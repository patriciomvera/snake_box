import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s29030 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375437) (lf 90117) (lf 90117)) (node (lf 30239724216359) (lf 139654083944560) (lf 30239724216359) (lf 30239724216359)) (node (lf 56630687948871) (lf 124803965845516) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129454227529) (lf 118757322850326) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1253509) (lf 3473779) (lf 1253509) (lf 1253509)) (node (lf 34637770711055) (lf 8412679163596036030510) (lf 34637770711055) (lf 34637770711055)) (node (lf 52232238784583) (lf 1022421580158320678) (lf 52232238784583) (lf 52232238784583)) (node (lf 62129454063665) (lf 11006705700) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3422724115) (lf 98964972666932) (lf 3422724115) (lf 3422724115)) (node (lf 134702591025301) (lf 8486484158687564480566) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511405016791359471638) (lf 124809334554716) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 136905641107641) (lf 122058944790596) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10403094669) (lf 119852807913477) (lf 10403094669) (lf 10403094669)) (node (lf 4228210715) (lf 1080990361923141716) (lf 4228210715) (lf 4228210715)) (node (lf 1826911) (lf 747675610448707598) (lf 1826911) (lf 1826911)) (lf 3211553))) (node (node (node (lf 1138823) (lf 3408215) (lf 1138823) (lf 1138823)) (node (lf 8486322024707362447494) (lf 819754091852234796) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 5973286981) (lf 936830092997951508) (lf 5973286981) (lf 5973286981)) (node (lf 811051) (lf 11006148640) (lf 811051) (lf 811051))) (node (node (lf 5033385995) (lf 3506557) (lf 5033385995) (lf 5033385995)) (node (lf 8781505959783715651726) (lf 9297978767246163886132) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12396716465226405969936) (lf 16845766704) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 2023669) (lf 7010609521500759752752) (lf 2023669) (lf 2023669))) (node (node (lf 1220629) (lf 139650057429044) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407855654) (lf 1080976068271833164) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076770979996205891734) (lf 82472767504396) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1711436585126035516)) (node (node (lf 10403111055) (lf 17046339591) (lf 10403111055) (lf 10403111055)) (node (lf 174826577117230) (lf 1144040763551432790) (lf 174826577117230) (lf 174826577117230)) (node (lf 14832836817) (lf 891790798524825614) (lf 14832836817) (lf 14832836817)) (lf 3260711))) (node (node (node (lf 1155205) (lf 3318163) (lf 1155205) (lf 1155205)) (node (lf 11879653541) (lf 119852807913516) (lf 11879653541) (lf 11879653541)) (node (lf 13758980291) (lf 1022431474957811738) (lf 13758980291) (lf 13758980291)) (node (lf 1941613) (lf 990899676335603744) (lf 1941613) (lf 1941613))) (node (node (lf 13758505101) (lf 117653515894791) (lf 13758505101) (lf 13758505101)) (node (lf 16174686353) (lf 9150548929844295155764) (lf 16174686353) (lf 16174686353)) (node (lf 14430134467) (lf 16845865020) (lf 14430134467) (lf 14430134467)) (node (lf 16712114405) (lf 7674737348549831868472) (lf 16712114405) (lf 16712114405))) (node (node (lf 14429659287) (lf 139650191646774) (lf 14429659287) (lf 14429659287)) (node (lf 9076653868811560468630) (lf 9150621000632472748108) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711885001) (lf 96766418878476) (lf 16711885001) (lf 16711885001)) (lf 3482023)) (node (node (lf 158331889188880) (lf 1135026961187028997) (lf 158331889188880) (lf 158331889188880)) (node (lf 12752224440) (lf 9150621013826612281444) (lf 12752224440) (lf 12752224440)) (node (lf 57731139018789) (lf 7231862348601457147924) (lf 57731139018789) (lf 57731139018789)) (lf 3506485))) (node (node (node (lf 335879) (lf 3309929) (lf 335879) (lf 335879)) (node (lf 33538124849165) (lf 1135043453861691436) (lf 33538124849165) (lf 33538124849165)) (node (lf 100344827939109294114947140) (lf 122052435230752) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16980484301) (lf 7010591500505180471332) (lf 16980484301) (lf 16980484301))) (node (node (lf 2214731789) (lf 95666437783598) (lf 2214731789) (lf 2214731789)) (node (lf 29140480991253) (lf 9298239976024551850036) (lf 29140480991253) (lf 29140480991253)) (node (lf 12544182333624451366932) (lf 1022438074980466758) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 17114783975) (lf 118759872987196) (lf 17114783975) (lf 17114783975))) (node (node (lf 10268893333) (lf 139651668025420) (lf 10268893333) (lf 10268893333)) (node (lf 101717107974297) (lf 139654083772494) (lf 101717107974297) (lf 101717107974297)) (node (lf 9224371956382669815962) (lf 81373390077966) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3260687)) (node (node (lf 8338730055520019054755) (lf 139653278638180) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55531042021443) (lf 1144050660901060720) (lf 55531042021443) (lf 55531042021443)) (node (lf 108203214782563297027211302) (lf 114359142055956) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3506491)))) (node (node (node (node (lf 155655) (lf 3457359) (lf 155655) (lf 155655)) (node (lf 88859811084653856798556166) (lf 1135043454465704056) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127008023044291) (lf 1022420479036063758) (lf 127008023044291) (lf 127008023044291)) (node (lf 66528037642313) (lf 90170288537626) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1384593) (lf 3375481) (lf 1384593) (lf 1384593)) (node (lf 97318524510375) (lf 8486529190285791756334) (lf 97318524510375) (lf 97318524510375)) (node (lf 52232104534087) (lf 1022435873809694758) (lf 52232104534087) (lf 52232104534087)) (node (lf 132507191877809) (lf 101166210285606) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5570224147) (lf 1026919677798285319) (lf 5570224147) (lf 5570224147)) (node (lf 9002857885867424759956) (lf 9150611981338590085174) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122610110881943) (lf 14898978910) (lf 122610110881943) (lf 122610110881943)) (node (lf 1121531563521802424) (lf 118760544075846) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14832328845) (lf 126450682986501) (lf 14832328845) (lf 14832328845)) (node (lf 1414164371210584090) (lf 1117024657037197396) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 14967070935) (lf 792711606722494478) (lf 14967070935) (lf 14967070935)) (lf 3326241))) (node (node (node (lf 1204363) (lf 3277145) (lf 1204363) (lf 1204363)) (node (lf 3288670247) (lf 1116991671687872556) (lf 3288670247) (lf 3288670247)) (node (lf 7047159881) (lf 15234924564) (lf 7047159881) (lf 7047159881)) (node (lf 1941731) (lf 936845484885409824) (lf 1941731) (lf 1941731))) (node (node (lf 13624254603) (lf 100064618266629) (lf 13624254603) (lf 13624254603)) (node (lf 26941189365777) (lf 8412634130898297126964) (lf 26941189365777) (lf 26941189365777)) (node (lf 132505178579089) (lf 1022435875017654328) (lf 132505178579089) (lf 132505178579089)) (node (lf 2007219) (lf 107763951239216) (lf 2007219) (lf 2007219))) (node (node (lf 10182981044251920580612) (lf 963870384741597238) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 105015777091751) (lf 8486466156383682871372) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526426882133) (lf 990868890009731084) (lf 66526426882133) (lf 66526426882133)) (lf 1139548160517701820)) (node (node (lf 14966546575) (lf 1026938371845161046) (lf 14966546575) (lf 14966546575)) (node (lf 1564847) (lf 1144050659156230230) (lf 1564847) (lf 1564847)) (node (lf 14899970256) (lf 120955809267726) (lf 14899970256) (lf 14899970256)) (lf 3457325))) (node (node (node (lf 1105927) (lf 3391845) (lf 1105927) (lf 1105927)) (node (lf 368683) (lf 1026938369496236076) (lf 368683) (lf 368683)) (node (lf 14698504331) (lf 15234973722) (lf 14698504331) (lf 14698504331)) (node (lf 7584194605) (lf 990906273405468704) (lf 7584194605) (lf 7584194605))) (node (node (lf 43433863536651) (lf 131950321729580) (lf 43433863536651) (lf 43433863536651)) (node (lf 434227) (lf 9298140896832749518900) (lf 434227) (lf 434227)) (node (lf 51133264076883) (lf 1022431477373730878) (lf 51133264076883) (lf 51133264076883)) (node (lf 16443547829) (lf 118759604551736) (lf 16443547829) (lf 16443547829))) (node (node (lf 7896026202252887867526) (lf 963882479503720524) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 66524279136309) (lf 1144050658485141580) (lf 66524279136309) (lf 66524279136309)) (node (lf 52233044189211) (lf 101164465455116) (lf 52233044189211) (lf 52233044189211)) (lf 3178761)) (node (node (lf 158331889188880) (lf 139652607565914) (lf 158331889188880) (lf 158331889188880)) (node (lf 1597507) (lf 9298240002412830916708) (lf 1597507) (lf 1597507)) (node (lf 13134568224772871192612) (lf 7674638249566820237332) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3424567))) (node (node (node (lf 335877) (lf 3457387) (lf 335877) (lf 335877)) (node (lf 90673421184014633310388236) (lf 9150395804158429397038) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 100344827939107644646129676) (lf 1022408385884373028) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584210991) (lf 855774096133701668) (lf 7584210991) (lf 7584210991))) (node (node (lf 5436088337) (lf 1116988374025961518) (lf 5436088337) (lf 5436088337)) (node (lf 33538661720085) (lf 1144052855897817140) (lf 33538661720085) (lf 33538661720085)) (node (lf 52232775721043) (lf 990906273875329104) (lf 52232775721043) (lf 52232775721043)) (node (lf 16577781943) (lf 108864402407486) (lf 16577781943) (lf 16577781943))) (node (node (lf 14563877013) (lf 125353251864654) (lf 14563877013) (lf 14563877013)) (node (lf 16711622839) (lf 139652338729044) (lf 16711622839) (lf 16711622839)) (node (lf 68725718605901) (lf 8117243010447808053262) (lf 68725718605901) (lf 68725718605901)) (lf 3277077)) (node (node (lf 55528894308389) (lf 1117019159478976517) (lf 55528894308389) (lf 55528894308389)) (node (lf 55531042086981) (lf 1022398488668962828) (lf 55531042086981) (lf 55531042086981)) (node (lf 1108016365720846502) (lf 828744798566613014) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3547567)))) (node (node (node (node (lf 548875) (lf 3342673) (lf 548875) (lf 548875)) (node (lf 127005875314855) (lf 139654620831864) (lf 127005875314855) (lf 127005875314855)) (node (lf 1035945575462789254) (lf 124804100063246) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 108807751488355205353373736) (lf 103364428267546) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1646761) (lf 3473785) (lf 1646761) (lf 1646761)) (node (lf 105015240155279) (lf 9298194936729743179822) (lf 105015240155279) (lf 105015240155279)) (node (lf 1712209) (lf 16845684774) (lf 1712209) (lf 1712209)) (node (lf 1085498367919390896) (lf 107763280150566) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 12013707411) (lf 1080962875541815348) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 9150666024534118629430) (lf 1499191) (lf 1499191)) (node (lf 122609976631447) (lf 7674485122781442850828) (lf 122609976631447) (lf 122609976631447)) (node (lf 2089211) (lf 120960238452816) (lf 2089211) (lf 2089211))) (node (node (lf 14832607381) (lf 131950455947348) (lf 14832607381) (lf 14832607381)) (node (lf 8389107757) (lf 8486484176279750525014) (lf 8389107757) (lf 8389107757)) (node (lf 1827031) (lf 101164599672846) (lf 1827031) (lf 1827031)) (lf 3178789))) (node (node (node (lf 1597587) (lf 3440987) (lf 1597587) (lf 1597587)) (node (lf 3825541157) (lf 139650190983212) (lf 3825541157) (lf 3825541157)) (node (lf 14027399365) (lf 1022420479572934678) (lf 14027399365) (lf 14027399365)) (node (lf 1958115) (lf 972878680487821344) (lf 1958115) (lf 1958115))) (node (node (lf 7453250302387237781643) (lf 136348368306183) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 62125695672337) (lf 1144026467618357300) (lf 62125695672337) (lf 62125695672337)) (node (lf 1728595) (lf 15235219512) (lf 1728595) (lf 1728595)) (node (lf 2023603) (lf 120958090969136) (lf 2023603) (lf 2023603))) (node (node (lf 12147957909) (lf 1080963975053443126) (lf 12147957909) (lf 12147957909)) (node (lf 100617327796375) (lf 8412697194487219961932) (lf 100617327796375) (lf 100617327796375)) (node (lf 12691760790363645214744) (lf 8117306059743079727116) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 1148555360443547838)) (node (node (lf 14966841495) (lf 1080981567373705302) (lf 14966841495) (lf 14966841495)) (node (lf 140200551833775) (lf 9298185953719744233562) (lf 140200551833775) (lf 140200551833775)) (node (lf 843875) (lf 6789077440436839301140) (lf 843875) (lf 843875)) (lf 3457327))) (node (node (node (lf 581639) (lf 3539301) (lf 581639) (lf 581639)) (node (lf 11745452171) (lf 1135026961187029036) (lf 11745452171) (lf 11745452171)) (node (lf 42336231399437) (lf 103360737280032) (lf 42336231399437) (lf 42336231399437)) (node (lf 8389501005) (lf 14764703776) (lf 8389501005) (lf 8389501005))) (node (node (lf 11745239183) (lf 17046011909) (lf 11745239183) (lf 11745239183)) (node (lf 12148170915) (lf 9150611980239078457396) (lf 12148170915) (lf 12148170915)) (node (lf 51132995624981) (lf 12751495230) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121147447) (lf 12348883000) (lf 8121147447) (lf 8121147447))) (node (node (lf 3825410071) (lf 1035940073407561804) (lf 3825410071) (lf 3825410071)) (node (lf 66524279119897) (lf 17046339662) (lf 66524279119897) (lf 66524279119897)) (node (lf 12765570287955625001034) (lf 891789699013197836) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3293449)) (node (node (lf 3422855203) (lf 1080989263820882020) (lf 3422855203) (lf 3422855203)) (node (lf 13356277955) (lf 1144052859119042660) (lf 13356277955) (lf 13356277955)) (node (lf 1062975421309026468) (lf 101165002326036) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3211577))) (node (node (node (lf 598033) (lf 3375473) (lf 598033) (lf 598033)) (node (lf 1433647) (lf 1144014372587618350) (lf 1433647) (lf 1433647)) (node (lf 121510062301325) (lf 1022421580024102948) (lf 121510062301325) (lf 121510062301325)) (node (lf 16175194343) (lf 7674737337554715590692) (lf 16175194343) (lf 16175194343))) (node (node (lf 14026940559) (lf 139649654759470) (lf 14026940559) (lf 14026940559)) (node (lf 11363464594523139899412) (lf 1026920777310126134) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 52232775720983) (lf 15235416144) (lf 52232775720983) (lf 52232775720983)) (node (lf 66528440295481) (lf 12751536190) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 6107127827) (lf 136347495546885) (lf 6107127827) (lf 6107127827)) (node (lf 12416622745) (lf 1117012562409111636) (lf 12416622745) (lf 12416622745)) (node (lf 16980353243) (lf 936826793187606542) (lf 16980353243) (lf 16980353243)) (lf 3211543)) (node (node (lf 125906229436579) (lf 1135033558861054054) (lf 125906229436579) (lf 125906229436579)) (node (lf 125907840311491) (lf 1022408384273760268) (lf 125907840311491) (lf 125907840311491)) (node (lf 62129454243941) (lf 91269531746326) (lf 62129454243941) (lf 62129454243941)) (lf 3227973)))) (node (node (node (node (lf 1138821) (lf 3473749) (lf 1138821) (lf 1138821)) (node (lf 127005875364007) (lf 139654889267324) (lf 127005875364007) (lf 127005875364007)) (node (lf 5436416071) (lf 1022401787740766228) (lf 5436416071) (lf 5436416071)) (node (lf 892971) (lf 828752495148040224) (lf 892971) (lf 892971))) (node (node (lf 1812045835) (lf 3391869) (lf 1812045835) (lf 1812045835)) (node (lf 105015105872015) (lf 1144050656471875630) (lf 105015105872015) (lf 105015105872015)) (node (lf 62127843434513) (lf 936845486160740400) (lf 62127843434513) (lf 62127843434513)) (node (lf 974931) (lf 120957419880486) (lf 974931) (lf 974931))) (node (node (lf 14161207443) (lf 1135006071070359604) (lf 14161207443) (lf 14161207443)) (node (lf 31339772698647) (lf 1080976068271784012) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804116066455) (lf 7231790286609372577804) (lf 135804116066455) (lf 135804116066455)) (node (lf 208915598770236) (lf 122060555403356) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 120958896783508) (lf 138546787287045) (lf 120958896783508) (lf 120958896783508)) (node (lf 2072765) (lf 9150611998930776129622) (lf 2072765) (lf 2072765)) (node (lf 17114587351) (lf 8117423154432903200782) (lf 17114587351) (lf 17114587351)) (lf 3309861))) (node (node (node (lf 106501) (lf 3195229) (lf 106501) (lf 106501)) (node (lf 7046897705) (lf 1117004865827602476) (lf 7046897705) (lf 7046897705)) (node (lf 5302231115) (lf 124804636934166) (lf 5302231115) (lf 5302231115)) (node (lf 1859787) (lf 990895278289027104) (lf 1859787) (lf 1859787))) (node (node (lf 9887797105876965343236) (lf 100064484048940) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11879702697) (lf 981883680853753908) (lf 11879702697) (lf 11879702697)) (node (lf 5704933395) (lf 999902478013808700) (lf 5704933395) (lf 5704933395)) (node (lf 1859763) (lf 855785091249979448) (lf 1859763) (lf 1859763))) (node (node (lf 10256777027746147745798) (lf 1135007170716205110) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 9076653869361651925158) (lf 8855464088253328293964) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711885015) (lf 8117315066942334484492) (lf 16711885015) (lf 16711885015)) (lf 3195139)) (node (node (lf 122058542629014) (lf 139652338728967) (lf 122058542629014) (lf 122058542629014)) (node (lf 12819308721) (lf 1144040763819868250) (lf 12819308721) (lf 12819308721)) (node (lf 1892579) (lf 855765297221861396) (lf 1892579) (lf 1892579)) (lf 3309873))) (node (node (node (lf 1630343) (lf 3457383) (lf 1630343) (lf 1630343)) (node (lf 24741897609229) (lf 1117018059967332396) (lf 24741897609229) (lf 24741897609229)) (node (lf 51132727140365) (lf 124808529051680) (lf 51132727140365) (lf 51132727140365)) (node (lf 16980517101) (lf 7231871364596804927524) (lf 16980517101) (lf 16980517101))) (node (node (lf 1140973581) (lf 810743599364210734) (lf 1140973581) (lf 1140973581)) (node (lf 819754100241744018) (lf 9150620987438333214772) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 48933972254741) (lf 124807723941956) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114800375) (lf 882808888037507132) (lf 17114800375) (lf 17114800375))) (node (node (lf 5972893717) (lf 1117004865827602437) (lf 5972893717) (lf 5972893717)) (node (lf 11511308765289750265880) (lf 1117018059967332430) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 9224371956933029675210) (lf 120955675049996) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3326221)) (node (node (lf 11476967587) (lf 1117018059967332359) (lf 11476967587) (lf 11476967587)) (node (lf 14161600707) (lf 9298276032309361573990) (lf 14161600707) (lf 14161600707)) (node (lf 65427989127207) (lf 107762072190996) (lf 65427989127207) (lf 65427989127207)) (lf 3359035))) (node (node (node (lf 1253511) (lf 3482023) (lf 1253511) (lf 1253511)) (node (lf 26941189316623) (lf 139649654308910) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707800064226900869260) (lf 15235055652) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040911023) (lf 8117540260117842952228) (lf 16040911023) (lf 16040911023))) (node (node (lf 936845489248256140) (lf 918833285130780677) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 103916265447589) (lf 139650191228982) (lf 103916265447589) (lf 103916265447589)) (node (lf 52232641372183) (lf 124809066119256) (lf 52232641372183) (lf 52232641372183)) (node (lf 1693419988264353848) (lf 936856481612562500) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 1269899) (lf 17046290439) (lf 1269899) (lf 1269899)) (node (lf 16711622809) (lf 1080989262411497556) (lf 16711622809) (lf 16711622809)) (node (lf 16980353229) (lf 738668411193950222) (lf 16980353229) (lf 16980353229)) (lf 3326231)) (node (node (lf 8412526037914533249156) (lf 139653412601863) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1026930679425286276) (lf 972854491970469900) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129454243881) (lf 103364159832086) (lf 62129454243881) (lf 62129454243881)) (lf 3211591))))) (node (node (node (node (node (lf 155653) (lf 3440973) (lf 155653) (lf 155653)) (node (lf 56628540153895) (lf 139654083772423) (lf 56628540153895) (lf 56628540153895)) (node (lf 98530627489893313900199942) (lf 15234859020) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129454227497) (lf 120956346138646) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1384581) (lf 3506547) (lf 1384581) (lf 1384581)) (node (lf 91277957943850287122169894) (lf 9298122879135705120814) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 44535523106831) (lf 1022425978204897318) (lf 44535523106831) (lf 44535523106831)) (node (lf 13577312605488510992464) (lf 8117360117232259432486) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5570207763) (lf 98961684070407) (lf 5570207763) (lf 5570207763)) (node (lf 134702322458773) (lf 1144034164334084150) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441748167) (lf 14764761180) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905708437720) (lf 13154189380) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 12684845205) (lf 125353251864660) (lf 12684845205) (lf 12684845205)) (node (lf 3422904347) (lf 1117019159478976596) (lf 3422904347) (lf 3422904347)) (node (lf 52232909938767) (lf 91268994875406) (lf 52232909938767) (lf 52232909938767)) (lf 3244321))) (node (node (node (lf 1204359) (lf 3424599) (lf 1204359) (lf 1204359)) (node (lf 8486322024707295297670) (lf 98961281417260) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7047028805) (lf 1022431474555158548) (lf 7047028805) (lf 7047028805)) (node (lf 614443) (lf 990883183660941344) (lf 614443) (lf 614443))) (node (node (lf 9597722763) (lf 3539325) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959783715618958) (lf 1144014372990271540) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027432137) (lf 1022420481854636088) (lf 14027432137) (lf 14027432137)) (node (lf 2056437) (lf 103365904662576) (lf 2056437) (lf 2056437))) (node (node (lf 46732801122323) (lf 918834388467810358) (lf 46732801122323) (lf 46732801122323)) (node (lf 93696104703966975552176150) (lf 1117004865827668044) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9076798002144061472918) (lf 84671790792716) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1139548161054703836)) (node (node (lf 12819062935) (lf 17046757460) (lf 12819062935) (lf 12819062935)) (node (lf 12819292335) (lf 9150666042126304673878) (lf 12819292335) (lf 12819292335)) (node (lf 122060556402896) (lf 108861181181966) (lf 122060556402896) (lf 122060556402896)) (lf 3309863))) (node (node (node (lf 1220741) (lf 3342687) (lf 1220741) (lf 1220741)) (node (lf 12416524453) (lf 136347495596076) (lf 12416524453) (lf 12416524453)) (node (lf 14698520779) (lf 972862188551864346) (lf 14698520779) (lf 14698520779)) (node (lf 7584194661) (lf 107759119400992) (lf 7584194661) (lf 7584194661))) (node (node (lf 918813498284261508) (lf 125353251864620) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1080961229026295952) (lf 9298122882434240004148) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14430134419) (lf 1130511271360757822) (lf 14430134419) (lf 14430134419)) (node (lf 16712114357) (lf 108863999754296) (lf 16712114357) (lf 16712114357))) (node (node (lf 118209782161559) (lf 112159246368844) (lf 118209782161559) (lf 118209782161559)) (node (lf 1515577) (lf 1144040762880344140) (lf 1515577) (lf 1515577)) (node (lf 16711884953) (lf 7231952416195958210572) (lf 16711884953) (lf 16711884953)) (lf 3514795)) (node (node (lf 158331889188880) (lf 139652607197189) (lf 158331889188880) (lf 158331889188880)) (node (lf 12752224432) (lf 9298194966416557129828) (lf 12752224432) (lf 12752224432)) (node (lf 13134568226422340206660) (lf 8117306064141126238228) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3522869))) (node (node (node (lf 598023) (lf 3359083) (lf 598023) (lf 598023)) (node (lf 59927477723149) (lf 139654620708908) (lf 59927477723149) (lf 59927477723149)) (node (lf 100344237589254090412032012) (lf 811040) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1957999) (lf 8117396144929766834212) (lf 1957999) (lf 1957999))) (node (node (lf 3288473613) (lf 1026916381478387758) (lf 3288473613) (lf 3288473613)) (node (lf 33538930286629) (lf 1144046258827952180) (lf 33538930286629) (lf 33538930286629)) (node (lf 12544200348022960848916) (lf 124807858159686) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 17114783959) (lf 120958896275516) (lf 17114783959) (lf 17114783959))) (node (node (lf 12416393367) (lf 139651667558407) (lf 12416393367) (lf 12416393367)) (node (lf 136901614297269) (lf 139654620708942) (lf 136901614297269) (lf 136901614297269)) (node (lf 1810525) (lf 675618011578810382) (lf 1810525) (lf 1810525)) (lf 3178773)) (node (node (lf 1351717) (lf 139653278654564) (lf 1351717) (lf 1351717)) (node (lf 46734412161093) (lf 1144052859924349040) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407143297191) (lf 120956211920916) (lf 131407143297191) (lf 131407143297191)) (lf 3522875)))) (node (node (node (node (lf 548871) (lf 3211601) (lf 548871) (lf 548871)) (node (lf 88859811120682653817520134) (lf 139654620708869) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 963880284776317062) (lf 1022425976594284558) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 66528037642281) (lf 91269800181786) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1646737) (lf 3408249) (lf 1646737) (lf 1646737)) (node (lf 97318524510351) (lf 8855464071760653877294) (lf 97318524510351) (lf 97318524510351)) (node (lf 43435743043599) (lf 1022438072832983078) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507057660081) (lf 7231970444888118886438) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 3422773267) (lf 1026919680147488820) (lf 3422773267) (lf 3422773267)) (node (lf 9002839869819446395028) (lf 9298185933928534933558) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804250415303) (lf 1859688) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905708208312) (lf 120959567364166) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 14832607387) (lf 126452763508820) (lf 14832607387) (lf 14832607387)) (node (lf 1548349) (lf 139654083772500) (lf 1548349) (lf 1548349)) (node (lf 17114587355) (lf 96766553096206) (lf 17114587355) (lf 17114587355)) (lf 3359011))) (node (node (node (lf 1335435) (lf 3342681) (lf 1335435) (lf 1335435)) (node (lf 3825541159) (lf 139650056749100) (lf 3825541159) (lf 3825541159)) (node (lf 13490512069) (lf 1022401787874983958) (lf 13490512069) (lf 13490512069)) (node (lf 2056429) (lf 990888681219162144) (lf 2056429) (lf 2056429))) (node (node (lf 10403045515) (lf 100064484048903) (lf 10403045515) (lf 10403045515)) (node (lf 62125695688749) (lf 8486421107193269551156) (lf 62125695688749) (lf 62125695688749)) (node (lf 16174948553) (lf 990893079735795768) (lf 16174948553) (lf 16174948553)) (node (lf 2056439) (lf 108863462883376) (lf 2056439) (lf 2056439))) (node (node (lf 83418980840614172431630340) (lf 981884783251111990) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105015777091735) (lf 8855401037858544992332) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526426882073) (lf 9395503116) (lf 66526426882073) (lf 66526426882073)) (lf 9335178535360133824700)) (node (node (lf 14966841499) (lf 1035945568885194759) (lf 14966841499) (lf 14966841499)) (node (lf 17114325167) (lf 1144052858179518550) (lf 17114325167) (lf 17114325167)) (node (lf 14899937488) (lf 122055320911886) (lf 14899937488) (lf 14899937488)) (lf 3522861))) (node (node (node (lf 122887) (lf 3424613) (lf 122887) (lf 122887)) (node (lf 385067) (lf 1080981565829988396) (lf 385067) (lf 385067)) (node (lf 1679437) (lf 16845586458) (lf 1679437) (lf 1679437)) (node (lf 8389501029) (lf 114356189265952) (lf 8389501029) (lf 8389501029))) (node (node (lf 9961448974183116652550) (lf 136347495268357) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 450611) (lf 1144034164199866420) (lf 450611) (lf 450611)) (node (lf 48933972369477) (lf 1022435875420307518) (lf 48933972369477) (lf 48933972369477)) (node (lf 2023543) (lf 990893080071340088) (lf 2023543) (lf 2023543))) (node (node (lf 1253401) (lf 981896874993221637) (lf 1253401) (lf 1253401)) (node (lf 66524279136297) (lf 1144052857508429900) (lf 66524279136297) (lf 66524279136297)) (node (lf 51133398278171) (lf 103363488743436) (lf 51133398278171) (lf 51133398278171)) (lf 3211529)) (node (node (lf 158331889188880) (lf 1035953265466703877) (lf 158331889188880) (lf 158331889188880)) (node (lf 4765294659) (lf 1144046262049177700) (lf 4765294659) (lf 4765294659)) (node (lf 134705543946405) (lf 96766955749396) (lf 134705543946405) (lf 134705543946405)) (lf 3473719))) (node (node (node (lf 598021) (lf 3506539) (lf 598021) (lf 598021)) (node (lf 90673421238059478307651596) (lf 9297969756748374245422) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100344827939109294114897932) (lf 1022413883442593828) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449927759) (lf 104464611000356) (lf 7449927759) (lf 7449927759))) (node (node (lf 5436219409) (lf 1135002771930857477) (lf 5436219409) (lf 5436219409)) (node (lf 11363464596172608782372) (lf 8412634131997808754742) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 48934106587207) (lf 124808529248336) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577650871) (lf 114361960628286) (lf 16577650871) (lf 16577650871))) (node (node (lf 14564139161) (lf 126452763508814) (lf 14564139161) (lf 14564139161)) (node (lf 136901614297257) (lf 1026940568519524436) (lf 136901614297257) (lf 136901614297257)) (node (lf 68725718556749) (lf 82472901722126) (lf 68725718556749) (lf 68725718556749)) (lf 3293461)) (node (node (lf 55528894341157) (lf 1117019160351539302) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926090784102505085681668) (lf 1022399588180606988) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1071983720075411622) (lf 990874387567869974) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3424579)))) (node (node (node (node (lf 286739) (lf 3375445) (lf 286739) (lf 286739)) (node (lf 100617059360931) (lf 139654889177093) (lf 100617059360931) (lf 100617059360931)) (node (lf 1035945575395639430) (lf 15234875406) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 909421) (lf 114359544709146) (lf 909421) (lf 909421))) (node (node (lf 7379454317793767374980) (lf 3187075) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 131403519221903) (lf 1144040760867078190) (lf 131403519221903) (lf 131403519221903)) (node (lf 44535523156041) (lf 1022420481317765168) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507124760752) (lf 108862791794726) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 14161191059) (lf 1116991671687872517) (lf 14161191059) (lf 14161191059)) (node (lf 34638441930791) (lf 1144046258962169910) (lf 34638441930791) (lf 34638441930791)) (node (lf 118211661586583) (lf 8117206980551277395980) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056411) (lf 122059750096976) (lf 2056411) (lf 2056411))) (node (node (lf 14832607373) (lf 136347495596037) (lf 14832607373) (lf 14832607373)) (node (lf 68723570810925) (lf 8855419057754612645974) (lf 68723570810925) (lf 68723570810925)) (node (lf 2089183) (lf 8117414147233648443406) (lf 2089183) (lf 2089183)) (lf 3195173))) (node (node (node (lf 1597603) (lf 3473755) (lf 1597603) (lf 1597603)) (node (lf 7046766629) (lf 963882476215304236) (lf 7046766629) (lf 7046766629)) (node (lf 14564270277) (lf 1022425977131155478) (lf 14564270277) (lf 14564270277)) (node (lf 2056431) (lf 990893079265738784) (lf 2056431) (lf 2056431))) (node (node (lf 1155085) (lf 17046740999) (lf 1155085) (lf 1155085)) (node (lf 11215841098488869093392) (lf 1116991671688085556) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 5839167571) (lf 1022421581634715708) (lf 5839167571) (lf 5839167571)) (node (lf 2056419) (lf 122057602613296) (lf 2056419) (lf 2056419))) (node (node (lf 810731505810817156) (lf 1116992772072472630) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105015642742935) (lf 9150566957436944203852) (lf 105015642742935) (lf 105015642742935)) (node (lf 12691900403601495359512) (lf 90169349013516) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 1148555359906676926)) (node (node (lf 14966841487) (lf 1117010363385823237) (lf 14966841487) (lf 14966841487)) (node (lf 17114325175) (lf 1144039664308224090) (lf 17114325175) (lf 17114325175)) (node (lf 811075) (lf 82473304375316) (lf 811075) (lf 811075)) (lf 3522863))) (node (node (node (lf 1171591) (lf 3359079) (lf 1171591) (lf 1171591)) (node (lf 95668988559498) (lf 139652607197228) (lf 95668988559498) (lf 95668988559498)) (node (lf 51132458688525) (lf 124807186710560) (lf 51132458688525) (lf 51132458688525)) (node (lf 8389500973) (lf 14898937888) (lf 8389500973) (lf 8389500973))) (node (node (lf 11745222795) (lf 17046741036) (lf 11745222795) (lf 11745222795)) (node (lf 12148170899) (lf 9298185932829023305780) (lf 12148170899) (lf 12148170899)) (node (lf 46734814781461) (lf 15235268670) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986798679) (lf 104466221613116) (lf 7986798679) (lf 7986798679))) (node (node (lf 5972893719) (lf 1035940073541779532) (lf 5972893719) (lf 5972893719)) (node (lf 11511025036863824265240) (lf 139652338729038) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 12765570287955624935450) (lf 108861046964236) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3195149)) (node (node (lf 3422871587) (lf 1080989263955099748) (lf 3422871587) (lf 3422871587)) (node (lf 13624713411) (lf 9150666050922397696102) (lf 13624713411) (lf 13624713411)) (node (lf 1099004218327990436) (lf 103364025614356) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3227961))) (node (node (node (lf 79791760605869320014184452) (lf 3408241) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 26941189349415) (lf 7896125293534955274286) (lf 26941189349415) (lf 26941189349415)) (node (lf 130306155323533) (lf 936838889090973732) (lf 130306155323533) (lf 130306155323533)) (node (lf 17114734831) (lf 891802893152731172) (lf 17114734831) (lf 17114734831))) (node (node (lf 11879456909) (lf 139649654046727) (lf 11879456909) (lf 11879456909)) (node (lf 101716973740197) (lf 139650191179830) (lf 101716973740197) (lf 101716973740197)) (node (lf 48934106488855) (lf 16846028880) (lf 48934106488855) (lf 48934106488855)) (node (lf 66527500640313) (lf 7674737355146901635140) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 6107127819) (lf 136348368306254) (lf 6107127819) (lf 6107127819)) (node (lf 16711622837) (lf 1135026961187029076) (lf 16711622837) (lf 16711622837)) (node (lf 1810651) (lf 990869989521358862) (lf 1810651) (lf 1810651)) (lf 3227927)) (node (node (lf 125906229469349) (lf 1135033558995271782) (lf 125906229469349) (lf 125906229469349)) (node (lf 125907840344261) (lf 1130507969470382092) (lf 125907840344261) (lf 125907840344261)) (node (lf 66527500755045) (lf 96767089967126) (lf 66527500755045) (lf 66527500755045)) (lf 3260741)))) (node (node (node (node (lf 1204357) (lf 3490133) (lf 1204357) (lf 1204357)) (node (lf 6715398561535624495238) (lf 1026916379263352876) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 5973286983) (lf 124804502126612) (lf 5973286983) (lf 5973286983)) (node (lf 909411) (lf 855774093314916384) (lf 909411) (lf 909411))) (node (node (lf 2885787659) (lf 3416479) (lf 2885787659) (lf 2885787659)) (node (lf 131404458745999) (lf 1144052855495163950) (lf 131404458745999) (lf 131404458745999)) (node (lf 62127843418129) (lf 1130517867491098672) (lf 62127843418129) (lf 62127843418129)) (node (lf 811091) (lf 11140923430) (lf 811091) (lf 811091))) (node (node (lf 12013756563) (lf 139650056749061) (lf 12013756563) (lf 12013756563)) (node (lf 34638307680295) (lf 139651667574860) (lf 34638307680295) (lf 34638307680295)) (node (lf 9076798002144061571270) (lf 7674512144379207122956) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 208915598639164) (lf 14764802140) (lf 208915598639164) (lf 208915598639164))) (node (node (lf 120958896783500) (lf 138547391594580) (lf 120958896783500) (lf 120958896783500)) (node (lf 16980091061) (lf 1144039664039788630) (lf 16980091061) (lf 16980091061)) (node (lf 14967087321) (lf 855762001505796110) (lf 14967087321) (lf 14967087321)) (lf 3162407))) (node (node (node (lf 172037) (lf 3277149) (lf 172037) (lf 172037)) (node (lf 11342766245) (lf 139651667558444) (lf 11342766245) (lf 11342766245)) (node (lf 6107537483) (lf 15234940950) (lf 6107537483) (lf 6107537483)) (node (lf 1859755) (lf 12616957984) (lf 1859755) (lf 1859755))) (node (node (lf 9887797121270329483268) (lf 112159112134700) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 11879702673) (lf 1116991671688134708) (lf 11879702673) (lf 11879702673)) (node (lf 6107619411) (lf 124807187071036) (lf 6107619411) (lf 6107619411)) (node (lf 1728691) (lf 7674728341350577111096) (lf 1728691) (lf 1728691))) (node (node (lf 84023517546404981246148614) (lf 139650190983173) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076653869361651925142) (lf 9150611993433217990732) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564384921) (lf 91268860657676) (lf 14564384921) (lf 14564384921)) (lf 3227907)) (node (node (lf 122058542629006) (lf 139652339130454) (lf 122058542629006) (lf 122058542629006)) (node (lf 12685090993) (lf 1144046261378089050) (lf 12685090993) (lf 12685090993)) (node (lf 1859779) (lf 972858889278324756) (lf 1859779) (lf 1859779)) (lf 3375413))) (node (node (node (lf 57349) (lf 3539303) (lf 57349) (lf 57349)) (node (lf 33538393350181) (lf 139653278367788) (lf 33538393350181) (lf 33538393350181)) (node (lf 59928820162573) (lf 118753900298272) (lf 59928820162573) (lf 59928820162573)) (node (lf 16175177933) (lf 91270471270436) (lf 16175177933) (lf 16175177933))) (node (node (lf 2214731791) (lf 819750798618968110) (lf 2214731791) (lf 2214731791)) (node (lf 1482805) (lf 9298194940028278063156) (lf 1482805) (lf 1482805)) (node (lf 51132995510293) (lf 15235317828) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130791) (lf 107764756545596) (lf 16712130791) (lf 16712130791))) (node (node (lf 3825475609) (lf 1117004866834595916) (lf 3825475609) (lf 3825475609)) (node (lf 11511308765289616048152) (lf 139653278367822) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 9224371956933029675162) (lf 122055186694156) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3162383)) (node (node (lf 12013838499) (lf 1135032459349426276) (lf 12013838499) (lf 12013838499)) (node (lf 8338874188302428700867) (lf 1144050660229972070) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731273252903) (lf 7674737328758622568468) (lf 57731273252903) (lf 57731273252903)) (lf 3391803))) (node (node (node (lf 1384583) (lf 3359091) (lf 1384583) (lf 1384583)) (node (lf 34637904994319) (lf 981880382318870574) (lf 34637904994319) (lf 34637904994319)) (node (lf 8707854109071898132620) (lf 16845668388) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17114718383) (lf 990882084955062308) (lf 17114718383) (lf 17114718383))) (node (node (lf 1204243) (lf 918833288956182580) (lf 1204243) (lf 1204243)) (node (lf 134702859493557) (lf 8486466144289054965814) (lf 134702859493557) (lf 134702859493557)) (node (lf 65427317907479) (lf 14496325720) (lf 65427317907479) (lf 65427317907479)) (node (lf 13872496543862660726840) (lf 114362363281476) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1794203) (lf 17046757454) (lf 1794203) (lf 1794203)) (node (lf 9150418326558640242840) (lf 1117018059967332436) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 1810637) (lf 90169483231246) (lf 1810637) (lf 1810637)) (lf 3162395)) (node (node (lf 1026919682161262724) (lf 139653412872294) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1026932878448541828) (lf 1022435872064864268) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 66527500755017) (lf 107762206408726) (lf 66527500755017) (lf 66527500755017)) (lf 3227975))))) (node (node (node (node (node (lf 548869) (lf 3457357) (lf 548869) (lf 548869)) (node (lf 56628540203047) (lf 139654083960944) (lf 56628540203047) (lf 56628540203047)) (node (lf 98531217785703672605851654) (lf 1022398488803180558) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500738633) (lf 10067181590) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1646725) (lf 3539315) (lf 1646725) (lf 1646725)) (node (lf 91277957880799342247591950) (lf 1144031964773924910) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 61029271347279) (lf 936839988602601510) (lf 61029271347279) (lf 61029271347279)) (node (lf 13577312605488510992432) (lf 792724800862027814) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1812127763) (lf 963869282075574279) (lf 1812127763) (lf 1812127763)) (node (lf 6936804533563976614036) (lf 8486529194683838267446) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441748119) (lf 15235514460) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905708437688) (lf 936857581124190278) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 14832328853) (lf 125351037140999) (lf 14832328853) (lf 14832328853)) (node (lf 1414164371881738282) (lf 1135033558256894036) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1576312102422495310) (lf 7674638246268285353998) (lf 1576312102422495310) (lf 1576312102422495310)) (lf 3277089))) (node (node (node (lf 1335431) (lf 3178841) (lf 1335431) (lf 1335431)) (node (lf 1384489) (lf 981883680853491756) (lf 1384489) (lf 1384489)) (node (lf 5973352521) (lf 972858890016981012) (lf 5973352521) (lf 5973352521)) (node (lf 13355938164704931299370) (lf 11140382752) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 10403029131) (lf 3383707) (lf 10403029131) (lf 10403029131)) (node (lf 8781505959233624260750) (lf 7896125296833490157620) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16174948557) (lf 1022421581366280248) (lf 16174948557) (lf 16174948557)) (node (lf 2007267) (lf 8117423173124600873008) (lf 2007267) (lf 2007267))) (node (node (lf 46732801155093) (lf 100064484245558) (lf 46732801155093) (lf 46732801155093)) (node (lf 93696104730988573316399126) (lf 139651667624012) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9076798001593970114710) (lf 882782497342226444) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1139548161054703804)) (node (node (lf 14966546583) (lf 981902372551442437) (lf 14966546583) (lf 14966546583)) (node (lf 1564855) (lf 9298239994716249522262) (lf 1564855) (lf 1564855)) (node (lf 122060556402896) (lf 114358739402766) (lf 122060556402896) (lf 122060556402896)) (lf 3375405))) (node (node (node (lf 1351813) (lf 3514795) (lf 1351813) (lf 1351813)) (node (lf 12416589993) (lf 17046339628) (lf 12416589993) (lf 12416589993)) (node (lf 13758980235) (lf 990876587061379098) (lf 13758980235) (lf 13758980235)) (node (lf 8389533805) (lf 13153894432) (lf 8389533805) (lf 8389533805))) (node (node (lf 1171471) (lf 126450682658821) (lf 1171471) (lf 1171471)) (node (lf 1466419) (lf 1144031965176578100) (lf 1466419) (lf 1466419)) (node (lf 14698569923) (lf 1022425979815510078) (lf 14698569923) (lf 14698569923)) (node (lf 16980549861) (lf 8117504242315940200504) (lf 16980549861) (lf 16980549861))) (node (node (lf 14429642899) (lf 112155823800325) (lf 14429642899) (lf 14429642899)) (node (lf 31339772813353) (lf 9150666036628746534988) (lf 31339772813353) (lf 31339772813353)) (node (lf 1117012018962432152) (lf 7674674273965792755724) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3547567)) (node (node (lf 19327623192) (lf 139652607549530) (lf 19327623192) (lf 19327623192)) (node (lf 12752191664) (lf 1144040764490956900) (lf 12752191664) (lf 12752191664)) (node (lf 13134568226422340206628) (lf 90169885884436) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3359031))) (node (node (node (lf 139269) (lf 3391851) (lf 139269) (lf 139269)) (node (lf 90671650296583557193433100) (lf 139654889177132) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 100344827885064449117683724) (lf 1859616) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7584211047) (lf 101166076067876) (lf 7584211047) (lf 7584211047))) (node (node (lf 5435957261) (lf 1035923580733145134) (lf 5435957261) (lf 5435957261)) (node (lf 33538930286613) (lf 9298276004821570879540) (lf 33538930286613) (lf 33538930286613)) (node (lf 12544200349672429617172) (lf 15235334214) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 17114783927) (lf 122058407919676) (lf 17114783927) (lf 17114783927))) (node (node (lf 14563877015) (lf 139651668041804) (lf 14563877015) (lf 14563877015)) (node (lf 12416639145) (lf 139654889177166) (lf 12416639145) (lf 12416639145)) (node (lf 51133398294605) (lf 6124994650483552600078) (lf 51133398294605) (lf 51133398294605)) (lf 3195157)) (node (node (lf 29140078338083) (lf 1080990363332509798) (lf 29140078338083) (lf 29140078338083)) (node (lf 55530505183301) (lf 1144052860461219960) (lf 55530505183301) (lf 55530505183301)) (node (lf 135805189808295) (lf 9932963860) (lf 135805189808295) (lf 135805189808295)) (lf 3162431)))) (node (node (node (node (lf 155659) (lf 3244369) (lf 155659) (lf 155659)) (node (lf 88859811120685952419553286) (lf 139654620815480) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1035937878814244998) (lf 936826794463068174) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 108807456308923179341512744) (lf 96767358402586) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1384601) (lf 3424633) (lf 1384601) (lf 1384601)) (node (lf 105015240155303) (lf 9150611976940543574062) (lf 105015240155303) (lf 105015240155303)) (node (lf 52232104501263) (lf 124805710676006) (lf 52232104501263) (lf 52232104501263)) (node (lf 132507124990160) (lf 103365233573926) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 10134659219) (lf 1035926877187244037) (lf 10134659219) (lf 10134659219)) (node (lf 9002857884217955877012) (lf 1144039661892304950) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441649815) (lf 2056296) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905573990584) (lf 122059079008326) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 12684796045) (lf 126452897726548) (lf 12684796045) (lf 12684796045)) (node (lf 4094074925) (lf 139654620708948) (lf 4094074925) (lf 4094074925)) (node (lf 1827035) (lf 8117396132835138928654) (lf 1827035) (lf 1827035)) (lf 3424547))) (node (node (node (lf 1597579) (lf 3359067) (lf 1597579) (lf 1597579)) (node (lf 7046766631) (lf 1026920777309929516) (lf 7046766631) (lf 7046766631)) (node (lf 14027399367) (lf 1022407285433204758) (lf 14027399367) (lf 14027399367)) (node (lf 1941707) (lf 11811553312) (lf 1941707) (lf 1941707))) (node (node (lf 11476787339) (lf 9060384773) (lf 11476787339) (lf 11476787339)) (node (lf 62125695688745) (lf 9150503893848021368884) (lf 62125695688745) (lf 62125695688745)) (node (lf 16174948497) (lf 124806918635576) (lf 16174948497) (lf 16174948497)) (node (lf 2023651) (lf 114361021104176) (lf 2023651) (lf 2023651))) (node (node (lf 10182981059645284720644) (lf 1026920779524898870) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 101717107859607) (lf 9298122895628379537484) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426865737) (lf 7231862344203410636812) (lf 66526426865737) (lf 66526426865737)) (lf 1148555360443678942)) (node (node (lf 12819030159) (lf 1035945571099918422) (lf 12819030159) (lf 12819030159)) (node (lf 2089151) (lf 8486529214475047567450) (lf 2089151) (lf 2089151)) (node (lf 14765719760) (lf 9530310670) (lf 14765719760) (lf 14765719760)) (lf 3408175))) (node (node (node (lf 188423) (lf 3457381) (lf 188423) (lf 188423)) (node (lf 352291) (lf 139652338729004) (lf 352291) (lf 352291)) (node (lf 44535388921869) (lf 124806381305888) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315693645) (lf 13959299104) (lf 7315693645) (lf 7315693645))) (node (node (lf 9961593089371192508422) (lf 136348368306220) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 3691405347) (lf 8486529193584326639668) (lf 3691405347) (lf 3691405347)) (node (lf 48933972369429) (lf 1130524465500487742) (lf 48933972369429) (lf 48933972369429)) (node (lf 8121147495) (lf 120958627840056) (lf 8121147495) (lf 8121147495))) (node (node (lf 1677910037) (lf 1026932874152804428) (lf 1677910037) (lf 1677910037)) (node (lf 66524279136281) (lf 119852807913550) (lf 66524279136281) (lf 66524279136281)) (node (lf 51133398212635) (lf 7674701295563557027852) (lf 51133398212635) (lf 51133398212635)) (lf 3227913)) (node (node (lf 2617548835) (lf 1035953267547095140) (lf 2617548835) (lf 2617548835)) (node (lf 5570601027) (lf 9298276031209849946212) (lf 5570601027) (lf 5570601027)) (node (lf 1099008066820260036) (lf 7969822183543728963604) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3522871))) (node (node (node (lf 204817) (lf 3539307) (lf 204817) (lf 204817)) (node (lf 90673421238057828838834188) (lf 1144013273075974190) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 114912724082829) (lf 1022418281489170468) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449927727) (lf 7674728330355460833316) (lf 7449927727) (lf 7449927727))) (node (node (lf 9731956877) (lf 1135002772535476270) (lf 9731956877) (lf 9731956877)) (node (lf 11363464596172608782356) (lf 1144026467752575030) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 52232775721031) (lf 138002668781648) (lf 52232775721031) (lf 52232775721031)) (node (lf 2039929) (lf 118760007204926) (lf 2039929) (lf 2039929))) (node (node (lf 972878684850667668) (lf 131950321729614) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 136901614297241) (lf 1035947767908483156) (lf 136901614297241) (lf 136901614297241)) (node (lf 1567303803656110156) (lf 84671925010446) (lf 1567303803656110156) (lf 1567303803656110156)) (lf 3326229)) (node (node (lf 88253503491431971867082756) (lf 1117019160485757030) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 97926681079912863791333380) (lf 1022401787203895308) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1108012517094375590) (lf 10066591766) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3490115)))) (node (node (node (node (lf 548883) (lf 3391829) (lf 548883) (lf 548883)) (node (lf 127005338427555) (lf 139654889250940) (lf 127005338427555) (lf 127005338427555)) (node (lf 1646665) (lf 16845488142) (lf 1646665) (lf 1646665)) (node (lf 893027) (lf 118757591285786) (lf 893027) (lf 893027))) (node (node (lf 1138699) (lf 3219847) (lf 1138699) (lf 1138699)) (node (lf 96218744414351) (lf 9150666020136072118318) (lf 96218744414351) (lf 96218744414351)) (node (lf 62127843434573) (lf 1022421580829409328) (lf 62127843434573) (lf 62127843434573)) (node (lf 132506990543024) (lf 114360350015526) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 10403111059) (lf 1116991672560844852) (lf 10403111059) (lf 10403111059)) (node (lf 34638441930775) (lf 1144050657008746550) (lf 34638441930775) (lf 34638441930775)) (node (lf 122609976533143) (lf 78074720927756) (lf 122609976533143) (lf 122609976533143)) (node (lf 2072701) (lf 13959495760) (lf 2072701) (lf 2072701))) (node (node (lf 103364428988556) (lf 136347495596039) (lf 103364428988556) (lf 103364428988556)) (node (lf 1548469) (lf 9298140915524447191126) (lf 1548469) (lf 1548469)) (node (lf 14967070935) (lf 846754802251038734) (lf 14967070935) (lf 14967070935)) (lf 3227941))) (node (node (node (lf 7158066364012550996100) (lf 3490139) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3825606697) (lf 981896874993221676) (lf 3825606697) (lf 3825606697)) (node (lf 14564335817) (lf 1022431474689376278) (lf 14564335817) (lf 14564335817)) (node (lf 1958091) (lf 101162049536032) (lf 1958091) (lf 1958091))) (node (node (lf 42334217707533) (lf 95666437472300) (lf 42334217707533) (lf 42334217707533)) (node (lf 11216124826914795094032) (lf 1135006070466002996) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 6107603027) (lf 1022431477239513148) (lf 6107603027) (lf 6107603027)) (node (lf 2056371) (lf 11812012080) (lf 2056371) (lf 2056371))) (node (node (lf 1237015) (lf 1135007169977434117) (lf 1237015) (lf 1237015)) (node (lf 135801968320663) (lf 1144034165810479180) (lf 135801968320663) (lf 135801968320663)) (node (lf 12691900403601361141784) (lf 6936723446222775697420) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 9408965512754617893054)) (node (node (lf 104463940632718) (lf 139652338728965) (lf 104463940632718) (lf 104463940632718)) (node (lf 12819341497) (lf 9150621008329054142554) (lf 12819341497) (lf 12819341497)) (node (lf 811043) (lf 84672327663636) (lf 811043) (lf 811043)) (lf 3211569))) (node (node (node (lf 1237127) (lf 3408231) (lf 1237127) (lf 1237127)) (node (lf 26941055131685) (lf 1035953265466703916) (lf 26941055131685) (lf 26941055131685)) (node (lf 51132727140421) (lf 124807320944672) (lf 51132727140421) (lf 51132727140421)) (node (lf 7315497005) (lf 852000) (lf 7315497005) (lf 7315497005))) (node (node (lf 783705509597364358) (lf 17046011911) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12282388643) (lf 1144039661758087220) (lf 12282388643) (lf 12282388643)) (node (lf 51133264076869) (lf 1022431477776384068) (lf 51133264076869) (lf 51133264076869)) (node (lf 7986798647) (lf 8117450201319434911804) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214797333) (lf 1080976069681348684) (lf 2214797333) (lf 2214797333)) (node (lf 11511308765289750364200) (lf 1117012562409111630) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 12765561280206010400794) (lf 114358605185036) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3244301)) (node (node (lf 87650737709102135901454371) (lf 1117018059967332357) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 14161584323) (lf 9298240003512342544486) (lf 14161584323) (lf 14161584323)) (node (lf 9003074083391570215076) (lf 855765300040679444) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3277113))) (node (node (node (lf 1106053) (lf 3441009) (lf 1106053) (lf 1106053)) (node (lf 26941189349391) (lf 1144026467215704110) (lf 26941189349391) (lf 26941189349391)) (node (lf 8707854109071898132676) (lf 1022431475628900388) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175194287) (lf 108862657576996) (lf 16175194287) (lf 16175194287))) (node (node (lf 14026940557) (lf 139649654775854) (lf 14026940557) (lf 14026940557)) (node (lf 101716973740181) (lf 981884780365381686) (lf 101716973740181) (lf 101716973740181)) (node (lf 52232641470487) (lf 1022438076188426328) (lf 52232641470487) (lf 52232641470487)) (node (lf 1693419988264484952) (lf 891820485338775620) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1270064574753816586) (lf 17046290437) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 136901614280873) (lf 139652607197268) (lf 136901614280873) (lf 136901614280873)) (node (lf 14832853197) (lf 9529720846) (lf 14832853197) (lf 14832853197)) (lf 3277079)) (node (node (lf 810740302977712260) (lf 139653412601861) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 918844288368394372) (lf 1022425976460066828) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 57731273498697) (lf 8117396137233185439766) (lf 57731273498697) (lf 57731273498697)) (lf 3342661)))) (node (node (node (node (lf 1335429) (lf 3539285) (lf 1335429) (lf 1335429)) (node (lf 8486285992611741450374) (lf 1116988373152940076) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047028807) (lf 1022418280415428628) (lf 7047028807) (lf 7047028807)) (node (lf 909387) (lf 990882084149297184) (lf 909387) (lf 909387))) (node (node (lf 5033271307) (lf 3441021) (lf 5033271307) (lf 5033271307)) (node (lf 7010555477762724118670) (lf 7527091336166825705524) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12396576851988690042896) (lf 11811971120) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 811059) (lf 6936804530807277813808) (lf 811059) (lf 811059))) (node (node (lf 14161240211) (lf 139650057412660) (lf 14161240211) (lf 14161240211)) (node (lf 34638307581975) (lf 1026932871938080844) (lf 34638307581975) (lf 34638307581975)) (node (lf 8191327264458147414166) (lf 8117234002149041668108) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1711436585126035516) (lf 14899019870) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 990895282450497676) (lf 17046339589) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 1564735) (lf 8855473100950141190230) (lf 1564735) (lf 1564735)) (node (lf 14967087313) (lf 104463134605326) (lf 14967087313) (lf 14967087313)) (lf 3211559))) (node (node (node (lf 303109) (lf 3162463) (lf 303109) (lf 303109)) (node (lf 11879653543) (lf 117653516173356) (lf 11879653543) (lf 11879653543)) (node (lf 6107553867) (lf 16845553686) (lf 6107553867) (lf 6107553867)) (node (lf 2056395) (lf 12751192096) (lf 2056395) (lf 2056395))) (node (node (lf 9731940491) (lf 5637505029) (lf 9731940491) (lf 9731940491)) (node (lf 16174686383) (lf 139650057011252) (lf 16174686383) (lf 16174686383)) (node (lf 5839151171) (lf 12617277500) (lf 5839151171) (lf 5839151171)) (node (lf 9224480056518695862450) (lf 8117450199120411656248) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10256777044238889312262) (lf 139650191630390) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 9076626847213796245654) (lf 1144039663368699980) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136903762043081) (lf 7674638245168773726220) (lf 136903762043081) (lf 136903762043081)) (lf 3260675)) (node (node (lf 122058542596238) (lf 1035947767908483077) (lf 122058542596238) (lf 122058542596238)) (node (lf 104466222612656) (lf 1144050659424665690) (lf 104466222612656) (lf 104466222612656)) (node (lf 1859747) (lf 990873288056242196) (lf 1859747) (lf 1859747)) (lf 3424565))) (node (node (node (lf 139271) (lf 3228009) (lf 139271) (lf 139271)) (node (lf 26941055082509) (lf 139653412601900) (lf 26941055082509) (lf 26941055082509)) (node (lf 51132458639373) (lf 124809065988128) (lf 51132458639373) (lf 51132458639373)) (node (lf 16980484325) (lf 7674638258362913259556) (lf 16980484325) (lf 16980484325))) (node (node (lf 3288473615) (lf 918829990421299246) (lf 3288473615) (lf 3288473615)) (node (lf 31339638579221) (lf 1144040761269731380) (lf 31339638579221) (lf 31339638579221)) (node (lf 12544200349672429731908) (lf 16845930564) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 16712130775) (lf 108864268189756) (lf 16712130775) (lf 16712130775))) (node (node (lf 5972959257) (lf 1135019265209892940) (lf 5972959257) (lf 5972959257)) (node (lf 12416639157) (lf 139653412601934) (lf 12416639157) (lf 12416639157)) (node (lf 9224371956933029609626) (lf 9396092940) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3211535)) (node (node (lf 11476983971) (lf 1135032459483644004) (lf 11476983971) (lf 11476983971)) (node (lf 1613893) (lf 1144052859253260390) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798918) (lf 891794097059708948) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3440955))) (node (node (node (lf 1646727) (lf 3391859) (lf 1646727) (lf 1646727)) (node (lf 61026184060943) (lf 1026916379263664174) (lf 61026184060943) (lf 61026184060943)) (node (lf 8707854107422429315212) (lf 1022418281623388198) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1974385) (lf 120957285662756) (lf 1974385) (lf 1974385))) (node (node (lf 1543675923) (lf 918833285130780679) (lf 1543675923) (lf 1543675923)) (node (lf 101716973625493) (lf 1144031965310795830) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038939215151174) (lf 15235481688) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1693419987324829752) (lf 118760409858116) (lf 1693419987324829752) (lf 1693419987324829752))) (node (node (lf 14698111123) (lf 117653516222469) (lf 14698111123) (lf 14698111123)) (node (lf 4228358171) (lf 1135032458745249876) (lf 4228358171) (lf 4228358171)) (node (lf 2072797) (lf 7674593210272011567118) (lf 2072797) (lf 2072797)) (lf 3244315)) (node (node (lf 1026919682362613892) (lf 1135039055815114757) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1026932878649892996) (lf 990868890479984652) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 66527500754985) (lf 108861718052886) (lf 66527500754985) (lf 66527500754985)) (lf 3260743))))) (node (node (node (node (node (lf 90119) (lf 3490125) (lf 90119) (lf 90119)) (node (lf 88858040197222780681601030) (lf 1135043453861691397) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 98531217821732469624815622) (lf 1022408384407977998) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500738601) (lf 10335027226) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1253521) (lf 3252619) (lf 1253521) (lf 1253521)) (node (lf 91277957943849737030778894) (lf 1144034163797213230) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 52232238784527) (lf 1022431475763118118) (lf 52232238784527) (lf 52232238784527)) (node (lf 13577312605488510795824) (lf 96768163708966) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 3422740499) (lf 1026919680013271092) (lf 3422740499) (lf 3422740499)) (node (lf 9002857885867424759972) (lf 8855464076158700388406) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122610110881991) (lf 16846127196) (lf 122610110881991) (lf 122610110881991)) (node (lf 1121531563521802424) (lf 114362497499206) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 12684845197) (lf 125353386082388) (lf 12684845197) (lf 12684845197)) (node (lf 1414163271698956314) (lf 139653412601940) (lf 1414163271698956314) (lf 1414163271698956314)) (node (lf 192420910940246) (lf 8117360104038119899150) (lf 192420910940246) (lf 192420910940246)) (lf 3293473))) (node (node (node (lf 1597575) (lf 3227993) (lf 1597575) (lf 1597575)) (node (lf 2751782949) (lf 1026919677798285356) (lf 2751782949) (lf 2751782949)) (node (lf 7047094345) (lf 1022435872601735188) (lf 7047094345) (lf 7047094345)) (node (lf 1958125) (lf 846773490995822624) (lf 1958125) (lf 1958125))) (node (node (lf 11476770955) (lf 95666571689989) (lf 11476770955) (lf 11476770955)) (node (lf 1450033) (lf 8043699249423435006004) (lf 1450033) (lf 1450033)) (node (lf 14027432081) (lf 936849884207251512) (lf 14027432081) (lf 14027432081)) (node (lf 2007251) (lf 104465416306736) (lf 2007251) (lf 2007251))) (node (node (lf 10182836929063844724740) (lf 100064484294710) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101717107957911) (lf 8043744298613848326220) (lf 101717107957911) (lf 101717107957911)) (node (lf 1777753) (lf 936825693675978764) (lf 1777753) (lf 1777753)) (lf 1139548161054572732)) (node (node (lf 12819062927) (lf 1026938369496236039) (lf 12819062927) (lf 12819062927)) (node (lf 17114325175) (lf 1144046261109653590) (lf 17114325175) (lf 17114325175)) (node (lf 14899970264) (lf 118756785979406) (lf 14899970264) (lf 14899970264)) (lf 3440941))) (node (node (node (lf 1613957) (lf 3375461) (lf 1613957) (lf 1613957)) (node (lf 3154485291) (lf 981902372551442476) (lf 3154485291) (lf 3154485291)) (node (lf 14698504387) (lf 10335576090) (lf 14698504387) (lf 14698504387)) (node (lf 7584194637) (lf 13288128544) (lf 7584194637) (lf 7584194637))) (node (node (lf 43433863553039) (lf 126452763508780) (lf 43433863553039) (lf 43433863553039)) (node (lf 3691421747) (lf 9150566944242804670516) (lf 3691421747) (lf 3691421747)) (node (lf 14698569875) (lf 936853182742134846) (lf 14698569875) (lf 14698569875)) (node (lf 16980549813) (lf 114361557975096) (lf 16980549813) (lf 16980549813))) (node (node (lf 14429905047) (lf 112159112200268) (lf 14429905047) (lf 14429905047)) (node (lf 31339772813337) (lf 1144046260438564940) (lf 31339772813337) (lf 31339772813337)) (node (lf 1794139) (lf 8117396131735627300876) (lf 1794139) (lf 1794139)) (lf 3383707)) (node (node (lf 19327623184) (lf 139652607197191) (lf 19327623184) (lf 19327623184)) (node (lf 12617973936) (lf 9150666049822886068324) (lf 12617973936) (lf 12617973936)) (node (lf 13134550210374361710628) (lf 91269397528596) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3408183))) (node (node (node (lf 204805) (lf 3441003) (lf 204805) (lf 204805)) (node (lf 90673421238059478307651620) (lf 7527082325669036064814) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 100344827939109294114947084) (lf 2056224) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584211023) (lf 103365099356196) (lf 7584211023) (lf 7584211023))) (node (node (lf 3288604689) (lf 1080959577006932014) (lf 3288604689) (lf 3288604689)) (node (lf 31339638464533) (lf 1144050656874528820) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761367) (lf 16845946950) (lf 1761367) (lf 1761367)) (node (lf 16577781975) (lf 12617318460) (lf 16577781975) (lf 16577781975))) (node (node (lf 12416393365) (lf 5637783557) (lf 12416393365) (lf 12416393365)) (node (lf 12416639129) (lf 1026938369496236116) (lf 12416639129) (lf 12416639129)) (node (lf 68725718605909) (lf 7305586271203111387150) (lf 68725718605909) (lf 68725718605909)) (lf 3227925)) (node (node (lf 29140078370853) (lf 1080990363466727526) (lf 29140078370853) (lf 29140078370853)) (node (lf 55531042054213) (lf 1022395190134030348) (lf 55531042054213) (lf 55531042054213)) (node (lf 1108016365720846534) (lf 84672461881366) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3350935)))) (node (node (node (node (lf 286731) (lf 3260753) (lf 286731) (lf 286731)) (node (lf 127005338443943) (lf 139654620708871) (lf 127005338443943) (lf 127005338443943)) (node (lf 8486466154191170060422) (lf 1022431474152505358) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108807751456828358694338600) (lf 101165404979226) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1646745) (lf 3449251) (lf 1646745) (lf 1646745)) (node (lf 97318524477583) (lf 1144039661355434030) (lf 97318524477583) (lf 97318524477583)) (node (lf 100949364581849158054887438) (lf 15235072038) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 132507124990128) (lf 8117423167627042734118) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 10403094675) (lf 1035926879268028468) (lf 10403094675) (lf 10403094675)) (node (lf 9002857885867424645268) (lf 1144040761403949110) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804250415255) (lf 639588115048153100) (lf 135804250415255) (lf 135804250415255)) (node (lf 2072827) (lf 13288407110) (lf 2072827) (lf 2072827))) (node (node (lf 14832279693) (lf 131948912214021) (lf 14832279693) (lf 14832279693)) (node (lf 8389107765) (lf 139654889177172) (lf 8389107765) (lf 8389107765)) (node (lf 17114587351) (lf 828740403741523982) (lf 17114587351) (lf 17114587351)) (lf 3457315))) (node (node (node (lf 1335443) (lf 3391835) (lf 1335443) (lf 1335443)) (node (lf 3288670245) (lf 1135007169977434156) (lf 3288670245) (lf 3288670245)) (node (lf 14564270279) (lf 1022408384944848918) (lf 14564270279) (lf 14564270279)) (node (lf 1941675) (lf 855785088431357984) (lf 1941675) (lf 1941675))) (node (node (lf 13624270987) (lf 131950455947269) (lf 13624270987) (lf 13624270987)) (node (lf 62125695672361) (lf 9298077846437966217268) (lf 62125695672361) (lf 62125695672361)) (node (lf 1080978823225868432) (lf 12348842040) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 2023635) (lf 118759067680816) (lf 2023635) (lf 2023635))) (node (node (lf 12147925139) (lf 1035927978779656246) (lf 12147925139) (lf 12147925139)) (node (lf 135802102669463) (lf 1144031966787190860) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526426865689) (lf 7674584201973245181964) (lf 66526426865689) (lf 66526426865689)) (lf 1148555360443678910)) (node (node (lf 14966513807) (lf 1080981567239487574) (lf 14966513807) (lf 14966513807)) (node (lf 12819292335) (lf 9150612001129799385178) (lf 12819292335) (lf 12819292335)) (node (lf 827491) (lf 675621310113693716) (lf 827491) (lf 827491)) (lf 3440943))) (node (node (node (lf 319495) (lf 3506533) (lf 319495) (lf 319495)) (node (lf 11745452195) (lf 1117012562409111596) (lf 11745452195) (lf 11745452195)) (node (lf 51132458688581) (lf 124806918242336) (lf 51132458688581) (lf 51132458688581)) (node (lf 7315693613) (lf 14496235552) (lf 7315693613) (lf 7315693613))) (node (node (lf 9961593105863934074886) (lf 138547391594540) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 12282405043) (lf 8855464075059188760628) (lf 12282405043) (lf 12282405043)) (node (lf 51132995625029) (lf 124807321288766) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121147479) (lf 122058139484216) (lf 8121147479) (lf 8121147479))) (node (node (lf 2214797335) (lf 1035940071326973957) (lf 2214797335) (lf 2214797335)) (node (lf 66524279119913) (lf 125351037141070) (lf 66524279119913) (lf 66524279119913)) (node (lf 50033349713947) (lf 107761535320076) (lf 50033349713947) (lf 50033349713947)) (lf 3260681)) (node (node (lf 2885984291) (lf 1035953267681312868) (lf 2885984291) (lf 2885984291)) (node (lf 97322144410151951708749891) (lf 1144050660095754340) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1099008066820260004) (lf 8117396136133673811988) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3178809))) (node (node (node (lf 335889) (lf 3285391) (lf 335889) (lf 335889)) (node (lf 90673421238059478307602444) (lf 8412535048407959912494) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 114912724033677) (lf 1022420480512458788) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449731119) (lf 882795693897973796) (lf 7449731119) (lf 7449731119))) (node (node (lf 11879456911) (lf 1135002772669693998) (lf 11879456911) (lf 11879456911)) (node (lf 11363446580124630417428) (lf 981884780365332534) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 65427317923927) (lf 13959454800) (lf 65427317923927) (lf 65427317923927)) (node (lf 66528440295513) (lf 122058542137406) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1269787) (lf 131950455947342) (lf 1269787) (lf 1269787)) (node (lf 12416622761) (lf 1080983764853276756) (lf 12416622761) (lf 12416622761)) (node (lf 14832853197) (lf 792711602964267022) (lf 14832853197) (lf 14832853197)) (lf 3162391)) (node (node (lf 88255274414891845003001860) (lf 1135033558256893957) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681115941660810297348) (lf 76972457984012) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9076870067985174806694) (lf 90170020102166) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3195205)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424597) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875298467) (lf 139654889177095) (lf 127005875298467) (lf 127005875298467)) (node (lf 4899528773) (lf 1022399588717477908) (lf 4899528773) (lf 4899528773)) (node (lf 893003) (lf 10335617050) (lf 893003) (lf 893003))) (node (node (lf 1006739467) (lf 3375485) (lf 1006739467) (lf 1006739467)) (node (lf 105015105904783) (lf 1144046258425298990) (lf 105015105904783) (lf 105015105904783)) (node (lf 44535523155985) (lf 1130507971886301232) (lf 44535523155985) (lf 44535523155985)) (node (lf 974947) (lf 118758396592166) (lf 974947) (lf 974947))) (node (node (lf 12013723795) (lf 1116991671687872519) (lf 12013723795) (lf 12013723795)) (node (lf 65425170178103) (lf 1144052856032034870) (lf 65425170178103) (lf 65425170178103)) (node (lf 135804653068439) (lf 6051198665889813790732) (lf 135804653068439) (lf 135804653068439)) (node (lf 208915598770268) (lf 120960775323736) (lf 208915598770268) (lf 208915598770268))) (node (node (lf 120956615032972) (lf 136348502523988) (lf 120956615032972) (lf 120956615032972)) (node (lf 16980091061) (lf 1144034166481567830) (lf 16980091061) (lf 16980091061)) (node (lf 17114587355) (lf 103363622961166) (lf 17114587355) (lf 17114587355)) (lf 3260709))) (node (node (node (lf 1089541) (lf 3539291) (lf 1089541) (lf 1089541)) (node (lf 7046832169) (lf 1080976068271767596) (lf 7046832169) (lf 7046832169)) (node (lf 1663051) (lf 1022438071759241238) (lf 1663051) (lf 1663051)) (node (lf 1958059) (lf 12348489760) (lf 1958059) (lf 1958059))) (node (node (lf 9887652990688889487364) (lf 98964972404780) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11216124826914660876304) (lf 139650056962100) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 5704933443) (lf 990895278759051324) (lf 5704933443) (lf 5704933443)) (node (lf 1859795) (lf 103366441533496) (lf 1859795) (lf 1859795))) (node (node (lf 10256632912558071889926) (lf 1135007170581987382) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 7010591510958326464662) (lf 8486529206778466173004) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564384969) (lf 7674593209172499939340) (lf 14564384969) (lf 14564384969)) (lf 3162371)) (node (node (lf 122056126677134) (lf 139652339114070) (lf 122056126677134) (lf 122056126677134)) (node (lf 12819341489) (lf 9298194960918998990938) (lf 12819341489) (lf 12819341489)) (node (lf 1876195) (lf 828743699054985236) (lf 1876195) (lf 1876195)) (lf 3260721))) (node (node (node (lf 1368199) (lf 3424615) (lf 1368199) (lf 1368199)) (node (lf 33538124898341) (lf 1080989262411497516) (lf 33538124898341) (lf 33538124898341)) (node (lf 44535388872717) (lf 107758783856672) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175177957) (lf 6936723459416915230756) (lf 16175177957) (lf 16175177957))) (node (node (lf 1187857) (lf 17046757420) (lf 1187857) (lf 1187857)) (node (lf 12282388627) (lf 8855473082258443518004) (lf 12282388627) (lf 12282388627)) (node (lf 51133264076821) (lf 990899676805562436) (lf 51133264076821) (lf 51133264076821)) (node (lf 7986667575) (lf 8191237177614407335996) (lf 7986667575) (lf 7986667575))) (node (node (lf 3825410069) (lf 1080976069815566412) (lf 3825410069) (lf 3825410069)) (node (lf 94300641405253634983526424) (lf 139652607197262) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 12765570287405265141786) (lf 118756651761676) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3260685)) (node (node (lf 11208532131) (lf 1117018060839911524) (lf 11208532131) (lf 11208532131)) (node (lf 13624729795) (lf 1144046262183395430) (lf 13624729795) (lf 13624729795)) (node (lf 1892455) (lf 7674728321559367811092) (lf 1892455) (lf 1892455)) (lf 3309881))) (node (node (node (lf 1187975) (lf 3457393) (lf 1187975) (lf 1187975)) (node (lf 34637904994343) (lf 1026916379263615022) (lf 34637904994343) (lf 34637904994343)) (node (lf 8117504253868195217548) (lf 124805576458276) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17114718439) (lf 114360215797796) (lf 17114718439) (lf 17114718439))) (node (node (lf 14027202705) (lf 819754097153851444) (lf 14027202705) (lf 14027202705)) (node (lf 99517816152213) (lf 1026920777310175286) (lf 99517816152213) (lf 99517816152213)) (node (lf 47834326425623) (lf 999917871176597592) (lf 47834326425623) (lf 47834326425623)) (node (lf 1693419988264484920) (lf 108864805060676) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 1269907) (lf 17046741070) (lf 1269907) (lf 1269907)) (node (lf 16711622825) (lf 1035953265466703956) (lf 16711622825) (lf 16711622825)) (node (lf 16980353243) (lf 8117306060842591354894) (lf 16980353243) (lf 16980353243)) (lf 3293463)) (node (node (lf 1026913085091496068) (lf 139653412855910) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8412634141899923931268) (lf 1022431474018287628) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66528037642343) (lf 101165136543766) (lf 66528037642343) (lf 66528037642343)) (lf 3162439)))) (node (node (node (node (lf 1597573) (lf 3359063) (lf 1597573) (lf 1597573)) (node (lf 8486322021408760414342) (lf 139649654046764) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5436416069) (lf 1022425976996937748) (lf 5436416069) (lf 5436416069)) (node (lf 811083) (lf 90166933094432) (lf 811083) (lf 811083))) (node (node (lf 1812062219) (lf 3473789) (lf 1812062219) (lf 1812062219)) (node (lf 8781505959783715651750) (lf 9150404814656219037748) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12396716465226540187664) (lf 15235153968) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1666396739890462770) (lf 101166881374256) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 7748434236364146507923) (lf 139650056749063) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65425170161703) (lf 1035940071327039564) (lf 65425170161703) (lf 65425170161703)) (node (lf 9076798002144061571222) (lf 81373255860236) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1711436585126035516)) (node (node (lf 120958896734348) (lf 17046741076) (lf 120958896734348) (lf 120958896734348)) (node (lf 4228309039) (lf 9298194958719975735382) (lf 4228309039) (lf 4228309039)) (node (lf 14967054545) (lf 107761669537806) (lf 14967054545) (lf 14967054545)) (lf 3227943))) (node (node (node (lf 565253) (lf 3244383) (lf 565253) (lf 565253)) (node (lf 12416524455) (lf 17046290476) (lf 12416524455) (lf 12416524455)) (node (lf 6107521035) (lf 1022420479841370138) (lf 6107521035) (lf 6107521035)) (node (lf 9224444023323630321834) (lf 936856480001851424) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 13758472331) (lf 8926167084) (lf 13758472331) (lf 13758472331)) (node (lf 16174686377) (lf 8043744285419708792884) (lf 16174686377) (lf 16174686377)) (node (lf 14698602707) (lf 15235252284) (lf 14698602707) (lf 14698602707)) (node (lf 16980582645) (lf 107764488110136) (lf 16980582645) (lf 16980582645))) (node (node (lf 12282175639) (lf 139650190983175) (lf 12282175639) (lf 12282175639)) (node (lf 9076653869361651826838) (lf 8855473095452583051340) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 136903762043033) (lf 8117360102938608271372) (lf 136903762043033) (lf 136903762043033)) (lf 3416479)) (node (node (lf 999903581216882830) (lf 1117012562409111557) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 104466222612656) (lf 1144052858447954010) (lf 104466222612656) (lf 104466222612656)) (node (lf 1876069) (lf 9932374036) (lf 1876069) (lf 1876069)) (lf 3473717))) (node (node (node (lf 204807) (lf 3260777) (lf 204807) (lf 204807)) (node (lf 33538393350157) (lf 139654083772460) (lf 33538393350157) (lf 33538393350157)) (node (lf 59929625468941) (lf 120952923586592) (lf 59929625468941) (lf 59929625468941)) (node (lf 15906676941) (lf 96768029491236) (lf 15906676941) (lf 15906676941))) (node (node (lf 5435957263) (lf 95663149137925) (lf 5435957263) (lf 5435957263)) (node (lf 33538661834773) (lf 9150666023434607001652) (lf 33538661834773) (lf 33538661834773)) (node (lf 12544200349672429731860) (lf 1022435875957178438) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 16712130743) (lf 114361826410556) (lf 16712130743) (lf 16712130743))) (node (node (lf 5973155865) (lf 139651667558405) (lf 5973155865) (lf 5973155865)) (node (lf 101717107974313) (lf 1117024657037197390) (lf 101717107974313) (lf 101717107974313)) (node (lf 9224362949183415074970) (lf 666610817155891214) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3244303)) (node (node (lf 12013854883) (lf 139653278367749) (lf 12013854883) (lf 12013854883)) (node (lf 46734412128323) (lf 9298276037806919712880) (lf 46734412128323) (lf 46734412128323)) (node (lf 108203214782563847118798886) (lf 108861583835156) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3473723))) (node (node (node (lf 1187973) (lf 3424627) (lf 1187973) (lf 1187973)) (node (lf 34637770743823) (lf 139649654358062) (lf 34637770743823) (lf 34637770743823)) (node (lf 8707854109071898083468) (lf 1022420480646676518) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129856913489) (lf 122056797306916) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1812111379) (lf 98964972617780) (lf 1812111379) (lf 1812111379)) (node (lf 134702591025317) (lf 8412697182392592056374) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511432038939215151126) (lf 999920070199853148) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905775325369) (lf 120959433146436) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14698111115) (lf 117656804573268) (lf 14698111115) (lf 14698111115)) (node (lf 4093992987) (lf 139653278367828) (lf 4093992987) (lf 4093992987)) (node (lf 16980353229) (lf 8117315068041846112270) (lf 16980353229) (lf 16980353229)) (lf 3178785)) (node (node (lf 1368103) (lf 1135039056419192944) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 1022439170599796748) (lf 1630279) (lf 1630279)) (node (lf 66528037642341) (lf 114359276273686) (lf 66528037642341) (lf 66528037642341)) (lf 3342663))))))
set_option maxRecDepth 524288 in
private def p29030 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x410674885db1ded40fe16c86bca07b092c1cf8384a077010c0229036a0730bac426c84d10f21efa81bc373206b0e5418250339096223c3d350318f760baa817c5df1fce0e12816c7b10fbd40ae0f58c6ea053089c6464ffb80e63fec05d50278ce61cba812c6a90d420da41d28338a0470da4810c3a50789406e80d86a10c6628542c98faea03f19c42f4501d8b323eba80dc633142a1b6433987050d1e0ee439750198dba14e438150178cea0af4347501586d21b7c38250138b6e1b042e6501190f221323adc04b11261d6c066500f8f0a07223a6c8870e9a01ca806c81103861f9c3c44fd9893e3f640394fdf80e63f7c0f6500b9096223c44e500982c6024a803c28d04394016283850d03793fb60e48fed0a652096412876f91261dba801c543012521f644d887d0d3d324661e831919211d3e3a78072a003070c7f4cfe90ee51d9644a87649fff0e3c5154535884214d27fec073016e3fee485874a9ff31e0c0e54f7181fa04e23a9c1c11ee21d4a7fbc5431fd53fd61ce83c48f93223c3e4487f911e21fc34f4827910e209a7f9c77f1fe3224c3ad4fef83863fb64138fe9910e1e0a7f3c8590fbd3f561cf8b169a1b160c5b24c7b8aca2d2a569c80b121722543a9463392162b4c319868f0d1a3f5402280471a1a31ec2e08cdc9fcb0e441c788b69fab03dc35186ab0e0a09147f287110d6618cc0498f6300b217a44fd8ce79a1a32442ed8ce692172b4c35986ab0c661a8c7f2890b0d1e1a342e687050b9e091407b804701260094122837303e9242e56986331fd2242c122868e95a71aac31986a30d1a10d4381490b9fd23f947ea8ad31fce3304160890a95a73fa47f28fd50c661a447f68cc106e60e3c569490b86e6242c7a6838f120d242e1c7890a9fdb276c4ee8feb895a024a7f4c6ab0d461c127f3c9db13ba3f22569cad30722289a7f2c6ab0d461c0c0b587049fc7204c26f4fe18f72072c42087869fbf1e4c3a54fdd9e621f1a3a7c74f025221bc3b44f7b80e63dec4144fdb80e612847ecc74d110e20327ebc3bb0d1d1e56443879493c727844f180929fab1aac31986a30d1e0eec3824fd381e2024a7e8c56516f93f3e0b580929f9b0af41e24fc985820afc0494fa19f423c927cac7130aba156c31a8fc88fc71f8c3f4883694531c4437086770e5d208e447882290c73e545728661155a3f347ca8ae51452092432e8ad10b5e1984556865915be19045598667092a189443188a5108e2004438868715760fa42e4825d08c93f1e0b582451f8b03dc0494fc38fd21f8a7cacf951451216643c88589e4f164c7934f959f8a229444b83910c823f0c7ca8aad0ad22b1c2c68fc69f8b1f6412483910c56189c57385930e663f141ce8f87153d3f3621c8ab29f973d2444b4fc98d5e1cd27e3c62d0c56158c0bd855c9f8b18ac31383b31e3d3f0e32087169f1716c47c54fc18c721adc2af4fbf880217727dec6590e493eee3bf877b91261dea7dcc7851f6f3dec03947d3910e1f4a3ebc8410fad3ed609f80928e8f1d1c3d24fb38cb61a327d8c6750d2121a643486249f5f19cc3964fad8cea0a7a44cc5710e4e1a9c2ac473f8e7e22627d5c4950d0d3ea63a388970e3120b641687471f4f225c38b4fa5914a20b27d1c6730e653e8630b87168a471bac0a383408a3b148c357851c8bc316c42f047218ca21c827cfc23b0b9d3e762dc85bd04393e6e1b383c09f331d1c431862490cb16442d547ad8c4a0a0c432889b0f5920d638f8625112e229443147438e8620d2417c89b105d1106222844100693e5e2dd85bd00693e56330871915c9201643c88049f2715e433087289f231a147c7c899113621ca730c239046639823edc4b50aca15423a0c49105561a1a245c6eb028e0cea143c5b10fb61f7c39f87410f5a21544348287091617823d9c6bb0a49122e24586248e8b1d143d94857911e215a7c6c24b05053cae79586249f1710042f04f898c4a20cc43c88689f0f0b2c1c24f8584960b2c1c44f83896613f22cac4bf0dd616540a385249f0320b445288968f6321e43d84f7f821a04ca7bec35900e61f547bdc86f0e9d3de61e8840c861f011411d81d703f10c1618286a9061d3dde02b823d051a086a7bac15501fe049c0e28f738eca3dc644a87809edf12fc2ad4f6d81c20702088c11302221af27b5c2cf06753c863748f209ed310b42574f678086059c0494e4b83ae07da721cf671c86107c7254f67884e108c71f4f65885610b423a4f6380ae08fc0494f61801e000411881ec9ebf39543408e4c8f2722543c94f5d8476015c0eb821e9eb70a3402b823d04411fde44987f69eb31c4436c8f529eaf128c0494f558b26169a7a9c67b07561cba7a8c70f0cba1b143924f4f8e1e15f41cc86bf0e4d3d361bb837901253d2e435871f112e1d1c3ec887b070a188434f486b8c2a186434f838510fe223c3ee417f900e18943a1886a82fb05f40bf80349e9322943ec4f47827e06f27a2c147037d3cb62d7864f1e593d0e0a3851e9e8316dc2e64f3f83c63cf615382669e771c4c221855e9e73051c0dc4f3788661c0a79ac3f100693cce32983930e313cc644d87da9e5f0b241c24f2d83d61722795c89b10c93ca632887189e4f1c441d687329e4b12d42b385509e470f4421586c107f13c862dc8679043217ba78fc6e50e69287612582491439) (ReplayFast.packedGroup 6 0x10ec2a84fa18ade15627c2c89f0e3d3dc625a8f47887a154247fc4dd114b205c418489b80e61ee415b48998b1212fc2ac489587321c92449c3e90b85223e325871e911b159c7d04887848e219a442c3d1081d220e29486f48fb710ec3ed47a9906a1ea2143c66f050d220601c8ffa90f712ac7fb45cd8b6e173243cc6d31f7d21de389889890df1bac47f486d809a3dc2388c711203921a602b900690bf0e7c7c2485d874a3d1a2e1c5af0b85049e01d81268bbb16c42ee41ef807a07ba0f6c03d03d90fb601f83ec87d700fc1f543ef807e0fba05bc039016d02e601c80b8817700e405d413b809a04ea09cc04d027104f6026813c826f013409b412b807604aa065c04b0195033602580cc819f012c0674209809e0822105c04f0415081e0278206825b00ec096420d809e0832094c03b025110160288404880f0144203440380a2100a2efc5b10bbd205644d88149093226c424478f914a1e3a3a5c8a50e95214e4528852903f229440f47c5914a1f1200bc86f002d1fce43787f28f4321bc3d0479790de1e5a3abc86f0ead2116437885e8f6f21bc3db476190de1d82407c86f101d1ff643787fc8e77221c39d47fb910e21723f8c8870fe11e7e443879e8ee7221c3b94767910e1d9a3f4c8870ff51f363f487cc8f871fa43e147ab8fd21eaa3c5c8450f15206e422881a900f2114403486790f221a20eac87903a9218643c8876879f223c1e74751911e1d42425c88f11191ef644787bc902f223c40b4843911e212a3f3c7e710851fd63f387f490571f9c41548118fce20423ffc7e70ffd210642088608f7321043dc47a390821e8a3ccc8410f311ce644a87389073225441c47ef912a1fba39bc8930e6d20f6449883c8fcb224c3f2479b91261e6a34fc8850d3d1fb6441869e8fd7220434f478f90f61a7a312c86d0c491e364338624879f1fac1e7478b8fda0f3a0eac78f03a91d463c681d48e971e2c0ea40738ea201ca3a4c74b00e51cf63a48072802f1cf400b473b8e76005a39cc739002d17162d785c48b8f16bc2e345c98b5e17221ebc05907ad25a62dd8968a09b1c4482d50278e22409a80fc5b9203d410632d904c8c671c3c3194fa38e223e8a7dec70f1f793ebe3888fae9f3f16dc7cf4f7f80863dfa7bcc0591ef13e4e3878f929edf1c4c7b74e4b8476392a7a9c7111ea5086e02b821a843b015c10e421f80ae087a111c0570445103e02c840e88270164209440d80b21032205c0590815104602c84108e631c44398472f8e221cba399c7110e651cb6388872c8e6b1c4439a4f1f8e223c7a110c057044107de02281f68abb1c4c2ae455b8e26156a2b0c7130ac1156638985588abf1c4c2af47278e1e1c9a0f0c5bd03c10f6e2dd83da81ab014c06a45ef8b7217ba0a4c0550291030e02080c28267010c09945cf8b6e173a2e9c5b70ba517b62dc85ec8bd716e42f545e98b7217a22f3c5b90bcd07d602281f483fb01140fe41f9808a07e20fdc04503f50fde02383f687eb011c1fa43fb808e0fea1fcc04707f10ff602383fc8ba316dc2e845d58b6e1752395c70f0e551ca638787288e4b1c3c39247238e1e1c8a7e0c65720253e763898fc09e47015c7ce4d33808e3c8a12fc25f04b634ca39bc737002d40de1ca83c6815f02bc31f502f80e6049c3b2874aa03708142fb8e9a898713042618034a007067c0cc80a501850f5e1eb840c9e871a9435687029e7b1b043814f378c9e07ac13348ff8b223d0a1b6c36d11fd1c368208f028b9b1b0479b85cc8e171c2c350870c9cd7241c2d64969885e10cc1ed49078a82400a47fc36b012522de1c58fe506e60c1201bd0170086011481b803691570e7c49e483591720e7c45a42a98b6219b436a82a88f53231c45c88b50b6219b436a8205049640ba01bc633006e416c3d4891c8fb310e441a47a98c6600dc82d80472026278431980370fb2416c3d488f1073e22aa3d4c63320363f9401b87d903d622dc46d836904921ea245bc1eb2036194c319905b1fca091c164893d06d222dc2d787a70f56223c3f4884b0f7a228c2e482f10e3e136c4cf47a98ca61c6444f88790f5222de79e83c4915701140f58e6a8fb3416c4694037a0363f94023901300ea0074041839d006e0c4410d90490fb22364483890f0c96092c1658385040a1b54336828711fd1f6603a8083003a406c7f280370622086c824839d008e404c83186530fb2238c4e682471e5e081436a866d050e25a23ecd01b1fca00dc83182c7073a07ac832901b1fca418c0f585af0ca60e740208047048e3cbc3ec88a5108e1e9444b90590b9209b438f86350ce6158c22e847d12c10aa610285de806f22dc01b88f7074e247201bc653073a011c80980370dda0e9449688ab11b6092c1648f2f0b5e07ac3ec88a5108e1e943dd85c50b92099c17582f1046e108c154906782ae3df2832c249070a1f64452905f11c11d1e3a387d8916f22dc831c39d008e404c45a88c31e5e192c7d450618f760bac1a18704a0bf192c2d788470f76225c2e482f109b61c7a82ec64b0e3141262dc9048a0b71b6481350598f4a099c153868ea0af0bac13390558f7e414e43c87a8a0a3399c6e982e71d6d413e0f58e64a09b010402384a508fd412e21e8f249e5f092c79750498db6407a823c1eb1ccd4116338868e901321e44044fa99f521f62821c5030d79)) (q (ReplayFast.packedGroup 6 0x13641738d9f1af6172c1fc451380a2368c0278d830bc61a843618d330d8246146cf8d7b09b217044c2441380a2368c0278d831b5a04640b2842f0292151408686c31a661c043608d611b3e364418783359af60b9c2e089088233013c6c180511b463054609811902ca14342178545066a052401891370bca103a19ac335065a1c1208cc1191ae90cc61ec840a8233013c6c180511b46305460981190a26146435e833103be104c10f8223047a08fc7f6c3a90789104e0288da31826305428c85130d7a139c6d3804f1b06002402e805f231636b420986f31b2244c416d82f51ac207260e487810eca049a209c05d00be018c7f641199b4e013c6c180511b46017402f80610826175c2f2918b1b5a0464188832d1b221bcc4d3c3590c1f1f4c7fc41199826305489b804f1b0601446d1805d00be018c03081191b221bcc4ca8149011e05846b081c909b21e0c6cf87fb07a2183c2df83f88233058c898814905a6046435e44139b4e013c6c180511b46305460988851b3e463c2098f5d1af6174c6d685c1130a269c29489d888270cd419886bd07b2104a8c7d191231e058c3855191866a0cb4383518f829200bc385918d847e087a8c5c5e50e053dfe0b08f7ea313075c0fa5187847a17b28c2c30f0bd1460e07980f708f1460634586890c7d06fe02a8053037d4556221856f0ab9431e1f491549fef3fdc2b490c6a2ff45fc38585410a861a567e486938d2a189c349517f895a167c255917d9e9a1c2a8bdc65b094a1a3243cc5b110f145e67c08554a2ef1c5c7c08f46a2eb1c5c84086f4a2e70b1c36b878ea2e300bc10d50878cce16c42fb9086a2df214c44b451b913e218434144bf897e146a8b6c73f0e3145ae2ff86f49edf16247b742b381c60acc05b890b0f6945a68a086f4a2cf1ef4425887f05da133437c51658dee212c43a51638dce179a8b0c6710d19457e29d85aaa2bb3e643d2515b90ce1faa8acd0a707ea0f4428d5157a02220ca8aac5c308c2454e403884ea2a3162c396514f858e1e3a8a6c2cf0d79452e1248384a293075c10d51478d620c1a8a2c84910e5450e2ff85c2a2832124445513f871e1c6289ec5db1e3544ee06d81c0a273052489bc119022e1af289ac24f042a19e414f447f8c4e18d423c447788fe18b423b500d81d2403424e476b824e0d4c3eb876aa24f105c1e58129224e0faa104c5db041144ce0748ff8a263058c11f832d06f53fbe7f78530a25f0bf409947ff8d9217523bcc7ff0ef144b633b87348feb0fac3fa8758a25704dc0098206a253189c31a847aa24f1fd43b651258d023c727c8c6451f21448e20e874c8f671bac0a387b30a4544863748679043217a288fc36f07791e8e363872a8f3311b4239863e867f08c401e804d02a23eda19bc33f0d620cda1abc15901fa13cc09d406f839a01b403787a30fae1e6410583570be607ba88ec8590fd5442e076910a8237046c35e432f83b607e2193c32f064e1af288dc7950eaa02da88cc0ff02511dc63b887650251445e00680b8a22b03f409487630ede21b23c8c79b0f211d76485875ca2270f441fa477d820a05d409c87730ef9444635c86ad0679443e12081f89f233e4438b510d8dbe0ce2885c0a3018544263c78888a20f041409b4e2981ba036c7145105813e03326b7c0e901be35ba6e0c03b007e00f46e0510399be32242ed8cf8a203135c094461180e6210430850ff897612cc5ba50fd8ca61c6287dd0810e3522162158884a1f307340f650f789661e3a87ac1270eca1dc2879c7bd05d943c616390c0a1df08cc7db50ed8c9a4362875c43b08d1437636f90dca1d308641a050dd8d864372873c1eb0b8943961c78f2ea1c70da41e050e18d9a21fa86fc6c7072e1c9286ec3630e0d436e0f582ea946f194451b50d987d21722866c5392199435e32f90d58d923d0284cc6c12131434e30f8550a187194c86150d18db21cc2859c67b2165433e3298716a18b1b6c86250cd8dba4312865c52909fd432629484dca18f194483a50c58d860dcc3834a378ca628da861c3930e3d43062d886d510fd221e3378886a17f1e3c44b50bd8d36219a85dc427217303a47dccfb9038142de1ca83c0963310f421d8b18a16b08fc11050b387561cd2858c24905920e1a857c4b309b942b622185750abd0b7640b884b10fe137c16e86f8a1571cfc38b50a98c961c5a7d0c4431f41426636d9098a14f0f541fa50a58dc219dc39650a386e61c123f4c7e91019424e1f484b309ba204c40f909309f942861cc8728a13f3b0c2798df6a133179c2f686270cf23e7c84c821aa13b076c0fa509b90362282150c0f1054142660eb85cea12f0f44205509587d2137423088051031424e1ff85e6a0df15e483750918cee1b842f3508f8a821c0a846ce4d1c8e120c6ba508b8afa168a844c65d0d8a1c8a843c879210b1bd44298888a107197c1f98f4091ff0fa447f50818e7e222a83fc5f30ded41f603987a3040d41ee27e8823106141e6116874c8aa741d42a950779caa393c3798e368f7301cc3dc82b49127193444948ff8aca23fc3ed50759f021c7a839c6530e3d41c62bd85aca0df1984391506d8db21cb2835c3990e4d41a61cc8f92a0cb0aec15c8092a0c7149c385505b875619ec39950598b86407626e90079036213a7fdc6510e2d20b63288569105a3fde25d85691f7f) (ReplayFast.packedGroup 6 0x15123c5c5b30f150f3e2d983cea4531b84914522382ca488a8ffc39b23fd43e611390f8a287190c8a1512f82ce44ba43cc66b10f148ce32b9160a46309040fb4e2981be38a26b7c0eb1add28de3228a3690db05344364869847a21a28a4c23b2291016e025805a882710ac2094b1f81da2c7a901c4330a3144b6370912c87af10b41eb46338c5618ca7bcc42b1ef1392e0228e4a85a70b4c9014faf8db23eba917c57706691c4637187108fc71f8c1c3522d87323ef2915c6c1202948a62cc912c9f9f09147e752278cf217aa912c24103e9488e2878148a44321f43e38320a43f0fd48f083f88e7b1094075873ca43b10d42a2521b885a104290cc6f306b1485e37385eca42b0244047821b005e0522909c04d02a61d32908c1f521aa07da057c6c10b9d02b607780d5015a02ba880c0ff02b24402907c23902be1d32906ce4b23520fae3649082801700fc3f8874d00160faa000c001000605d2905c2e702591d6e3bf800d0eb520ee3ab883a853b0ea414e520989b63dca1fbc04701ea11bc049802707ed481e07880d4823b03d408e520588de4722901c2d100694806328843b0ad211827eec2cb064a3f741c251ff8afe1e8a857c56b215d47f621c8460a3f73e3c343506f8d7e41ba8fcc42d081947de7f8876f019a0a8e0068136853b0a8c31b829ca3eb16c43328f98a3e71c9c39486bf0d8e218a19ac65d066947c61ae8f6aa3df1aa419d50878da614a484351ed8c8a44fa8f5c5970e612b3e07e8acea3d33edc4148532a3cf195c2e7411d88de030a08dc11d0235479622c91e3812e036405c51e18cbe173a8efc3cb238547760e68206a3b700fc20f8fb6a3b3008c00d8169086a024a3a9c7530171475e2178092a34f027c8d351d5829e18fa8e9c6ff0e0204428e7c031239d474622583f4a39f143420551cd8ef2101a8e5c42d081547261e8842b07e9471e07284570171471604c80b8a36f05548db51c38832100a800c14f200204e28e0c13706b21f5c3bb4acf829a1dc456751bf812e036406651bd8cae1a3a8dcc765237146ee217840aa3731e040e551b781fa3dca8dac90b0fde46c28d9c6e50e6146c622e83eb002202e2891c05122451fd600c80210125005600a800d08ba1fd405c51af88ba02e231fc04d1f710c0643e88550bc10bd609982f506021af2054c1552231029e05380a90c7d46b624380cca3570a0406551a9847646228d3c483019902260448091018600b41fa474f80761d3a63dc3cb0bb61012149cc7b177d0a2e14582930c7d4696279813884df03d423680a901850996132861904dd01ce03991a38fae0d4a8d0c14f020a400409b519f844e07340f7519d8486173a88ac14d222900163fe8fb7000a100a8cdc0e71f71466632d847c815b02b414580d49ee7070c7b98128a12f10ac84b5197851e087401580d4a32b00fc2108fb6a327027c065519189e630e2424c5c5109221528c7c05500ae44428c5c1791f2d303e06d8c0e9837306c0ac8c5ca30b1a9439250298bee2dda66cc45701ca02ea5a2c2e502ae049a5a0c14d159f03f409b49d98b722b3c4ec83e9168a2b462f88b40959f17fc2f98b3f07d22e02566c5b70b722b3456885f7159d335666a8cd9083e33aa7bdcf7b205231da89bc2e921f1443e0ae8155184d41660708fdf813202da56cc5b70b7a443a4c2c98515b13dee119822d18d13356213842319a934ce0e68fde97ef03840748bf6980f0bf42894b83809e012c6034b1f8146035256fc80508cd27662db85b9171226565bd85f1170520965918b1f0be62c72298c139104a14c24c2c5f115bd245e07080990ea602da289c5b70b7a144a484cf490f75240e0a78138913701440268c328f6b039c44d45e59a1633f43798cb08bc719341f490588b97336c26c8cfc8a3316dc2dd83f88a2b1ce43da4513848607e21f7c5c105d50cd6362872a80b7013402d8d6a86073dec298411983be0b6202fc1650a1a052202dc04f1b0601446d1811900b60cb46c8805f0d861b2417f8da7066a10ac18143358d921b0c0288da308260c0e6cf8dad0de6144c4ca8d7b09b20c0c6b042ff82ca1434095c42f0a89017e0278d8300b60cb46c8811900a2368c7bf8d6100be369c0b2850d085e151469986c11b3e0c3c19a8dac80bf3dfc6b0804f1b06016c1968d91023201446d1812b09b2367c215805e8257013c6c1890305ce35ec18786c11b5a1bcc4ca405f9efe358408c80511b4634cc1e8812a80b704640288da300b614346d383ef0a2a358402f8d9f1a660f4420986c9025714646d6405f8a2a35840288da300b614346d384e7009e360c26c805f05fe16fc1878d7b0b8236b202fc4d909ce002402f806305b604ac3b6882b0a6114561f780511b46016c2868da702323dfc18183010d861b246bd8d910826367c6d685138de617044ec441387a20fe21f7c0511b46016c2868515085a16aa17fc00b00be018c29883ef0fe620a202dc119009e360c0288da300b636b42098da705fe023c048842b0292367c0178115021a087c6b68d610a2613644ca86f31b2244c416d8f751ae90bfe2098da700a2368c6d682ff029205840b18d611b221c2c379899509b2425c6cf42ff823201446d18031021a103c6b085130a321b241fc8d9f09b226544c286f30b82364417f8d7a8a3304640278d83226236443798995122e))) (q (q (ReplayFast.packedGroup 6 0x409a9b7c56b1e954b562b58ffa85ab0b5496a536d82f63dba9b5cee11dce1bcc75b5283a69a4a0a9b4c04500860c32983d3070fb94d9e1a183e91086205c86c889303c61bcc182812109c91eb62d8866d040a1eb27a2c3af1e894d569aa87daa6633cc499853658dd2407a9b1c3af1ed54d862b38716a6bf06f40dc935d815603529adcee11db613646e944c18a3e1474260840ca6b3036c8d053578b6210f496b53558b0242922ccc5990e614cc6998887ca6a710c41fe52f981fa053497c514f8da2453a9a8c6cf2212220a9a7c43307f905fe0bf91fca55b12d4956534d808e01142ea5283a506173a974c81710961be434c934291ff12d447f52b180ee00d22adc4b3256106fe2b9858d0ab61abc35d9327075e06fc9748338a19712cc865534b82ce04ca9a4c6f509aa170a9a3c5b10cd610f443350e18b62438279fcf3f0b9d4d162949343a63a13729a0c8170b5e224c1f4887f0dde137299fc1e30ba14cf6296852f1f714cee07382371f714ce67c090a8a66f15ac2b38b34a5973d2499852bf85964b2a8aac17b0ae616348aa92bea66b0b4c35e533389664aea998c6210d3a0e12965c4b325954cbe24885a4a65b13bc43f532b8b06412a994c21524c14c9e0208043032d4c962a18539029149b62b3926ca647109c3a653218d4e157a98fc3e923f94c761ee8f40a637055c26f52eb87d24baa972c5a50332149c97253198cbe02ba98bc5831ee14c5621c8866a62719bc433531189021772987c7950eaa3f7a965c6d71e951e8637a84cb228517be02b80590bdd1dd610387a10ee91cf60e992cb0e792f7e3328bdea61b05bc79c530ba60e227438d529b896a4a6a983c6d1260d4c2621d8466a60f0b1c8b3530583ae0872981c6650bee1b342ef5301842e496297fc49b01c21a1c30e8466a5fb03347f9cff303851d4e04c80e10ea54bee32f8f40a5f343d409b52f781fe049a97ac0ff25e705540e4480d807600fc27147f1901a1fc41f652f18bee1b3437b47e78cbe17423c4c7e70f114bbe3338684a57716c495d503f806200cc81f47c190361f02976c49523f9401e80385c8a5d7138c87581210166065233fc3e90b5e10ec2b286472022201443388930cfe1182974c21324b54b9e1d790e8a5cb048426f52e38182034407c52e1825e0c127dac1bb037203447da5153a2a643aa932c5af24c91fb626e881b0fd94b7e0bd92dd8b1a156a96dc5b10cd6219a96cd10924f94b5e3358f98a1d715948754f398b223ce296ac2d700694b4e37485eca19312cc86452d18cce4b1a967c623070d4b361f49142a5971e6c10352c984320ce28ffc66123fd220e36788829a87351422a8d42a58f125434151458cce17fc32183e9092a450c8a28682833b02cc090819ca58b1634961c17b22a94a9695282eca5831f8c95452bf8b1a05ec0dc81bb1efe4af68858196a55b4ab495452bb8da621fa95cc1ff06860ce278fc17b1e3d4ade2d886cd24c54ad625a86690496191c9548f950d2e1a7495652b38cee1b842f452b18a52137a957c10f02654ab6418883710fe3f0c3108388a55710cc1fa52a98aca4a52899c74d22654a6e21e85549f2b159421d929a9e3f162c2b98f94876319ec1d88f1ea1971b3c86552a7818211da762cec508ae351a952c4d70df14a8e8e485d0a5431b9c80f529f887211a294ec0f301854a6e7c49294a53314a45d54fab8caa219a79ac6671f552f7e2fb868497ab1b2479a4bc997be2f242f98bd497b317fc5ec52218b621b541029220a52b12d494a52978ba62f4294ac43b0aa94a4e32185ff2526450a945c56525154a4e8a28684a5231e3c423528f8c4e4a3631a847487a70f4c1fd43f988660fe2945c6430bfe12d41f4843b0b86455c2aa52898cd21a12943c6db0bd14a160cf80f320053cd632f8f411e6a173a941c1f100694a060f881e0a4ff0f4c1fa442b8d8242642e785d308560f4432f83f4a4fb1b3c29486f8a4f705a4099527980b2102401a52778122151293ac12b0bcd49ce2f88bdca4e3214c43850e98dd243a2937c5f7178949b625a8554a4d72ef45b18583175149a62c18ba6a4cf2ee45d0858316b93e7e7cf821ca4cb222c931c4b510f93cd60f88f348f97092c16582050f630c8414187b10f95451e350914684b7404443085c504b61a12930c6790bd1497e1538692a4bb192c2e2525b8b1a49662b99257a4aa05f42ad855d098e112401a5255898a111c2ac498d8b7226347cb4f57894e3d5a929c2471e6d49462f982a8a49f17fc91c4553887615a42a9524d8cd22e2a925c7290e4e492631386a10e5d491e2b8858b10ef1ca43168876a2bb0aac123915d04d549161e183c1054e0d0c8b2d1650d09212632185f1109248fa921c7ab11453fae2558feaa48344fc7e590e4a47f17c4154523d87520f0a8a5c2c9071a452a91dc343077d40a62ff9028a4730d2436886f6860316c4180520982aa482217ac16705e9001602880049ee705547b9476b82ae1daa90cc15f2431483e214920ea003041480051b581c246d291bc14f0385444e21891129eeb00ec7ba520d808a4832905c15724150fde21883f6a34f037c8d351ad81be46b263dc42318f546960a991a4a26f089c89b519781de465a104c22d0411457e2c8915ea11f1b6c847507f8d9a41fa3a8c5b50ea107562da81d48e9716d43a552358866) (ReplayFast.packedGroup 6 0xb2c931878f1116204c37c84dd06920f7486a8ae8a52b149c932c5910b4d42fe36882cb217d459638b8ffb0c8a2d1a66bc64717fb517c5b2401786fa05cc0b88325002d0abe225852f0a5a149c24c85bf0da20b2c5f18a1714262d9433385910b4a499430a85b318be07143c0890b0fde0fb466b846f17fa03847dc94390176182c1579164a4cb10f433384b5217f1faca1b8a64893312d436882cb24ca12648b585670e3632dc85f4499a4ca0b2c36884b50a5a14bca318e39196e498c3c788731116204c44b880d0e362f8c50b8bd10bfe190c37b834b16ca3ee433384990d05499616586d128ca45ac2b39460a2d72f8c5e8926522d53d062c08f412529519616586d128c2518e25a856709aa2f8c5e891430b5e4a42a30c2cb0da251845e8839114b5518625a85af27a62f8c5b2864328bf12d443f88310cce10f494d837f22b551763338b56a8b7297c52d93cd1475515e0b78121033150f65718ad50b5e44248b553318afa4ef42c8945726620e7c1ce857d287a27144e48a87073248f42d485a707820aec21a8fcea87b0e6425a86d1059650f44458cbd24c5515e2be945728b30e2c529838d28b14cc62be86d1059651741cc945b096a4cc44458591287b1b441659455069250f2a2ec57d0716516ca2bc59128ad516e19a8bb314a65104a2cc7270d8e2b2aa2bc57d07160cd436882cb096a51541a4838d287a499452d5455a88615f419a8ae315aa4f347c98ab0a88715f4a21543d8afa50f437c545382f606da971c24b070929263238f34947b28f45258a49228a28ca88fc5f7173d3d060b78f4089532f5409743eb87520af41f583bd223e0dc404984a925c5514621883f49fc303847dc42b781ce3f8415b453182a614c2192c04f009a0c92a27c1c518c5513625892dea62b194498a540b86de0dc4a05544b8b6616d49db5449894a15ec2d485ad0b22511e94694350a8951162b28d0324c5510e3638726a8830b2c1a481eb22960e34a1fd3df0fb950f629385a6a87715f43945439869a0d2c7dc454f8d36153ca1bc2490c92219aa1ac16b02d20f040d58198a51b196c2528433251a45eaa19c05502823faaa10c57326da5082a18c64d0b8950be1b88fea90ef15c443b542d88521d32a15c2bd1fd9506e252941aa8530ea414f54278cb2405aa12c3a90371508e0408131250950862b9858d02f650642d381690331507ea0c816b0b4d507631686350d1d49863739260a837196c7d854198b4e48742d447478e8e09aaa0bc591280950561e38f770781504e087927aa8231294349540f8ce217aaa06c67122f544762d8911d0551502e7f58692a8130afc7f5915ea80f14ec0a0813106e205b28afc59122be16ac29b8fc8a80b15ec25285a8a8070af491e52e58b221bdc37a83430a4e0f1c2d582bf25ca3faaa00c343054e0f1a3f6c5af07d21fb29ffc1b703720ea458f53cb82f2034c0dd532f82ee05140dc52a58f7a212c95252e5828204c40b64f41a5ca066c24893ca859b16d4166878e97ab02fc0bc819a825f197c3648f4107e2173c0f88bd509860b4c0978177028a047a220c6f50d06149c99743db898611041ed8034a7fb02fc222847aa7e3197c22093f100694fee1ff8500a49f4b342ff8883165d45069669141249d4efe04393bea7f305a418453f782f606629fac16102914fce2b9936ca70715cc0bd858d27054fc61f88474a79b16bc9e652838cae1b2494147a1909616bc3d053ef84964fa23d0c7a110fd09a612382ab04d1458e33c9162a7db19c48b153db80464f6a00bc5b30b6a005c62f53eb8efe07129f4c3851f961c7a9f3c67123794f962d985b527714f8e0ff8320a7c3191438b93d3113e2274808884b0f414f7e3de82eaa6871b249a153dd8c8a1c5a9edc07902654f661228f66a7af021c16153d5905e12d42aa861f24c54f4e2d790bf21514f4602a805303694a8e8a492a2a1e743cc44e53438a524d0a9e7d2b711164bc2917c399245d4f3694892cca79702cc23353c982e205cc00b53c78be64f163278fe2a78715dc9de53c1840a1f743e48320a77f05049af53bd87321ca29ddc5f70da2215c425930306261bda0e3c5b30b6a316c00bc017038d434e44e889710fe3e9486953b982e205cc9dbc01718c6071e3c281c5838a01b40e353b58b624ed20f9c1f324214ed62fb9350a15742ac44553b382c605229d8c5971f454ebe2ba936ca75b092c9c745998dc616623d0c5ff0f414eae124839126f63f2c1c251698bfe45a48a153a984923eae21c8faaa74f081498153a58bee17729a8c4b326a14e8e8198f36a68b12cc9a253a185920bc298ec817263a13929cfc2a706860f129a1c78f10264d0a7f1c1eb21ce21341784909859209240f5838712120bc27d8c2bd1f61229625985290f1e3f8a245c3a509151e8e1cd87a28aa3137c4528550a73b0e647a8539b85ca49f2394c6590e514e667258336a72f3d244235395859e0d7419c539384a20a929c8d2b925e14e3e33784391f314e360f5905ea62710f4989538b872a0efa09ecfe902794e261d29380a70f195c7a05385913a205c26f538383362c7c0dd43dba4f20fc41ed43518a5e0d4437c52d78b624b5a9c0c39526ff0d741e0537d8592092c1c3537b872243f29bcc2c9217e44fa9bbc13106094dd63218866a32f08f48cb5373847a0b0a9b8c6e5074e)) (q (ReplayFast.packedGroup 6 0x1e0c1a5804d0e990f6e0318017196e0b2c1ed86d1136e26ec5d593d3025e2e6c5628395149a4eac1cf83eb150932de29387a3894a41c21edc57f27790b4e33087a285671b1c1cb8726802f005c2b982b307b6459444e944d0ae61b4416582d297ab01440268500899315cc62f85730a8e07142c684c887b70acc00b806307b612cc5d58ba7165e48bc5cd914516a50f6e15980170ae6018c36882cb07b62f546818c518da20b2c43e88a51116048493e834915d20e549fb4bd58ae648bc1cc945517aa3b8a1edcbab174e2cbc91793cd17350ace962801780c6197436882cb0566005c8b2889f113a414c40b884b10fe2034310861507b6271c5cb8bbb0a52156c93e88830c1204bc0908343069a0d2c5658395060a294c0f1839104ce466c62843db85961b448b2889d10fe187c40b880d112e3e9493683db0a52156c0978c579eea318a1edd165112e3e9430f926d02e205cc03189b92895005e36882b30596018c32e93d318ae227440b8017172e2ecc294865f025e4d143648aca802f0b2c3688c57113a21fc30f8817101a225c7d287c90af60f6c9368017196d315e38b90cf0c8a297a32ec4b509662e5a159c65d00c61b441658bbf17c6285c5098bab096a0acc5a58cb919ae20c462b4cd78a521b441658817109621fc26e927d19f6318c1f185a12872126c6774cb98c8e12d46818e51288a4d44452887f10e6182c3048155100631867dc919b25fd0ace0318bab0a520acc2bd8d0298af4c5c5b24bef8cce2d9232ec6d105960e64220857d1f2619747719459096a51545eac38d28b522ce32e934c90bf0a1c42f488d969604bc558417f887205fa41fc087095d018e9f980628f130e7c53645878cba437a267c249258112a61d6902689470eb4914406380c61266371858f075a1cc2220c57d214104be3688349071e43ec37c4063a66204bc03184e70b22110468484cf18c51106998812f00c62efc4e489c50da20b2c2c89405166a4b5444e844115960d241c7916688830e54a03940928160f1a192d15f0d25018e03185670aca505c5a54063896a19f436882cb064a4f4c22085b10c2a187c2d985b50e2e227444b88170f92212c7d2880d24da05cc0b88c63038a1dfc3c187370ff60124030806311661264306839525c9110636884b5059621fc418889d111a3fec8678581280a28ea192c3110b22501419285af0b622f445ee86570dce407c9f6901725450c962c8940516960c9432a8a64864b0b2c25a86d10f1e1eec43f88030b2250145a5843b064a2f4432b945f0a4e16ac248846107ba13642208ae906924cfc17744418cae4352192c7ed07d2149c23084910b5504be998812f177e2eec32283250f124cdc254889f113a218442585630b5e2ecc30d89c3138e139c368859109461104293852d0a5e135430585a509221a1c8cd8c6118ae161c237883f17de038c3a64789825e0c949988bbf1776191438b88971e9216c45dc86e70c42271427382cb0b221e24565838f049e0e14543839d17a91e261ca8a53072232e462884cf8b0e1e240e244c98efe33fc41e8586864b04bc9988bbf17761b4416583250ac64cdc5fe84c9099e45a45d984a9113a212c251c9c9138a1b442514bfd8f1e225c254d37b14a50c96998812f177e2eec3228717113e0c942bd84a8864b0b2c3689331025e2efc5dd86450e2e227443f889f064a12a659a8a5316ae09243339314864b4cc40978bbf1776191438b889d1096227c43086d105964f845d989c9138a1b4419284a38df20d24565839509510c962c884b11392270c4e385270a5a14bc26685a516ae124425184a70cce1a0c34386f30bee182c5dc919b0dce36f4719851f1efe0dbc7b3412fa66204ba159c6d1059645ac32f945e825f12d436882cb025e158c2bd82b322ca227444b88170f9221fc7d282cd101a187c936817302e20c9465e839528961266368804f009a247c1a48322864b16cc2b1857b22ca22743e486d105960df419293b6856704bc2bd85630da20b2c5f18a1516960acc2d88bdd0dce1264956839d073e2a6c2c88bd58cf24ca49e5932f24f2179a24cc5b50b66284c50b93b88567191c21d84b50da20b2c931878f10fe1fac43988010fba20c42aa817317fa093c5b28667092a3cd49d4868308ce08dc159424f859640f2097c4b50da20b2c097838b049e159c5f18a1714260e545748a65069209243248b650cce10f48ad859128c60e1c95287dc849f04bc12783db871612d436882cb0e362274169cd0310fd093e25a86d105962f8c53282490c922d94333843d1a06456a097c12f049e159c5f18cbd28ad0abe7a48386849f04bc25a86d1059632dc3c7887f1002204c44b88310e362f8c1278b4b0876191c7a087da849f04bc16584b50da232dc3c788970e3612641579460825f1264165929519ae159c2b28be3142a285c5098a191696515c31085b117ba16445ea812f1e92518c42f838915360e749978a6507b60e34019824f042a2ba41699280a8c716d42d9817302e2152439b93eb18c104be50c8a150da2222437c8349025e2ba2a2bc4b50da20b2c3f58b6514ca199c21e943699af4a5425a86d10596518c66b945722c9335e5f18b4b1a06335aa31d295093212d436882cb28c20e4452f86450e2e515e44e8897102e21fc7d284df0c3e515c93654618cbe340ca2fc4b50da2) (ReplayFast.packedGroup 6 0x2340b492bb073e092c10282210fba0e247128f751b8d1fce574856b15610d3600b856300c61bb484493bd07320d3433b8529096604bc18086d10596516ca1e838d069232f496c467780c6005c09786770ace15ac5978b27075a3c7a33bc063002e0c0409787f30692158c3768311105e20fc33b858b214a416ca0f9419173e2a0c046820504423a2241fc063002e0c0409787f3069220bc2b193bd07324224925839d147a0e348a58cbd260d20be0318017060204bc3f98563165e2eac9de9089174e45045cd47f3958a2a942b2856b157e2b0c3f6c58b073221da3e4d27d111621f46578cfb02d649dc1bd412f825e005c2b180630dda155e1d68f550b26416c2d49419094e05949af42cd8b163e82097c12f09661b4416582cd0aae0d2493e888b0e7e21f430a913e8aaf005c166856706024b1456542cda0d204bc25983010da20b2c50b8a1315d20d2493e888b11124b14417887d059a2efc30f85b318c64f242ab412f80c6005c962812e8f0f0e3453245579a1a155a180c6ed00c6005c2b18301072a0d3233bcb950aca2cb21a6c3ad0b26507c1e043018dda0c041ca94208603005c18080630da20b2c32e83950ace2ff465e839114a50c063768395284212e41ca80170ac6018c3768bbf0aca2d2c180834d094a511c2d6434d89722efc16586d100c6005c2b1856516960c045b2843d175614a425983950dda2f8c8b58667217e1b2467d943521061512180c3950dda50142d49419283e129c04683c707820ea4161412f972e159c2b28bab20d22cba00bc12f09660d3425a806306022afc25880170ae6162c2ac86351e4d0c0600b80630dda0c0433b8673072a162c2b991512832507c2d386a10d624fe233bc301025e12c400b80630dda162c2b98fa10c2716a4a0c84cb811e20fa180c12f096a12cc0318301002e184c2bd8b2725aa22742658301025e12cc25a801700c60b2c52393ab073a4eec5148b908c270e54180812f096612d40318ee30722291a265c3db17250d36180812f0d360d241c7930a860304bc25984b5002e018c18086ed069a2e54561858b0ae60d24a0f8ecc869b0e642be92471dc62afc1c68a468603018c00b812f096612d425886ed09722e542c58573072a3e84a0f941928460f1a0f9c241078d04be36881f3099604bc30a8717113a205c411884b101a137437c86f508460d341a5830117aa33ec68185a10ced0c0636886150e2e227442586f906960d3437a84230b62005c0318cfb1a06166c2d090a518c633bc4d590b8825f07cc265812f0da20b2c9e9801700c621fc43e878f0fba2274410888b10263fec38d87170df21bd426f84dd071618643098645069a0d2c1804751875a3e8a180c42302420d0c16583c1073a0eac1c4816f01fe0664093857b0ed221143f9860d07da0f2c1808319040a1404539467798c642e467744cb802e0f6c0f982cb0da2018c00b85290ea2185438b889d102e203444b8fa50c3616c4297852d1a06318c2bd857309961e1c33b834b06921bcc482919b1f2119de38b889d10961f2400b86d105961bdc30587ed0cee1b8451485e9073a4f8a3f6c717113e21844028063165226ac6304787973a2cac9aa8b928997318c30a8717113a212c44f8861100a0e5465e83910f0e132c37b478794962304519860b18c11d4643f889d1ff6433c38b8645149619cc8bd8a3283e7005c0f983db8ce63c9a0f9c3db002e1b4416584c903e61e1c43e875111161be41a48ae1276a12dc56d47878b62340c67d859b214a416c548839f075a33423a8c39505961b4400b83db10fa222c37c84cb86860eb41e041f385961b4400b83db0992018c0f98ac306921be4445887d0b62340c3a88cfa83e7018c16586d1002e0f6c2648ba506220e540f984cb0b62340c3a8cb9f0b364292265c87d0f1e222c40986f90dea137c1a185f702420f045cf8305075619dc37091490bd1132622086271e4d12e61cd944287b7005c03182cb0a4e14a40f983db174a3d54561857306922e549e78b9f096f0eb451443db8afa3d520f9c6d103e60e54a218ba5165a191c1d68f270cc628a488f924483e715ec7aa401780c607cc25989b51372197425b84b90962005c36882cb27862eac1ed812f158a0e544528b2f25aa194444f889d112e414c4258f490df20d349b38b9b0cae1b2452685cf263a09241c893ab03c6049c1c3831304da1d8c04c87510e6d0f6e259865d27862eac29384cb196e2cbc2b992d50ca216b444f8b53092220148fe41f3802e19f436882cb0fda4f4c26481f30b62185438b889d102e212c26e86f90dea108c1a5860d10821e1ca2741f38da2018c00b83db0fda0b2c9e984c9025e07cc38a887f113a3fec38b8b3d111a19049a141f3965e2e6c56292d50cae0e54364889d25d24c7440b83430242137418283dd03e207ca264c6d105961fb41ed80630a5226e44da8b2f25aa227444b887f1f4a0b3430f85b30992318c5cb93c924d91fb6031801707b6335c29486d105960fac5a587ed17a231442d88cfb1a062f74684c5a12465314600b83eb0da2018c1ed8cd70a520b2c5a587ed17a2195ca2f8bbf0ae6314266bcbab07d7196422043db802e32dc1f583da99731a9c452c17b21590fae03186d10dda0b2c252857b1e2e3c446818e51251a15140749351114a05540b581650396109c01d8ecd1c06)))) (q (q (q (ReplayFast.packedGroup 6 0x31446684bc19a6642a45e08b3499a32cbc25986cf0a52227c44e90111046212c927927d168e0d0c33885e719a23daa78fc5ff0cd20aac7c84d338ace42a266bd2cd20164b52668c13527f532de2ff92c695c31a9c5704bfd84da038c1334bcda3461dda5e3c52710dd2f060bd856325b92e761ca8671057e508c7f592750b592e660ad860e96b30d7481b4b1d87520ef22b0c18908e9128e5ac8063163a192c3618b8d09462d242b58a63072a50845de843b17320e44936871f02de227c44e8805102e15825ccc3e90ad6192c41987432022201445090ed21d6098438f44a38d862d6453186c316b2128ca0d8a9916c62e340318b1d0c9616bc3538391114a2ef42b38b671f092dee361839528912de63118b9c833b05bc0ce4b7787d205fa5b3c24b26252d665b384a29647159c2b48b22969f412c2b39074963b1b0c36386a1094612a45f24b0b896a0fa42b284e296131a9c35085910a492c1e07e814d21e92c161f4915321d92bfe1ae83a307792bde2b985a88d070e443414a8d874a4dfa545c6a918a12a2625a856722ed29f61ae83a7216d217e2f888788d0715ac449900b0e3d19ee2d785672626227c8544597a6221a0a251c6c30d8e1a8425183ab17c9128e35083ab0945158625a92ea89471b0c5fe8bbd17c22e342b380632152227c2d78b63087a199ca1b8a6289170eb48f542fb87520bea1d5c3ad1799018e36186c900c62dec58586a907562c245e7835d26e22f1c322848b16b22e6425984a3175e159c33d44a38d861b2403183ab16122f3c1d386a123d50eae36186c900c62f3c03186c90d86128c54683ab175e2dec58583a90ace12d435090b3204e16045ac8bc70c8a45da251c6c30d92018c2b086d50dae2f3c5e084a31731158636180630d92092c5858b7b07562ebc2b384b505961a845e783ad204e2d645e3866f087a19148ad91770b6216048968bc087571b2403186c3179e1b2403186c30d420eac5458a8c87571b0c03186c916161a9c350839f04960eb42cb834d16b21cd48968bc70c6a2f0432285610daa08140b7885e80c70eac3648b7f16161b241d58b6716f219145448a7d0d86092c1d68af716d62d3c5828aff0ac6018c58e4af787561b245838af7151229f458586a70d42165c39a912d0c6a2ddc2ac82050ac631825b3c6a109512c1e1d586c916fa2dfa582c717112e3e949ab89ab16ee48a45b34aff8ad22afc38b8b67112e48a49ab8b7695e32274425889f10b21b3435486a10bbe4ae437b4a8b8b2e42ca544c3ab0d921a847a98b7e94df0e948f844e586ba0e8c53743ab87561394852859309cb1b245c483a509c92a069548a779f024b52537c6a90d424b2233dc58322ed1396364867a891300ec01f84e487571b241d58b8909124e0233dd3811711183e307835289130eac36483a517110eae79385930d9219cc33186350d420eac58586a70e620e9c583867b160a191438b889f10b216c436685f71e3a31847c8820504e62bc443384890bb919ee2b185670ab2005c57f43ab8d920eac5448a8f0d421b245378a77074e4dc43988a8b0b1e421c54043ab8cf60eac9c0467b87561b245c486a10cf61cba1d5c6c907460eac5c442fba8060bec7e64a6f802e29ba582c017160932be36686450bee45d2583c017160d3186322930322de1c5a628c35d09152f362c9873096fb164c1d94b0b8d921b0c3638bcd16fa31441d28b0a98a31b2436186c7179a2df49c08b0b802e2c2a5fec6a7107d2e2600b8b0c84b7199c3348a788287159ca2e93370d92159c5d9864502862244445873f0e32096c52941438d922ecc2b186a111062e5c0a186f70dea0d0c26a938b054e4a4a0a1c9c9138a19f436686d117722c0c9ca835d23e2084410c938b02860a9c7ab929307ba4a9c1614b8196f22e242f98b80932b40a44ca4ba58bee17c45e64b9f83d62e4a5cec25908d12e4e3ed915721d92e46217840e8e131b743844b2d8cae46f479e85cd0d1a2cae7e387049653120c6ff4b278aee4282570c17b1e752b6e1d6904c95870eb486843b3876646ca55fc58310592abe09f836706751c8e32c872285130b1c43e41dd847a0774144821a955719142b390ab11052a9e1138d32954b1dcc3cf912a9523025c0654a838d7e1c8a539c1c31fd22d02535c7010a0a1af2533ceaf1b9613647544a4b9c8a393c26c8dbe948f224c1f49152947b040c2688f729467430c1c981eb27be2272233c62308cd26ae25d85831e8d24169ab889691fb497480590a891f3160c7fb48c18cae3cfc9f3488d907e2efa422c43b10cd210611c9218907f15cc96f482f8c9e439a3f9c5f30bce2f723e4c64f21ce07ac81c47b58be62f2a3d7d35f01de06f233bc24f1fce4e9a2fec2cb2782093a2fdc59320b5155e860878c87130524014811501aa06ea1a6c3ad27610c0625a856721a61c7c30a861710fe20c47924221894a44a48bd420f841e4982097c831106e21fc7e18621070d018e24c8556802f0c4416586d100c60c0433b812f06920d3400b412f8a5212cc37687c8802f19dc259812f0602005c2b180630da21bb416583110fe60e242b3856b154e23f447c858b214a416ca0c8aab14ce02340a59333276a44741cf824b0cda081411087af0bf617f49d582830f6a38921c4c4b30ac60b2c1888aaf0aca2b242c590a520b6169ca0c8adb14d6) (ReplayFast.packedGroup 6 0x1b4c251481f9e92093a224c0630e2618e422493348fe70e2c1c691f28e4f05ec2bb8b27073218b499087268f4312d443f46fd85562922363c5af26e91a0e05f847c8ce71c6444f889725962d9a30bcfa9070d171634d86970d3a3d2a235d3ad1f4d118e235861708c5170e328856926110e5e1d386e500c60e5c1ae9395060e3d44725456f8c8a1c62297c6e109510efe1d283be85070e7c1278205205a0a0a272d14b1f86228c79944b7859243941c7943e894719ac7c54413897621fa1e9c1b9015606f2185c063008a010c1854383859e314217dcfcb25c5050e0278aa682830f9c30285c2821719cc7d9406380c61a841d54063828629140a180630d8e2e3c08584a305f62e2c1c8905d113a212c1e98a7f0706050457c4383872a0af41c1414182862d441e98a7f0d8e2e3c1c8824902822c9425b8b750aea104a25bc0630d8e050c5c7905d112e192c9ab84e5170d104e0a1814115c22c921e9c0630d8e050c5c7864b0722417444f824902822c942d786a716a24c4c4528b7485f71b1c03184a30216050c1e98b8f0722192c82e889f10c20bea1e9cb8f054e0aac53f83950722417444e884b07062bfc57c43838da21bdc1a18b1c85f71a143338b5082831b1c0a18b8f0282222c39f8f2904af0e4452241418d8e050c5c786a702822da441f8b75157e2d420a0c2570286042c2518a8b15f21b4437b83430286268c4cf8141281240da12bc6c702862e3c2518b8b00c6192c08585af16a210e43338cb710ea21cc421873f1e5650c4794825714890a1600b839114610966297931b0df9095632d84a5088615bc23a41438d8e1a9c142888d04aa1b1c1428b170216018c35384b502862d2c12c85650bc62f1c5d5414396f6050a142c14316f60e54031864b04aa042c5468aed0d0628c212ac0170945050e25181431002050c17d84a300c61a9c66b825511161cfc142425580c6128c17d8cd702861a9c12a889d050b0f4c5e0425580c6128c17d8cd70286192c08586a7108609545e08d33215222949a486d116050956031810b05f6192c42185c50946335c0a185af0d4e227c44b8fa504aa1e849a4801700c6128c17d8cd70286192c2d786a715da22945818af30cce10f494d838310cd095644f88610da22bb44528af31606199c21e868510ce0954518414380c60bec32582850216128c5458ba70286227c44e901110c2212c8a1841309aa12dc54283af22422e84361c66515e112de78f8a4c88272e9c08584a30dea1b345d09121150a19a434282ab1499050e03184a305f6335c3538bc102860bee14284a30d8e1aa43f98baa850b042c25180630d8e1a9c441825911161cfc17d82851e6a1a9c363806309460964085888311161cfc17d828507a734cc4528325802e2c0a17dcbc116950a1603186a70d8e128c12c810b1106222c39f82851112207c35088a502862efc53781351a1a432a0a1c6a7114a042c251806321520e940a1428597c62d1c69988a51775096608580631126213c40d83e909461b1c3538529096642bc79285e28217128c03185ff04b20b6c1428325168e2e2c0858bbb07a62d8212cc2db00c6128c1428413064a25a425b810b04b216bc32585692152227c17d8b6714fd0966031832509460a142098969096e0b6c5a8810b8ad2192c30386050b5e12d41f492d51502227c44e88972022201440b8fa521da4d0490090eb1616137440687db0216039404c81590d86049c3b4875712f202dc24282591f5525a630385f30c0a0b6c5a189f913ea2e1c361c3e9096a159432592d51502227c44e9011100a205c9a0920121d62c2c26e810b01ca0564817441380c6128c2f9841316ba0a1403184a30be60c942098b43170e0f4c5dc441389461b0c209801727122c0a209c67108261a8433885ef203e0a1419284b709460f4c4bb801726022bca209c285064a12dc2b580630d42128c2c0858908260f4c5a946c396ea2d444cf86a10ce2407c0ff8325096e17bc03182850c9616bc21c86c30d1a1a3c80b84ab054e3f2453f8a4506e219bc12386250e8a0a0c1ce90b68d870c944cf86c30d4218b433885ef203e15cc44c8b9d206e1a4c11f942e864b0c94a0683250946018c2ff8b8b12d22a5c12584a300c617fc5c58969152e32e45dd82850c9619ec5b04969a24220020a0c5910d4e1a8429d81410a3d0c9665c828500c6128c2f985ff17ae2ee44fb89fb170e12942b3933916ba4cac1928ba09003005c58947f398a23cd2364c5731131104e29486cf21250a1635086c70946018c2ff8be30be62f7480f8b8f12d21a4c153867114ca45ec5a581ff0d921fcc20986a7057a2a6c79282470bfe2f8c2f98bdd0ce245ec5a5864d0b5e0a14423938f16c90a162ff8be30be62f74338917b169643b45b2824707d219342d784390cde4e3c443862502fe2004419874508d20a141308487072a3dc476b858d177d25a603186c7094617fc5f184a5169619345b284910be62f745c785af0d4e25a4792931f10023cec54d8247271d3cee3638b8f0946448479ac017162d3c962b2888c92d31b1c53247f38be617fc5f18bdd0ce21fca1e9c56b00c6192c854889f100a4c7c03183e908961b2435384910ae63bfc1e983fb07fa25a42d64cd1a1021c6225bc4b7164a128c00b8aed074a1a9c03184a3096e2c943638b4b1782005c57686a90d42)) (q (ReplayFast.packedGroup 6 0x24846528c95199e087c7ae8c6b012231c4206803d198a3154028841d02b6466a604c0430b7a16ec055810f006927ee322864b17951ed60fc86ad0c521a9480b87050f691ee612493e885070a0c50f85b7151e0a643188629072a29b47b587258d1e3f2a154ca8f03d6287a14cc2830e4a27ec65981f919460aa435c86a5053230c43dc830b061204340d68f9718a6302404a815b187f036c7f980ca8f7330fc1d48a6c853330fc0fc8ca314221ae42db85b90b7a1a94026831902a231fc10f822305323d6c7ae82251812324c1838cbb01ba246c56a8f250bea1ee261fca110b7216f461f8c7f0752088a61fc1f919460d1c18c8c31034606b461f8c53181231be06d8ff323250aa602a8057055127ee4fd8f3b0f0f3e143c38ae8978b30bc61c85db186527ee35281f90d720c1c62883c6924318c431d94288e4b16e479d8bdd05062a4c39283a919651c962dc839114b9144e00b8b86855330c418c8c7e8507144c16585b90b6e0a0c1c592e30fbe3f0c42c88a305522f14490862921be27ea141c1f9078e1a94314872503f2144c12585b90b7a284413882230d7216dc1538c51060e27ec336820505063cc463449fb8b6e16e45e28a5d1ed62b72490d05d17b9144e2dc85bd142209c41118c8f0d5a1a940fc870504e228442dc8fbd002e3f1a1fbcf35171d07e66858a111f9a18c42db86290b72335c0fc83f70d1e1ed45eb8b1306e608142898bd318d10fde0fc8cd7068628442dc82a713f60fdc5eb8b130f971b54336839f0f950fde12283f702d628441bd8c77054e1a943148725068618c42db868d058200dc21a8fc913c6286446b8391124127ee1228c7707ee05ac31886b90b6e18a42dc86a506e64da43da868d058210d47e489fb13c507e666b8c7707ee05ac31886b90c521a940fc824518de0dcc9b487b50d1a405c160843511ea024a637cc77048a0a9c35286290e4a0fdc0b58343142216dc56c8f3f06f631bc5e58ae3071e2f8452f4c6f8d4a18a463b872507ee18c43469017058200dc21a88f51e9907e666b86a50c5231dc39286310b6e16f434787b51fa60ddc1b981f915c60e3c5e98c6e99af335c1b98f250d4a18a463b87251e820e3c65f8c779a1628447e68f29076a0eec63b8fcb191e3e346694fd39e822f8a7e5c5b70b722a4c54b85f1151d0fde35686a50e060fdc7e94fbd97b62c541028a989e5318c431d83bb076a0a7a1fbc5bd0b6e18a4318868f057e07dc63b86a51f7a1a343568703142231e46858f291f8e32fc1308c031f963cc41b883f71f4d3f4e68587b599ae16dc2dc87330f6a2f5a672cce51a153f362dc85bd23193f2e5c48bce9f8f16dc2dc8f5516fd339664785db19c93d062db85b91e813e9e6858cdb0b8231e25e9cbcb17a62b8a7d0cb17071e2a8a79fc5b71e7e2ba27cecb87040a2be27c6c277193d0a16531828514892f1e5768b25002e2d22508cbc714221a949164f8b8f5609b27b5c82f272e452a490cbe112413d4e21284a09e5316dc2dc8f6b14b528467948bc7142231de31886291fad28467948a110b6e32ec7a9851318ee3cc67c28f3115d13e161c88ffe9ea70d7479445cb8b9630a27a5c5bd0b7601fc9584cd199a21bda635c231046a31aa5d1c5b90b7a2e8a794cbc70d5a1ae42dc85bd074a0ce41e28ba3857e0af410e4a118d4a40543188629178e1a3c2db8ba3179e27845088bc71e9617925d1ca111e523d4c5e386ad0d7216dc2dc85bd0d4a0afc15e81f71e463dac19c83b7060e0e448158ba29e973d2c0b2918f0c6218a47e484350d193e064fb85f314193dae53185f314b928465088f298c522f1c318868e94230d0c7a985b70b720a9c794835d07762e8c5088a5b072632fa508cf6b0be6284452e4f6b94c628461c98be093f727ec2f98a109eab2e1c2f98b8c9ea71a942db8bd10b722f742f9901517c93d2e35686b90b7216f419d886922213d069398bd09e7f3cc4532838d18dd3cee31491849e632f440f58a649e4b16dc2dc8f249a6f08c47dc46838c7218a43414bc7978e34dc794c6a5202905f62de85bb02f93c9656a85f115b93c36164838f05d53b5e63c8c9f04ba300a6a6cc7919620b9c6144d458ad6178a69bcd0b19af16e466b417d82fa3e7266bccd70bfe17c45ed4cd78b6e16e49378bce99731a0464f4cb796d22d442c18b7498a316dc2de923097c30b2412481eb1e6e41541754bc78b6e2f2c2dc8bd7178e0da41ae87330a262b8c2f98c7717a707ac52f4bc78b6e2f2c2dc8bd70d5a1a943828733178317cc68545df8d9a17cc84285de97472b9c56a85f315b918de31786370d1d2e765c58b8d0bfe2dfa5bdc5910a392d7e21a8fd2964f3ab473b825d1aa92c462c8935e95ff43cc38f451b8ca217dc28d8ffa95e3014c02a945295c336942468f06955f3c4c78684831b552a9e03c807d0a8920ee26b80b9107615b254ac42f239e017a546cd371a9a3514194823f04352a2e02a80590a4925be4b7896d0069098e13180b694df01648eb47338e662f824b4c66d05051cce2c983ad0e65223612282c290b715a47fd46138ae6163430947cd8d5e1aec3a2c3a5155d184e962936d0c251cce8968bd320b61ccc39891b3152a198c36586e316222d7c5d182050946215442d8f310e8a1f341cf82cb1f1a093c19082a7071648ea207c42d081d21d616493e88947) (ReplayFast.packedGroup 6 0x1041cc819e8bbf266c2ef8a0891fb0e549b447e78082011c3dccd5d1e06115c78a473583d623f21f7c3ef1e591cb62fb89cc8d8b0ba41738cd08d8716bc43f45538c8a1c7226cc6510aa50ec62cd872c855f0ec47ac82ae89a7191454442af855e3d3c1d842af933e134c48e83b1142a234c36189e109b227142b9932703d60e4c0b782c904920abc82f44d991a607ac32983930ace1c7c44f90111e5a20bc86c89610086007c02280850af641046e189b709b219e436d85e71cf214e420546c3808a011c2b0c6c10ba5134e81d83b18bf615841d882db06ba1f9a1d8c5fb11a617ec2b083b107320e2c26986c5141a011402386c30bee174432b8a008d87285450683a3008a011c2e985d10cae2804361856e89a70ec42fd899f141a158448e82c9073228541c58045008e27842d781eb20be1cd489089f71f021b342698e6e8e6b4f1c362d12113ed0ec6041808100fe02142fd85610762267c39a891d0f722c242b188d3175a1b147c9857713c225845cf89c4975b092448e82c9142a430c56bc8971e920e1c0b78ad69613010c020819e95af010c02081949243056c6e647e7923a0b3c49047b987161cd448e838d11a51e762008f828bbf005c49b44d389a61e3a2cac64b0ca6230a2b0c93d133e005c50644cf8ca61ee2260c5af1f321e9479b43b18982158404985810762267a260c56101261e742ef8581075e051c1d884c10a461aa416282cf037205ec0b78bad12c227144698787099d13062c084c10a72007c1d781470a4e1bac1d88219081a149458485950962011402385d30b0206e40b787e715ad2eb62be906a95af25844f08a01141a4a2c4e247e7a84e25844f08f811a8a28523d9c045008e1f9a2efc5610126011402387e70b021584049879d15ae130429383af003e0ec429c9121081a1ecc0ff89e1140225dc50689f70cce177a56bc57b2081130637581470a3e1304548c6bb25cd26de50085f113ed22ce417838d27451e762c083b10ac2024c0218041136e1e744e2857302f6065a3cec58312ed1de61f48f2c8d8b1b14459430b859e0d74185473580c60b3c9b4456180a601542c083af0379103e0779372841f03c47b4420981de0b0a0f7cf79041e425a08fc0df23b501c632690c680db319402ec0710a32038406d8c9f00ba2fdc5f3814118022fc46418bf50796176c0368beb023e2fb408281ef080e1de448141ef99062fd427c84f317fe167c5fd411f8a32320c5fa83cb081e06a45f48bff09f24734436406d81c2017406d8be70d5a18c40d681af0e6a07e202ecc9f01d2035c28c83dd0b6e16f4020923100ba2b5c5488c75014632d408f8c4100da302461182e91ee9047e28c83dd0c7218a42b080c280db03a402e8c3518e203a402e8c9f15ae014c02080a31f2e03ec0a08c8700da04dc18e8cc880bb036c609805d00a6010405181771f2d0176029804101463e5c64f81410b7a16dc918805d01ae07bc06a82711a16320c64080fb0a3218e435b86b91856047c6168c2f18662f140c781cd079608242af8bad0f39320e2dc85bb23f1320605180d701aa1ab40d790b303f12eb628c803f0b6e16e40e685c10e7205cc5d641ef8146035c06a8c9f0146014c0208f970d6e1ae409a811f052231c407d8c9f0282014c03680d7120604dc27381ef19020c7418c8cc5194a4694122816716be332a640c0fb1902320c18a91a518fa322412291d88eeb1dd409b4c9f81ce327a054ccd301513c9620c91329e4703fc7b94cf588323eda66dc41d1f6d33266648cd785222c7a669c7650f020712096d1b90259146666d92030a31333e11285b70b7a07dc7bd489b9952324c44d4cbb81fe1d3a28cc51919b616dc2dd857b07f5081e0078206854318c431d85b90b7a08fc10e821f1ec60ca407b82a0997316dc2dc85ff0bee273a604c0551811146666d85190b5932ce2798302995301440278c82986f30dc6704c0f82b632a256bc0e9181d2b3667c919119c526162dc8acd130a0a0c2ff8ad68a63041429849858b7226145664ca399d6120c6714c9582ee462a28cc4310a311df62a484f90ef9324e1968fcc986f33d42798c36956b12cc2714a23956a0e445114c7f9fe2469a63bcd0b197233c23aec75d016d31c63b793ea98db03848004c6b8d5a1adc290c05500b21482634c0e1234130260868f9697833fc49f5440f80a630220f7c5b90b76103a0a0c23d051e3c8a081c88b0de904063c187d30f021e4c3b28157007608c4173920b024e0d6c1a980090026040c08086d10e9a07b40f7878f0c9e211c0a04ba3812e02da548c6390c52064c23a910a9423036454847b581d2070a3c4c04f045a1d22392c26121f10aa6318862917461a3a14cc3691f990a0e2f985f10e6507ee073803b1f7107e63da85bd0e4a16dc0fd8299050628442dc822303f231a41cf82a90f1107e62de87250b6e07ec14c828303f20c4c6368bc1055229b25e0c299073e0a0a392cc6b18a21ed42dc8283053216f4508822303f20e7c31886290e4a2f02635c1f90d721a941ca83068f6b1ed46854c558d0a3e3c2b748958d4a18a444a4bc1995a0c4c646428385060a660fc86ad0d4a1c1450885b9161e16dc5868bc116290a0e14c8283076e334a629c6ad0d4a1c12618c5b90b7a08f410f492186162472005c00b0ea90a0e14181f9142216e42de85bb0752))) (q (q (ReplayFast.packedGroup 6 0x6e157801511ce113c01b89e5040a1b544db89ff08d62744325801d0032006c00f896f06260e74125828721c9031e00a89b713fe11ac4e8864b0b5e007400c801b003e25bc15788e7089e021401b840d13ca0eac39980c7093226ba063c6cd062609d400c807f055e03540218041008a21e4200885510b235446ee8da11ce61cfc44882e105d2032406382e70df61fac38f84bb107515d61c793ee88d709d400a87b312a909d613a801512da01fc042844b095e113c01b896b075625cc2fb87e68757113c194c6d9075509d603f8085002a112c25782af00820114041827511ce12541618b27116909d613a8655048e15d421c844f062600544db8329092a27fc799889f25b642944f2432980fe005415780830586021422584af0032035418980410baa0aac194825d08d634422eac655048e01fc00a82af01060b0c3378439010a112c2578313136e010c0228dc91cba32641748f2b1f5621cc44f86870e3227fa13ac015136e232413a88ce8aeb164c227446b855e010c020801d008a346c6978d3d05ce09ec13c8a8c865300544db89ff0ca201fc042844b095e0104022804718e639b4697845d08d509fe323827b04fe29249c7887084eb1254323807f010a005422584af0626010c022804704ea1c6438b832908ba39b41748dd68653010c02080451a360ba46974275892a191c337843900fe021400a844b095e113c00c82af01aa0c4c00e8083113e225c40488610d0e09d42478c0d07fe4e3c8488273043a35f213ac4950c8e0abc021801d008a020c13d827504f24e3c6428cc7184231cc10d832905ce329a227c015140226dc50a8645055e23c43348041008e113c44f8861133e15d42b1856b12c211dc3a088d28b1f0aac9294575802a28044bb844f113e21842c785750af625822bac2af0aea23c22c7c015140225dc03f80850b1e258425784951e21163e00a8a0112ee113c44f88610b1e17f4506808100fe01140238083010a17544f18eff0b8239f22fec2af11e217fc4f087b312c215d62ba8a488b1f26dc50a82af11e219a47c885758556234a227c015140226dc50a864500860104227856311f61c62227c9b727ba2852221c39f24810e4e36c872e86270c4c00a8911055e236448e801d01061b8436c86e5043a243c48a901b11ed0c4e1d5891c806f007c042858f212100564db808100fe011c0418085072600547e080370cb60c4c9b88a1511a615d44f14313802a26dc1c9831307160abc22188cf116a22e441a88bf058e22ea221c083055e007410d9049136e00dc32d80471f82110c4cd88e11316260c4a38bff089d110e04182af003a086c82489b7006e196c0238fc1008a110c826839d0bfa23b449b89db13e225740f5820507d239622fec9b7006e196c32082af17fe21d42b582c911762372221c9b7055e23c450a893d058e22ac45d4015802a110c9b88bed13c114be2b587d888870054221852f17da275a297c017008a011c5f5898288872fb44964015936e16fc00a852f26e224dc45c892717ea248c22189248a5f005429783930496234c4cf89b7142a192c5e289610886271433d89768a5f0abc478937111b50056157801511d2005c47044b7855e23c42f992b311c90056041808106220dec1c982c70b7e0c4c1c589b70a5e22c4504864b0496093c1cf8875119a1f7c3ee8f4917f607ac80890530f7a417c2e482f1096e09b45fe842302ae0d1400a874e8a5f0c444db852f142a192c45592408a5f1b441a489b70f520e7c2fe852f13e11ea61a48045209e192c1578311106a49021c9c91d26e21ea448a88f7002e2402189c31307261ea656d891c872726dc01b865b008e3f043d48393116e27da3d4c9b726e2285446989e10aeb25845e2899e872726dc01b865b008e3f04157801d0106086c8248393126e236c45c892d124624bc123844f8cda113a1c9c2c701060abc00e821b2092011c7e080450cfa0e4c45a8575118608143d48e570b823a2a1c9c083055e007410d80471f8201040228393139a238c1028d351cae09744b44393808a411a189c08101060e4c48e937106f623dc4db8919123a3f9404182af003a086c75b8e8d06260eb4769439387b60e4a492c9b7055e24dc46d8927125624944968653048e19ea1c9c8d3136e28541c982c9055e23c412389b7142a267c5f88ad720e52fc64db8a150ace2fc44e24c019d4635041308e5e92d3092c4b4472d97ee1cb25ffc2af0496092445a4bfb93ae3dac46644a3840a128a5fbc5ff0be627922c7d0a50b1e102a260c64f0981189602280470ba511461cc8e66889f0e4c32885af03d62fdc796844f2186227c829845110cd113e227845d1f1618925fbc3930ca2211c42888431f321eac44e826d08a6430a228c45104d901d603a801b0032007c9414bf5925a22e45e288f697e3010c0208573033d23ee1c5819e9177092c38a80471f8200dc320865b116e4b8c9f48f490ad622ec47d938d129922de0218045116d2fb6022804717d7195c2e848fb8e2a00dc32d903b11f522ee32d88ba939b011c7e0904913992fa616486c294ef29dc3ed4be78ace194483a87da978b0fa42b58b088bab1b042ea4bad80c6428a2eac045008e197c2ea4b9f8cb22a0a584d0c320163cb24fbc38d119d231e1c58b088aeb232482488c68887010402384430aea46624dbc57d0086) (ReplayFast.packedGroup 6 0x1f9e00a92588fb3005493c47b3802a4a123d4c0151f691d8600a8f568e9f005492b4747802a26323a0c01524b51cbe00a8fea8e5b00547e7472b802a45f2388c01522fd130e00a84c28e1f005483246f7802a400a372c0151cd50db600a836c8dc3005448346c5802a21ea361c0151f911a1600a8f62806b005401a4093802a024a33dc153196519b66a5825d1ccd190691c914f1111189600a84351f8904de0a88136811311bc04445fd8dba29aa235c66908d50f5602883d486270c4c8a4430b863a0c2a2bac2c90ae917a60709236828700f40a145e18c9a4c7a2efc61916f1047e025811e8bab09244594595871a2f82281c64d148d13de3268b04896f0e3448443e5829a0f92254c0ff1689103e147840e88ff089c8ee447d81b6464a1cbc2cf072d0c1e0318306861b018c186430980c60c22235c64922b9114607091b0837f05ec0df444f93b21462209c3d12395100e32392ec87fb3fcc8d643e581fa049a1eac0e919e90eae35f872a8727136c07e814d224d0d366948e4908ae39021a3c7db22ae224a189c0150cea3d7436d91a91c96018c596430b84ee08a455242e180c63dfa16cc01505aa148a162c0151e990abe27c9000850f036c791410182ae03840808f6c84eb35246ae86f31aad08763b087fd019a004420141cd839a467c2f9820a842b05a40998063225e10cc2a286ff243e0f5417a411b81c203a46aa411786d64432064c41f084e3bd2063c27b04f23a3a042cd871afe09dc6cc40838c92091c155826680172dfc0f5864f13420b24124838d001620bc4598fe30f92211c428884302ae08d47a487ab113a0e1c5fe826d01fe44643a78769082a1d5c8e2844b07ca0ff476c8399227e2e3a005c00b16fe193c5c789a1227e0e3412482c903d6193c44f889d112e404482987bd1e923cb41338bfd1e1a0bc41c38423046a055c65d400b871a2dfc0f582db00162e747aa86590ce21a3c15f81fd08a1002e387838d04920b245bf81eb0d7e405457c800b01061b2c36e86db16d22e1c2f88b8b284e29fc127839f1f3a19b43ef87dd1fba216436184f70bc1020e16485af03f2418438186bd1e9212c4127878f14fe1b5436b8b8716d219e428185e68017405457c838d05922dfc0f586b10016418440f8a7e801700541c6824916fe07ac16d86b1058a1aa4005942717162e742f88b8720c21c1438190150cf217a42f38f4906f210bc10a914b070e3d8c16c839d02de034408b81b48017002c5928b7f05b61ac416286b50d5207e45c78083171a2e747aa9121203e2be410a944106920b641ce8a330236045c2b481b90b1a2dd2041c6bb0d620b143548705068628cc2b4883f16e9002e5bf864f20d22e3c00580819f86228c89f400b8896002ca0d8b8a80170924162838d070e2e3c0f5864f0c0618042f88b8722422be4799889f113a404482987bd1e5a2ff41368f0d238a0d1c005407f858e0d2486d4075807a43ba022c0150089011e00a8b2a808b3f3c38240438cf2448494391a90855010632b80ae806f0cec434833c803f005402a9008803b159c83a926c803709243a3824e8033005494283c2802b00540318019058a23f200cc0150616006c00f864b0b5e0abc01b8019003a24f446d824b00821c7c9f4889d073a22e478f8931069a409c388892b0d96104c4944041802a0c2c00e801b072222e200ec01b00820e4400e40418102006601b80150616006400d801f0c960abc474893304960e7c9f48391119900de2b188c700820d0c00a830b003e006c82e889d112e212c7a4804320fe011400e80371279007600f801b20ba225c7a48043113a212c020834301060abc00e80150616086c12786d1096e1bda022c01506160abc472824f125d010e00a830b00320abc474824f1265010600a8043008a40d200fc041003600540228047003e01d43ff88c306160e44496824f1f86228c38c801a80eb01d403f88c28103005c45f407f802a011402380630ba501d600f80152076006c1c88041002a0abc00e80830616086c03a887300fe02047d4824e810324b432b893080ff0054031808100fe020c042867d0cd20aac342862513c6275c959872c80eb45b400d4041802a0abc022804711c61ffc31382af1e4e23c200fc01b002a011402386410ffe165200dc01b136e0abc4768a15002a007c49b839f008201d41ca83ad1d4101d64db88cf055e23b400f89370082093c3ef8859142a005415589ff00ea276c06386e10db227c49288a08818f26dc50a82af11da233c15584a913fd01064db8043002a0e2c00f8045060a0dcc2ef401f8616005200dc9b7055e285400a806300fe010c022808305860e54182936907721ac48134019a076005613a844f062626dc1578043008a006c0208a29018e005400c88ed11ba2394322801f11d21b346f286c51d01031e02280470ba649242e84019803a020c157844f008228a410e80191de20a0474d4015889e0104514801b04ea005439680c7003e27ac2f889d6803f010400f844e818f25442f8894c8033010400c807f055e03546cd801d01060abc22780411452087400c807f01aa0c4c02180451b0235e46af827705d20b9c6c48d950776363a020c3ad089d006e227801500820e9c00d893080830054063846b13a2113c01b8bf70e6609d44aa801f8082011c86883930c4e18d423f859d08f9)) (q (ReplayFast.packedGroup 6 0x41ec4d548658a722192446c0f31119236e22484ab095a1b1416282bf078915e636d857891b3054c27985329077014c41d48d3885208e437991e8919f08e401d8157224523360ac815d02be36da3f8c15d1fdd127620f87f10939232e07e8902919319e494348c7811a4f5a2eec5af05921b4c94885dc918b07ac79b903321d9230e2a1870f1fd922fe200887d10423e0a233c80508cd22f671f845d1a4d22ee16482cb154522e61658a9c916f0e7c57648b381de024a458c05500ae0cda1f7c38d07dd213686d884d1e5922be13085c103bd22b60458091058522ae7068e13114f1a0470b400b957a002c52248a5807e00f401c8d2c87df0b247b5914b0fbe1f7438590110f7a0d0c1f748999c5e386c1738db890bf105c8ea485b876e06d2429c1b7284a0352424cdd505ce3ae2395ca31073e287a0efc1df14b51bd616881f68cef1e844184449895a12ac395422386e642da102c06306c61c120efc59303be0ecc51641df83be2b0c52c41df8ea2416c50d90a514aa08141888a570bee4e9c74d8859216a088c725889103be48e45138307071619da223c447089117762f8882e89d71b3c42b884b21c2177427586f4905319a47cc481d87d24074876480d9bfe115c69047ed9a3e115c6f047e39a56391422b8e4c8eeb0e7c2ba475f872228922f7c5ef13d91d762af811302651b5630e830705a2086a185c30b1ff11b2607e8b448d7f11bc1fa4699820a05d2330c5b70d821af230ec2cf060d003e1148aa50ebe032c006800f0ee9173606c8ff31421168e36d858b8d821c122bcc6bf208a45842f78703008f10d402344b1874a0f0200cc4b10b02151c933857917ba0e941c190690afa0e6499785a724f600622bcc3a50af1138e2b3843d09c515e65c38567028e10f41c18add03720b241c7816f09c7007494d86190fc512fe1c7816f003912c62c083b2891710ec42d856922f107c60f88f9e891308ec9824409a37e025c3ae40a7814e030a16ac21126c908661d781471e42086433c90e908120b54069939288cb0aac94444639d0239d42ed8e5a87af159c45b909b27b90eae07a84ae874f12b42d642ef8b9a429a169c57d173d019e07982c280cb019c032839b0652277c36083290b62405449d86d5203226d44ce82cb096600fc01d878f0f76204c169906309c10b4e01e803b06860dcc177891a859b044493d42698af616a2035c3690e1501a61a1870a80cf019c4d984991415019e1cd82d3140e264c505897100ce204c40b8fa5113a4cac96a89bf12b20b34357848a80cf12cc01f803b0b8e2ad427089bf0ac6149c2c585a680cb0e6c16982690c9a019c5038889109e206c03283ab1325019632682d3140e2224427881b100e211c4298039007e264c2b5846908c622ac30e806480cf09a41cd83a708ca1934444884f100e12c440d884710a600e401f83d708d2118c45584370c3a01944be86c913010196032806700d601a401f803b0912138c29986991052203c002849f0be217721ebc5630ad625f44c085390dba22642c484bf07ae168a232c64d1112213c40d8807108e214c1cd8039007e0eac2bc84391156217c2328563092216b42a18541115a1a544c745798c9a2224427881b0756259a258c039007e10ec2b48468875700fc01d856b15690e9e16983a7126a266401e803909ee2704509803d0b163d647d788eb109227f21d3c2d3007200f44cc84f71382284c2c583a721a109a61cd82d3075609a41948a1284d300fc01d864b1112213c40d85790cc209a42e387ed0a4e14e427084b1096622944d247ed8c9622242bd884710a6203440e87ed0e1520761cd88a7115e48fc38583691151203625285ac8fdb0de41bb87610b5909a6325888910a21eac46f87ed131e09a445e47ed915a1f0625287a30a86150434a46618c962224427881b0cc225142e38573129519863258889109e206c01f803b128a171c4a5858d0b4e149c27084b1107d171e2b388b68aff0dcc81b457991623d641c888d08ae300f401d838f27410eae1cd82d3140e192c44488510f56232c1698a07007200f4124839104d90b4e01c803d007e3d3c9ce89d5075625642bc82d31f26244c1c588cb1e5a193c42882491f150eae7a7939d13aa00ec2bf89bf0ae20acc48988cb27860a0c3f983aa8aff4e744ea8039007a13dc4c943ab85924f121cdc39b137a22cc4f787ed13e90e6e45989ef073626242b29069129d0e6e4c4839b121a1f044e585af116627bc45c894f0afe1984164803d007e00ec25a880d1032204c40e90110f1e1f0c2e382f105de0e2c37883ab13d11f0645989ef1172253c2bf839b121a0b2401e803b066a0e2c4c484b5101a1f0417848b9807200fc21d88b908d2200c40b88bb101a262245dc4b5131122e632a88c4873722cc4f7839b23fe253c01c803d1ea2272c27b8988916f12d440648b585e2415413648b3918a0e444628653007200f487e889f20a6092413648b18c9641748058888915700e401f929e9147159c25a880d1032201401c803f0ca243aa444c03d007e1722134c039007a09a243dc27b08f921e618c92f88f2f44dc17487970ed20f92150c2e50ed5005600a82a090eb005464a4871802a302241dc01516bd05f600a817c889300542244835802a29ba34ac0150d29207e00a94328fff00548af47fd802a4fc216ac01505a9) (ReplayFast.packedGroup 6 0x13c47724b37874a1ba44e8406980d2488214fc29f202d24562fb891495bf1b5c165887e94ab02cc56f46358dfe0f1206ec1bb14aa06f2007c0dd001d18b631686350d192cb6031830916571ac438246818d023c3a567c6a70d5e1c1218ace011c9e38547768ec9062a2b3a593c96b01b235d223cc51907ba11e2582ce331b7a0b9c70e42518862429a058c25101612bee36f8a4895c30b3c1844ad782b2049a568d29d0056489252cc68914b12b3e7008c691aad2b0e0dd81b7074a2632537ca6f03352ad64078f52955f0dcc3854aa589da106c2994a9d86ba4e6430e4a8d8592185a537cf7f27fd29ae11c912294c3036c17292f494b73c5c70184f31e150cee35586b50675296634580a694af04148d24a5582c60da408a480190021cca04ec09d0136219a524c0632299291e06d92fc945b0aac53f4a2995fa005c5d4444581ea1112223c307228e1aec223855e87ef0fdc5f24a2786ce0d940494a258b5e0b249488f2c943704cc37b41d983b20904908495d81b62572053c0f5014d285636f8f3c900320045c54a0d8a320f7463c8c8f1a9a3e9c8cf4a099faa2a6a45bc8b714e9281e6fe8e050bb637c2500c6530492185a4a6c94d1c56038c694494d81ce038469f4945929a25124eac43313a927fe28c8423082e338a4fec3a506ca0f124fbc6eb26c5154625a8550911f3c2c89e8e988c97223c3258b67113d1e8616487a0939f078c057498f99ca273a080cd5519de39346f08ec7020239da398c053131d09fe8f1827f237d1b8e37187308aa719148fd855293eb3b046ed82e71ce127c67f488ca93df35046368e0c93db180c1f649eb8efe1e043b7890b222e04e24f4c10512050ff607483fc842b480c10a492182aa248246cc41b11b115e632c857888cb1924232431380ae0c4a09dc14d02751afe21886be8f530ebc3d441cd845a073228dc6650a3527961ca8f7e8e3b4e1438e49df9d4e37cc18a8e9e93833c0c4e08ea88d33027c34c4235846a25ba496cf13224a3aca45eca99073e2c52317c92d13bd0d3645e834c8c4f350c22c845d1d750a7e313862f053d27468d4909d067122f64e888bc83fb09040fe49e38076419a37ac6430c92077a0fec6f503f927867288d2b08ba39124efcad11675237e1b983c68713237c5708aae810f0ca42c9905b0766021c1d6935f02ca0e224edc2310456396a2c5c58b07f1276621d801c93af05540a78db293ab10d423b49d188b2115469249cd830e0f0a4e5c0db236d25ae06d80e11a2924ae7538df31d0e24ac6e540c981923ee4048896a938b38dc6f683191c4927063408efa9233246475a49bf829e056c6fb49bd9c0a37cc3408dfe92333a1c2ed8eaa9223246448840f38e0a044417a404581e601124dbcd411aba1a046aa49af935e372a4d9c0ff241126be6f286811bc1269e7888eb10d023c6a4d2c3ad0789267e7588dcb09b63aa24cdcfbb02e9263e0778044818f2c7c0cb4085818e02144c78ea493333d7c716400f82a2003a222c0a5018502c622280b0932718a431c84748deb0c2437a8304931f0a04741498d821a4fd24b9c6cf0da21b3457d400f8632003a484c04d1211024606489731f710236219927e8117024404640878116021c2a2408d811a15124c5c16502290cbe0b5837a818f031c042430f84820cbc187910c93130eb40dc410390fa040a496c5ff0bee2cda492c9251259260e2178410909321247344981871e29824bec03b12ef05547dc4973884610747794971974a2f645e1496f82b6269a4b6c03b007e00e468c494f83ea0cbc4a7496b9e0a105c77c490980a22422496c92d1b5e05446db4967807600f401c8d16928b251411882391cf5258618a91a092bb027c97e49598b7640fa4aac0e9009a053c8ed900e928f01344a340c981d2070c3c187850e9a0f54064494b807e03a44a5491981ce2462488c911123124960aa8924827b053c09e81c0922303ac488495183ea00cc205494f8b7a1af24a6c225231223da4a5c41f1f71251e027804b1ac924f649e8e35046638624a2ce6304663b2a49ec2310472387a498c04d126124de0258d68926b3aac27390969267069470649318096358a490c8cd124124be04b91ac923b03a448e492d82ae05540a68de89167014c45947f58fea030a495c31d159d24a64948f15083a3c1a494c42708323c3a06fc9291256039406f8d0e9257349c06c8d709253038407480db1a21081636f8204924f053c2e6492582b6053c6d8492380a603b4049491d81b6369248cce291ade3612480c431120124563228c549227362c7168dcb050e3832480c0f5120118f6315863d08f5244606e8d70921f00a40a4490d82c60cb40a4430b829e0c2a484c04b1acd241e0b18906827703f409d467b809a19ea483c01f06be0522480c7f5023907260aa80fd039123f60288cda825b05540964115822a052247dc31d25f111e6314863908f10bde03182f70d7923de47b822b047208d474248f79d1208a474f48f183ae3dda476c32b276523ae3cc80c291d3059441a48e784724c8a10dc23d043523962ff8f6a8bab0b241c685d5273e1f22007c279001d238e47188e51ab211546a748e588ae116477f48e39df6355422e8f1091c3362c2418eaa91bf2abc24384811b4519b66b084831bbd097e600825f0cd920a612588289187150446148dd8976))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16dc3528c6b01ba01b4252805d12922b34010856b07d21c8c4ee40218046008400a85b70e8e265c2f9898680db037400a805900ae015428c86ad0c620a64667806d099e32e426a91030bdd01b64ff806d0a3200fc67c8c39021e338a06ecc6b00b2015c02a80bd0b7234046458ce1186e26b2024c6310c521a34024409195162a9a02ec05900aa00546358949159a015c2dc895b12a607e42949102809300dc05e851907ba264c02a806d00b2015c024803f054a01740be8455199e316461a814f012101760298059017a14641ee899319d6304422a8ca3128500de44a814101ba0a9414186290c621a3c07584350d861ab435c85b90b7a05a40b28c51006e30c402e4283817a18e431485b90b760a0c20682830b3e1ab405e80150a320f7435b888d09b630a40b4921d0a4a1a0c4384283886a1464141845d0756300a141cd0b02fb00542dc85b70c5e2ce41418b3e828318c4314868d054a02f428c83dd132605040be8d0a83f300542db85b9104907de22a84a082fb00542db85b912e2133c227856b0ace2cc20a0c0bd02f9037606e80bd0b5a07e425583a70cfa320c61586310b6e18a42de868f02824f6491881f681bb02f42d681f9094a21d415280dd257a31946098c29050e31220fcc519054a07e444642a5817a341214ccc6b002a016402a85b70b7226c44e989e705062b3202ec519007e31946858c8f141a017449c84230f261e220fbc5e5153a146401f83dd18ca32c46858fa700ba300430840eb81ee10d439640bd81d60a940fb82990b4216e42de818f0c762a741e08869017a31946418c2b02821a42152c19103ef03ac14c85a10b6e16f41528c831856050415f82a903ee306c359429988f2063c0c88299078d11e607586310c521a3c152c5a10b9503ae07584790c62005428c85b70c5216e43468d0b19e2300c22784570cf503ae0c78629032618c400a86b90b6e16f40759231061a1a344c286310c5203ac34683b90af6062488581b519260a92075c1930a320f742dc85bd19aa0f0c1e3857b22160e948c68ccf170603aa31dcc070c75172e28c83dd0b96223668584cf802a16dc2dc8995099d1ace28c803f18ca3dec4d446918a3200fc4d4467b8c5e2ce2267c0150b6e16e45c043b18722133a0fcc4d519f9043e26a867a81bb25fc28c40bd817a08e41168c7c817b32b41158c8c802b1ab4352870503f23d0c35686a502d609141d88c07017a10d407b8015008e20d428c83dd0b6e16e47d3898e817b3d0c28c83dd0762301c01f85b90b7a16ec29c8b91113602f41b1918d131a3dec632806d0d22032205ecf430a8203741d881f9017a1ab4352927b27b6043c022819a87630dcc3148f4303f209140b58519007e0f7431c8ad901ba1acc8c18993106a10d400a889b13fe007c7bd83b118c91ace06e81f9017a1eca1d8c06d076118ee28c85b7197e342c60188af18f103760fc83b91e861ab435285390a82166c39880dc854b18c431d910b054a2232075cc6501d630a20fcc0bd07860eb40fc4691829e30ea1d8cfb902aa053c60b40bd817a0eec62940bd8d5a1a9405e8705031a0a66603894e81d7146401f805d12ed02f63188f43017a167c83681f8817b0ec42d485930d5a1a9438286b3017a061c4a740bd87623d0c31886290d2214641ee899318ee255c35686a50e0a03ac54185410a8616e42dd85391722065c811837305320ddc79482c5124602f47a580fb11ca319428c81c524121dfc60c8c1f184631fc60248e58b6e23924abc5190b6e26444ab83e913a524e60aa815b183923be47789f312d224e24a7c51907ba16dc61943b19e8618c435683b103f10506605814119511ace35686b70d6616dc352824305f2253a4d4c05d1f7125fe26a84db184d03ae02e8c5901d631324a4c5190b6e25244bf83e9135130ae615851898ab16444c64c0f8af6442a54eca9d181e3172605c0510096302a627c4d50a69306e8878c1a953b057c0ae8c4e935b176c4d641f1953a0d7432b8063153a18748f883370dd207c2620c35d0c3930ce7d38ed703bd30be0a8815b1bd930b603186b1059e44e23f4c419080a1fa424f4c2b882e108466f4c2180660fd2206cf650819303611688fc86f70e941bd4bf58da22fd2604c427083e3c0a600c23104723a025ffced11bca0b9c74049859a1635344c24b2792d62c9c695481f857e015440f87fe97f712348824bf78836108477b4bf58d9a2c3a490c3a5036923362439104801f46a4007450b8a16410a007cd731c4637ac719800f1c5514fe0a383a50379055e49088cd1c62055c0ad8dba8a7b14fc29e8092860710941814bf1884a14ca559c583156513a6274932c97db07ac327826c8f3b1b4c3ce4beb84924b5a2bcc6710af119de33b8f7097c30aac2a94bc985ce3472516ca2d14892dfe360908293f72dfc58148e597c627ec5f18ae3152e1dd458945978cce17dc2cb447b894a196c23d45d591ca17fc1ce85d4864b0c945de4b558c920aac123826a95df2d5400b8aee96ef16bc5bb497192e22f2234ec1bd022a06ea34bc163227104be34d86970d3a04bc2aa4bd9a12e179a458c06b06d2408c1d285430a8222c43614bc396c62d4400b8af2974b1b0c82241038592040a5ced12115352dfe1278a868c9716bc32544bd8b6612f443f4b79887a3e244d54b5f8bfe20ba59dcee11bf2) (ReplayFast.packedGroup 6 0x15f45c78bab049619a42bd8b4b0c8e10ec25a8a17142601ac5f280dd0d9e456c62d81c50efe1e0c3b78283188605c40b981c685071b3c18884b50ac605bc0c5818503124f542588c2517f220844458343024a2d0407085010df6182c89142358af615f45a5864708762e3c25a856307ee2c5c11a83a904462d945328ae90cce12541248b7717a2010c5ee85b121e21e3211ac57d162e0b2c1fb857b1696191c21d8b8f096a285c509856314122a6c334824b046a2eac36b92b527ca456a11ac6dd10ca12445b28b771e7a2f420e9c2ef0cc103160e980c50ae62eea0e9c0c505060e942b9857b0ac62cd45ba92d5113a212c0e985910a7e21bc0a386eb1e7201ac05586bb09860d045de8299042e2ee20e9c5730af62cd45ba92d5113e21844e389c3062219142b18b9716ae0a9454381d322422ef411a8bb8854b1bf45294283818a19140afc5730ac62dd4581832503a6057c54341d38ae62dd42bd8b350ac60ea41118a5316ae2b2c8678bc50872225c5d98beb00862ee20afc775155e2b2a062c57b018a057c5a3865108762e2c0e98ba7157e2d820e9c3a507063ce425f8ae282bf1914062857b0ac60e94141815f164a1c5c44b8fa5054a4f2c16e8b2f10de051c37586bb0986084c1a0415f874a0c442b985630876057c25a83d714ee2a040b7806b1e7249ac15889b916a6074c890801885634b5444e8a81062205c40b982b082bf15cc2b1899d00d62e341848b6902be21bc0a38a91170d0c262738cb710590a0e2b1857b018a0e94322828314ea092c16e8b2f07063ce4558816f01b10b763228717112e3e944d58b1a854b16047b88b1a8507158c06282a505050ac64258823102e0f5c25a855b0a521b3c93e8aab17aa071c11c82dd0ed50a9696a88971e92227c4028a770b020e94540816f03720c449c485ab1efe12442e1920107ba292c7c281c50efe1e043f2890b20b2172c53683a122950a0e21d85630ae603141d2864514fe493412587170506227c44b816f10ce3e9479c869b196e3efa107cbe703f32d3c58d40e3931a0c22062c57b0ac603145c580e30752200458c8223146e2d1c5b08a5f15c609248678bc5113e2f2c96d804317ad038e4008b4716262a5c21d8651073e1dd41258ae3218a0e545eb88df054e1eb2062c57d0af6158c15880e30752083c3228bc71786125406281f9002e2afc54483df15f9031624a8667114610ec3228a0f14c60e44867824917ce23e400e889f268e21142c0816f02e205cc40288090b6616d40e381bb0e72100c21080c50ff20a9424743df8b020ab699793cb0281083e1d482230c8a22ec7c2871f113e225c1078b1b147610f4333824917d61b1c59e80431685083e322871f113a205c2e388971f4a227c40284b508761f6c954858102de05c40b985ab03761244062846107c60fa41ef820f0b62199486094371461083e21d88090c8a083c33388f9091e014420387f90e7216d41268866841f16f436d8b5c81c7083c12d8645178e2f0c2a988a3092a179449f8b1515024b540b88173113e20144308b670b861a1c0e38c6301c60ab499e45e58596005c1cf85bb8762298a2a9c5971531083e322825b041e29d458d8553049643348628b2f168616c45bc420f8876096c3228aaf117616ec24a85e515463e8453885750e422f9c00e864b04960e7444f858102de2c340dd93470b56083c84c8b0e8bcb12d42f2839f04961dd4385834324422b7436d87030d822ddc56a45e594da0e3c39088f9113e2a1440285e1151e1b0480c45bb94f22bcc3ba8ab68aa722dc53a857515610ac62bd85630b7617945e3843b0c8a2d445228667092a433c1c8889f157e154c4028861286e0ac420192d119f6318c21187f08bcb0ea4322856304462d440058a45157a010c12490c3120a2e1a2ddcaf914fe0b2c296c39f0762291228dcaf914fe09cc1cf824b218a0dcc81b82a70b7509ce57c8a7f0eea2af212cc583151101a6163806883a73fec44e884b102e227c43088970ca217dc6308caf21c24bc428d91f517be09640e9822b0a5a126c139907c8b9719a45f045bd9e7a2d6a2ddcb2514fe2be45c3843b0f5916e61d6869d0a56481c48789888b6f50ac7d884ad0956289a2cbca7f002e29c2295c0ab240d07e628d81f8802b0054616450b802a142a28cc0150d2d0bde00a82f68a27005457d44eb802a2962053c015014d133e00a8a4881e70054079448b802a44e223cc01511d50b3600a82cc864f0054193444f802a17f2056c01501590a2e00a828a85eb005417a440d802a474a204c01523010eae00a87988223005408843a7802a1af21b8c6530ca228ea185c36f06e21cba181c6cd0b2d0aa632d9160854b0f2c2034299a7223182143c017161d07ee1ff81fa82bf4f7444e884b113e21843228caf18c2146c5ef92f1009e08a424d815e850710ec32293dd091642f444f4235a7ba2274425889f10c2191433285f7195e318428d8bdf25e213ac295822b0e7907ee366817c82bf057c18141f98a262c3a0bec6652749040e2d885f70205050637393290fb2458a087c35d15c103765f29299171d008620f802081b30e3c54640bd81b21022048c14713ed01b6073830a80bb05540fd404981ce08d201bc58311b9008622b80e5238e2b4c2504015802a1ab435b8037009200842cf80908043016402a80bd0a32)) (q (ReplayFast.packedGroup 6 0xc82000ce2d029e3ac475685a90b0203a40b78207234200046a0854b053603a480091a10dae053c3da877f1fe2149c64e91a709fa2084165887c8537362c1888e2d029e3ab43da878501d216a4026813500a603b425f81b31d4e277c18e8e87047e1b941978eb5078601d417c8e5e800338b40a78eb1052e3ab43da878110721dfc3bd8e0d01d2468418882071a821e142d4804d0d3200046c5805301da12fc7db82250dca442c2c6859308960c942b642979c1a04147168eb10b3e3acc2a482971a8217a404c899a852f167c09a8ca10a2206e40db8b1f052e0a6c1d545119c5a3834758859f1d66144407a814f018600b404a91bb0efa3aaa288c4e718e227a2131c4311d62098c6a0846f0302383484b8eab083613cc29883390ad61594853927f26a6157c8448b9484c73ac40ae8c9d01c2113c0e18e0d0efe1e043c181a903063fc43b7890b104e362c75180970b9a478c8df8263016e19bc1238453212e3aac75a88d9234a1bbc083810922b5113e758815d01c2070c3c084df1d521d943bf876f0072440404c8dcb089e37cc0829001234a24d2227cca118aa04340b0851d0a22145c227451d821a05740e1877f1fe21e0c0d88ea7035e016c6c591ab1d0e243474f920f1d69137e21084d52369113e267813284bf068c1e14177a12e3aaa08cc2fd04bd032e0b584350196035c07080db09be1a146a08d8b04863a1c0c081870342069c72f8dcb1d4637cc75382e911f5032e21a8177194214746f981a3034a06847538eb31b1607143bf8ff102323a1c8d58281012e033c6a0848d01ea3aac00f8a95044a0c440654119921a0cb48988119089d14760b581770266053c6e5859f1d6646dc0e1899f0efe1dbc465851b89ce13e42098eaa8a033ad4116909711fa3aaa26fc0e901b63ab441d8d8a897f109420c841f1d5e3aac7548507212d12c606d848f835e362a23dc47b16d615ac5d8447b8ad23f4223ac22b045a3b42224c59b00d10fe62b5872085531f6c418881717260ba458542658a721b7480c86a70a421c2c1328693095612b416242658a721c2c12286dd20321a9c290806b06f201a439785ac82171294316857b0cb611d4085906f0b5a1f0403d8027004a0fe4360804103ea0dcc382826514320e442244265894a15ec2d687c10216196c34694110c5a11ec03d867508ea009c1fc8041004a07d41ca85a906e62b3c59681810abe1b04382820503c6160405982a7055241bc47784490ca609943d28f4913f6268c5a7897a88931b6446b420788b21d4a065cff10f36081c065427b84f630fa207cd83063235aa201c15b12b90fbe03485a6856308f415843df87be0e3c3af43df94a20e34564412981fa136c09443a18ca643f492182668683199448a4339965e164c3a883b3010e071a184c59321a10bbe41f8573098e1f3409993f682071b3408142b1a2921b5214fc6671f31054e0a980fd10da135c3b842858a6e14ec361428387220a12107c283041e08d42a0859b074a408c871829f031606ea14fc6df0e62103c81242838652158c10782350b3615ec2b9829f05620a0c1778b75164a29fc21d8669073e29141c8824f0b8a50dc3ef42ef8ac6083c11a857b0ae6166c14f82b10a720a7c141865d05960bbc1848a85073e0ec4526430985060c241ce839f116e088c536838f11f229e2184c6d70596149c1d892bf071e28ec95693dd113a205c43f8c5709bd0bbe1658a87073e0ec452942b195da2c0c21d853915fa1c541418a7105620e741118fa111f22bca158c66914620e4486785c5286e227a141c5430a720ea4141869c853f2c4c29c8543053e0e741cf869d05062a5a14fc2cb0762297a141c5411186034416242738d520ce201bc401006d083e10785430a82168434a420f916201a20afc66b22b501a611a83db0afa057c0348aaf07ed01a62be815f07ee15f40af8ae9046a15f40af8b8f0ae62efc25a8b170506282454d8a6500d20fbc5ee8bd10db63cf20afc2b115f208d414f815f0ac60b2c1078395280614b42a9420f8af62f0c59286510ac609cc55e9403071e062c47c820f16d10b76547923315250ac611a829f02be15f42bd8563178e2f0c21d865105620b741778063072a500c2a98a3104960e44867864b113e2c3482992db11822c3a177cbc70ca210ec5e184b511762a8c7d08721169e23e400e889f113a160457e816f100a43842d5820f161e124425585530bc215d4586839d0cae4efc5d242dd802e0ac62bd815f046a2f1c328829f178615cc2b182b128060e2c0c58395169e083c93542b1962a0b2c45e85ba853f15cc0af8299864a2dd2107c2bd075250ac2c881b922620a7a0afc2350ae615ec141820f0532057a141c3a9057a236c349420f846a15f42bd856306e2146c10784490b55083e1b88581041e0a0c3c342a58cde2dda14cc6530ca228d2141c3730e2108d60878b7d0af6071a0ebc5b10aad071e2c984990bf616ac26585b8821f15cc2be80c5177e15f408780c517c5043e062857d0af6158c5c784b5046a075c5d581c7021e2ba40358be501ba1b3c0818bdd1e422d941ff8036821f15f45d583a50af62d2c21d8b8f0ac60e54111810f01ba0484686855083af0e945a58b8f0b2214fc43781470dd63ce403580ab0d4e1aec261851d068205bc5f291c903ae4a2c94b41c78afa2a6c9c48ae90592) (ReplayFast.packedGroup 6 0x54408c8d6082a3054c09d805700aa103c6c1822b1ad605440bb81811aea35b45e689e882a7009403d82db02a607960fa8d7a82ef35d409d805700aa103c6b5896b0279054e09d80551ad60b9c1718d611b2e06340c18d7512d640046b6413b80aa35ac02c8da309e613e46d38dab0b3e054c02a8d6b00b2368c2798da709ce015c2078d830456054403c807d02761f542a286ed06b1054e02a8d6b00b2368c2798da709ce2a9c02a834300ae1b7c19e86a90e0904ee02c8da31b4a015c02a840f115235ac6c1822b02a20f546ba411fa7b6358208ccb070275045617483e4819f013c83c40cd85c20652065c319017b053c88340ab8fae0b6c1a9401182ba50b2000c01100023abc0ae8e2c800300440008df3194238b40ad81551d3e372c08680ab002238b40ad8e9f000237cc0aa8dcb021a052c0a488ed27023dfa055c50f0027141417a4011802200046f98ca101563abc0b28e2d002638340d28eb30b5206846c580db22761dfc3c08ff10eca068c75380bd022a03342468eab130646ec37483d9099e032c1e240cd819e46fc06682811a8200347438181030e0cb46e58ea3168a3a7a05ec0011be6004c70681a31c5a02ac75781a51d6606846c5913b0efe3fc48028eab091a46fc4e68d40802738b400880ab1d5e02f42cf8eb3002625746c58eb10a9205bc0008df3023e14e47b7814715de2d32009c0111d6202ac75780bd0b3e3acc2a4843502de00046f981651942327400981ad01e23a9c08c811f0a1e14e42828f6f028a051c37183c506861a1417a8919242e3a1c6e58b01176a2fd45b6831b0df21344884411f800237cc00880ab1d5e02f42cf8eb3023206b4078843502ca015408f8149005e00a43a792070bf60f143428919244e499a08fc0011be602ac75780bd02ca27f441d411982ca20ec4fe8a948027004475880ab1d5e02f42cf8eb30a9205bc71680011be6362c0dd809f227612343bf8eab0ef61e6c2868983152a05d42eb831106660cac0098e8711ee082a05ec0111c5a02ac7578eb1000237cc75685a901d21ed428487810f0a1fbc40780bd035e362c47091bb212e0f247548455023e107c1f684a10c063ad205ec0111c5a3ab43da877f1fe203a42d480011be6441424740ab9c5a00440008df30a4e169c25881c30f061f4c0558dcb18aa0c440d281b1035e38347538d8b18de0a04743832d1d3e210475a40ab8a4e004475880011be6135c71685a709623dcc07f8932802338b42bd80011be6328400881a1035a383475380ab1b9600ec0aa80ff017a0e2c0c98d4101c2026448b875325ea3dcc32a82db07020b241e2834302c6415c0f381e5023201440278eab1d0e4724898832d14ce14e431a8701091504660e187811f721ce420a83e307920fd475440bd800237cc00881ad078502ae0008df3002206b40c883c2802300046f980551b16036c0088e0d015605847bf82db017a3ab42ce85a1037608d4034872f06220cac1128b991d3d02f60c78d41000237cc7bf8191013e054c2cd8eb307fa121c0ad80bd02323a7a0a9c491000237cc02a8693046902ae6c580111c1a036c2bd8dcb122605540e1877f1fe244140558ead090e238475991c90b36299a055c0011be601542ce85a11d6601a4533848d028e05da008c0011be6062c12f40018002004475685a11d5e167475984f11c5a07bc0c2818f13dd00460088001031e35040088e2d01d2053c00081c30efe1e043b7890b02a6471c05c8ea90896472475582071d660abc0554207800206142cd8e0d14ae3aba0a9c001013202ae0c28e0c802338b407480010ac6053c64e8dcb01fa02ac6a081c31ee61dfc3c087851fe21dbc48587650fde203c4818b4107ca12cc18886d7058e0a243c787eb10e6204c0a98d8b00a601a429384dd083e115c4aa91c719b2403425080110c9227b49774153a3c628448df8097089a116c44380b68157372c07e8e2d01d200042b18c9d02a63abc2cd8eb3040e48dc97a877f20020abc8d08f731fe213d427d8eab058e10bc3c7881309ba255411283451d3e05ac49180aa840f081c00041539c5a00040a98207831238320a9c5271b9603f407490011ee6139c279817714cd02ae4668d8a80033ac471680ab0002167c1038eaf1d52164484b82631d56372c2798152800300042d64207807e02ac716814f009a3ac42cf8eaf09aa10841038d8b01b646dc0e187f11f72372c3c0878309e6089426f88271d56350429a8059085a03d40c08f671c1a3a7c1a591a0840f02ac2cf8eaf1c5a04d465081a901e2383422785311a82139c27980a3163e3aac0d9921b0cf2081c495829508f1081e0c6923c815738b40a7804d1d623acc2d385a9052e081c6c580ab1d5200fc14d8dcb02d2060441d8d41044a03847dc84231d690a6e0a78cd3025102ae28d80ab03df07144f88dca8157081c6c580ab029e05a40c0883b1a82089401c80e10bd21e140f78eab11fa3ad20f7c1ef240d081e0a78eb101b644ec3bf87811fe2242c1038d41012e478c8df91af0896123475491c91d55081e0a7913b0efe1dbc06d81811b9646dc436899f09f2481475540019c5a053c7588c9d1d5a16a407487b50efe1e043c2876f12161d940008e0d0352362c8f28d410302061c6e58ea3007603f451e91b707ca21b45a08b45133e0b7c27386d705121f1c1e1839d0a02))) (q (q (ReplayFast.packedGroup 6 0x1c444988471086227424890c3013609247cc866316ca07b45b0409b8876043a012c5af15622af421d85650c9a12d41f78581004a140c44985e300e20394423884f0a4e10942488fa510364aa4585815901324bdc3b4880f0eae02dc04d849f021f12141248f98813719f405d402595620fbc2c08abd096a19342b283e90876246c48f85af013620644198b0b09ba0564954812101fe149c214816f25ee1d8c3b6882b039e1184401884321da10dc33e92cd0a662a9427483cf03a21cdc04a810f004a02ea21bcab115c62af404d889f25aa0fac57441cf957a2ac404d883325522064585815925ee1db44158769101e1d941f484b50aca1374214891b123e073c3a486030c0e127c4d58bf0839f2ac424b8ab681372af4326856507d210ec808880521da1184875823301ca109c21b809b0bbe446c0e74437957a0fa4326880521d610ec2b2846101ca124480890ed07de246c48f85af108a19fc331848515c6127c7ec81ed10162ba448581591026205c7d2889d24da1c7c1308fde82b312d42b283e91616056426e43ef8c9a2af42b283e90876246c48f85af0fb60d1c47f8b93106620c43a182330852201440b88a108c243ac585849101ca05643a48793039e211433f866315c607b46998ae883db196434641cf839e177c0f6413b8aca169c2d48527092204ea1edc4b504920b2425b83870fbe1f8480887431e5a136c2aa43ab896616c436988be87431a848f74381a00e13720e3cb25038e126419c41c787022c9427380870cfa2df40e343938d82405484785a3203210ac84c837712a10e0659283db16410bee17d867109561a321b6c6930b5a0b0415f807a867b0e4412483a0866b083c2d485a7086a015416c424f867a2dd453e8af514822dd419a824f16e50cf65ba8335067a2df457a433587320ace5ba82b316e60cd457a8a41049f0e4487e88971e9217ec1278a7a866b2df45ba42b386da3d3c19a872916e22dac5b785ff05662ae4520838d1dcd0db65ba849916fa021c034433d96ea2ae45b9833d09ca290219ec39f0bf629ea078c591074a051c29f85a901e22c42199c16505450cae8cd90bb0d0d047e12580d8822304449a540238046047a05dc02301750ca60118448863b008c1f7421980460862062c02301890c6e01185b68617008c185428580460a1211ac0230469043e011810e80d3008c034420f8046083a075c02301d50c26011853c85f7008c5d242f980464f6216fc023088d0116011804485b3008c46142c580460b62151c0230c49011e01180468537008c3ff429780461ff214ac0230fcd0a2601187a884c7008c3b0425f80461d3a113c0230e81082e011872e840f008c38841ef8046130a0bac0230e1d024e01186e480fb008c1b6407b80461b8203cc0230d8901de01186c280b3008c7b34035804600d202bc0230125015601182c480a7053c0ae8e00804b050c0cb402380460ca41ed807700f600942fd82c2804b01f402b8077095e164c4d2857b0b4e01ec1d9832f072a0eb41e140238046015c012859f0b3a28644d1805312ca15ac2c880791375014e02b80250b0212944bd858d02e9009650c89a300b2014c02a802515e206dc4e4816f0ace2a044b2857b12f63c2c2468f188277193409d407980b2015452d402380f201dc01183990afa12e48348a1a80af089c105805703de014c0128059211a24740a781c10efe3fc43b7825f040e0e941d48941063205dc1dc800104f223d212fc31d054646aa113c97b03df0eb42cc830903dd082e029802500b201545948dfc840f3bac2418ee883df01e403e85930a8a16aa02bc053004a016402b8e9309063a520f2d19f0f2211fa0bbcec709063b0a0baca051432272426989a282a7066ca09819e82a30e54620414381ea030a050c0a102e904665108391154102fe08c80bf15c904ee25a843b2129046608c8ac70b1a4b0c41f8573284205ec55684c70b4e0e2c55d85a90aba19442b5927b07f2124421b819714aa227a08fc59316fa021c1f7411995ce04642fd8a6882332b9c08c849915662b0208ccae716fa164c1d68a9f073e3bba05fc863088102ee11a85a481630bec38c406d817e02c2013c65113b1004e08681492446004a012c02500da365a012cd75004a01ec01381e5004e01546b5814f00b2368c02b8d8300f201ec01e82270176367c08c93db1ac204543b4890107aa369208cc0571b06009c02a8d6b1a2a09843cb811e8177015c6c18227007a01546b5814f00b2368c02d8417017634544b5826111021d243cb845d121635846d49059030a35b205dc0bb1ac2009c9ed40bb80ae360c113803d00aa35ac0a780591b4601e403b807b00fa04543b487f507aa112c08c8da4804f01646d180551ad601e403b807b00fa009c6b080bb12d62474480813b0fe9046623881188277112c2388d9f02330e4c6d440bb85b601546b580271ac20f943b4803b029e01646d180571b0630346d6402785b601546b5814f0232364402c8da300ae360c013807d05fa35ec09d81511a2a098439281430f2a105c3aa8d9f23a202ea0a8c13b00ae360c08c8d9105fa35ec113803d00aa35ac0a780591b46009c02d8f251b4a1afc42f8d9e827725ac0738181000204646c883b927a101b66ba81191b22015c6c180551ad60ed41dd8d9d00da000208cc05700aa35ac207813b02a6) (ReplayFast.packedGroup 6 0x10b4208913b1db61dfc7f882d5131616847719209001a067c8d580f51d1a084447442d5863a169c11a813f05aa082a16bce3b04f6374c00f8ee51c2203fc152828b1ee606642d0935b032a15ec84b910b1dba12346cb42a5803e3b9476f85ab0902121c76e8d9705fe2a540d690e28517330407380e101b63a8c6a58d9722162c7c2368473051509ee086801f1efe09ec18e8281803e3b940a383b321ba16aca1085a7046a49ac25684ab120e4daa13dcf7f02c2007c7728cc104f63b74240848d1dbe365c0d6883b07820d7c009427b8a1a0bfc8dd8a9507b2144a122c5db1601079684b935a82b310bc37f851906620c9a00fc5911c76007c76e8159034a06c47088ed303ca06bc6cb824502aa374c4c68f7f06c60bfa122cc6f05023a341968a9483cb38ec2c88159034a38440d88ed3054a3b840ae81c30efe3fc40d78d97013e31bc43d91ab04e23a8c7468245065a45c4486415983620f0200fc1e51d6e007c0ac8dd31c76055415281c30f06233c77341e5803e069470881591ba638ec0aa803b02ca164415281c30efe1e147f8859f1dbe3b9c8d383d5181a08dc6cb82251d1a3a8c459828f065a48520acc1a51c2205942c88cc1021a06c44c681af1da60c446cb8159121a3dfc10a8e8d05b60bf476d82811cce3b9c2e081e482b3027c71d8eb702b6257461f827b09060a047518edf02b23a3200fc5911c760a94770815d003e06c44c681a5035e3b4c1888e110386365c3c18c6f0fa60a04746832d1d6e2104773401f9dc2106c71d8051054a374c16b81a51c2203fc0d88f7326b638ec1528ee102ba069470881c30efe3fc476981af1b2e469c43d8edf003e3a8a16bcdd3007638ec770815d053e3ee2152c0db035e365a0f6c2350b4d028e06d8d972216036c6cb80a301ce3a8c0748edf01ae3304236847303d90a7e75b82391dcd09de20d84211dba0f4476d41f386de07cc183426d84da093c2b58bb684db15942b48b84849b485c969898c841b08147bf41ed851603520f4c6db0dce15120e8c3110279073e06d8bfa803f091421880f7003d05f622b849c82b308f4151410f8dd20b5c1d340bb8b460dcc1c940b58d9a191c2fb817d24e24b42011c499004501c6012857b00e20884a08857b094a16b4946941b163e042c03b81652892061c42d4071821e00940388ae320d228ac12486430b5e1e1c57485670e3e225c55b809b887a0a7a038c10f096a16fc2d782c900e2297c5e98a030c9e0e3412480b517c6159c38f8735161228cc1d88061113e22741f382390f1e414c3de86f1062e2ff44f182f080e3009483480250c860b24087878700e229942b3871f112e3e947a4809b02de02ec5268591039e15d450f83a91e7206ec0ac8a30839f16441ce8f39037628c4395815981a2005c19a8a6281774cac51f40718af6190c16484b5089616bc12480bb1f4a3d243c7914b070e0e740b78071039e2eac2ee86d702b22f7458b854d10522e720e7c5911e724cbc0dc83f7264a169a0acc9ab16c901c632182c90ace1c7c39a8a3300e2227c2f88317127e27e482991210b1e23ca05dc24903d6190c16488470f4a1eec82f8889105e2ff41788a170c02180c0928158816b41a4012409ba59e0072038c6430e3e22743de889f20a6404416481eb04921cd451983b116be2ff417886010c0607a2030c2c9071e417a012c061004a16fc2d7800b096a01c44b1895f1476193c0f582c9071a092405d809b1e6e2ff4136823702b202d405c81250eaa0bc425b879f0f7e1eec0b890111e921e3c2e4914b07c21cec3a5831f04ee074204dc38d059207ac32784b50f4e414c42187bd17d2227c2e482f105d6136c37890c301362d220acc249071a0b240f5864f096a1d343aa8159039e09b43d387a50f7a2fa47a482eb22961bc40f4c31713c507462ec820c839f02d405c415984920e3416481eb0c9e12dc45a8173017102ee25a86050852108c2fa860116920e045a18b470ace15e45a540b5871a026421f83da80e316fc00584b500c2009421d864d07d2159403881eb178a1de427b8b93103a213c01c80b50b02149c403881b08c2056405d8491211502ee3c38a170592289442684ef11a501c62df800b0aca0fa4326843b00c2009446888d501761e1c0388a64817701842df800b0aca02ec7a78a62817719342ff85f3002e297c52e8a310ce244840f68a1f147e124412582a480e31c7c013889f113a4044402881721da11a4900815903d2026421380e51ff90186038802500c2211c4178a3a80c301c40128061017610f458d40bb964a12d432185af01762d248a78aed059220a43c78a750d9a44845a140bb964a3d3c0e74071821e159421d80710922018433e84b50bc6149c1a3858101750186030810f8b7e002a030c061021e00940e7cb4b0ace1cd451d410f87d62d1a04dcf4f169501860128893109e206c28188470aca12d40ac8843113a0d1c2f1843b00e2124421285270b02039401c864d0b5e018408790c32116285c04d8fd8821f224c427881b0a06211c7d292a90aca12d40ac85e3087601c421280e500723f7c3aa88d50e9901860128893109e206c58581230a06211c7d292a901320fa42b284b5068e178c21d8071084a039401c864d0b5e01840878fdf0eaa1d64408849f090a12047cc878b049a1cea087c5af087619341a380250aca)) (q (ReplayFast.packedGroup 6 0x3f415040a99cc2276c75c40a380a2013c749409393b611d474440478d522caa01dc2c1057e011c01d407d829a04a203dc61f025d005635a801480eb042ca244065881e3642023c047057e0b04032807b00d2024a032c379057e082a024cbd100e22efa023c369057e0b0401dc07b0e1500c60188715071e0462018ca2f071a2a8200fc2a30e15004e3508272801305a491a40058dba14e438340038012004c77080051bf2000c6e980fd029a00ec65e801f006213340238edd083601243b38773104e484c56b83570a660b1c320914f069608cc81840498006374c0028df9029a1e0c0e18e3a808f007c001801300624d6c7708dd309ae3b8c2bd91c8806300146fc8003222a374a00fce3b003e00146fc8003236e374a00fc0131dc200146fc84f31dba139c00181e4802700146fc80031ba603f40a68cbd1c76028c0098f7303861dfc3c0876f0eca21b45a083e509660b1c1a291730f760bac1198ee6802738ec05180051bf2000c6e980fd029a004c00f8edf0b3e16847728ee3038648243bf8edb0ede21b427384f908263b7200fc4271dcd004e71d80a3000a37e40018dd3029a00ec31f4007805204ca001c003000a37e471d814f009a001c77080131c22028c80091a10386139c27983110f021e0c3c28edd0652242c3f788271dc616b484b842d1db6108426a8c4f08a246541a58d4b044a3adc07a80588027061471d80a3000e3b8400180051bf2053c65e8ee30b5a06a46cb81c30efe1e043fb8ff10ede242c0c08d4b23c6249c04b91bf0896117422f84530cde02dc76d8247086247241fa878d1dba0f2413b84f3234a04f42038109020e4302003c0071c2238ec0b480030b3e3b7c0098edb009210cc05180051bf240042738545029e070c3c2804d19823b9c21380751cce011c2c58acf0062007c09940498866028c0028df92002139c2a286ed029e01340f486ff1dce019414f90ba803f10cc0b4854500c6330407940139c76028c0028df90026139c8008e11000f060400340138006167c76f859b1dc6115420f8e3b014600146fc814f038625543c087850fde203c02481f71dba0f2c1f686031dcd001e001859f1dbe166c7718e3b0146352c0cd80051bf2053c0e18781121647940d48d968007001c00184e71dca00146fc84f91dba007c71d814f0146070c3c2804d00263ee4024c169000a37e40268cc102563b9c11c80751d6e399c023c40d225d007e01f80391db6352c209818f0b51004e7738423084e3b6c2098ede800700146fc8e3b029e028c0e187830fa61e04485877f0ede001c0b48cc1200204f44818e1101f6000c006818503023b8c2d48d4b235e10d44f58edb08964aac099825124aa0b6c00982150a8a3adc14f86ed06b5004e22591c91dba4d3c7a892ab00661e0c00285250dce09b400991231dcd004e18882250406087c7464007800a37e471d8b3b063a028c0e8400581d200144c6810d000e0a047bf40058012374c71d80071dc20574002819f0026365c89d875b1ee5004e71d80051ba6002479181a11c2100260518e3a800f00140748e3b000e26344c58dd301523842003c16501d2001c2a2800702ca03a400f842f086a3b7c1269418800f15040748e3b1982001c196807d0e020d8c7468ee701ae05647bf804f045a3b746e9841d12f9001e36f86ed0622001471d8eb702b60124751800700c61b047bf8dd3014604b47b9905101fe0c3c0d18e10800f38ec00f8ee5008e1cc40228edf1b2e352c04b83fc800b00147708e3b0146004c54a82ff085e0594773820504f63dfc6e9803b02aa070c3c0878312161d9410683d11db6136c2118ee31f72033c2d080070012016c7468edf238e049c1968d4b20a208ec491420d81d246ea009ce3b01460014770816501d2067c00f8edd00a2083476f85a9083209344c681490026374c01881c3201a00ec3bf878508963ee43fb880f2556127c76d83cb043a1012126cedd0832014471d80a302ca03a40cf828b246a3b6c773803f079609ec7dc815b02aa3adc6e9832d021a0b84746824d0af6063c89785db1a96174c3f484570c5d09ee11c822d04f50a2e71d80a31c7608147bf8dd302aa070c1458782841b38ec05180051dc2059407485a1243a3b9c20e82a502aa004c1068dd2854b001477080e91c76070c3c182a5131a262c0cc42a582ca03a490e828b9dce08147bf8dd30076233c067827b9d6e0cb4746400581d2067c71d801f1dca149c0ae85ab063a169c11a828b095a12ac16a813f0386104402b87851dba089420d84ed000908762fc8ee6814703840518d4a81d338ec0748dd302aa007c10e85ab0a1a3b7476f84e70832067c71d87b5201a1dfc22587f723be470c76d83c9255503a610e8edf003e16ac2868edd08320144282850f1c7603a42d48cc1021a0bd47bf818f028e3adc17b8d4b0026399c01c8d36843b007c10e81470639087671d828b0b423b8c2868edd09ce051c10e801382ca38ec660815b02aa3adc0098dd2843b067c71d801f1dca070c3bf8785107a16142a48e110342365c10e841d1dcd067e00f8ee504f6067c15282d70a1a168476e848d1b2e06840cc42d79c760a94145827b033e139c00f8ee1063a169c11a86eb0f4612ac8ac8edb26b610843f8419f9c7609ec6e98155003e3b9416b81a303423b4c6cb80db090e123476f8edd212e) (ReplayFast.packedGroup 6 0x154c1768801064e0a0c1a08b1484e709cc5c342ed92d20a0e1418326840708ac5cc41f7871a0c7a0a8d013212e42620a5c58d1162067c2d494190056481c42e413380761b047e08f3d0d2610cc38284ad00a901ae29c806b04050316058802314c502c601180c5117a19241708a99162a0e4416580b0822719f471b8d911a9207144df896b012e09843c08a471cca242c12080b90586125407b8ec6821f0edc00040c580460dbc15582e1018a0de40a840c586de008c1708391017e15bc44f886108ca0aac33486490d0e109c8298b5501ca02cc44e87bd067a079c12380d902de0b245078a0b074a0c4433e8f3906c603140cb812105da0d0c7be814b171a3dfc099933307420cec089810f17b5031610a80c5000206e40b281f686f3078c19e436f80462a621b1c02317510d7e233889e86af0e54001434b8b263e8c2cc80870b2607b21a3c03b23790d169c48b0305964eac0b9427785aa09dc15940f581ea10d402a42f996462ccc2b5824e85470be437b425f82d20a8a0cfc58d04bd038e071819e8527038c14940f381c603ca19ac0e317dd0126071804884db038c136403181c600c2198c0e307bd037607180dc865b038c504432781c60fda18fc0e313010c5e0718a22861f038c3c342ff81c6285a17ec0e317a10bd60718a1285d7038c5c742e781c62c5a170c0e317c90b5e0718a9a85ab038c5d542d381c62f72159c0e316c90aa60718b4a854b038c5f1429f81c629920b9c0e3177d05c60718ae8811f08fc197408185160b241c784b3053e1b3c00b8171011e0aa4040838482e318643109378811f0e740b884e7011d05c6152829f0d9e0a2c164838f096605c430a887f113a1c6c2b3832482e30a9414f80170a521b3c145838f096644fc9bc889f113a18842d985b520a6205c3de8823109603642b88bd5110649f41a8834f064a159c0b881730e3a432439c82e708461d245fe827a854b0a7c29486cf051612cc27382a5053e005c154c65304f50a969bc808719f50a7e011828b05920e3c273829f162a1b5c192926b06010a7e58a828b05920e3c25984e70dae023c1ce83a910d602c454c408f8e26163414a8573107e4b140bd802f018e1a9c35781b9037609340a4851901a216ac047942b095d0a2e05f828780462a8c00b8abc8503169c15185a884f7008c518427781c62a6c58b84a317b907be1d78523042607bc0bc80d31e8909ce1438bda84a301c456a424d82ca122a11dcbeb112d08d67668ec708b23522116cecf1c1e1524766415f8b621b340af4229979234c210fc6271d8a3af2036c17901a601b210ec2490592452c1c3839d2619031e0dc81bb1efe031a084c119021100de3698036842b166c11a420d86ba0b3c37483a3259107de456854483bf09044e841d9842e0a5200cc01915110676120826f00ce13ac204868b08de07620aac15514e504ee123925f0981038e0ce84c909724e74005839901c6112c09d82490e4e15f40fb8bb317122b54164838d258205bc0cd819922163dfc490419d899212e49ce800b02760e640ce80e31456077c10282c90b5e4b3442388770b12293436790f6833b12e426480e307d60e649ce8ae314be0e3412482c9171607845e58bd30aee1de442388511e921eac3e1838717da067417841f780e207dc565420583be01c452940e3840a0834834821507323d440718aa8842b04ec2c391ff072e2bac00b81c6841b41a4102939d167908162648399287604ec83484b914762d1c2ea8ab082770e647a7857d041a04ec1028a42841b0e642be8f4f041904ee1cc857d23e60b247a7943b0e661c9c7a890690276077c5d782490fe610ec2b292c1197a38e40b781c503361dfc059910b1fe211ac23e8d9282770e642be91f328761c9c7a890691e9e0fa410a8a4f0aca04ec2c088ff0552149c76a9353025d08561f483990afa47cc16482490fe62314a00884c841b41a451c82058fe6000a071c1f703bd005600a80e2840714e418e41f7871a000a0f8c53901fd07a603485ac83cb08dc1148e9a821b043438541e1977601c45e540c38ad615a4127409381260614142859b1585024e0b4807708660afc15182bd007605642d485930186024c0c08183255e06ac0f888e3178d074619282b2833f0fdc2b4856b0565030e0d88f7f27023152049c2bf02d20a8c2d485930b1a0b0403b843302b220d49de8415057a00ec0da83b707720e940cd80c3005600a410d8133281e018c9c3923101262f1c0cf839b04da3944701891d23a9067e447870d08c611ec22a85c11e2905669478fb2829b00ec1e2412f846a16b2093c02516790436093810c8253013449b4127895a12ac02a407980f2158c5cf812715b62e3a093c563025a01e408581c70ad2093c567883e80f300ec2b18adb173e042c09785a70b5212b403c8127025104b61bb812c825f158c5cf810b0b1a2b6c094c129266e2d2a096c37904160db2094c5650ad62efa093c5430c6e507408c85410ab21aec56782430d0a078414a411985a6083c2cd8faf0b42158c293810b04ca04642b98bbf171e2d2c5d584b51f7e23fc4188bd1104648cc5b2879d17b90466107859b1f5e09945d585731a1a2efa086c5ad021322c403441078012103410a40ff8b2207b207dc5a1046903ce86e8a15009103a65fb8efd082e3c22030c5af059212cc3c78060819f)))) (q (q (q (ReplayFast.packedGroup 6 0x24748d08e1303de19f403782db1c2a2b44225814480fb30549ac8c4a80df247491991a10912080c705405f876e0ee40fe9231012600ac3d1929c808f0024617800d077237b400883a900be011c0c08e07020a00241dc803d20ee4702023c009076e011c001405f801a00241db800303de2c7c04980479b7e03f4150803d84723952008c31111e22712006c009076e000c0068e2105c60ee4008861d060e0b44a0a8e25007a27140d181ad1c0e011c6958b2704c24c3c392404780220ee41db9147001a0c1430e830705a2505401e89c503622eb472a898d1c4a0eb402382bf03da143472391870bb609ca023c01107720edc00683050c3a0c1c1689415007a27141d4898d103e019a01ec011001a0edc00183b90c3a0c1c1828e2104f6098469581811c0e063c72882df02620b44a0a8e25228e002411882e3075a39545d6803d06a60d546179077035a06c400a80930a1a0ea472980671c8e461c2a48244807b1f3c3e8879b0f26073458a401180120edc001800d1c420b8c1d68a2b002200241db8003001a388417183ad02e100461db83910005003600483b7000600341718011008e0e94118815b03821e0c3e9828706b5004602383a5001a00241db83b9060e0c141689415002200f420a813100ed00461db83a507720c1c16894150d6a451c031804700120034118800305c6056c037805f03821dfc3c087831fe21e4c00887d306a60d6c01e807d0112467c05b8605034606c42458e171e3a36b404f83fd039e3c5478780fb0a1a4992044cd3b00ce3a6c21384231d2a0224748407d835a01f405bc319233e1814702407d963e34ea01ec15b03821e14118803d1f720cfc027805b035a37c2037c3b707724dda02fc29100b6011c004800d046200f40ad83b707720c147dc8415026205d2023c0470522069c06b83a5035a06cc02f821b0056214a02fc047035a069c0708009001a0edc00182e300be35746908d3b1a460c6403e405f99ae011e06d83a500120edc001800d05c60ee4593891d182a0ea46d680b71b06011c6b5806510f201bc6b08777030202f46b64047982a0ea405b83b70346011c02f40b784de08f40ee840900cd011e0b0804680bf06c46d581a31ada0ea41378c15076e000c02f8047031e1d746d485490661017e1db83b925c2451c1828bad002a0eb4153818f0b4e017c049921705d901f6065806f0eed011e18f819909d603ea008c79312160b8c1308f61016d00361d280471cb600244ed815b076e000c1dc800d1bde0c6401882db060a00441a98181034e1f4c4b58ff8801b00240ad83b70006068c0d681b11c1200346bd8ac31cfe25742468e750a1a0c72023c3b7051a0ee41588003075a0c3a008c15b13b637bc7048e5b06322f34065400d9c1235ec5308dc480130ee471b80111a9200240d381ab0346364476789bf1bee036c0e0877f0f021dbc3b2800d1d86011c46581811ba1011e273818103123744766807d01fd003606d81c10efe1dbc24684f9148e00344814009874a0ee471b8e0f001237dc0d681b11b223b3c06d804701de2f0488240ef891a2a547614047877200246fb81b1074a0c72004c3b91c1e011c1d28e37076e000c1ce82a7026a01340a780ef0366364406d8c6f12ba07048d0866f0efe1e143b789e909ce1b5c165837f0f620ca4100819900123b2484f919501ff425c75f40098b3e0024763894b1d7d03be1dc813500224ffc6a44011877238dc07080b3076e000c1d48011038a3b1c3bf87811fe2242c08a82611cca090410a80ef076e000c1dc867d0412044a077c3b91c6e004476381c50efe3fc410a878112161dbc1d4813901de0b046c8892f237e07cc76781770a0e03fa10ac1ad036236444978ece827338dc07080b31bee04e4006810501fa02e47078dd1030a08d209ccdf71c6e26fc76380e1016604e427381f31b22069c0d980d51c1e3b3c04a8753055e008422591c91d8507ce76380b3012e46fc010909702ed00461dc83a507520edc0018e3701c207143c0890b022a098473291491d12013c120878300723b4423a80111d92097c1998dd11bee03f41c692f2808f0ee471b83a9076e000c01d8047038a38dc6a480e10efe1e047f8890b022a098446388ad1cca090400f88b31d8e36448f1892f046a085476741159fbe02dc7078097034e3642023c03b077238dc1d283a9076e000c0f78e65007a0b3c112823d008e1c2c5678ed11d1207cc0278539107e0cc408a8dd10302063c4c6822d137e167c85d8ec6822b07143c0876505d23dd408a8e0f034637da167c3a90076019a0f7c24100cd02461678091028e1bac29181ef047e0d840de85250a3e034441a40219a92008475f439b85fa0a7c0f581708733027405c43978cae19c43748b3717b217421c9c5af1e6e1eac34f43578c8a192414f433d83d60cf20e1c27520ee00e47f0415d85a60b9c3e582d6828b05740e18ab50f0905069198bda81a72e341708a630ca609241c890fd112e3d241ab80bf229603641ce816f16c605040dd81b91efe034a0a0c2e10b0216345448bbc81a72d8c44b8fa5113e0b845318653070a2ef42b384b51e8e4d1c9358bdb0682034c0a28140870b15cc96292bc86af0b84531839106ad0e06259936e86f315cc0df858d018d0dbe1c88a0080d31e8c03487b2868316440dc431f832a11c40cc42ed84e6) (ReplayFast.packedGroup 6 0x2d7400a813f05f5017e1a581c700be2c6c164833906962d2429486cf00ca160c1bc8b3480cb0aa41d5830116862cd40ec93648043011c01e800906960e2c01d82a70b020084293859f00ca01bc0e3833914762c6c164824909661b3c1d58393168648cc59e406f857a0e2c004834b007a011c2c080210a4e167c03782d505660b5c175829f08720b24337813b07560bf491982d280df0e2c004834b008e1604039806f0b1a2d5a037c2bd00120d2c0378a1f049601f2037c2bd071600241a58047007a160401085270b3e01cc037808114fe0b245e283ab05b90206123807d8cde00ec1c58009069600f402385810042149c2cf806506e201cc03786cf0b3600c41dd82c900fa1634127407d8ad612cc1fc852f070222746558c5f19d23114411849712c213fa037c58d172d01961b18b8d16922d8c1708a63178a0b245e783ab02810086023800906960e541dd838b00760afc03281e90b5a158c2b9802100fa2ef2010c00900ca16b40c8819303d200f4018839507760af4160867d00de06bc06a8337005a02548cb91a924660fec18a8bff02021bcc010406f80ca01ba03ec58100fa0dc403981f9038d01f616a80dd0566012401b839705a501ce7fb8be716d101be0f48009006206d409f8077082a0eec2d6819102ae064c023803d0cfa09d406f907700b6070c0e5834f0efe36447f881f280cf294c0b98b35172e43fc1b88b5717720b24124843902bd01961dd800900ca167425582bf04161a24345804700620d2c1ca82bd007616340338f7f027e065c02f80a7253a1aac016802b0816086c2f38d0719ce09b2033c009057a00ec16081b5221603540568275005a0cec1fa805f1a0e117466e40658b3a12ac15f820b0d121a2c023803100120d2c1ca83bb057a00ec1608065036a442c06a80ad005a0cec1fa805f117a330c5f9845d199901962c6859d06963dfc09f8197117a029c19382f91999011e0188009103e0d0201ec03100120e5401d828b1e720e5401d800906960e2c15e8047007a2b2c5628ab111f22ada01ec395007a0a2a023c39500120d2c0b8403d8ae6052a018c3bb03060afc0c583950062011c142816f00120d2c1c582bd007600f4219934f011a0fd40168033244a094c8f386a3074210242d4858100be0194196817b09b20a62032c03b072a00240c5818300620eec15f8047007a4d3c21983f5006648948f383a1057a24948e482c1005a0354484818712ce023412986a30812086c14580df113221240548fb9217610744fa403d8776060c15f818b072a00c4023818700120d2c15e803b058205e406a81bd0b3e00f44718b48807b00240de859f01be25b44928285069600ec01e91a9244a0cdc4a38033051646ec02f834d043e0d3c064405f838e0ce404082a8808f05940d28280807b25b433e81bd124a167c06f803d069a24f472189311fb6393201ec0df124a19f40e08785101e04044718c09094100c61dd82bf0b4e16b410581a502d900960ac910b26ba066a00ac2bd00121eba008c5a9088a054a006cb97004a2e6a004c3a5002200341db83b9008e05940048015007a0522004c05f002200341208047066606c40d68009076e000c286838900ca00c418b834903ed01960048011034606b40d8800d0482011c199850d07120194282850f076e0ea417b8195053607ba032cc1518ce100c625405f87720edc00881a3008e003412083a90076019c0ca80cd131a143c3824047802206c418e403d805e4892008c009002200f46f8822b009e37b40238d2101c200e4617800d04820edc00181c11fc21e043c1841512161d941d2805f1ad6025c52391e30926112c6ff8e0514d6108c6fe91131bf5017e0d388b30366379c2548db302d20c7201ec3a9007a0032008c3a9001a004401ec3a5229100460048011045608e474d401180220ea40238009185e003412083b7000600f416180d701ee017c91b87830fa6019202fc04d185e0c4418c91491a763a5401c90bb1d3500f6008804d0752011c0048c2f001a09041db8003058200f41888319229234ec01c80e1246e3f843c084150eca015c3648dc702d23a5c2148e9a807b00440238009185e00f4593860f076e017c001403d80120edc00181a7007a01961a9805f85b600c61d28030807b1f3c3e9876f0f0602f47b68d2280230ea40238009185e00341db80030772004402f81a71c0e041401e83a5026e00c4055877680bf002401e8d2b00722c9c02f804d00120edc00180cf1b7e39547268d2b1aea025c5938039001a00241dc842711ce3df4039875520ee0b6c8f191c7012648942258e45115a308202fc04d001a090400483b700060ee407b82c31caa08e40678dbf0126393c83b84291ef9011e1d48047001a00241db8003077207bc58f805f00de0c448a4806500fa32440ce407d81b60c4403e8319246e1e043b286c91b8e024c0f4407d80b630bc6f8822b1bfe48cc2df867d0396252c3c18dfb0ff63814213860d1ef2281a037c00d03de2c7c02f804700120edc001806f1ad630f406d819d246612246f8822b17320b6c1728ad11b66024c3d1406f801a07bc023800900be01bc052818100fa067408e86a3270d01f66179233091224740268155246e04f46b08dc71bc21dfc3c284e70456476c8fb8dd9110a19b2037c1ef00fa067448e91a100de05540498db480df)) (q (ReplayFast.packedGroup 6 0x27049a792ab0066012c31581f5015d012e8538958807f266422e8455136e03b46d2803f19e6146416689bd139604c201fc4551b4a012c01f899907c6136c4d78c55022226f467680d9193500c61b983bb006104ce4e084770182269c01f899902d609a4093812b0a8a1054000807d01ce014409983c3036226f40a78fb903ca08bc11b920d1d0104ce00080e7031a061c09889b31155049e2a08054821b3c046ad84571e2503be0cb80fb264a00a40998143010102960e980a481b3053c99d40bb87ae267203dca7f04b22a12010c6790041007621e86450ace4d8400e889f02de00eca1b401f80460cd400f802305ce0b2c015817305d60c9c03a84b500d6009416a804901760b4c860883113560aca00fc04f004600ac00f80d905d601d407782eb05ae092c01581730c8e05bc7ca807b07060c3a06cc023003e0b5c12582d501b205bc9c4817105d60b241d2802b02e6013c03a92a9258220c41c588171096438c170939b0ab5036601182d5003e013c16b824b005605cc21d8647271205c416480d906d20bac02485a305a616c4999878c81b30b240158173097610ec17a82ff0c8e0b84367915b016b16d42d993b9188d00ee2da85b3188a4f2462f401f8046013c06c803b05aa0acc086801f041a0b8405a82d281b30ebc011804f003e0b8406c816f1e720b54159810d016a448416940d9805605cc06c92a905d504361ff84011e420b4a06cc8371f8605c414f830f2161013e02780230551013e011804f01b20b2409340d981b204345e3412780562cd458d8127266e071a093c38f001a28ec1b882490762433c1ce889f113a01bc9a387bd06862d0c86d80ab1679036607f8079004a083c017813514760e741d8404f804600ac59a804f00d60ce425d802515620b248f6889d25762d0c01280bb024d013e322802300562cd45e383a5021a0e3c16480d906723ce40e3816f009e007206cc023178e04348f6889d05922d24322802b166a257c4b184bb0d9e12f443f86210b6a4ee406c410da7122ac2077c3a51e71007e1b480ff20460b6415c810d01de007a008c0110b4d04de0ca8c0f0331045e6bf8d6906323632022cafd073e2a12018c5410e021bfc0228152805f0454089402b8b1a00569f98015052a00ac0178af7240e514a017c01502f6509200ac713002a089c2b9817b107e1a9c35d86af0b52169c0b28435049a48741d782890426045a00ac0150e2615cc41f85a50d4e1abc018824c802b15cc0cf85a7005600bc0b29207107e005490e88ed159d04d616488b882674a740cb412f9c2604bc000404f8c46185a026c04f009a37c2098c9af010104be4538080825b0eb401283a5075200240008553018a28b4155801704f5047614f82ab05ad009e13f8a10801b003401341198266009a03bc077004d0426084802680f301e40134115825a009a089c14d004d043633e812e8217043401341018232009a07fc8b1004d01ce039802680d301a401340fb8216009a07bc265004d03be33e84ca81bf0c6c01340db9f5a009a033c067004d03561858026819f0d1c01340cd8626009a020c041004d032e31b80268193095401340bda856009a05bc7a3004d02b6950802681574f9c01340a98416009a037c06f004d029e1038026814b3f04013409fa092009a04bc633004d025633a8026812719c401340918cae009a046c4ad004d0226255802681031a4c013407d8d023c1a03bc00d204101d699b829280e704241b6406f801a0f12035c59100d501a6006941080cf003434940659e6645cc44b4027804e008c5c54061896645ca01ec3c700120f02018c3a5002a16340bd81b900620bbc9c1835d037d00c60bd89e50709009e030861300462004011938915c60b24018838f074a2eec032857b168e009c5f3816f1e7200f2032c3a50e66008c018806502de3ce45d386cf06021604a0c807d03d90196011803109c62d82030c0230062083c0f8802500c22b8c0f0838f059248ac0118bbb174e00c458986d7007a0c02030c02522aa067c2c6817b07520e94015802f15ee07b49039325036d017e36090150855011e0f58060807b49a45b0403b8b220ebc04840158b1a0052018c023054900962bf80090445008684c9287212e46a42b0400d801a15ec006865b057a0b040048021094a16b49fe80d5251a01dc0b281b5030e0882010c075001900560bd81ba801b008400682bf050a0054105829a8043008400682bd058200241e0803105461ecc25585ad012610cc0124031801a00241e0834b057a0b04018910b01aa05e40ca830f2702263419487ae806300241a5803102c60c3c9c083290d3900c6004834b057a1ebc194835d061d00860068002802b00241e08f9b02ce01a2006c03d07160eec1ca8031008e0084004803b00be01bc1a582bf001a05cc127832514a62ef45e28067176648cc105813f00290036004834b072a00ec01e838b077600c4023802100be01bc1648065001a0b8416a80dd05d6012414986cf0b060eac33b8cff19ee3424169400d80120d2c1ca803b07160eec018803d008e008415e805f00de019421c83710ad201cc47c871f196e2a14514800d113e0054125865725b604fc17d8ba080df00840188395057a0024037407d82ca06e2037c573018d0196004834b00760b241598a3f16a62f0c5a883f9178a22745ad93330cae) (ReplayFast.packedGroup 6 0x149c42a81fb16f5008e00b801f0026051c01183a5043216442bd8b11094e4cbc1e980c108ee0a5c1f882170589004e00b801d01da049c08684b30232037408181070dd21b3c00f80230cbe0b241d2816b02ca03e40c08649049201ec304860b224204740098211235217442e783dd07e61aa43a280570a8a035c05a888b24fa0d441a18fb920ed02d640a887d09c225f462d40138dd2197c2f690970ba24bec0f180130686415a03dc01701f200740768127021a12cc08c80dd0206041c441889110c2119489081108047005c00e80ed0592007c08c81690bfe05a42d7812700924d449d7810c803b005c00cd3890311005e062802b002e04e444b8f49113a212c44f88610c8a054c0c0801902e205b409b80a30592087409986cf049e05dc441835110fe1824305861b01a5006601181530302031400b8139112e3d2444f8645003200740af800900960144334811f043a05bc2a780330d9e02d49bc401d8ace00640a980710302031400b8139112e3d247d2889d102e227c4309053074a19140bd813d02aa007409d80eb029e2d542e582c90d9e12f486480e502f90076011864504b201ec0a286fd003a15ec02741559e7208740b7929b01d504f606c80b101c64df412c813c8033005c09c88971f4a0e9432280190162012c21e825924da04f6986808a8033054c00b80c50272227444b8645049204f48908018827b16c4366935701d61e8401f40198062006409e4153a712005a09cc56f2712060200bc02b031e054c1d480c50c8a06440aa9361002e2a2412c889f0b0204e442c886106060ab40ab4155832210f433380230c8a05840af82cb0342012c2b7824906de227c9f2886682a703140c98191005619140a98017073e093c0d9867282a703140c98191005619140a98155025e05849b08567113e225c5b38fa527ca4a6a0dcc12f026a110c09b418f831e093a069c32b18c5031606980c48177030c0c44023804602ea03dc02300f501160118044823b008c08e41b7804628b20d9c02304ad06c6011835682bb008c0ae41af80460e6a0d6c0230aa5034e01180d28353008c1a241a5804609da0d0c0230505067e0118250833b008c1024075804601d2079c02301e5065601183348093008c0244071804601c20c9c0230b2d037601180dc8323008c5e1418f80460c920c6c0230659062601183268017008c0054185804622ea0c0c023061d05ee011825a82f3008c32e4177804643fa0bac02312e905ce011897882e3008c4e3416d8046270a0b5c02305fd05a601182fc82cb008c17a416180462be20afc023134105660118aa282af008c5874155804624fa0a9c0231275053e0118b52829b008c542414b80462b120a2c0231371050601189b4827f008c579413d80462d7209dc02314f104e60118afc826f008c565413580462a1a099c023172d04c60118bb8825f008c581412b80462d5a093c02305d5046e01182e68233008c170411180460b5a086c02305a9041e01182d281fb008c15940f980460a7a07ac02302e503b6011817081d7008c55b40e780462b72071c023145503660118a1e8163008c51f40a38046294a045c0231499021e0118a5c80fb008c5ad405d80462eca02dc02315a901460118abc8097008c522403f80462d42019c02316d100c60118b868013008c53f4003800605ac004800300ce009c00180970e021bfc0b585a101d60004054807906d60dd411f82431e363bfc7288519059a01346e0842313ae4cea013c6ff000603ec08c934e80134874033400382d600c42d08033011604ac2bd92350b36013c0048311000606140c4810d074a1f8c0e2811b0efe1e043fb8ff1121600fc6f08d551dd633bc0aa80271bfe06846d2403f82361ee44948495007e354c6a78d1f00a20f2c4be85f9080900fe22b892f1bb2367c0aa81a11bf5000e019803102d61684045812b00120e9401f89991c7a381c1dd837d000500fe019803102d604ac2d0808b0b3600249c483a5037244c40518f7f125200fc00089af03ca017201fd389074a06e47bf81bb077604da004c57b009e166c0b59235065e0b6c1ca8009131a262c0a4819500524a744cc812f1eea26ba004c03f037200244cc89bd000204bc49680e7055e01f201fc185031200fc7268dff1bc2046c0e4403f893600fc40687ed08ae03f49798d2a807f39146ec81c91bf500ce018857b041e007a018c03300620dcc1bb816b024e098c2d480c102a618f423b83bb020e03e40d48196806700c40b5921d0a8a10cc4ea928f0066021c01f8a6301a602c201fc16b0a8a10cc86b86f506ba0e5409580870686149c193803f24ea17ac35886af0d96483437c830d1116060439f90ad0ade07449b08256807f0c9c4b986f911161cfc141856e8067021c187816b0a8a10cc90e803102660eec001403182d600c490e804f010e00cc9c483950056038c7888495178500ce0b580310a8a10cc90e84150256022c1bd804f11c600ac01f8f111ca23bfc78d8f0b092a07143bf87f718f600cc4d38e99051e2c7a019c04f1e22126c78d8eff1ca2238c02d803307862b4473e823312fa25546f18f7f1c0500fe02780c3003d00ce0c68187077604c44558999134e270448889b2806305ac1b4837706e600c441d80f502a6167c1da869c806300c41b9837706d21c0437f804f134e16a40938541007e))) (q (q (ReplayFast.packedGroup 6 0x460028247000203ec0278655021601cc248810100f209f48df8d031e36108c0bf400b800a072c3c0890b056e361c5d18d3e800f00142a18101000e3dfc0774007a7fe214c003819680030014034800d0102002c0378011002600042cf832902c631540cb8143005249940a44001800a0034034800b00de00441948013000a02042cf8089011a013c065800124ca06d4885819700b20894121823f01b60134903802d2396514445280e913c2014c8cd401380560024002800d00160044034804f078605bc2c0838b09b2063a008c005001a002c037808100d2013c06582db002a0c742d0808f01b6004429580bb010a06b2008c5a1018d002e002800d0102023403482db00260c742d0800b076a1bdc0088a6e80170014005803d0716004c00a839d00d2013c05d80090ca21c7c44b8f491e5e06b2009c005001a0204194806905b606ac00b8013007a066c0b380070285004e0028017024200ac1d4839d00d2013c1c580090592004c328827b003215a4051401985924fa457f83491439005e00281ab06520034040802b073a1244034804f0332065c1c580b30012194416480c30e3e0d7c9f4401381860ec2005c00501790026002800b0026033c002800b0026010400480cd013e005c00c80f9009e195408385b10cc6025408881a501fa091c42b84390f19006600280970d82010404886dd014a1c140ed82f3233a07d200bc00501f6004e00481888017002c00c802500170014009810d01ee004c08681af02d2060400280090236046436880ed06920b1c07c864f0b5e05ac0b2807f109a1f243df87bb0c0e17cc82987c51e92041c05681ff06460c840c6800b04e209242ca81050f1e2fb45fe81d5056a0f3404c8514802706040b480ed01f2004c259812680270014006800902361b5c16385af10fe45cc3ee87bb21b60d0c1e2839d2295002e07680f9030242c2004c127005600140068009021a2d64024809101be0e940a380f10786062c1a04009800a139c004800300ed002607984e701ba001407a800d016e2d6403a80490156041c01b80fc800b004c0128005024e001407c8249030200242df81af003e005c07a80ed0016043432184b30bba041c00d87a70fba163c133914b21620444153839d02de44d485684c7098a01b401a401b800a03b407c800b021a002425985dd020e09240c085bf035e0b2400b86430b5e05ac00986ed10861ef456f882f05e2436c08d86010c06048c09289e322420d645fe81110f9e1e94334877b1e923e64050937c802f01c4004c00502d2007c0058009003a041a004c0050016043400481110496004c01280ed024e0b240d88016801300240028169003e197c00986c105760ae400d8107224223240a880632352478200dc0050026006c01280ec8037001407c86490492002c08682c9024e005e36985b1000a03f40ca84b322b610f401580f4801701ac0094009800a05a400f865f002602bc00280090026002c02b80ec8017001400f800905b6004c0b491a916fe0ea414e80d100aa0f12004c005022200241c5839501da03e40058ff5000a05a400f865f00263cbc3ef9053139e020a005c005023a0e540b4801f0cbe004c360834306d20ddc1da815d031a325c36d909900be404c381909d0a16009a004c005002600241b9811d03023a8a004c3bd073a0014088824b0cd2007c225816b02ca03e408e8649077e04b408d81811f0e006c65e8e271d3a1f7c04e80e10172056c430875508ca239c3434005800a02d40058033016a060400986c1000a008400b80230ad2013c32f81b7001205844b4803120320542011c0b5000a005c3228022800b02d401080170c8a004c2b3820f000a00ec12481850722433c44b8f4900d60e1c022816f007d00ee00280210ace02d400b864501b2038c3ba827a800b004c0108567016a151c322836903021c7c44e803b01c6067416486c10b4600140439333011500ee01085670c8a02d40c0871f112e227c829801306d21b7c1078547002e09241d2902302f60a9c0ef826b0076010c62f809b108a01f498c804e8087005c0bd80210ace191405a81810e3e227c00983690622083c37681c501c21e04485896f195621141cc403b8492191405a81810042159c38f889f20a6004c44b9023054e099c1b4820f0462079c655809b01d50086015803b025e005c09a839f004100ee019802b2712028c00b81350556030409b4033a456004a010c0170c8a01ec0dc4017802601ac0158033016a060432280170e3e225c7d2808b014626ac0584017816a005c0c2802b0066004c10781810c8a092438f88971e920e1c0b7802102820514099814f0076026a010c013007e04dc09780430b5e16c402e80210261010e030824e807f3e9425d89ab02e603ac0ba813f007645ca019c02b016a005c0258013006605e42b38133026e04bc36b804700ba010c09885b100c900ce05a8017030a1914009824f007e002c01981610976199c21e80430492075c018404b8056028c2b3804a81830cf402e407d825601c403e40b5804a004a031c06300260dcc184870880f706a4051405786e60e5458e4045829605340228574804701440b087750011007632f80130b460da40a8401780260da416c870a8027004c00b81888027005c00e80ed0232007c16481270026051c9d780f5096a008c0838103256e) (ReplayFast.packedGroup 3 0x202000c0050002042c07b800302260b6c053800d00e6023400381a3007a060c49280790202061c4a6800f039600443bf8df51b9e351c3b7800b1681003e002800101ee042c001811305b6029c0068073011a001c0d381a3007a060c0808079001e2c12008c005000203dc085800302260b6c053800d00e6023400381a7034600f40c1892500f204040c3894d128a1bb40e5896f0f0a1edc08782b50016344c1148279235234e2005c005000201e4006810b020203dc001803d05b6029c039808d000e061c4a681130346060c49281cb0f0a1edc4a281a7021e0ad4005877f1fe204a401c825d1fc200446bb91a9022d)) (q (ReplayFast.packedGroup 2 0x1c0018001001604dc9f980150296160429486cf0302038c839889d102e208c864879d07ba039c064809301561ba4027909300b5002e003800500060004004819f0156039c21e818101c641cc329823a8007001c002903701aa019a000c005000200340018076800f00140064003800a00041b383650152) (q (ReplayFast.packedGroup 1 0x3ac00180010012001400380f700f203fc084802f022a052c0ac839d007a0e2c95f40078006000405f828b000a0024003856b00d2013a003c009000a) (ReplayFast.packedGroup 0 0x2000c02880010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29030 : (runProg 6 (evenMask 217) (s29030,get4 s29030 0) p29030).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z297 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3906 := (m.poolC true [22] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4155 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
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
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5969 := (m.poolC false [5, 15] [48] 0 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5996 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [48] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 33] [48] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6613 := (m.poolC false [33, 45] [48] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h29 h48 h58 h63 h64 h78 h79 h86 h96 h103 h106 h112 h116 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u80 := (R u96 (R u79 (R u78 Z787 78) 79) 96)
  have u93 := (R u29 Z1447 29)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u53 (R u29 Z3123 29) 53) 57)
  have good : Claims4 f s29030 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3671,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z922,(R Z4718 u63 63),Z922,Z922⟩,⟨Z1782,(R Z6022 u116 116),Z1782,Z1782⟩,⟨Z2678,(R (R Z7286 u64 64) u128 128),Z2678,Z2678⟩⟩,⟨⟨(R u68 Z165 68),Z3839,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1146,Z5279,Z1146,Z1146⟩,⟨Z1982,Z6414,Z1982,Z1982⟩,⟨Z2878,(R (R (R Z7566 u64 64) u116 116) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u1 Z395 1),(R Z4274 u106 106),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1330,Z5483,Z1330,Z1330⟩,⟨Z2213,(R Z6694 u116 116),Z2213,Z2213⟩,⟨Z3094,(R (R Z7816 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨(R u78 Z683 78),(R Z4557 u106 106),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u29 Z1461 29),(R Z5779 u106 106),(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨Z2401,(R Z6969 u116 116),Z2401,Z2401⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3718,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z968,(R Z5073 u86 86),Z968,Z968⟩,⟨(R u4 Z1833 4),Z6145,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2732 53),(R (R (R Z7410 u64 64) u80 80) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u1 Z193 1),Z3878,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1179,Z5325,Z1179,Z1179⟩,⟨(R Z2056 u48 48),(R (R Z6492 u64 64) u128 128),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u121 Z2930 121),Z7643,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z440,(R Z4312 u63 63),Z440,Z440⟩,⟨Z1363,(R Z5668 u106 106),Z1363,Z1363⟩,⟨Z2239,(R (R Z6763 u64 64) u128 128),Z2239,Z2239⟩,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u79 Z742 79),(R (R Z4587 u63 63) u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R (R Z1578 u15 15) u32 32) u63 63),(R Z5810 u63 63),(R (R (R Z1578 u15 15) u32 32) u63 63),(R (R (R Z1578 u15 15) u32 32) u63 63)⟩,⟨(R u112 Z2491 112),(R Z7020 u116 116),(R u112 Z2491 112),(R u112 Z2491 112)⟩,Z3503⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3756,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1008 68),(R (R Z5149 u86 86) u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1903 117),Z6270,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2753,(R Z7464 u80 80),Z2753,Z2753⟩⟩,⟨⟨(R u78 Z269 78),(R Z4155 u86 86),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u96 Z1228 96),Z5387,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u121 Z2123 121),(R (R Z6568 u64 64) u128 128),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2974 121),Z7712,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u79 Z526 79),(R Z4368 u63 63),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1393,Z5699,Z1393,Z1393⟩,⟨(R u112 Z2285 112),(R (R Z6828 u64 64) u128 128),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3335⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z4641,(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R (R u96 (R Z1655 u80 80) 96) u128 128),Z5854,(R (R u96 (R Z1655 u80 80) 96) u128 128),(R (R u96 (R Z1655 u80 80) 96) u128 128)⟩,⟨Z2576,Z7087,Z2576,Z2576⟩,Z3569⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3799,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1093,(R Z5190 u86 86),Z1093,Z1093⟩,⟨Z1945,(R Z6337 u80 80),Z1945,Z1945⟩,⟨(R u117 Z2787 117),Z7513,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4214 u106 106),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1296,Z5413,Z1296,Z1296⟩,⟨(R Z2160 u58 58),Z6638,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u121 Z3036 121),(R (R Z7762 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4510 u63 63),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1423,(R (R Z5749 u63 63) u103 103),Z1423,Z1423⟩,⟨Z2347,(R (R Z6900 u64 64) u128 128),Z2347,Z2347⟩,Z3386⟩,⟨⟨Z859,(R Z4690 u63 63),Z859,Z859⟩,⟨Z1720,(R Z5870 u63 63),Z1720,Z1720⟩,⟨Z2639,(R (R Z7162 u64 64) u128 128),Z2639,Z2639⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3684,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z940,Z4722,Z940,Z940⟩,⟨Z1805,Z6062,Z1805,Z1805⟩,⟨Z2683,(R (R Z7319 u64 64) u128 128),Z2683,Z2683⟩⟩,⟨⟨(R u68 Z169 68),Z3858,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1156,Z5298,Z1156,Z1156⟩,⟨Z1988,Z6430,Z1988,Z1988⟩,⟨Z2895,(R (R Z7587 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨(R u1 Z402 1),Z4291,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1337,Z5496,Z1337,Z1337⟩,⟨Z2222,(R (R Z6705 u64 64) u128 128),Z2222,Z2222⟩,⟨(R Z3102 u116 116),(R (R Z7826 u64 64) u128 128),(R Z3102 u116 116),(R Z3102 u116 116)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4569 u106 106),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R (R u29 Z1473 29) u61 61),(R Z5783 u106 106),(R (R u29 Z1473 29) u61 61),(R (R u29 Z1473 29) u61 61)⟩,⟨(R u112 Z2428 112),(R Z6980 u116 116),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3729,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z976 4),(R Z5085 u86 86),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1838 4),(R (R Z6166 u64 64) u128 128),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2738 117),(R Z7428 u80 80),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3914,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1185,Z5357,Z1185,Z1185⟩,⟨Z2072,Z6514,Z2072,Z2072⟩,⟨(R u121 Z2934 121),(R (R Z7666 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z462 u14 14),Z4334,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1372,Z5675,Z1372,Z1372⟩,⟨Z2245,(R Z6789 u80 80),Z2245,Z2245⟩,(R Z3208 u128 128)⟩,⟨⟨(R u79 Z746 79),Z4600,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u96 (R u79 Z1587 79) 96),(R Z5815 u63 63),(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨(R (R u112 (R Z2504 u80 80) 112) u128 128),(R (R Z7033 u64 64) u128 128),(R (R u112 (R Z2504 u80 80) 112) u128 128),(R (R u112 (R Z2504 u80 80) 112) u128 128)⟩,Z3531⟩⟩,⟨⟨⟨Z88,Z3776,Z88,Z88⟩,⟨(R u53 (R u29 Z1032 29) 53),(R Z5159 u86 86),(R u53 (R u29 Z1032 29) 53),(R u53 (R u29 Z1032 29) 53)⟩,⟨(R u117 Z1917 117),(R (R Z6290 u64 64) u128 128),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2757 53),(R Z7475 u80 80),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z297,(R Z4174 u86 86),Z297,Z297⟩,⟨(R u57 (R u29 Z1242 29) 57),Z5395,(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,⟨Z2137,Z6578,Z2137,Z2137⟩,⟨(R u121 Z2981 121),(R (R Z7726 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z543,Z4480,Z543,Z543⟩,⟨Z1398,(R Z5706 u63 63),Z1398,Z1398⟩,⟨Z2299,(R (R Z6838 u64 64) u128 128),Z2299,Z2299⟩,Z3351⟩,⟨⟨(R (R (R Z783 u15 15) u32 32) u48 48),(R Z4648 u63 63),(R (R (R Z783 u15 15) u32 32) u48 48),(R (R (R Z783 u15 15) u32 32) u48 48)⟩,⟨Z1659,Z5858,Z1659,Z1659⟩,⟨(R Z2585 u58 58),Z7112,(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3575⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3806,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1099,Z5205,Z1099,Z1099⟩,⟨Z1949,Z6350,Z1949,Z1949⟩,⟨(R u53 Z2810 53),(R Z7537 u116 116),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z352 4),Z4242,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1305,(R Z5417 u63 63),Z1305,Z1305⟩,⟨Z2190,Z6657,Z2190,Z2190⟩,⟨(R u121 Z3040 121),(R (R Z7781 u64 64) u128 128),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4530 u103 103),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 Z1427 96),(R (R Z5760 u63 63) u106 106),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2356,Z6913,Z2356,Z2356⟩,Z3417⟩,⟨⟨Z879,Z4697,Z879,Z879⟩,⟨Z1729,Z5958,Z1729,Z1729⟩,⟨(R Z2661 u116 116),(R Z7191 u80 80),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3696,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z952,(R Z4728 u63 63),Z952,Z952⟩,⟨(R Z1816 u103 103),(R Z6094 u116 116),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2692,(R (R Z7361 u64 64) u128 128),Z2692,Z2692⟩⟩,⟨⟨(R u68 Z173 68),Z3862,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1163,Z5305,Z1163,Z1163⟩,⟨Z2030,(R (R Z6448 u64 64) u128 128),Z2030,Z2030⟩,⟨(R Z2909 u128 128),(R (R Z7611 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u65 Z421 65),Z4298,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1341,Z5503,Z1341,Z1341⟩,⟨Z2228,Z6725,Z2228,Z2228⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7839 u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u78 Z697 78),(R Z4576 u106 106),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u29 Z1509 29),Z5791,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u112 (R u79 Z2434 79) 112),(R (R Z6991 u64 64) u128 128),(R u112 (R u79 Z2434 79) 112),(R u112 (R u79 Z2434 79) 112)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3737,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z984 4),(R (R Z5101 u63 63) u86 86),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1857 68),Z6194,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2742 117),(R Z7439 u80 80),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z225,Z3963,Z225,Z225⟩,⟨Z1198,(R Z5362 u63 63),Z1198,Z1198⟩,⟨Z2083,(R (R Z6530 u64 64) u128 128),Z2083,Z2083⟩,⟨(R u121 Z2938 121),(R (R Z7684 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 Z478 78),Z4354,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1381,Z5681,Z1381,Z1381⟩,⟨(R Z2264 u48 48),Z6802,(R Z2264 u48 48),(R Z2264 u48 48)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u79 Z750 79),Z4608,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1597,Z5826,Z1597,Z1597⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7042,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3540⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3783,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1065 117),(R Z5170 u86 86),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1931,(R Z6309 u80 80),Z1931,Z1931⟩,⟨(R u53 Z2761 53),(R (R (R Z7485 u64 64) u80 80) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u79 Z315 79),(R (R Z4185 u63 63) u86 86),(R u79 Z315 79),(R u79 Z315 79)⟩,⟨(R u121 Z1270 121),Z5405,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2143,(R (R Z6597 u64 64) u128 128),Z2143,Z2143⟩,⟨(R u57 Z3003 57),(R (R (R Z7732 u64 64) u116 116) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4494,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1410,(R (R (R Z5716 u63 63) u103 103) u106 106),Z1410,Z1410⟩,⟨(R Z2316 u61 61),(R Z6867 u116 116),(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3357⟩,⟨⟨(R u1 Z819 1),Z4678,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u65 Z1689 65),(R Z5862 u63 63),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2609 u116 116),(R (R Z7127 u64 64) u128 128),(R Z2609 u116 116),(R Z2609 u116 116)⟩,Z3582⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3826,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1129,(R Z5221 u63 63),Z1129,Z1129⟩,⟨Z1965,Z6366,Z1965,Z1965⟩,⟨(R u117 Z2833 117),Z7546,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4250 u63 63),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1313 u58 58),(R Z5458 u103 103),(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨Z2196,(R (R Z6670 u64 64) u128 128),Z2196,Z2196⟩,⟨Z3061,(R (R (R Z7796 u64 64) u116 116) u128 128),Z3061,Z3061⟩⟩,⟨⟨(R u29 Z618 29),(R Z4541 u103 103),(R u29 Z618 29),(R u29 Z618 29)⟩,⟨(R u96 Z1432 96),(R Z5765 u106 106),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u112 Z2377 112),(R Z6940 u80 80),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3424⟩,⟨⟨Z899,Z4702,Z899,Z899⟩,⟨Z1744,Z5978,Z1744,Z1744⟩,⟨Z2667,(R (R Z7226 u64 64) u128 128),Z2667,Z2667⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3712,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z961,(R Z4732 u63 63),Z961,Z961⟩,⟨(R u4 Z1825 4),Z6106,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2725 53),(R Z7400 u80 80),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3874,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1172,(R Z5311 u63 63),Z1172,Z1172⟩,⟨Z2040,Z6469,Z2040,Z2040⟩,⟨(R u57 Z2921 57),(R (R Z7629 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4306,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1349,(R Z5659 u103 103),Z1349,Z1349⟩,⟨Z2235,Z6740,Z2235,Z2235⟩,⟨(R (R (R Z3180 u58 58) u61 61) u64 64),(R (R Z7850 u64 64) u128 128),(R (R (R Z3180 u58 58) u61 61) u64 64),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨(R (R u78 Z701 78) u80 80),(R Z4581 u106 106),(R (R u78 Z701 78) u80 80),(R (R u78 Z701 78) u80 80)⟩,⟨(R u96 (R u78 Z1542 78) 96),Z5804,(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,⟨(R u79 Z2446 79),Z7005,(R u79 Z2446 79),(R u79 Z2446 79)⟩,Z3495⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3743,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z990 4),(R Z5135 u86 86),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u53 Z1874 53),(R Z6226 u116 116),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2747 117),(R Z7449 u80 80),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4130 u86 86),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u96 Z1213 96),(R Z5374 u106 106),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u57 Z2093 57),Z6557,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2943 121),(R Z7703 u116 116),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z515 u15 15),Z4364,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1389,Z5694,Z1389,Z1389⟩,⟨(R u112 Z2274 112),Z6814,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3319⟩,⟨⟨(R (R u79 Z754 79) u80 80),(R Z4619 u63 63),(R (R u79 Z754 79) u80 80),(R (R u79 Z754 79) u80 80)⟩,⟨(R u96 Z1637 96),(R Z5831 u63 63),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7073 u80 80),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3550⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3789,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1082,(R Z5180 u86 86),Z1082,Z1082⟩,⟨Z1939,(R Z6326 u80 80),Z1939,Z1939⟩,⟨(R u117 Z2781 117),Z7493,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z335 4),Z4190,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1282 u93 93),Z5409,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2151,(R Z6622 u116 116),Z2151,Z2151⟩,⟨(R u121 Z3026 121),(R Z7746 u116 116),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4501,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1419 u32 32),(R Z5740 u103 103),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2342,(R (R Z6880 u64 64) u128 128),Z2342,Z2342⟩,Z3380⟩,⟨⟨(R u65 Z843 65),Z4683,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1700 65),Z5866,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2622,(R (R Z7151 u64 64) u128 128),Z2622,Z2622⟩,Z3589⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3830,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1135,(R (R Z5267 u63 63) u103 103),Z1135,Z1135⟩,⟨Z1973,(R (R Z6398 u64 64) u128 128),Z1973,Z1973⟩,⟨(R u117 Z2845 117),Z7557,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z384 u80 80),Z4265,(R Z384 u80 80),(R Z384 u80 80)⟩,⟨Z1325,(R (R Z5472 u63 63) u106 106),Z1325,Z1325⟩,⟨Z2207,(R Z6682 u116 116),Z2207,Z2207⟩,⟨(R (R Z3075 u58 58) u64 64),(R Z7806 u116 116),(R (R Z3075 u58 58) u64 64),(R (R Z3075 u58 58) u64 64)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),(R (R Z4551 u63 63) u103 103),(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨(R u96 Z1439 96),(R Z5775 u106 106),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u112 Z2388 112),(R Z6957 u116 116),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3430⟩,⟨⟨Z914,(R Z4707 u63 63),Z914,Z914⟩,⟨(R Z1762 u106 106),Z6009,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2673,(R (R Z7256 u64 64) u128 128),Z2673,Z2673⟩,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3674,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z926,(R Z4719 u63 63),Z926,Z926⟩,⟨Z1787,(R (R Z6026 u64 64) u128 128),Z1787,Z1787⟩,⟨Z2679,(R (R Z7289 u64 64) u128 128),Z2679,Z2679⟩⟩,⟨⟨(R u68 Z166 68),Z3840,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1151,Z5283,Z1151,Z1151⟩,⟨Z1984,Z6422,Z1984,Z1984⟩,⟨(R Z2880 u64 64),Z7574,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4275 u106 106),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1334,(R Z5487 u63 63),Z1334,Z1334⟩,⟨Z2217,(R (R Z6697 u64 64) u128 128),Z2217,Z2217⟩,⟨(R (R Z3099 u116 116) u128 128),(R (R (R Z7817 u64 64) u116 116) u128 128),(R (R Z3099 u116 116) u128 128),(R (R Z3099 u116 116) u128 128)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4566 u106 106),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u29 Z1464 29),(R Z5780 u106 106),(R u29 Z1464 29),(R u29 Z1464 29)⟩,⟨Z2412,(R (R Z6970 u64 64) u128 128),Z2412,Z2412⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3719,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z969,(R (R Z5077 u86 86) u103 103),Z969,Z969⟩,⟨(R u4 Z1834 4),Z6146,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2735 53),(R Z7419 u80 80),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3879,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1180,(R Z5326 u63 63),Z1180,Z1180⟩,⟨(R u112 Z2067 112),Z6494,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u121 Z2931 121),(R (R Z7651 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z450,Z4322,Z450,Z450⟩,⟨Z1365,(R Z5669 u106 106),Z1365,Z1365⟩,⟨Z2240,(R (R Z6778 u64 64) u128 128),Z2240,Z2240⟩,(R Z3205 u128 128)⟩,⟨⟨(R u79 Z743 79),(R (R Z4588 u63 63) u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u96 Z1584 96),Z5811,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R (R u112 Z2501 112) u128 128),(R (R Z7021 u64 64) u128 128),(R (R u112 Z2501 112) u128 128),(R (R u112 Z2501 112) u128 128)⟩,Z3505⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3757,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1010 68),(R (R Z5154 u86 86) u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1905 117),Z6273,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2754 53),(R (R Z7466 u80 80) u116 116),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z277 u86 86),(R Z4166 u86 86),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R Z1231 u86 86),Z5388,(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R u121 Z2125 121),Z6572,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2976 121),(R (R Z7717 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z529,(R Z4472 u103 103),Z529,Z529⟩,⟨Z1394,(R Z5701 u63 63),Z1394,Z1394⟩,⟨(R u112 Z2287 112),Z6831,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3337⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),(R Z4645 u63 63),(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨(R (R u96 (R Z1656 u80 80) 96) u128 128),Z5855,(R (R u96 (R Z1656 u80 80) 96) u128 128),(R (R u96 (R Z1656 u80 80) 96) u128 128)⟩,⟨(R Z2581 u58 58),Z7091,(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3570⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3801,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1096,(R (R Z5191 u63 63) u86 86),Z1096,Z1096⟩,⟨Z1946,(R (R (R Z6345 u64 64) u80 80) u128 128),Z1946,Z1946⟩,⟨Z2806,Z7518,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z346 4),Z4230,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1299,(R Z5414 u63 63),Z1299,Z1299⟩,⟨(R Z2161 u58 58),(R Z6646 u116 116),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u121 Z3037 121),(R (R Z7765 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4511 u63 63),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1424,(R (R Z5751 u63 63) u103 103),Z1424,Z1424⟩,⟨Z2348,(R Z6902 u80 80),Z2348,Z2348⟩,Z3412⟩,⟨⟨Z864,(R Z4692 u63 63),Z864,Z864⟩,⟨Z1723,(R Z5871 u63 63),Z1723,Z1723⟩,⟨Z2658,(R (R Z7169 u64 64) u128 128),Z2658,Z2658⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3690,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z941,(R Z4725 u63 63),Z941,Z941⟩,⟨(R Z1813 u103 103),Z6074,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2684,(R (R Z7331 u64 64) u128 128),Z2684,Z2684⟩⟩,⟨⟨(R u68 Z170 68),Z3859,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1158,Z5299,Z1158,Z1158⟩,⟨Z1990,Z6434,Z1990,Z1990⟩,⟨Z2901,Z7589,Z2901,Z2901⟩⟩,⟨⟨(R u1 Z404 1),Z4292,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1338,Z5497,Z1338,Z1338⟩,⟨Z2223,(R (R (R Z6710 u64 64) u116 116) u128 128),Z2223,Z2223⟩,⟨(R (R Z3103 u116 116) u128 128),(R (R Z7829 u64 64) u128 128),(R (R Z3103 u116 116) u128 128),(R (R Z3103 u116 116) u128 128)⟩⟩,⟨⟨(R u78 Z688 78),(R Z4570 u106 106),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1500,(R (R Z5785 u63 63) u106 106),Z1500,Z1500⟩,⟨(R u112 Z2430 112),(R (R Z6981 u64 64) u128 128),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3477⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3732,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z978 4),(R (R Z5087 u63 63) u86 86),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1848 68),Z6170,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2739 117),(R Z7430 u80 80),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3915,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1186,Z5358,Z1186,Z1186⟩,⟨(R u112 Z2073 112),Z6517,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u121 Z2935 121),(R (R Z7672 u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z464,Z4338,Z464,Z464⟩,⟨Z1373,Z5676,Z1373,Z1373⟩,⟨Z2252,(R (R (R Z6792 u64 64) u80 80) u128 128),Z2252,Z2252⟩,Z3209⟩,⟨⟨(R u79 Z747 79),Z4603,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u96 Z1588 96),(R Z5816 u63 63),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R (R u112 (R Z2505 u80 80) 112) u128 128),(R (R Z7035 u64 64) u128 128),(R (R u112 (R Z2505 u80 80) 112) u128 128),(R (R u112 (R Z2505 u80 80) 112) u128 128)⟩,Z3534⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3778,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 (R u29 Z1038 29) 53),(R Z5161 u86 86),(R u53 (R u29 Z1038 29) 53),(R u53 (R u29 Z1038 29) 53)⟩,⟨Z1924,(R (R Z6292 u64 64) u128 128),Z1924,Z1924⟩,⟨(R u53 Z2758 53),(R (R Z7477 u80 80) u116 116),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z302 u15 15),(R Z4177 u86 86),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u57 (R u29 Z1248 29) 57),(R Z5396 u63 63),(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨Z2138,Z6582,Z2138,Z2138⟩,⟨Z2999,(R Z7728 u116 116),Z2999,Z2999⟩⟩,⟨⟨Z546,Z4481,Z546,Z546⟩,⟨Z1403,(R Z5707 u63 63),Z1403,Z1403⟩,⟨Z2302,(R (R Z6847 u64 64) u128 128),Z2302,Z2302⟩,Z3352⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),Z4673,(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨(R u1 Z1663 1),(R Z5859 u63 63),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2606,(R (R Z7117 u64 64) u128 128),Z2606,Z2606⟩,Z3577⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3808,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1100,Z5206,Z1100,Z1100⟩,⟨Z1950,Z6354,Z1950,Z1950⟩,⟨(R u53 Z2818 53),(R (R Z7538 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z353 4),Z4245,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1310 u58 58),Z5448,(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨Z2191,(R Z6666 u116 116),Z2191,Z2191⟩,⟨(R u121 Z3041 121),(R (R Z7786 u64 64) u128 128),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4534 u103 103),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1429,(R Z5762 u106 106),Z1429,Z1429⟩,⟨Z2365,(R (R Z6916 u64 64) u128 128),Z2365,Z2365⟩,Z3418⟩,⟨⟨Z882,Z4698,Z882,Z882⟩,⟨Z1734,Z5962,Z1734,Z1734⟩,⟨(R Z2662 u116 116),(R Z7198 u80 80),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3625⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3707,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z954,(R Z4729 u63 63),Z954,Z954⟩,⟨(R Z1817 u103 103),(R (R Z6098 u64 64) u128 128),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2721 53),(R (R Z7387 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z174 68),Z3866,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1165,(R Z5306 u63 63),Z1165,Z1165⟩,⟨Z2031,Z6454,Z2031,Z2031⟩,⟨(R (R Z2910 u116 116) u128 128),(R (R Z7617 u64 64) u128 128),(R (R Z2910 u116 116) u128 128),(R (R Z2910 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),Z4301,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1346,(R Z5505 u63 63),Z1346,Z1346⟩,⟨Z2230,Z6727,Z2230,Z2230⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7841 u64 64) u128 128),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u78 Z698 78),(R Z4577 u106 106),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1518,Z5792,Z1518,Z1518⟩,⟨(R u112 (R u79 Z2437 79) 112),Z6997,(R u112 (R u79 Z2437 79) 112),(R u112 (R u79 Z2437 79) 112)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3738,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z986 4),(R Z5129 u86 86),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1859 68),Z6206,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2743 117),(R Z7440 u80 80),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z228,(R Z3971 u63 63),Z228,Z228⟩,⟨(R Z1203 u32 32),(R Z5370 u103 103),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u57 Z2086 57),Z6534,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2939 121),(R (R Z7686 u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z490 u106 106),Z4358,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1384,Z5684,Z1384,Z1384⟩,⟨(R Z2267 u48 48),(R (R Z6805 u64 64) u128 128),(R Z2267 u48 48),(R Z2267 u48 48)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u79 Z751 79),Z4609,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u79 Z1598 79),(R Z5827 u63 63),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z7052 u64 64) u128 128),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3543⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3784,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R (R Z1070 u86 86) u93 93),(R (R Z5171 u63 63) u86 86),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨Z1933,(R Z6310 u80 80),Z1933,Z1933⟩,⟨(R u53 Z2762 53),(R (R (R Z7487 u64 64) u80 80) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u79 Z321 79),(R (R Z4186 u63 63) u86 86),(R u79 Z321 79),(R u79 Z321 79)⟩,⟨(R u121 Z1271 121),Z5406,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2145,(R (R Z6598 u64 64) u128 128),Z2145,Z2145⟩,⟨(R u57 Z3013 57),(R (R Z7740 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4496,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1415 u32 32),(R (R Z5724 u63 63) u103 103),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2319 u61 61),(R (R Z6868 u64 64) u128 128),(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3373⟩,⟨⟨(R u1 Z825 1),Z4680,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1692 65),Z5863,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2610 u116 116),(R (R Z7136 u64 64) u128 128),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3583⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3827,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1130,Z5249,Z1130,Z1130⟩,⟨Z1966,Z6377,Z1966,Z1966⟩,⟨(R u117 Z2834 117),(R Z7550 u116 116),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4251 u63 63),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1316,(R (R Z5463 u63 63) u103 103),Z1316,Z1316⟩,⟨Z2198,(R (R Z6672 u64 64) u128 128),Z2198,Z2198⟩,⟨Z3072,Z7797,Z3072,Z3072⟩⟩,⟨⟨(R u29 Z619 29),(R Z4542 u103 103),(R u29 Z619 29),(R u29 Z619 29)⟩,⟨(R u96 Z1433 96),(R Z5766 u106 106),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u112 (R u78 Z2378 78) 112),(R Z6942 u80 80),(R u112 (R u78 Z2378 78) 112),(R u112 (R u78 Z2378 78) 112)⟩,Z3425⟩,⟨⟨Z905,Z4704,Z905,Z905⟩,⟨Z1750,Z5996,Z1750,Z1750⟩,⟨Z2668,(R (R Z7237 u64 64) u128 128),Z2668,Z2668⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3713,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z964,(R Z5067 u86 86),Z964,Z964⟩,⟨(R u4 Z1827 4),(R Z6110 u80 80),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2726 53),(R Z7402 u80 80),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u1 Z181 1),Z3875,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1175,(R Z5312 u63 63),Z1175,Z1175⟩,⟨Z2046,Z6472,Z2046,Z2046⟩,⟨(R u57 Z2926 57),(R (R (R Z7632 u64 64) u116 116) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4309 u63 63),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1352,(R (R Z5662 u63 63) u103 103),Z1352,Z1352⟩,⟨Z2236,Z6742,Z2236,Z2236⟩,⟨(R (R (R Z3181 u58 58) u61 61) u64 64),(R (R (R Z7851 u64 64) u116 116) u128 128),(R (R (R Z3181 u58 58) u61 61) u64 64),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨(R (R u78 Z702 78) u80 80),(R Z4582 u106 106),(R (R u78 Z702 78) u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨(R u78 Z1545 78),(R Z5806 u63 63),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u112 Z2481 112),(R Z7007 u116 116),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3498⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3746,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z999 68),(R (R Z5137 u63 63) u86 86),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 Z1879 53),(R (R Z6230 u64 64) u128 128),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2748 117),(R (R (R Z7452 u64 64) u80 80) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z254 u14 14),(R Z4142 u86 86),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u96 Z1216 96),(R Z5379 u106 106),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u57 Z2095 57),(R Z6562 u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2944 121),Z7706,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z517,(R Z4365 u63 63),Z517,Z517⟩,⟨Z1390,Z5695,Z1390,Z1390⟩,⟨(R u112 Z2275 112),(R (R Z6817 u64 64) u128 128),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3321⟩,⟨⟨(R (R u79 Z755 79) u80 80),(R Z4620 u63 63),(R (R u79 Z755 79) u80 80),(R (R u79 Z755 79) u80 80)⟩,⟨(R u96 Z1643 96),(R Z5834 u63 63),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7077 u80 80),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3563⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3792,(R u4 Z143 4),(R u4 Z143 4)⟩,⟨Z1087,(R (R Z5182 u63 63) u86 86),Z1087,Z1087⟩,⟨Z1940,(R Z6329 u80 80),Z1940,Z1940⟩,⟨(R u117 Z2782 117),(R (R Z7500 u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z339 4),Z4194,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1288,Z5410,Z1288,Z1288⟩,⟨Z2154,(R (R Z6626 u64 64) u128 128),Z2154,Z2154⟩,⟨(R u121 Z3027 121),(R (R Z7747 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4504,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1420 u32 32),(R (R Z5742 u63 63) u103 103),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2344,(R (R Z6882 u64 64) u128 128),Z2344,Z2344⟩,Z3382⟩,⟨⟨(R u65 Z845 65),Z4686,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1706,(R Z5867 u63 63),Z1706,Z1706⟩,⟨Z2623,Z7152,Z2623,Z2623⟩,Z3591⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3833,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1137,(R Z5269 u106 106),Z1137,Z1137⟩,⟨Z1974,(R (R Z6400 u64 64) u128 128),Z1974,Z1974⟩,⟨(R u117 Z2847 117),(R Z7562 u116 116),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z387,Z4266,Z387,Z387⟩,⟨Z1327,Z5476,Z1327,Z1327⟩,⟨Z2208,(R (R Z6685 u64 64) u128 128),Z2208,Z2208⟩,⟨(R Z3076 u58 58),(R (R Z7807 u64 64) u128 128),(R Z3076 u58 58),(R Z3076 u58 58)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),(R (R Z4552 u63 63) u103 103),(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨Z1444,(R Z5776 u106 106),Z1444,Z1444⟩,⟨(R u112 (R u78 Z2389 78) 112),(R (R Z6958 u64 64) u128 128),(R u112 (R u78 Z2389 78) 112),(R u112 (R u78 Z2389 78) 112)⟩,Z3441⟩,⟨⟨(R Z915 u86 86),(R Z4708 u63 63),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R Z1763 u106 106),Z6010,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2674,(R (R Z7271 u64 64) u128 128),Z2674,Z2674⟩,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3675,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z935,(R Z4720 u63 63),Z935,Z935⟩,⟨Z1788,Z6030,Z1788,Z1788⟩,⟨Z2680,(R (R (R Z7292 u64 64) u116 116) u128 128),Z2680,Z2680⟩⟩,⟨⟨(R u68 Z167 68),Z3841,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1152,(R Z5284 u63 63),Z1152,Z1152⟩,⟨Z1985,Z6425,Z1985,Z1985⟩,⟨(R Z2881 u64 64),(R Z7576 u116 116),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4279,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1335,Z5494,Z1335,Z1335⟩,⟨Z2219,(R (R Z6698 u64 64) u128 128),Z2219,Z2219⟩,⟨(R (R Z3100 u116 116) u128 128),(R Z7821 u116 116),(R (R Z3100 u116 116) u128 128),(R (R Z3100 u116 116) u128 128)⟩⟩,⟨⟨(R u78 Z685 78),(R Z4567 u106 106),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R (R u29 Z1469 29) u61 61),(R Z5781 u106 106),(R (R u29 Z1469 29) u61 61),(R (R u29 Z1469 29) u61 61)⟩,⟨(R (R Z2423 u15 15) u48 48),Z6976,(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3725,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z970,(R Z5080 u86 86),Z970,Z970⟩,⟨(R u4 Z1836 4),Z6149,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R (R u53 Z2736 53) u61 61),(R (R (R Z7422 u64 64) u80 80) u128 128),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u65 Z206 65),Z3881,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1181,Z5354,Z1181,Z1181⟩,⟨(R u112 Z2070 112),Z6498,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u121 Z2932 121),Z7656,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z456,(R Z4326 u103 103),Z456,Z456⟩,⟨Z1367,(R (R Z5671 u63 63) u106 106),Z1367,Z1367⟩,⟨Z2241,(R Z6785 u80 80),Z2241,Z2241⟩,(R Z3206 u128 128)⟩,⟨⟨(R u79 Z744 79),Z4589,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u96 (R u79 Z1585 79) 96),Z5812,(R u96 (R u79 Z1585 79) 96),(R u96 (R u79 Z1585 79) 96)⟩,⟨(R u112 (R Z2502 u80 80) 112),(R (R Z7026 u64 64) u128 128),(R u112 (R Z2502 u80 80) 112),(R u112 (R Z2502 u80 80) 112)⟩,Z3527⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3763,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1013 68),(R (R (R Z5156 u63 63) u86 86) u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1907 117),Z6277,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2755 53),(R (R (R Z7467 u64 64) u80 80) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z281,(R Z4169 u86 86),Z281,Z281⟩,⟨Z1235,(R Z5389 u63 63),Z1235,Z1235⟩,⟨(R u121 Z2126 121),Z6574,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2977 121),Z7719,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u79 Z532 79),(R Z4473 u106 106),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1396,Z5702,Z1396,Z1396⟩,⟨(R Z2292 u106 106),Z6833,(R Z2292 u106 106),(R Z2292 u106 106)⟩,Z3339⟩,⟨⟨(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48),(R Z4646 u63 63),(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48),(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48)⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),(R Z5856 u63 63),(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨(R Z2582 u58 58),(R (R Z7094 u64 64) u128 128),(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3572⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3803,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1097,(R (R Z5192 u63 63) u86 86),Z1097,Z1097⟩,⟨Z1947,(R (R (R Z6346 u64 64) u80 80) u128 128),Z1947,Z1947⟩,⟨(R u53 Z2807 53),(R (R Z7521 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z347 4),Z4234,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1300,Z5415,Z1300,Z1300⟩,⟨(R Z2162 u58 58),(R (R Z6650 u64 64) u128 128),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u121 Z3038 121),(R (R Z7767 u64 64) u128 128),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4512 u63 63),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1425 96),(R (R Z5752 u63 63) u103 103),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2353,Z6904,Z2353,Z2353⟩,Z3413⟩,⟨⟨Z869,Z4694,Z869,Z869⟩,⟨Z1724,(R Z5872 u63 63),Z1724,Z1724⟩,⟨Z2659,(R (R (R Z7172 u64 64) u116 116) u128 128),Z2659,Z2659⟩,Z3606⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3691,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z942,(R Z4726 u63 63),Z942,Z942⟩,⟨(R Z1814 u103 103),Z6077,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2689,(R (R Z7342 u64 64) u128 128),Z2689,Z2689⟩⟩,⟨⟨(R u68 Z171 68),Z3860,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1160,Z5300,Z1160,Z1160⟩,⟨Z1995,(R Z6442 u116 116),Z1995,Z1995⟩,⟨(R (R Z2906 u116 116) u128 128),(R (R Z7596 u64 64) u128 128),(R (R Z2906 u116 116) u128 128),(R (R Z2906 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z415 65),Z4293,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1339,(R Z5498 u63 63),Z1339,Z1339⟩,⟨Z2224,(R (R (R Z6712 u64 64) u116 116) u128 128),Z2224,Z2224⟩,⟨(R (R Z3104 u116 116) u128 128),(R (R Z7831 u64 64) u128 128),(R (R Z3104 u116 116) u128 128),(R (R Z3104 u116 116) u128 128)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4572 u106 106),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u29 Z1505 29),(R (R Z5787 u63 63) u106 106),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u112 (R u79 Z2431 79) 112),Z6988,(R u112 (R u79 Z2431 79) 112),(R u112 (R u79 Z2431 79) 112)⟩,Z3481⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3733,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z980 4),(R Z5096 u86 86),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1851 68),Z6178,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2740 117),(R (R (R Z7433 u64 64) u80 80) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z213 65),(R Z3934 u106 106),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1189,Z5360,Z1189,Z1189⟩,⟨(R u112 Z2076 112),(R Z6526 u116 116),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u121 Z2936 121),(R (R Z7677 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z466 u14 14),Z4346,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1375,Z5678,Z1375,Z1375⟩,⟨Z2256,Z6798,Z2256,Z2256⟩,(R Z3258 u128 128)⟩,⟨⟨(R u79 Z748 79),Z4604,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u96 (R u79 Z1589 79) 96),Z5823,(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩,⟨(R (R u112 (R Z2506 u80 80) 112) u128 128),(R (R (R Z7036 u64 64) u116 116) u128 128),(R (R u112 (R Z2506 u80 80) 112) u128 128),(R (R u112 (R Z2506 u80 80) 112) u128 128)⟩,Z3538⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3780,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 (R u29 Z1041 29) 53),(R (R Z5164 u63 63) u86 86),(R u53 (R u29 Z1041 29) 53),(R u53 (R u29 Z1041 29) 53)⟩,⟨Z1928,(R Z6302 u80 80),Z1928,Z1928⟩,⟨(R u53 Z2759 53),(R (R (R Z7478 u64 64) u80 80) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4178 u86 86),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u57 Z1250 57),Z5403,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2140,Z6588,Z2140,Z2140⟩,⟨(R u57 Z3001 57),(R (R Z7729 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4490,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1404,(R (R Z5709 u103 103) u106 106),Z1404,Z1404⟩,⟨Z2304,Z6850,Z2304,Z2304⟩,Z3353⟩,⟨⟨(R u1 Z814 1),Z4674,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1668 1),Z5860,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2607 u116 116),Z7123,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3579⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3809,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1101,(R Z5207 u63 63),Z1101,Z1101⟩,⟨Z1954,Z6358,Z1954,Z1954⟩,⟨(R u53 Z2819 53),Z7540,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z361 68),Z4246,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1311 u58 58),(R Z5453 u63 63),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2194,(R Z6668 u116 116),Z2194,Z2194⟩,⟨Z3052,(R (R Z7790 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R Z595 u80 80),(R Z4538 u103 103),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨Z1430,(R Z5763 u106 106),Z1430,Z1430⟩,⟨(R (R Z2370 u14 14) u48 48),(R (R Z6931 u64 64) u128 128),(R (R Z2370 u14 14) u48 48),(R (R Z2370 u14 14) u48 48)⟩,Z3420⟩,⟨⟨Z885,Z4700,Z885,Z885⟩,⟨Z1735,Z5966,Z1735,Z1735⟩,⟨(R Z2663 u116 116),(R (R (R Z7201 u64 64) u80 80) u128 128),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3629⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3708,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z956,(R Z4730 u63 63),Z956,Z956⟩,⟨Z1818,(R (R Z6100 u64 64) u128 128),Z1818,Z1818⟩,⟨(R u53 Z2722 53),(R (R Z7391 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z175,Z3868,Z175,Z175⟩,⟨Z1167,Z5307,Z1167,Z1167⟩,⟨Z2033,Z6458,Z2033,Z2033⟩,⟨(R (R Z2911 u116 116) u128 128),(R (R Z7622 u64 64) u128 128),(R (R Z2911 u116 116) u128 128),(R (R Z2911 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z424 65),Z4302,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1347,(R Z5507 u63 63),Z1347,Z1347⟩,⟨Z2233,(R (R Z6730 u64 64) u128 128),Z2233,Z2233⟩,⟨Z3158,(R (R (R Z7842 u64 64) u116 116) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),(R Z4579 u106 106),(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨(R u96 (R u78 Z1538 78) 96),Z5794,(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,⟨(R u79 Z2440 79),(R Z6999 u116 116),(R u79 Z2440 79),(R u79 Z2440 79)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3739,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z987 4),(R Z5130 u86 86),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1862 68),Z6210,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2744 117),(R (R Z7442 u80 80) u116 116),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z244,(R Z4122 u86 86),Z244,Z244⟩,⟨(R Z1207 u32 32),(R Z5371 u103 103),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u57 Z2089 57),Z6546,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2941 121),(R (R (R Z7687 u64 64) u116 116) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z493,Z4361,Z493,Z493⟩,⟨Z1387,(R Z5686 u63 63),Z1387,Z1387⟩,⟨(R Z2268 u48 48),Z6808,(R Z2268 u48 48),(R Z2268 u48 48)⟩,Z3263⟩,⟨⟨(R (R u79 Z752 79) u80 80),(R Z4617 u63 63),(R (R u79 Z752 79) u80 80),(R (R u79 Z752 79) u80 80)⟩,⟨(R u96 Z1633 96),Z5829,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z7067 u64 64) u128 128),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3546⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3786,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1077,(R Z5178 u86 86),Z1077,Z1077⟩,⟨Z1935,(R Z6314 u80 80),Z1935,Z1935⟩,⟨(R u53 Z2763 53),(R (R (R (R Z7488 u64 64) u80 80) u116 116) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z330 u103 103),(R (R Z4187 u63 63) u86 86),(R Z330 u103 103),(R Z330 u103 103)⟩,⟨(R u121 Z1276 121),(R Z5407 u63 63),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2147,Z6606,Z2147,Z2147⟩,⟨(R u57 Z3014 57),Z7744,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4498,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1416 u32 32),(R Z5729 u103 103),(R Z1416 u32 32),(R Z1416 u32 32)⟩,⟨(R Z2320 u61 61),(R (R Z6873 u64 64) u128 128),(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3375⟩,⟨⟨Z833,Z4681,Z833,Z833⟩,⟨(R u65 Z1694 65),Z5864,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2611,(R Z7143 u116 116),Z2611,Z2611⟩,Z3585⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3828,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1132,(R Z5257 u63 63),Z1132,Z1132⟩,⟨Z1971,Z6378,Z1971,Z1971⟩,⟨(R u117 Z2836 117),(R (R Z7551 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4252 u63 63),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1317,(R Z5465 u106 106),Z1317,Z1317⟩,⟨Z2202,Z6674,Z2202,Z2202⟩,⟨(R (R Z3073 u58 58) u64 64),(R Z7801 u116 116),(R (R Z3073 u58 58) u64 64),(R (R Z3073 u58 58) u64 64)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R Z4549 u63 63) u103 103),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1435,(R (R Z5767 u63 63) u106 106),Z1435,Z1435⟩,⟨(R u78 Z2383 78),(R (R (R Z6945 u64 64) u80 80) u128 128),(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3427⟩,⟨⟨(R Z911 u86 86),(R Z4705 u63 63),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R Z1760 u106 106),Z6002,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2669,Z7244,Z2669,Z2669⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3715,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z966,(R Z5070 u86 86),Z966,Z966⟩,⟨(R u4 Z1828 4),Z6126,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2728 53),(R Z7407 u80 80),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u1 Z182 1),Z3876,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1176,Z5315,Z1176,Z1176⟩,⟨(R Z2052 u48 48),(R (R Z6489 u64 64) u128 128),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z2927 57),Z7633,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4310 u63 63),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1358,(R Z5666 u106 106),Z1358,Z1358⟩,⟨Z2237,Z6744,Z2237,Z2237⟩,⟨(R (R Z3182 u61 61) u64 64),(R (R (R Z7852 u64 64) u116 116) u128 128),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z703 78),(R (R Z4585 u63 63) u106 106),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1553,Z5807,Z1553,Z1553⟩,⟨(R u112 Z2482 112),(R (R Z7008 u64 64) u128 128),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3500⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3750,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1002 68),(R (R Z5139 u86 86) u103 103),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u53 Z1885 53),(R (R Z6232 u64 64) u128 128),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2749 117),(R (R (R Z7460 u64 64) u80 80) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u78 Z256 78),(R (R Z4149 u86 86) u106 106),(R u78 Z256 78),(R u78 Z256 78)⟩,⟨(R u96 Z1217 96),(R (R Z5381 u63 63) u106 106),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u57 Z2097 57),(R (R Z6565 u64 64) u128 128),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2945 121),Z7708,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4366 u63 63),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1391,(R Z5697 u63 63),Z1391,Z1391⟩,⟨Z2276,Z6823,Z2276,Z2276⟩,Z3323⟩,⟨⟨(R (R u79 Z756 79) u80 80),Z4629,(R (R u79 Z756 79) u80 80),(R (R u79 Z756 79) u80 80)⟩,⟨(R u96 (R Z1653 u80 80) 96),(R Z5836 u63 63),(R u96 (R Z1653 u80 80) 96),(R u96 (R Z1653 u80 80) 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7078 u80 80),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3566⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3795,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1088,(R (R Z5186 u63 63) u86 86),Z1088,Z1088⟩,⟨Z1942,(R Z6330 u80 80),Z1942,Z1942⟩,⟨(R u117 Z2784 117),Z7506,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4206,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1291,(R Z5411 u63 63),Z1291,Z1291⟩,⟨(R Z2157 u58 58),(R (R Z6628 u64 64) u128 128),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u121 Z3028 121),(R (R Z7753 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4506,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 Z1421 96),(R (R Z5746 u63 63) u103 103),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2345,(R (R (R Z6883 u64 64) u116 116) u128 128),Z2345,Z2345⟩,Z3384⟩,⟨⟨(R u65 Z849 65),Z4688,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1712,(R Z5868 u63 63),Z1712,Z1712⟩,⟨Z2634,(R Z7156 u116 116),Z2634,Z2634⟩,Z3593⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3835,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1139,(R Z5271 u106 106),Z1139,Z1139⟩,⟨Z1975,Z6406,Z1975,Z1975⟩,⟨Z2859,(R (R Z7563 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z389 1),Z4267,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1328,(R Z5480 u63 63),Z1328,Z1328⟩,⟨Z2210,(R (R Z6686 u64 64) u128 128),Z2210,Z2210⟩,⟨(R (R Z3078 u58 58) u64 64),(R (R Z7811 u64 64) u128 128),(R (R Z3078 u58 58) u64 64),(R (R Z3078 u58 58) u64 64)⟩⟩,⟨⟨(R u79 Z638 79),(R Z4553 u106 106),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u29 Z1450 29),(R Z5777 u106 106),(R u29 Z1450 29),(R u29 Z1450 29)⟩,⟨(R u112 (R u78 Z2390 78) 112),Z6965,(R u112 (R u78 Z2390 78) 112),(R u112 (R u78 Z2390 78) 112)⟩,Z3445⟩,⟨⟨(R Z916 u86 86),Z4713,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R Z1764 u106 106),Z6013,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2675,(R (R Z7277 u64 64) u128 128),Z2675,Z2675⟩,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3677,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z938,Z4721,Z938,Z938⟩,⟨Z1789,Z6050,Z1789,Z1789⟩,⟨Z2681,(R (R (R Z7306 u64 64) u80 80) u128 128),Z2681,Z2681⟩⟩,⟨⟨(R u68 Z168 68),Z3854,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1155,(R Z5291 u63 63),Z1155,Z1155⟩,⟨Z1986,Z6426,Z1986,Z1986⟩,⟨(R Z2883 u64 64),(R (R Z7577 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u1 Z401 1),Z4290,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1336,Z5495,Z1336,Z1336⟩,⟨Z2220,(R (R Z6700 u64 64) u128 128),Z2220,Z2220⟩,⟨(R Z3101 u128 128),(R (R Z7822 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4568 u106 106),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R (R u29 Z1472 29) u61 61),(R (R Z5782 u63 63) u106 106),(R (R u29 Z1472 29) u61 61),(R (R u29 Z1472 29) u61 61)⟩,⟨(R (R (R Z2424 u15 15) u48 48) u63 63),Z6978,(R (R (R Z2424 u15 15) u48 48) u63 63),(R (R (R Z2424 u15 15) u48 48) u63 63)⟩,Z3473⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3727,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z973 4),(R Z5082 u86 86),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1837 4),Z6150,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2737 117),(R Z7424 u80 80),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z207 65),Z3906,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1182,Z5355,Z1182,Z1182⟩,⟨(R u112 Z2071 112),Z6509,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u121 Z2933 121),(R (R Z7659 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4330 u106 106),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1370,Z5672,Z1370,Z1370⟩,⟨Z2242,(R Z6787 u80 80),Z2242,Z2242⟩,(R Z3207 u128 128)⟩,⟨⟨(R u79 Z745 79),Z4599,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u96 Z1586 96),(R Z5813 u63 63),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R (R u112 (R Z2503 u80 80) 112) u128 128),(R (R Z7030 u64 64) u128 128),(R (R u112 (R Z2503 u80 80) 112) u128 128),(R (R u112 (R Z2503 u80 80) 112) u128 128)⟩,Z3530⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3775,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1027 53),(R Z5157 u86 86),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1914 117),(R (R Z6289 u64 64) u128 128),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2756 53),(R (R (R Z7473 u64 64) u80 80) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z291,(R Z4170 u86 86),Z291,Z291⟩,⟨(R u57 Z1239 57),Z5394,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2128 121),Z6577,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2979 121),(R (R Z7722 u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u79 Z538 79),(R Z4474 u106 106),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1397,(R Z5704 u63 63),Z1397,Z1397⟩,⟨Z2295,Z6835,Z2295,Z2295⟩,Z3341⟩,⟨⟨(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48),(R Z4647 u63 63),(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48),(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z5857,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨(R Z2584 u58 58),(R (R Z7106 u64 64) u128 128),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3574⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3805,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1098,Z5196,Z1098,Z1098⟩,⟨Z1948,(R (R (R Z6348 u64 64) u80 80) u128 128),Z1948,Z1948⟩,⟨(R u53 Z2809 53),(R (R Z7530 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z351 4),Z4238,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1302,(R Z5416 u63 63),Z1302,Z1302⟩,⟨Z2189,(R (R Z6652 u64 64) u128 128),Z2189,Z2189⟩,⟨(R u121 Z3039 121),(R (R (R Z7768 u64 64) u116 116) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4513 u103 103) u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 Z1426 96),(R Z5755 u106 106),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2354,Z6910,Z2354,Z2354⟩,Z3415⟩,⟨⟨Z875,Z4696,Z875,Z875⟩,⟨Z1726,Z5954,Z1726,Z1726⟩,⟨(R Z2660 u116 116),(R (R Z7187 u64 64) u128 128),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3692,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z950,(R Z4727 u63 63),Z950,Z950⟩,⟨Z1815,Z6078,Z1815,Z1815⟩,⟨Z2690,(R (R Z7352 u64 64) u128 128),Z2690,Z2690⟩⟩,⟨⟨(R u68 Z172 68),Z3861,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1161,(R Z5302 u63 63),Z1161,Z1161⟩,⟨Z2000,(R (R Z6446 u64 64) u128 128),Z2000,Z2000⟩,⟨(R (R Z2907 u116 116) u128 128),Z7601,(R (R Z2907 u116 116) u128 128),(R (R Z2907 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z418 65),Z4294,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1340,(R Z5502 u63 63),Z1340,Z1340⟩,⟨Z2225,(R Z6716 u80 80),Z2225,Z2225⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R (R Z7832 u64 64) u116 116) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u78 Z696 78),(R Z4573 u106 106),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u29 Z1507 29),(R (R Z5788 u63 63) u106 106),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u112 Z2433 112),(R Z6990 u116 116),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3483⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3735,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z982 4),(R Z5100 u86 86),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1853 68),Z6182,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2741 117),(R Z7435 u80 80),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3958,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1195,Z5361,Z1195,Z1195⟩,⟨(R Z2079 u103 103),(R (R Z6529 u64 64) u128 128),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u121 Z2937 121),(R (R Z7681 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u78 Z472 78),Z4350,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1377,(R Z5679 u63 63),Z1377,Z1377⟩,⟨Z2258,Z6800,Z2258,Z2258⟩,(R Z3259 u128 128)⟩,⟨⟨(R u79 Z749 79),Z4606,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u79 Z1596 79),Z5825,(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7038 u80 80),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3539⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3782,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1062 117),(R Z5169 u86 86),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1929,(R Z6306 u80 80),Z1929,Z1929⟩,⟨(R u53 Z2760 53),(R (R (R Z7482 u64 64) u80 80) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z306 u15 15),(R Z4182 u86 86),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R u121 Z1265 121),Z5404,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2141,(R Z6594 u116 116),Z2141,Z2141⟩,⟨(R u57 Z3002 57),(R (R Z7731 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4493,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1409,(R (R Z5711 u103 103) u106 106),Z1409,Z1409⟩,⟨Z2313,(R (R Z6862 u64 64) u128 128),Z2313,Z2313⟩,Z3355⟩,⟨⟨(R u1 Z817 1),Z4676,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1680,(R Z5861 u63 63),Z1680,Z1680⟩,⟨(R Z2608 u116 116),Z7124,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3581⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3823,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1102,Z5216,Z1102,Z1102⟩,⟨Z1963,Z6362,Z1963,Z1963⟩,⟨(R u53 Z2822 53),(R Z7544 u116 116),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z366 68),Z4248,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1312 u58 58),(R Z5456 u103 103),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2195,(R (R Z6669 u64 64) u128 128),Z2195,Z2195⟩,⟨Z3060,(R (R Z7795 u64 64) u128 128),Z3060,Z3060⟩⟩,⟨⟨Z599,(R Z4540 u103 103),Z599,Z599⟩,⟨(R u96 Z1431 96),(R Z5764 u106 106),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u112 Z2376 112),(R Z6934 u80 80),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3422⟩,⟨⟨Z888,Z4701,Z888,Z888⟩,⟨Z1736,(R Z5969 u80 80),Z1736,Z1736⟩,⟨Z2665,(R (R Z7214 u64 64) u128 128),Z2665,Z2665⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3710,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z958,(R Z4731 u63 63),Z958,Z958⟩,⟨(R u4 Z1822 4),Z6102,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2724 53),(R (R (R Z7397 u64 64) u116 116) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3873,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1169,(R Z5309 u63 63),Z1169,Z1169⟩,⟨Z2034,Z6460,Z2034,Z2034⟩,⟨(R u57 Z2920 57),(R (R Z7626 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4303,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1348,(R Z5508 u63 63),Z1348,Z1348⟩,⟨Z2234,Z6734,Z2234,Z2234⟩,⟨(R (R (R Z3179 u58 58) u61 61) u64 64),(R (R Z7845 u64 64) u128 128),(R (R (R Z3179 u58 58) u61 61) u64 64),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),(R Z4580 u106 106),(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨(R u96 Z1539 96),(R Z5795 u63 63),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u79 Z2443 79),(R (R Z7000 u64 64) u128 128),(R u79 Z2443 79),(R u79 Z2443 79)⟩,Z3493⟩⟩,⟨⟨⟨Z35,Z3741,Z35,Z35⟩,⟨(R u4 Z989 4),(R Z5134 u86 86),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1871,Z6218,Z1871,Z1871⟩,⟨(R u117 Z2745 117),(R (R (R Z7443 u64 64) u80 80) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z249 u14 14),(R Z4126 u86 86),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R Z1208 u32 32),(R (R Z5372 u63 63) u103 103),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u57 Z2091 57),Z6553,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2942 121),(R (R Z7696 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z514 u15 15),Z4362,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1388,Z5693,Z1388,Z1388⟩,⟨(R u112 Z2273 112),Z6812,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3317⟩,⟨⟨(R (R u79 Z753 79) u80 80),(R Z4618 u63 63),(R (R u79 Z753 79) u80 80),(R (R u79 Z753 79) u80 80)⟩,⟨(R u96 Z1634 96),Z5830,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7071 u80 80),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3548⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3787,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1081,(R Z5179 u86 86),Z1081,Z1081⟩,⟨Z1937,(R Z6317 u80 80),Z1937,Z1937⟩,⟨(R u117 Z2780 117),Z7491,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z334,(R (R Z4188 u63 63) u86 86),Z334,Z334⟩,⟨(R u121 Z1277 121),Z5408,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2149,Z6613,Z2149,Z2149⟩,⟨(R u57 Z3015 57),Z7745,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4500,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1418,(R (R Z5731 u63 63) u103 103),Z1418,Z1418⟩,⟨(R Z2321 u61 61),(R (R Z6877 u64 64) u128 128),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3376⟩,⟨⟨(R u65 Z840 65),Z4682,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1698 65),(R Z5865 u63 63),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2613,Z7146,Z2613,Z2613⟩,Z3586⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3829,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1134,(R Z5262 u103 103),Z1134,Z1134⟩,⟨Z1972,(R Z6394 u116 116),Z1972,Z1972⟩,⟨(R u117 Z2843 117),(R (R Z7556 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4254,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1322,(R Z5467 u106 106),Z1322,Z1322⟩,⟨Z2204,Z6677,Z2204,Z2204⟩,⟨(R (R Z3074 u58 58) u64 64),(R (R Z7802 u64 64) u128 128),(R (R Z3074 u58 58) u64 64),(R (R Z3074 u58 58) u64 64)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),(R (R Z4550 u63 63) u103 103),(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨(R u96 Z1438 96),(R Z5774 u106 106),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u78 Z2384 78),Z6955,(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3428⟩,⟨⟨(R Z913 u86 86),(R Z4706 u63 63),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1761,Z6006,Z1761,Z1761⟩,⟨Z2671,(R (R Z7247 u64 64) u128 128),Z2671,Z2671⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3716,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z967,(R (R Z5072 u63 63) u86 86),Z967,Z967⟩,⟨(R u4 Z1831 4),Z6142,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2731 53),(R (R Z7409 u80 80) u116 116),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3877,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1177,Z5324,Z1177,Z1177⟩,⟨(R Z2055 u48 48),(R (R Z6490 u64 64) u128 128),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R (R (R u57 Z2929 57) u58 58) u61 61),(R (R Z7642 u64 64) u128 128),(R (R (R u57 Z2929 57) u58 58) u61 61),(R (R (R u57 Z2929 57) u58 58) u61 61)⟩⟩,⟨⟨Z436,(R Z4311 u63 63),Z436,Z436⟩,⟨Z1359,(R Z5667 u106 106),Z1359,Z1359⟩,⟨Z2238,(R (R Z6747 u64 64) u128 128),Z2238,Z2238⟩,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R (R u78 Z704 78) u80 80),(R (R Z4586 u63 63) u106 106),(R (R u78 Z704 78) u80 80),(R (R u78 Z704 78) u80 80)⟩,⟨(R u29 Z1564 29),Z5809,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u112 Z2485 112),(R (R Z7015 u64 64) u128 128),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3501⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3753,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1004 68),(R (R (R Z5147 u63 63) u86 86) u103 103),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u53 Z1891 53),Z6254,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2752 117),(R Z7462 u80 80),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u78 Z263 78),(R (R Z4150 u86 86) u106 106),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u96 Z1226 96),Z5382,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u121 Z2121 121),(R (R Z6566 u64 64) u128 128),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2973 121),(R (R Z7711 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u79 Z525 79),(R Z4367 u63 63),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1392,Z5698,Z1392,Z1392⟩,⟨Z2278,Z6825,Z2278,Z2278⟩,Z3331⟩,⟨⟨(R u79 Z757 79),Z4637,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z5837 u63 63),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2560,(R (R (R Z7081 u64 64) u80 80) u128 128),Z2560,Z2560⟩,Z3568⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3797,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1090,(R (R Z5189 u63 63) u86 86),Z1090,Z1090⟩,⟨Z1944,(R Z6333 u80 80),Z1944,Z1944⟩,⟨(R u117 Z2785 117),(R (R Z7511 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4213 u106 106),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1294,Z5412,Z1294,Z1294⟩,⟨(R Z2159 u58 58),Z6634,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u121 Z3029 121),(R (R Z7758 u64 64) u128 128),(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4509 u63 63),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1422,(R Z5747 u103 103),Z1422,Z1422⟩,⟨Z2346,(R Z6899 u116 116),Z2346,Z2346⟩,Z3385⟩,⟨⟨(R u65 Z851 65),(R Z4689 u63 63),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1717,Z5869,Z1717,Z1717⟩,⟨Z2635,(R (R Z7157 u64 64) u128 128),Z2635,Z2635⟩,Z3594⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3837,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1143,(R (R Z5276 u63 63) u106 106),Z1143,Z1143⟩,⟨Z1976,Z6410,Z1976,Z1976⟩,⟨Z2865,(R (R Z7565 u64 64) u128 128),Z2865,Z2865⟩⟩,⟨⟨(R u1 Z392 1),(R Z4270 u103 103),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1329,Z5482,Z1329,Z1329⟩,⟨Z2212,Z6689,Z2212,Z2212⟩,⟨Z3088,(R (R Z7814 u64 64) u128 128),Z3088,Z3088⟩⟩,⟨⟨(R u79 Z640 79),(R Z4556 u106 106),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u29 Z1455 29),(R (R Z5778 u63 63) u106 106),(R u29 Z1455 29),(R u29 Z1455 29)⟩,⟨(R u78 Z2394 78),Z6967,(R u78 Z2394 78),(R u78 Z2394 78)⟩,Z3469⟩,⟨⟨Z917,Z4714,Z917,Z917⟩,⟨Z1765,Z6018,Z1765,Z1765⟩,⟨Z2677,(R (R Z7282 u64 64) u128 128),Z2677,Z2677⟩,Z3651⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29030 ok29030)
