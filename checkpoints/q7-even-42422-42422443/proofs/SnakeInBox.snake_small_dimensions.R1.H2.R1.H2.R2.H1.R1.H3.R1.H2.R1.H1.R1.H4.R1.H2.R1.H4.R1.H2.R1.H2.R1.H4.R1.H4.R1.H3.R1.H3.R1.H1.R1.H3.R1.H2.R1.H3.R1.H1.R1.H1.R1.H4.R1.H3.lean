import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s40321 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309875) (lf 1153022671488221232) (lf 90117)) (node (lf 88255274414891845003001860) (lf 1135033558256893957) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8486466154191170060422) (lf 9372081008709192351820) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108608659625) (lf 124807723860036) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 1812045835) (lf 3539291) (lf 140750239809598) (lf 1812045835)) (node (lf 11068532859376786243596) (lf 1144027563506122780) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 8707854109071898132620) (lf 9371972930014716657754) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040927409) (lf 1153022669072302092) (lf 16040927409) (lf 16040927409))) (node (node (lf 1543675923) (lf 8926167068) (lf 1543675923) (lf 1543675923)) (node (lf 11363716797751741415444) (lf 9298122878036193493036) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 102762974708232082422267924) (lf 124809334915092) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8121147479) (lf 1153049057485979662) (lf 8121147479) (lf 8121147479))) (node (node (lf 7969822190145161576596) (lf 1144016568994218042) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1135011022429913260) (lf 927843783457488954) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 14832836817) (lf 140754334023716) (lf 14832836817) (lf 14832836817)) (node (lf 3195139) (lf 846773497304055834) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1335435) (lf 3408193) (lf 990910677089189936) (lf 1335435)) (node (lf 10847144904496058220550) (lf 810742494416699420) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14564270279) (lf 9371927887421373104206) (lf 14564270279) (lf 14564270279)) (node (lf 109412288176133264657432618) (lf 138002668699728) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 24740957888523) (lf 3457383) (lf 990910678565584966) (lf 24740957888523)) (node (lf 6936768500368374268044) (lf 1135026961187029020) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 113813078204559) (lf 1022395190134030348) (lf 113813078204559) (lf 113813078204559)) (node (lf 1071986469257216176) (lf 1153030365653811212) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 29139004465171) (lf 139646903238684) (lf 29139004465171) (lf 29139004465171)) (node (lf 9002857884217955877012) (lf 7527109350565335220276) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441649815) (lf 1022435872735952918) (lf 119311441649815) (lf 119311441649815)) (node (lf 113643491687329514818043960) (lf 846773496901402644) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 120409073868939) (lf 1135020364721520718) (lf 120409073868939) (lf 120409073868939)) (node (lf 3825606689) (lf 8412679170193105797178) (lf 3825606689) (lf 3825606689)) (node (lf 827491) (lf 1022421580829409328) (lf 827491) (lf 827491)) (node (lf 3195149) (lf 140747823890458) (lf 3195149) (lf 3195149)))) (node (node (node (lf 319495) (lf 3440973) (lf 1153040264211398712) (lf 319495)) (node (lf 11342766245) (lf 981883680853491740) (lf 11342766245) (lf 11342766245)) (node (lf 6107521091) (lf 1026940568519524436) (lf 6107521091) (lf 6107521091)) (node (lf 1941613) (lf 127558583386206) (lf 1941613) (lf 1941613))) (node (node (lf 918828891447050372) (lf 3252619) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11142328850567259275278) (lf 8043618180232095678508) (lf 11142328850567259275278) (lf 11142328850567259275278)) (node (lf 1513254010118275088) (lf 1022431474018287628) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 2056437) (lf 990876589946519566) (lf 2056437) (lf 2056437))) (node (node (lf 1252013892092182534) (lf 1144008872278605868) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 1107989974287171734) (lf 927840487338524724) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 66526426865689) (lf 124809334964250) (lf 66526426865689) (lf 66526426865689)) (node (lf 1711436586065756268) (lf 7969876226739257507860) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10403111055) (lf 139646903238740) (lf 10403111055) (lf 10403111055)) (node (lf 46734412128323) (lf 9371981919621785370682) (lf 46734412128323) (lf 46734412128323)) (node (lf 128108474179749) (lf 1022425979412856888) (lf 128108474179749) (lf 128108474179749)) (node (lf 3211543) (lf 1153029267484344352) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1253511) (lf 3490133) (lf 120960776110168) (lf 1253511)) (node (lf 352267) (lf 927853678659469340) (lf 352267) (lf 352267)) (node (lf 12249124497688531386380) (lf 8486484176279750525014) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 15906480301) (lf 1153002877862707212) (lf 15906480301) (lf 15906480301))) (node (node (lf 5435957261) (lf 3539325) (lf 5435957261) (lf 5435957261)) (node (lf 1482931) (lf 7896134299634698403884) (lf 1482931) (lf 1482931)) (node (lf 5704933443) (lf 138003474399246) (lf 5704933443) (lf 5704933443)) (node (lf 8121131109) (lf 1153025967741452302) (lf 8121131109) (lf 8121131109))) (node (node (lf 2214797333) (lf 102263507550266) (lf 2214797333) (lf 2214797333)) (node (lf 11585104749883086422042) (lf 9298140896832749518900) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1126020867820241050) (lf 124805307940896) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 14093884496544902529118) (lf 990888685111476246) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 2617548835) (lf 119855693889626) (lf 2617548835) (lf 2617548835)) (node (lf 1630279) (lf 1144026463994544204) (lf 1630279) (lf 1630279)) (node (lf 131407143297191) (lf 16846127292) (lf 131407143297191) (lf 131407143297191)) (node (lf 3326241) (lf 7674701308757696561188) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 548875) (lf 3506485) (lf 120958896963632) (lf 548875)) (node (lf 125905692565667) (lf 1144040757645852679) (lf 125905692565667) (lf 125905692565667)) (node (lf 4899528773) (lf 1035941170838667342) (lf 4899528773) (lf 4899528773)) (node (lf 15638241449) (lf 140750642700356) (lf 15638241449) (lf 15638241449))) (node (node (lf 5033385995) (lf 3318163) (lf 990906280384790596) (lf 5033385995)) (node (lf 103915460059301) (lf 126450682986524) (lf 103915460059301) (lf 103915460059301)) (node (lf 52232238784587) (lf 1135026961187274842) (lf 52232238784587) (lf 52232238784587)) (node (lf 17248919785) (lf 120958896668684) (lf 17248919785) (lf 17248919785))) (node (node (lf 3422740499) (lf 119852807454725) (lf 3422740499) (lf 3422740499)) (node (lf 134702859493557) (lf 981879284820557868) (lf 134702859493557) (lf 134702859493557)) (node (lf 52232775721031) (lf 140752723279892) (lf 52232775721031) (lf 52232775721031)) (node (lf 17114783975) (lf 1153003977911222292) (lf 17114783975) (lf 17114783975))) (node (node (lf 50029725442059) (lf 112159112495180) (lf 50029725442059) (lf 50029725442059)) (node (lf 1564735) (lf 8486430117691059191866) (lf 1564735) (lf 1564735)) (node (lf 14832771233) (lf 138001327112230) (lf 14832771233) (lf 14832771233)) (node (lf 3326211) (lf 1153022670011826202) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1597603) (lf 3490115) (lf 140749300285488) (lf 1597603)) (node (lf 1035920284480454790) (lf 94563637493788) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15638012101) (lf 1035941172046774350) (lf 15638012101) (lf 15638012101)) (node (lf 1941707) (lf 124809335472216) (lf 1941707) (lf 1941707))) (node (node (lf 42334217707533) (lf 3391851) (lf 140752253927494) (lf 42334217707533)) (node (lf 8707709974640019669132) (lf 1135032458745249820) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8781587041621250719886) (lf 1022401787203895308) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 974965) (lf 990910674673270796) (lf 974965) (lf 974965))) (node (node (lf 46731190542357) (lf 837764097616855084) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819308695) (lf 8486340042399976734772) (lf 12819308695) (lf 12819308695)) (node (lf 972895731106496662) (lf 140752723296278) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1040507) (lf 846777894947979284) (lf 1040507) (lf 1040507))) (node (node (lf 15944730714125) (lf 1144027563506122759) (lf 15944730714125) (lf 15944730714125)) (node (lf 175925618933792) (lf 9371909862027747311674) (lf 175925618933792) (lf 175925618933792)) (node (lf 1892579) (lf 1022435874480783408) (lf 1892579) (lf 1892579)) (node (lf 3162383) (lf 7969786161343779700768) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1368199) (lf 3359055) (lf 891817192441036862) (lf 1368199)) (node (lf 11879653541) (lf 1135006070465789980) (lf 11879653541) (lf 11879653541)) (node (lf 14698520779) (lf 1144034160575987796) (lf 14698520779) (lf 14698520779)) (node (lf 8389501005) (lf 5903597691702104670220) (lf 8389501005) (lf 8389501005))) (node (node (lf 9961593089371192508422) (lf 3449251) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 401449) (lf 9297996777246626889772) (lf 401449) (lf 401449)) (node (lf 14027448521) (lf 1044959917515800588) (lf 14027448521) (lf 14027448521)) (node (lf 2056439) (lf 1153011674090078222) (lf 2056439) (lf 2056439))) (node (node (lf 118207768879251) (lf 918833288956182580) (lf 118207768879251) (lf 118207768879251)) (node (lf 8120639529) (lf 981883680853753908) (lf 8120639529) (lf 8120639529)) (node (lf 14564384969) (lf 140752723329050) (lf 14564384969) (lf 14564384969)) (node (lf 141304224653501) (lf 1153030366190682132) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 87971266216078) (lf 1026938371710943318) (lf 87971266216078) (lf 87971266216078)) (node (lf 55531042054213) (lf 927853679062138956) (lf 55531042054213) (lf 55531042054213)) (node (lf 8707908163813707907236) (lf 124806918553656) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3326231) (lf 990910676015448096) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1253509) (lf 3473751) (lf 17181671612) (lf 1253509)) (node (lf 12550758563) (lf 1026932871938015260) (lf 12550758563) (lf 12550758563)) (node (lf 112713566560397) (lf 8486529212276024311894) (lf 112713566560397) (lf 112713566560397)) (node (lf 909415) (lf 846761401736445964) (lf 909415) (lf 909415))) (node (node (lf 9731956877) (lf 3441023) (lf 9731956877) (lf 9731956877)) (node (lf 1532083) (lf 9298086849239174463532) (lf 1532083) (lf 1532083)) (node (lf 6107586579) (lf 140754333843470) (lf 6107586579) (lf 6107586579)) (node (lf 8389566549) (lf 882783598598979598) (lf 8389566549) (lf 8389566549))) (node (node (lf 5972959257) (lf 1035930175722176519) (lf 5972959257) (lf 5972959257)) (node (lf 103916399583387) (lf 9371981916323250487348) (lf 103916399583387) (lf 103916399583387)) (node (lf 14832853197) (lf 1022408385884373028) (lf 14832853197) (lf 14832853197)) (node (lf 115457101795695841518534718) (lf 1153025968278323222) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 11208532131) (lf 1144034161046044762) (lf 11208532131) (lf 11208532131)) (node (lf 98531217785703672605851654) (lf 9298122895628379537484) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1908841) (lf 1022424880303865918) (lf 1908841) (lf 1908841)) (node (lf 3326245) (lf 792724800190939174) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1138821) (lf 3359035) (lf 990896383437815856) (lf 1138821)) (node (lf 125906229502117) (lf 138547525812344) (lf 125906229502117) (lf 125906229502117)) (node (lf 5436416069) (lf 8043744299713359953998) (lf 5436416069) (lf 5436416069)) (node (lf 893003) (lf 124809335324742) (lf 893003) (lf 893003))) (node (node (lf 13624254603) (lf 3391845) (lf 972885277960503364) (lf 13624254603)) (node (lf 97318390243469) (lf 981902372551442460) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232238784527) (lf 9371981942711529554020) (lf 52232238784527) (lf 52232238784527)) (node (lf 17248919729) (lf 855760901323079692) (lf 17248919729) (lf 17248919729))) (node (node (lf 12013707411) (lf 125353386082332) (lf 12013707411) (lf 12013707411)) (node (lf 103915996881045) (lf 9298185928430976794668) (lf 103915996881045) (lf 103915996881045)) (node (lf 52232641372183) (lf 1022408384944848918) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023655) (lf 6789122476433113088020) (lf 2023655) (lf 2023655))) (node (node (lf 10404224881745549475850) (lf 1135019265344110668) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 8523341883) (lf 963872580610719802) (lf 8523341883) (lf 8523341883)) (node (lf 17248755873) (lf 1130522264866586662) (lf 17248755873) (lf 17248755873)) (node (lf 3547567) (lf 140750106083354) (lf 3547567) (lf 3547567)))) (node (node (node (lf 303109) (lf 3260741) (lf 120958897029176) (lf 303109)) (node (lf 3825541159) (lf 94566053412892) (lf 3825541159) (lf 3825541159)) (node (lf 8560262142083443769540) (lf 1144027563506466894) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1958091) (lf 1130531064315183192) (lf 1958091) (lf 1958091))) (node (node (lf 81000834017446539126980612) (lf 3539307) (lf 120960238469200) (lf 81000834017446539126980612)) (node (lf 7449485351) (lf 1144040757645852700) (lf 7449485351) (lf 7449485351)) (node (lf 1712209) (lf 792710506875322380) (lf 1712209) (lf 1712209)) (node (lf 974947) (lf 6789068429939049660430) (lf 974947) (lf 974947))) (node (node (lf 83418980840614172431630340) (lf 1026915279751708677) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12819259559) (lf 918833285667848244) (lf 12819259559) (lf 12819259559)) (node (lf 1108003719927611542) (lf 1022413882771505178) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2089211) (lf 1153022669609173012) (lf 2089211) (lf 2089211))) (node (node (lf 1279038238836817932) (lf 125353251864660) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 97322144410151951708749891) (lf 9298140900131284402234) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 59930430971941) (lf 138003474677808) (lf 59930430971941) (lf 59930430971941)) (node (lf 3326223) (lf 1153022670414479392) (lf 3326223) (lf 3326223)))) (node (node (node (lf 204817) (lf 3244369) (lf 140750240579646) (lf 204817)) (node (lf 15637815465) (lf 102260219002908) (lf 15637815465) (lf 15637815465)) (node (lf 13893197963) (lf 1144039658134208596) (lf 13893197963) (lf 13893197963)) (node (lf 2072813) (lf 1152999579327774732) (lf 2072813) (lf 2072813))) (node (node (lf 927820697673220230) (lf 3187075) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 97318323159184) (lf 7896125292435443646508) (lf 97318323159184) (lf 97318323159184)) (node (lf 14027432137) (lf 1022399588314824718) (lf 14027432137) (lf 14027432137)) (node (lf 2056419) (lf 792711606051405838) (lf 2056419) (lf 2056419))) (node (node (lf 14429642899) (lf 981883683739484212) (lf 14429642899) (lf 14429642899)) (node (lf 12416622745) (lf 8043744285419708792884) (lf 12416622745) (lf 12416622745)) (node (lf 12765696389844703002698) (lf 1022418281220735008) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 139104664395965) (lf 140752253517844) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 104463940632718) (lf 117656670634070) (lf 104463940632718) (lf 104463940632718)) (node (lf 97926681115943860034904068) (lf 9298086866831360507980) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 57731273252903) (lf 138001461510206) (lf 57731273252903) (lf 57731273252903)) (node (lf 3375389) (lf 1153012775078117412) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1384593) (lf 3227993) (lf 990899682912272446) (lf 1384593)) (node (lf 26941055131685) (lf 1144026463994478620) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510062301325) (lf 1035945570093285462) (lf 121510062301325) (lf 121510062301325)) (node (lf 1958119) (lf 7674566187574735667212) (lf 1958119) (lf 1958119))) (node (node (lf 10805715085) (lf 94560953008135) (lf 10805715085) (lf 10805715085)) (node (lf 12550824083) (lf 1026915279752036396) (lf 12550824083) (lf 12550824083)) (node (lf 14698569923) (lf 1022408384810631188) (lf 14698569923) (lf 14698569923)) (node (lf 7852433461) (lf 990906276760911886) (lf 7852433461) (lf 7852433461))) (node (node (lf 12416393367) (lf 102262634921991) (lf 12416393367) (lf 12416393367)) (node (lf 9224227824150619963546) (lf 7600977394952135344186) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 138553297944780) (lf 1022424878559035428) (lf 138553297944780) (lf 138553297944780)) (node (lf 1153061709118554302) (lf 1153035863883120662) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 8338730055520019054755) (lf 125353252028516) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127007486189767) (lf 9371927886321861476428) (lf 127007486189767) (lf 127007486189767)) (node (lf 66527500755017) (lf 124807321206846) (lf 66527500755017) (lf 66527500755017)) (node (lf 3440941) (lf 7674701309857208188966) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1138823) (lf 3506491) (lf 1153029268558086192) (lf 1138823)) (node (lf 8412526040113556504708) (lf 1144052852273938437) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7047094345) (lf 9298122896727891165262) (lf 7047094345) (lf 7047094345)) (node (lf 909355) (lf 1022435876628267088) (lf 909355) (lf 909355))) (node (node (lf 11476885643) (lf 3539301) (lf 140750642462788) (lf 11476885643)) (node (lf 130304007577741) (lf 1135024762163740700) (lf 130304007577741) (lf 130304007577741)) (node (lf 100949364644899552838074382) (lf 1135033558257041510) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15638077617) (lf 882782499087351820) (lf 15638077617) (lf 15638077617))) (node (node (lf 12013756563) (lf 138546786828293) (lf 12013756563) (lf 12013756563)) (node (lf 6936804533563976614036) (lf 9371981911925203976236) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511432038939215052822) (lf 1130511268676403222) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66527500640313) (lf 7231862348601457147924) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12550627467) (lf 1144026464598868044) (lf 12550627467) (lf 12550627467)) (node (lf 2089151) (lf 102262635135034) (lf 2089151) (lf 2089151)) (node (lf 140752254075040) (lf 140752723427366) (lf 140752254075040) (lf 140752254075040)) (node (lf 3227913) (lf 1153035864151556122) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1351813) (lf 3227975) (lf 7969876246530466807864) (lf 1351813)) (node (lf 7046766629) (lf 918833285130780700) (lf 7046766629) (lf 7046766629)) (node (lf 6107537483) (lf 1035945568885194836) (lf 6107537483) (lf 6107537483)) (node (lf 2056395) (lf 16846127198) (lf 2056395) (lf 2056395))) (node (node (lf 112711552835723) (lf 3391859) (lf 120960775340120) (lf 112711552835723)) (node (lf 11142328850567661961254) (lf 7600869300864496861228) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 12396576851988690042896) (lf 855760901658624012) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 811059) (lf 1153002877996924942) (lf 811059) (lf 811059))) (node (node (lf 810731505810817156) (lf 1035922481221517356) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 855785096216887446) (lf 927840484922605620) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 48934106603545) (lf 1022424877887946778) (lf 48934106603545) (lf 48934106603545)) (node (lf 1711436586065756268) (lf 103364025892884) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 12819112091) (lf 8053751815) (lf 12819112091) (lf 12819112091)) (node (lf 13624729795) (lf 9298185936127558189114) (lf 13624729795) (lf 13624729795)) (node (lf 107598678076773038304280612) (lf 140754334122032) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3277077) (lf 140750106132512) (lf 3277077) (lf 3277077)))) (node (node (node (lf 598057) (lf 3375445) (lf 140750777450566) (lf 598057)) (node (lf 3020251171) (lf 1035930175722176540) (lf 3020251171) (lf 3020251171)) (node (lf 1679437) (lf 138546787582036) (lf 1679437) (lf 1679437)) (node (lf 15906676941) (lf 7231790286609372577804) (lf 15906676941) (lf 15906676941))) (node (node (lf 3288473615) (lf 3416479) (lf 3288473615) (lf 3288473615)) (node (lf 3557187603) (lf 918828890037256236) (lf 3557187603) (lf 3557187603)) (node (lf 1712273) (lf 1022424877082640398) (lf 1712273) (lf 1712273)) (node (lf 1728691) (lf 936852086116188174) (lf 1728691) (lf 1728691))) (node (node (lf 1677910037) (lf 1135006071070359604) (lf 1677910037) (lf 1677910037)) (node (lf 34638576115739) (lf 9298122882434240004148) (lf 34638576115739) (lf 34638576115739)) (node (lf 121510733439179) (lf 1022425977802244128) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445872513900345000124) (lf 1153009475603660822) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1297054836503805968) (lf 1135024762163740679) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 8412634141899923931268) (lf 1026932871938080844) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108203214782563297027211302) (lf 124809066807384) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3178785) (lf 846777896021721124) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1646761) (lf 3391835) (lf 990910678028714046) (lf 1646761)) (node (lf 11068532859376786292772) (lf 1026933971449659420) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 130306960629901) (lf 1144031961552978006) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040911055) (lf 846773496364531724) (lf 16040911055) (lf 16040911055))) (node (node (lf 14027071633) (lf 102263641554972) (lf 14027071633) (lf 14027071633)) (node (lf 31339638464533) (lf 1144008871808499756) (lf 31339638464533) (lf 31339638464533)) (node (lf 48933972369429) (lf 1022425976996937748) (lf 48933972369429) (lf 48933972369429)) (node (lf 138554908639412) (lf 1153040261392826382) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 14563877013) (lf 1135009369000722439) (lf 14563877013) (lf 14563877013)) (node (lf 139100906021045) (lf 8486421110491804434490) (lf 139100906021045) (lf 139100906021045)) (node (lf 69825364418639) (lf 124809335046180) (lf 69825364418639) (lf 69825364418639)) (node (lf 2105599) (lf 846764701210902554) (lf 2105599) (lf 2105599))) (node (node (lf 55528894308389) (lf 1144039658604183652) (lf 55528894308389) (lf 55528894308389)) (node (lf 127008023044291) (lf 9298194953222417596492) (lf 127008023044291) (lf 127008023044291)) (node (lf 13282128667113555558440) (lf 1022431477776384068) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3359023) (lf 140748629196838) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 90119) (lf 3375413) (lf 855787295105073200) (lf 90119)) (node (lf 88255274414894044227608580) (lf 1135033558256893959) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8486466157489772093574) (lf 963883575726997582) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15638257865) (lf 138001863393348) (lf 15638257865) (lf 15638257865))) (node (node (lf 2885787659) (lf 3162463) (lf 7674737355146901635140) (lf 2885787659)) (node (lf 97318390292645) (lf 117653516222492) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854107422429315212) (lf 1035947769116541018) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17248936145) (lf 855787292689154060) (lf 17248936145) (lf 17248936145))) (node (node (lf 1812111379) (lf 9060384796) (lf 1812111379) (lf 1812111379)) (node (lf 101716973740197) (lf 9371909854331165917228) (lf 101716973740197) (lf 101716973740197)) (node (lf 12544308434414017740820) (lf 124804502634516) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8523800679) (lf 5903633724897170210836) (lf 8523800679) (lf 8523800679))) (node (node (lf 1269787) (lf 112159112200268) (lf 1269787) (lf 1269787)) (node (lf 138551150198964) (lf 7896134307331279798330) (lf 138551150198964) (lf 138551150198964)) (node (lf 17248788697) (lf 1022413883576811558) (lf 17248788697) (lf 17248788697)) (node (lf 3227907) (lf 990888685379911706) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597579) (lf 3522881) (lf 1153040263674527792) (lf 1597579)) (node (lf 11342766243) (lf 837764092583575580) (lf 11342766243) (lf 11342766243)) (node (lf 15638012103) (lf 1026933972792016974) (lf 15638012103) (lf 15638012103)) (node (lf 1958125) (lf 1044959922079203408) (lf 1958125) (lf 1958125))) (node (node (lf 42334217674763) (lf 3309929) (lf 972886377472131142) (lf 42334217674763)) (node (lf 8707709976289488486564) (lf 1144034160575987740) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 131405532684431) (lf 666609717308719116) (lf 131405532684431) (lf 131405532684431)) (node (lf 1153052362329948336) (lf 7969930265536739541004) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 46731190509587) (lf 139646432673799) (lf 46731190509587) (lf 46731190509587)) (node (lf 9002857885867424645268) (lf 7600896326860307644468) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 118211661586583) (lf 124809334931478) (lf 118211661586583) (lf 118211661586583)) (node (lf 13872496543862660726840) (lf 7010555462912068419604) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 981886983751221386) (lf 1135020364855738446) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 175926021652528) (lf 8486466146488078221370) (lf 175926021652528) (lf 175926021652528)) (node (lf 843875) (lf 1022424879364341808) (lf 843875) (lf 843875)) (node (lf 3244301) (lf 990883188224344096) (lf 3244301) (lf 3244301)))) (node (node (node (lf 581639) (lf 3457357) (lf 140752253812792) (lf 581639)) (node (lf 11879653543) (lf 1026919677798285340) (lf 11879653543) (lf 11879653543)) (node (lf 6107521035) (lf 1035947767908483156) (lf 6107521035) (lf 6107521035)) (node (lf 8389501029) (lf 17181728862) (lf 8389501029) (lf 8389501029))) (node (node (lf 918828891648401540) (lf 3375481) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1450033) (lf 8412553061706957799468) (lf 1450033) (lf 1450033)) (node (lf 14027448525) (lf 1022435872064864268) (lf 14027448525) (lf 14027448525)) (node (lf 2007267) (lf 7674566188674247294990) (lf 2007267) (lf 2007267))) (node (node (lf 10256777027746147745798) (lf 1144008871808172039) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1107989973884518550) (lf 9298086853637220974644) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 12691760790363645214744) (lf 124804905287706) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 208915598835820) (lf 990899680093700116) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 12819062935) (lf 139646433132551) (lf 12819062935) (lf 12819062935)) (node (lf 55530505150531) (lf 1135009369001230394) (lf 55530505150531) (lf 55530505150531)) (node (lf 134705543946405) (lf 1022431476971077688) (lf 134705543946405) (lf 134705543946405)) (node (lf 3227927) (lf 7674737335355692335136) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1384583) (lf 3539285) (lf 118759873036376) (lf 1384583)) (node (lf 11611234467) (lf 112155823800348) (lf 11611234467) (lf 11611234467)) (node (lf 12249124496039062568972) (lf 981902374564741206) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1957999) (lf 846759202713157644) (lf 1957999) (lf 1957999))) (node (node (lf 3288604689) (lf 3359103) (lf 3288604689) (lf 3288604689)) (node (lf 12550840499) (lf 8043708252224643252268) (lf 12550840499) (lf 12550840499)) (node (lf 5704933395) (lf 124804099981326) (lf 5704933395) (lf 5704933395)) (node (lf 8121131093) (lf 7305793436785970806798) (lf 8121131093) (lf 8121131093))) (node (node (lf 3825410069) (lf 1026922978548154426) (lf 3825410069) (lf 3825410069)) (node (lf 105016045559979) (lf 9371927873127721943092) (lf 105016045559979) (lf 105016045559979)) (node (lf 1126020867820175514) (lf 1044959918857977888) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 14093884496544902529086) (lf 1153018271696814102) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 2885984291) (lf 1135026961187028997) (lf 2885984291) (lf 2885984291)) (node (lf 47834057990211) (lf 8043744298613848326220) (lf 47834057990211) (lf 47834057990211)) (node (lf 9076870068535266394310) (lf 127558584074344) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3178789) (lf 990896382632509476) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 286739) (lf 3522869) (lf 103365904941104) (lf 286739)) (node (lf 125906229436579) (lf 138546787581957) (lf 125906229436579) (lf 125906229436579)) (node (lf 5436416071) (lf 113257751412814) (lf 5436416071) (lf 5436416071)) (node (lf 1049465172316979368) (lf 140754334285892) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 9597722763) (lf 3342687) (lf 936856480941473860) (lf 9597722763)) (node (lf 95119232770189) (lf 8053751836) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232238784583) (lf 1144034160576233562) (lf 52232238784583) (lf 52232238784583)) (node (lf 15906709713) (lf 103363489021964) (lf 15906709713) (lf 15906709713))) (node (node (lf 3422773267) (lf 119852807454727) (lf 3422773267) (lf 3422773267)) (node (lf 101716973625493) (lf 9298140892434703007788) (lf 101716973625493) (lf 101716973625493)) (node (lf 65427317923927) (lf 140754333892628) (lf 65427317923927) (lf 65427317923927)) (node (lf 17114783959) (lf 846761402273316884) (lf 17114783959) (lf 17114783959))) (node (node (lf 50031738724379) (lf 1135019264605519877) (lf 50031738724379) (lf 50031738724379)) (node (lf 516155) (lf 927843785873408058) (lf 516155) (lf 516155)) (node (lf 17248788641) (lf 1022424878693253158) (lf 17248788641) (lf 17248788641)) (node (lf 3416479) (lf 936852086921494554) (lf 3416479) (lf 3416479)))) (node (node (node (lf 7158066364012550996100) (lf 3178821) (lf 1153049059767681072) (lf 7158066364012550996100)) (node (lf 1384489) (lf 963864884028997660) (lf 1384489) (lf 1384489)) (node (lf 14564335817) (lf 9298194954321929224270) (lf 14564335817) (lf 14564335817)) (node (lf 1941675) (lf 118753900347480) (lf 1941675) (lf 1941675))) (node (node (lf 42334217805837) (lf 3441003) (lf 140750776680518) (lf 42334217805837)) (node (lf 8707709976289488437388) (lf 1144039658134208540) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1071971074416656526) (lf 1022405085738827788) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 958563) (lf 120955675066380) (lf 958563) (lf 958563))) (node (node (lf 46732801187861) (lf 918828890909671468) (lf 46732801187861) (lf 46732801187861)) (node (lf 16577454265) (lf 9297996781644673400884) (lf 16577454265) (lf 16577454265)) (node (lf 1108004270019068054) (lf 140754333909014) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1007707) (lf 7010591491709087449108) (lf 1007707) (lf 1007707))) (node (node (lf 18143888187405) (lf 1144027564110495822) (lf 18143888187405) (lf 18143888187405)) (node (lf 1597507) (lf 8412697184591615311930) (lf 1597507) (lf 1597507)) (node (lf 1859779) (lf 1130522265537675312) (lf 1859779) (lf 1859779)) (node (lf 3211535) (lf 990888685782564896) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1630343) (lf 3457359) (lf 936853188714823742) (lf 1630343)) (node (lf 12416524453) (lf 1144013269854748700) (lf 12416524453) (lf 12416524453)) (node (lf 13758980235) (lf 1035953265466703956) (lf 13758980235) (lf 13758980235)) (node (lf 8389500973) (lf 846754804666581004) (lf 8389500973) (lf 8389500973))) (node (node (lf 9731956875) (lf 3473785) (lf 9731956875) (lf 9731956875)) (node (lf 401425) (lf 9371783753541599313964) (lf 401425) (lf 401425)) (node (lf 1712335) (lf 140752723214348) (lf 1712335) (lf 1712335)) (node (lf 2023651) (lf 747675609777618958) (lf 2023651) (lf 2023651))) (node (node (lf 1253527) (lf 927840488210939956) (lf 1253527) (lf 1253527)) (node (lf 8120639513) (lf 98964100251700) (lf 8120639513) (lf 8120639513)) (node (lf 14564384921) (lf 1022407286104293408) (lf 14564384921) (lf 14564384921)) (node (lf 141304224522429) (lf 990906277163565076) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 104464343318678) (lf 1026938371845161046) (lf 104464343318678) (lf 104464343318678)) (node (lf 55531042086981) (lf 7896134317226884448332) (lf 55531042086981) (lf 55531042086981)) (node (lf 9003074083391570215076) (lf 1044959920468590648) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3162395) (lf 140752253616160) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1384581) (lf 3490135) (lf 17181409374) (lf 1384581)) (node (lf 12550758539) (lf 1035940071326973980) (lf 12550758539) (lf 12550758539)) (node (lf 121509793849485) (lf 1026938370838528086) (lf 121509793849485) (lf 121509793849485)) (node (lf 8523735119) (lf 990876589812301836) (lf 8523735119) (lf 8523735119))) (node (node (lf 10805715087) (lf 3473791) (lf 10805715087) (lf 10805715087)) (node (lf 1466531) (lf 9371873825534146887724) (lf 1466531) (lf 1466531)) (node (lf 14698602707) (lf 1022399588717477908) (lf 14698602707) (lf 14698602707)) (node (lf 8389566517) (lf 1153029266276384782) (lf 8389566517) (lf 8389566517))) (node (node (lf 5973155865) (lf 1035930177937129530) (lf 5973155865) (lf 5973155865)) (node (lf 105015911211163) (lf 1135006070466347060) (lf 105015911211163) (lf 105015911211163)) (node (lf 16980353243) (lf 1022413883442593828) (lf 16980353243) (lf 16980353243)) (node (lf 1153061709118619886) (lf 990899680227917846) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 11476967587) (lf 1144034160575987719) (lf 11476967587) (lf 11476967587)) (node (lf 98531217821732469624815622) (lf 9371909871923351961676) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500755045) (lf 1022431477373730878) (lf 66527500755045) (lf 66527500755045)) (node (lf 3162407) (lf 1153018272770555942) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1204357) (lf 3391803) (lf 855780692532379696) (lf 1204357)) (node (lf 6641602578041397330052) (lf 139646903238776) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5973286981) (lf 8412679181188222074958) (lf 5973286981) (lf 5973286981)) (node (lf 892971) (lf 124807858077766) (lf 892971) (lf 892971))) (node (node (lf 10403045515) (lf 3424613) (lf 1153040265016705092) (lf 10403045515)) (node (lf 130304007577765) (lf 1026938369496236060) (lf 130304007577765) (lf 130304007577765)) (node (lf 52232104501263) (lf 1135032458745413732) (lf 52232104501263) (lf 52232104501263)) (node (lf 15906513073) (lf 1153025967607234572) (lf 15906513073) (lf 15906513073))) (node (node (lf 14161191059) (lf 126452897726492) (lf 14161191059) (lf 14161191059)) (node (lf 134702859460773) (lf 9371972904725949218860) (lf 134702859460773) (lf 134702859460773)) (node (lf 103367511432038939215151174) (lf 124807187447830) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023639) (lf 846764700808249364) (lf 2023639) (lf 2023639))) (node (node (lf 10404368996933625331722) (lf 1144026463994478597) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 1564859) (lf 981886979388637242) (lf 1564859) (lf 1564859)) (node (lf 17248690337) (lf 124809335062566) (lf 17248690337) (lf 17248690337)) (node (lf 3383707) (lf 1153025968546758682) (lf 3383707) (lf 3383707)))) (node (node (node (lf 565253) (lf 3293509) (lf 140750106329144) (lf 565253)) (node (lf 7046766631) (lf 1135001672419213340) (lf 7046766631) (lf 7046766631)) (node (lf 1663051) (lf 9372081009808703979598) (lf 1663051) (lf 1663051)) (node (lf 1958059) (lf 140751984681048) (lf 1958059) (lf 1958059))) (node (node (lf 81000834017453136398098436) (lf 3285391) (lf 1044956073788506192) (lf 81000834017453136398098436)) (node (lf 4228259855) (lf 138546787581980) (lf 4228259855) (lf 4228259855)) (node (lf 44535523156041) (lf 1022413881831981068) (lf 44535523156041) (lf 44535523156041)) (node (lf 974931) (lf 846758103335731214) (lf 974931) (lf 974931))) (node (node (lf 99516071190675) (lf 1026915281966759980) (lf 99516071190675) (lf 99516071190675)) (node (lf 12013854871) (lf 7896125296833490157620) (lf 12013854871) (lf 12013854871)) (node (lf 1777753) (lf 1022418280818081818) (lf 1777753) (lf 1777753)) (node (lf 2056411) (lf 855787293226024980) (lf 2056411) (lf 2056411))) (node (node (lf 1279039888305586188) (lf 125353386082388) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 13356277955) (lf 9371927876426256826426) (lf 13356277955) (lf 13356277955)) (node (lf 57731139018789) (lf 124806381682736) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178773) (lf 972880884343177248) (lf 3178773) (lf 3178773)))) (node (node (node (lf 335889) (lf 3260753) (lf 972885284268736580) (lf 335889)) (node (lf 15637881001) (lf 963872580610506780) (lf 15637881001) (lf 15637881001)) (node (lf 14698504387) (lf 126451891093588) (lf 14698504387) (lf 14698504387)) (node (lf 1941709) (lf 6051198665889813790732) (lf 1941709) (lf 1941709))) (node (node (lf 1187857) (lf 3219847) (lf 1187857) (lf 1187857)) (node (lf 1466419) (lf 8043699245025388494892) (lf 1466419) (lf 1466419)) (node (lf 1712333) (lf 1022405085873045518) (lf 1712333) (lf 1712333)) (node (lf 2056403) (lf 1153018271159943182) (lf 2056403) (lf 2056403))) (node (node (lf 14429642899) (lf 1026919680013271092) (lf 14429642899) (lf 14429642899)) (node (lf 101716906541208) (lf 8412679166894570913844) (lf 101716906541208) (lf 101716906541208)) (node (lf 12765696389844703002650) (lf 124807187529760) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 139104127525053) (lf 140747421237268) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1318945) (lf 117656804851798) (lf 1318945) (lf 1318945)) (node (lf 125907840311491) (lf 9371873843126332932172) (lf 125907840311491) (lf 125907840311491)) (node (lf 108203214782563847118798918) (lf 124807724630084) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3391773) (lf 846773497975144484) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1646737) (lf 3277145) (lf 1153029269497610302) (lf 1646737)) (node (lf 24741897609229) (lf 113255335444508) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306155323533) (lf 9298194958719975735382) (lf 130306155323533) (lf 130306155323533)) (node (lf 2089199) (lf 7969714092754625363980) (lf 2089199) (lf 2089199))) (node (node (lf 11879456909) (lf 94567060045852) (lf 11879456909) (lf 11879456909)) (node (lf 1482805) (lf 1035922479140995116) (lf 1482805) (lf 1482805)) (node (lf 14698569875) (lf 124807187431444) (lf 14698569875) (lf 14698569875)) (node (lf 16980549861) (lf 1153035863346249742) (lf 16980549861) (lf 16980549861))) (node (node (lf 14563877015) (lf 102263642062906) (lf 14563877015) (lf 14563877015)) (node (lf 9224218816401005428890) (lf 918836584202731578) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 52232909938767) (lf 1022425978070679588) (lf 52232909938767) (lf 52232909938767)) (node (lf 1148555360443678910) (lf 120956346155030) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1351717) (lf 125352379449351) (lf 1351717) (lf 1351717)) (node (lf 127008023060679) (lf 1026932873280389196) (lf 127008023060679) (lf 127008023060679)) (node (lf 66527500754985) (lf 1044959920871243838) (lf 66527500754985) (lf 66527500754985)) (node (lf 3457325) (lf 855775194974240806) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1204359) (lf 3522875) (lf 1153030368069730352) (lf 1204359)) (node (lf 8412526040113757855876) (lf 1144052852743716988) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 7047159881) (lf 9371909873022863589454) (lf 7047159881) (lf 7047159881)) (node (lf 811083) (lf 1130522267685158992) (lf 811083) (lf 811083))) (node (node (lf 13624369291) (lf 3359079) (lf 1153049061109858372) (lf 13624369291)) (node (lf 103915460010125) (lf 1144031961552699420) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912858300559) (lf 1144040757646000230) (lf 114912858300559) (lf 114912858300559)) (node (lf 17248690353) (lf 1153029266142167052) (lf 17248690353) (lf 17248690353))) (node (node (lf 14161240211) (lf 138547391594524) (lf 14161240211) (lf 14161240211)) (node (lf 9002857885867424759972) (lf 1135001672419835948) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511432038389123694614) (lf 1022425977131155478) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 13872496543863466164312) (lf 1153011674492731412) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14698111115) (lf 113258623828046) (lf 14698111115) (lf 14698111115)) (node (lf 4228325425) (lf 1135009369000935482) (lf 4228325425) (lf 4228325425)) (node (lf 140752254009504) (lf 1022418282294476848) (lf 140752254009504) (lf 140752254009504)) (node (lf 3260681) (lf 990910675612794906) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1613957) (lf 3260743) (lf 990899682509619256) (lf 1613957)) (node (lf 3825606697) (lf 927840484519739420) (lf 3825606697) (lf 3825606697)) (node (lf 5167996939) (lf 117655797940308) (lf 5167996939) (lf 5167996939)) (node (lf 2056363) (lf 127558584336488) (lf 2056363) (lf 2056363))) (node (node (lf 112711552868493) (lf 3424627) (lf 1044956074325377112) (lf 112711552868493)) (node (lf 11142328842870677880846) (lf 8043591158634331406380) (lf 11142328842870677880846) (lf 11142328842870677880846)) (node (lf 12396576851988690042896) (lf 1022421578413490188) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 679987) (lf 990874390923231246) (lf 679987) (lf 679987))) (node (node (lf 98966046916740) (lf 94566926450732) (lf 98966046916740) (lf 98966046916740)) (node (lf 1107989974287270054) (lf 7896134304032744914996) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 66526426882121) (lf 1022425977399590938) (lf 66526426882121) (lf 66526426882121)) (node (lf 1711436586065756268) (lf 140750106034196) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10805764239) (lf 138547391594580) (lf 10805764239) (lf 10805764239)) (node (lf 14161600707) (lf 9371972912422530613306) (lf 14161600707) (lf 14161600707)) (node (lf 107598678076771388835266596) (lf 124807187726392) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3293461) (lf 990896382364074016) (lf 3293461) (lf 3293461)))) (node (node (node (lf 79791760605869320014184452) (lf 3391829) (lf 972891881338503248) (lf 79791760605869320014184452)) (node (lf 3959791659) (lf 102262634922012) (lf 3959791659) (lf 3959791659)) (node (lf 42336231399437) (lf 139646433427540) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906676909) (lf 7969660049559096819724) (lf 15906676909) (lf 15906676909))) (node (node (lf 5435957263) (lf 3441021) (lf 5435957263) (lf 5435957263)) (node (lf 3959840803) (lf 9298077842039919706156) (lf 3959840803) (lf 3959840803)) (node (lf 1728595) (lf 1022431474152505358) (lf 1728595) (lf 1728595)) (node (lf 9224480056518695862450) (lf 120958896685070) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 2214797335) (lf 1144013270325116980) (lf 2214797335) (lf 2214797335)) (node (lf 11585104751532957909034) (lf 9371909858729212428340) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 121510733439131) (lf 1022431475360464928) (lf 121510733439131) (lf 121510733439131)) (node (lf 9445872513899808129212) (lf 1153011674626949142) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1319065) (lf 1144031961552699397) (lf 1319065) (lf 1319065)) (node (lf 1026930679425286276) (lf 1035940071327039564) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 131407277777063) (lf 138003206340696) (lf 131407277777063) (lf 131407277777063)) (node (lf 3211553) (lf 8560118002699601379364) (lf 3211553) (lf 3211553)))) (node (node (node (lf 7379454317793767374980) (lf 3440987) (lf 1153040264614051902) (lf 7379454317793767374980)) (node (lf 90673421184014633310388236) (lf 1035941170838618140) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8707854109071898132676) (lf 9372081014206750490710) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17114718415) (lf 990888684440387596) (lf 17114718415) (lf 17114718415))) (node (node (lf 14027202705) (lf 112159112134684) (lf 14027202705) (lf 14027202705)) (node (lf 11363716797751741530148) (lf 8043744281021662281772) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 48933972254741) (lf 1022431474555158548) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023543) (lf 120955809284110) (lf 2023543) (lf 2023543))) (node (node (lf 12416458905) (lf 1135009369739460666) (lf 12416458905) (lf 12416458905)) (node (lf 139100906021037) (lf 918836586618650682) (lf 139100906021037) (lf 139100906021037)) (node (lf 1576312102422495310) (lf 124805576376356) (lf 1576312102422495310) (lf 1576312102422495310)) (node (lf 2105597) (lf 990879889286758426) (lf 2105597) (lf 2105597))) (node (node (lf 55528894341157) (lf 1144039658134208519) (lf 55528894341157) (lf 55528894341157)) (node (lf 127008023109831) (lf 9371981929517390020684) (lf 127008023109831) (lf 127008023109831)) (node (lf 13282196222757367775272) (lf 1022435875822960708) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3408175) (lf 846777896827027504) (lf 3408175) (lf 3408175)))))) (node (node (node (node (node (lf 155655) (lf 3424565) (lf 882808892869345328) (lf 155655)) (node (lf 95119098552483) (lf 1144040757645852677) (lf 95119098552483) (lf 95119098552483)) (node (lf 8486466157489704943750) (lf 981897974504915022) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638257833) (lf 1044959921273897028) (lf 15638257833) (lf 15638257833))) (node (node (lf 1812062219) (lf 3244383) (lf 990900782826569796) (lf 1812062219)) (node (lf 103915728511147) (lf 119852807913500) (lf 103915728511147) (lf 103915728511147)) (node (lf 8707854109071898083468) (lf 9298194960918998990938) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17248936113) (lf 936852085981970444) (lf 17248936113) (lf 17248936113))) (node (node (lf 3422724115) (lf 117656670355484) (lf 3422724115) (lf 3422724115)) (node (lf 103916265447589) (lf 8412697176895033917484) (lf 103916265447589) (lf 103916265447589)) (node (lf 12544308436063486509076) (lf 1044959918052671508) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 8523800663) (lf 6789077440436839301140) (lf 8523800663) (lf 8523800663))) (node (node (lf 32437539397651) (lf 963882479369502796) (lf 32437539397651) (lf 32437539397651)) (node (lf 138551150198956) (lf 8043708259921224646714) (lf 138551150198956) (lf 138551150198956)) (node (lf 14832836769) (lf 1022418281623388198) (lf 14832836769) (lf 14832836769)) (node (lf 3260675) (lf 1153018271965249562) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1335443) (lf 3547567) (lf 120958090985520) (lf 1335443)) (node (lf 15503532199) (lf 918828887084204060) (lf 15503532199) (lf 15503532199)) (node (lf 14027399365) (lf 9298185947122674466894) (lf 14027399365) (lf 14027399365)) (node (lf 1941731) (lf 140752723771472) (lf 1941731) (lf 1941731))) (node (node (lf 24740957921293) (lf 3342697) (lf 8560262136579375169606) (lf 24740957921293)) (node (lf 8707655931444491223180) (lf 1035953265466703900) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1071971074416656582) (lf 1022398488668962828) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 1153052362061512880) (lf 990906276626694156) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 46732801122323) (lf 139647037456412) (lf 46732801122323) (lf 46732801122323)) (node (lf 12819308723) (lf 7896044232040197341236) (lf 12819308723) (lf 12819308723)) (node (lf 135804116066455) (lf 124804636852246) (lf 135804116066455) (lf 135804116066455)) (node (lf 13872496542763149099064) (lf 990888684977258516) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 18143888236565) (lf 1144027563506122757) (lf 18143888236565) (lf 18143888236565)) (node (lf 175926021652512) (lf 963872582892437562) (lf 175926021652512) (lf 175926021652512)) (node (lf 811075) (lf 1022425978875985968) (lf 811075) (lf 811075)) (node (lf 3260685) (lf 1153012774809681952) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1171591) (lf 3490125) (lf 140749837156408) (lf 1171591)) (node (lf 12416524455) (lf 1035926877187244060) (lf 12416524455) (lf 12416524455)) (node (lf 13893214411) (lf 119854821228628) (lf 13893214411) (lf 13893214411)) (node (lf 7315693645) (lf 140753059471464) (lf 7315693645) (lf 7315693645))) (node (node (lf 1171471) (lf 3408249) (lf 1171471) (lf 1171471)) (node (lf 3288703017) (lf 8486340038001930223660) (lf 3288703017) (lf 3288703017)) (node (lf 14027448525) (lf 124809334849548) (lf 14027448525) (lf 14027448525)) (node (lf 2007251) (lf 990879888481452046) (lf 2007251) (lf 2007251))) (node (node (lf 1252047977019793414) (lf 1144008872412823596) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 1515577) (lf 9371873829932193398836) (lf 1515577) (lf 1515577)) (node (lf 12691900403601495359512) (lf 137999044821018) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 141304224719069) (lf 1153029266679037972) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12819062927) (lf 139647037456468) (lf 12819062927) (lf 12819062927)) (node (lf 55531042021443) (lf 1144016568390189114) (lf 55531042021443) (lf 55531042021443)) (node (lf 9003074085041039229124) (lf 1022435875017654328) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3277079) (lf 1153030366995988512) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1646727) (lf 3359063) (lf 140751985410136) (lf 1646727)) (node (lf 12550774955) (lf 963882476215304220) (lf 12550774955) (lf 12550774955)) (node (lf 12249124497688531337228) (lf 9298140915524447191126) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 8523735143) (lf 7231799293808627335180) (lf 8523735143) (lf 8523735143))) (node (node (lf 5436088337) (lf 3383707) (lf 5436088337) (lf 5436088337)) (node (lf 12148170915) (lf 8412643133699505373228) (lf 12148170915) (lf 12148170915)) (node (lf 6107619411) (lf 1044959917650018318) (lf 6107619411) (lf 6107619411)) (node (lf 8121131061) (lf 7674728318260832927758) (lf 8121131061) (lf 8121131061))) (node (node (lf 5972893717) (lf 1035930175722176517) (lf 5972893717) (lf 5972893717)) (node (lf 105016045559963) (lf 9371972909123995729972) (lf 105016045559963) (lf 105016045559963)) (node (lf 9224362949183415074970) (lf 140752723378208) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 14093884496544902398014) (lf 1153022669743390742) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 3422855203) (lf 1135026961187028999) (lf 3422855203) (lf 3422855203)) (node (lf 56630687948871) (lf 8486466156383682871372) (lf 56630687948871) (lf 56630687948871)) (node (lf 9076870068535266394278) (lf 17181728956) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3195173) (lf 1153025969217847332) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 548899) (lf 3277113) (lf 140750106263600) (lf 548899)) (node (lf 99517413531813) (lf 138547391594616) (lf 99517413531813) (lf 99517413531813)) (node (lf 5973286983) (lf 1135020364117213262) (lf 5973286983) (lf 5973286983)) (node (lf 909421) (lf 1022431477910601798) (lf 909421) (lf 909421))) (node (node (lf 10403029131) (lf 3514795) (lf 8560226106682844512324) (lf 10403029131)) (node (lf 103915460059277) (lf 138546787287068) (lf 103915460059277) (lf 103915460059277)) (node (lf 44535523106831) (lf 9372081016405773746266) (lf 44535523106831) (lf 44535523106831)) (node (lf 15906709681) (lf 140750105968652) (lf 15906709681) (lf 15906709681))) (node (node (lf 10134659219) (lf 119855827861532) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025317) (lf 9371927868729675431980) (lf 134702591025317) (lf 134702591025317)) (node (lf 52232775720983) (lf 1022405086409916438) (lf 52232775720983) (lf 52232775720983)) (node (lf 2089207) (lf 990876590349172756) (lf 2089207) (lf 2089207))) (node (node (lf 50031738707987) (lf 1135019265209892940) (lf 50031738707987) (lf 50031738707987)) (node (lf 8523341883) (lf 9298086856935755857978) (lf 8523341883) (lf 8523341883)) (node (lf 17248755921) (lf 1022425978204897318) (lf 17248755921) (lf 17248755921)) (node (lf 3449251) (lf 120958896783386) (lf 3449251) (lf 3449251)))) (node (node (node (lf 106501) (lf 3195205) (lf 855787295641944120) (lf 106501)) (node (lf 2751782949) (lf 981879282806915100) (lf 2751782949) (lf 2751782949)) (node (lf 15638077641) (lf 9371981930616901648462) (lf 15638077641) (lf 15638077641)) (node (lf 1958115) (lf 124809066037336) (lf 1958115) (lf 1958115))) (node (node (lf 80999653353768227677749252) (lf 3457387) (lf 990910679236673616) (lf 80999653353768227677749252)) (node (lf 4228259879) (lf 126451891093532) (lf 4228259879) (lf 4228259879)) (node (lf 1071971074416623758) (lf 1022407284762116108) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 958547) (lf 140752253452300) (lf 958547) (lf 958547))) (node (node (lf 83417800140907063963435012) (lf 94566926155820) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12416508055) (lf 9371783757939645825076) (lf 12416508055) (lf 12416508055)) (node (lf 9076770979996205891734) (lf 1022405086678351898) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1007675) (lf 7969822183543728963604) (lf 1007675) (lf 1007675))) (node (node (lf 1279039888305635348) (lf 117656670355540) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 4765294659) (lf 8486484160886587736122) (lf 4765294659) (lf 4765294659)) (node (lf 1859747) (lf 120958091026480) (lf 1859747) (lf 1859747)) (node (lf 3244303) (lf 1153018272367902752) (lf 3244303) (lf 3244303)))) (node (node (node (lf 139271) (lf 3178833) (lf 120959031279678) (lf 139271)) (node (lf 15637749925) (lf 918836583665713180) (lf 15637749925) (lf 15637749925)) (node (lf 13893198019) (lf 125352379449428) (lf 13893198019) (lf 13893198019)) (node (lf 7315497005) (lf 7674485122781442850828) (lf 7315497005) (lf 7315497005))) (node (node (lf 13892722831) (lf 3506553) (lf 13892722831) (lf 13892722831)) (node (lf 11879686313) (lf 7600977387255553949740) (lf 11879686313) (lf 11879686313)) (node (lf 14027448465) (lf 140754333827084) (lf 14027448465) (lf 14027448465)) (node (lf 2023635) (lf 1153012773601722382) (lf 2023635) (lf 2023635))) (node (node (lf 14429659287) (lf 98964972666932) (lf 14429659287) (lf 14429659287)) (node (lf 11511308765289616048152) (lf 1135006070466052148) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 119311374549144) (lf 1022408385615937568) (lf 119311374549144) (lf 119311374549144)) (node (lf 139104664527069) (lf 936830092662407188) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 104464343318670) (lf 1035945571099918422) (lf 104464343318670) (lf 104464343318670)) (node (lf 97926090784102505085681668) (lf 8043708269816829296716) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892455) (lf 140752723574840) (lf 1892455) (lf 1892455)) (node (lf 3195163) (lf 140748226543648) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1646725) (lf 3178841) (lf 140753059151976) (lf 1646725)) (node (lf 837764100167843978) (lf 112158239719452) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 121510062301381) (lf 9298185951520720978006) (lf 121510062301381) (lf 121510062301381)) (node (lf 1040495) (lf 1153006176397639692) (lf 1040495) (lf 1040495))) (node (node (lf 11879456911) (lf 3506559) (lf 11879456911) (lf 11879456911)) (node (lf 1466515) (lf 963864884029325356) (lf 1466515) (lf 1466515)) (node (lf 14430134467) (lf 1022401787740766228) (lf 14430134467) (lf 14430134467)) (node (lf 7852564565) (lf 990900779202691086) (lf 7852564565) (lf 7852564565))) (node (node (lf 10268893333) (lf 102262634921989) (lf 10268893333) (lf 10268893333)) (node (lf 9224227824150620029098) (lf 1144013269855305780) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 139103053766861) (lf 1022418281489170468) (lf 139103053766861) (lf 139103053766861)) (node (lf 9445881521099734106302) (lf 1153029266813255702) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 12013838499) (lf 1144034161180262490) (lf 12013838499) (lf 12013838499)) (node (lf 98531217821735768226848774) (lf 981896877006602316) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 57731273498697) (lf 120959030550590) (lf 57731273498697) (lf 57731273498697)) (node (lf 3309863) (lf 990893084231794726) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1335429) (lf 3440955) (lf 1153025970023153712) (lf 1335429)) (node (lf 8412490009117514285188) (lf 139646433427463) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7047028805) (lf 8486466157483194499150) (lf 7047028805) (lf 7047028805)) (node (lf 909411) (lf 1044959921408114758) (lf 909411) (lf 909411))) (node (node (lf 11476787339) (lf 3457381) (lf 120959433162820) (lf 11476787339)) (node (lf 103915728511117) (lf 1035945568885194780) (lf 103915728511117) (lf 103915728511117)) (node (lf 100949364644900102929465414) (lf 1144039658134372452) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 17248886993) (lf 7674728317161321299980) (lf 17248886993) (lf 17248886993))) (node (node (lf 10403111059) (lf 8926461980) (lf 10403111059) (lf 10403111059)) (node (lf 134702859460757) (lf 1035922480349102124) (lf 134702859460757) (lf 134702859460757)) (node (lf 103367511432038939215151126) (lf 138001326981142) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66528440295513) (lf 990879888884105236) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 12550627475) (lf 1144026464464650316) (lf 12550627475) (lf 12550627475)) (node (lf 17114325179) (lf 1026922976333430842) (lf 17114325179) (lf 17114325179)) (node (lf 140752254075088) (lf 138003474595878) (lf 140752254075088) (lf 140752254075088)) (node (lf 3178761) (lf 990899680496353306) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1155205) (lf 3342661) (lf 7674701319752812838968) (lf 1155205)) (node (lf 3288670245) (lf 1144008871808172060) (lf 3288670245) (lf 3288670245)) (node (lf 5302231115) (lf 981902372551442516) (lf 5302231115) (lf 5302231115)) (node (lf 1859787) (lf 140752723837016) (lf 1859787) (lf 1859787))) (node (node (lf 95117487743115) (lf 3482023) (lf 140752254009424) (lf 95117487743115)) (node (lf 4228177935) (lf 139646433427484) (lf 4228177935) (lf 4228177935)) (node (lf 44535523155985) (lf 1022418279878557708) (lf 44535523155985) (lf 44535523155985)) (node (lf 974899) (lf 990873291411587086) (lf 974899) (lf 974899))) (node (node (lf 810731505810817156) (lf 1026915279751708679) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12819161239) (lf 8043699249423435006004) (lf 12819161239) (lf 12819161239)) (node (lf 48934106603593) (lf 124807187480602) (lf 48934106603593) (lf 48934106603593)) (node (lf 2056379) (lf 936852086518841364) (lf 2056379) (lf 2056379))) (node (node (lf 10805797015) (lf 126452763508820) (lf 10805797015) (lf 10805797015)) (node (lf 13624713411) (lf 8486529196882861523002) (lf 13624713411) (lf 13624713411)) (node (lf 59930162274341) (lf 1044959919931719728) (lf 59930162274341) (lf 59930162274341)) (node (lf 3195157) (lf 120958896832544) (lf 3195157) (lf 3195157)))) (node (node (node (lf 598033) (lf 3293521) (lf 120959433932868) (lf 598033)) (node (lf 1400875) (lf 981886979388424220) (lf 1400875) (lf 1400875)) (node (lf 14698504331) (lf 1135033558256894036) (lf 14698504331) (lf 14698504331)) (node (lf 1941677) (lf 6493920523659648335884) (lf 1941677) (lf 1941677))) (node (node (lf 1140973581) (lf 3375485) (lf 1140973581) (lf 1140973581)) (node (lf 3959857203) (lf 8412634126500250615852) (lf 3959857203) (lf 3959857203)) (node (lf 14027432081) (lf 1022408384407977998) (lf 14027432081) (lf 14027432081)) (node (lf 1859795) (lf 990893082621181966) (lf 1859795) (lf 1859795))) (node (node (lf 1761431) (lf 98964972961844) (lf 1761431) (lf 1761431)) (node (lf 1531963) (lf 8486466143189543338036) (lf 1531963) (lf 1531963)) (node (lf 12765696388194831515674) (lf 1022421579755667488) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 9445872513900345131228) (lf 990876590483390486) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 2214830105) (lf 1135024762163740677) (lf 2214830105) (lf 2214830105)) (node (lf 125907840344261) (lf 963882476215369804) (lf 125907840344261) (lf 125907840344261)) (node (lf 108203214782563847118798886) (lf 124808529936464) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3490077) (lf 7010555471708161441828) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1384601) (lf 3342681) (lf 990906279982137406) (lf 1384601)) (node (lf 26941055082509) (lf 963883575726948380) (lf 26941055082509) (lf 26941055082509)) (node (lf 121509793800333) (lf 9371981935014948159574) (lf 121509793800333) (lf 121509793800333)) (node (lf 1958095) (lf 990879888347234316) (lf 1958095) (lf 1958095))) (node (node (lf 14026940557) (lf 98964972404764) (lf 14026940557) (lf 14026940557)) (node (lf 31339638579221) (lf 94566053740588) (lf 31339638579221) (lf 31339638579221)) (node (lf 981902380672499858) (lf 138001326964756) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16980549813) (lf 990910674807488526) (lf 16980549813) (lf 16980549813))) (node (node (lf 10805780629) (lf 1135009369000722437) (lf 10805780629) (lf 10805780629)) (node (lf 9224227823600260169882) (lf 7896125300132025040954) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 69825364451415) (lf 1022435873675477028) (lf 69825364451415) (lf 69825364451415)) (node (lf 17249067261) (lf 140752253534230) (lf 17249067261) (lf 17249067261))) (node (node (lf 55528357404707) (lf 1135032459349426276) (lf 55528357404707) (lf 55528357404707)) (node (lf 118211393151171) (lf 9298185946023162839116) (lf 118211393151171) (lf 118211393151171)) (node (lf 66527500738633) (lf 140752723623998) (lf 66527500738633) (lf 66527500738633)) (node (lf 3506477) (lf 1153025969352065062) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1597575) (lf 3350935) (lf 990906279042613296) (lf 1597575)) (node (lf 1368103) (lf 1144052852273938439) (lf 1368103) (lf 1368103)) (node (lf 13490512069) (lf 981897976518230094) (lf 13490512069) (lf 13490512069)) (node (lf 811051) (lf 124809335406672) (lf 811051) (lf 811051))) (node (node (lf 7453250302387237781643) (lf 3408231) (lf 990906280519008326) (lf 7453250302387237781643)) (node (lf 130304812884133) (lf 1035947767908483100) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912858267791) (lf 9372081023002843512934) (lf 114912858267791) (lf 114912858267791)) (node (lf 1153052362330144976) (lf 7674737324360576057356) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 7748434236364146507923) (lf 138546786828295) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424759956) (lf 1144008871808794668) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441748167) (lf 1022431474689376278) (lf 119311441748167) (lf 119311441748167)) (node (lf 13872496543863466164280) (lf 846767999343181844) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14698373275) (lf 963883579015348302) (lf 14698373275) (lf 14698373275)) (node (lf 4228325409) (lf 1144016568389894202) (lf 4228325409) (lf 4228325409)) (node (lf 140751985574048) (lf 124807187660848) (lf 140751985574048) (lf 140751985574048)) (node (lf 3293449) (lf 120956614590490) (lf 3293449) (lf 3293449)))) (node (node (node (lf 122887) (lf 3342663) (lf 1153029269094957112) (lf 122887)) (node (lf 7046832169) (lf 98961684070428) (lf 7046832169) (lf 7046832169)) (node (lf 5302214723) (lf 1135024762163740756) (lf 5302214723) (lf 5302214723)) (node (lf 1663147) (lf 17181728988) (lf 1663147) (lf 1663147))) (node (node (lf 774698310208405636) (lf 3506547) (lf 140751984640088) (lf 774698310208405636)) (node (lf 11142328850567661961230) (lf 8412526040109193527340) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 1513254010252525584) (lf 1022424876948422668) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 111830139851395718072385586) (lf 1153003977508569102) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 98966248267908) (lf 1135001673023848492) (lf 98966248267908) (lf 98966248267908)) (node (lf 1107989974287270038) (lf 8043708256622689763380) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 66526426882073) (lf 1022431474957811738) (lf 66526426882073) (lf 66526426882073)) (node (lf 208915598884980) (lf 990896381558767636) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 12819112087) (lf 138547525812308) (lf 12819112087) (lf 12819112087)) (node (lf 8338874188302428700867) (lf 1035930176930496570) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 134705812644037) (lf 1022421581366280248) (lf 134705812644037) (lf 134705812644037)) (node (lf 3326229) (lf 1153025968949411872) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1106053) (lf 3424597) (lf 120960239239248) (lf 1106053)) (node (lf 352291) (lf 1135009369000722460) (lf 352291) (lf 352291)) (node (lf 44535388872717) (lf 1144052852273938516) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980484301) (lf 990873291277369356) (lf 16980484301) (lf 16980484301))) (node (node (lf 2214731789) (lf 3473789) (lf 2214731789) (lf 2214731789)) (node (lf 3959840787) (lf 9371864818334892130348) (lf 3959840787) (lf 3959840787)) (node (lf 5839167571) (lf 1022435872199081998) (lf 5839167571) (lf 5839167571)) (node (lf 2007157) (lf 140750105985038) (lf 2007157) (lf 2007157))) (node (node (lf 3825410071) (lf 927843783054671877) (lf 3825410071) (lf 3825410071)) (node (lf 11585104751532957909018) (lf 8412697181293080428596) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 121510733373595) (lf 1022435873407041568) (lf 121510733373595) (lf 121510733373595)) (node (lf 9335178535360133824700) (lf 1153012774138593302) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1319057) (lf 1144031962022789206) (lf 1319057) (lf 1319057)) (node (lf 1026932878448541828) (lf 112158239785036) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 135805324288199) (lf 14765490275) (lf 135805324288199) (lf 135805324288199)) (node (lf 3244321) (lf 855787294299766820) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1138699) (lf 3473755) (lf 120959030509630) (lf 1138699)) (node (lf 11068532859376786292748) (lf 113257751363612) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 8117504253868195217548) (lf 1026940569861783642) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17248936169) (lf 1153018271025725452) (lf 17248936169) (lf 17248936169))) (node (node (lf 7674638256168252850316) (lf 112159246352412) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11363716797751741530132) (lf 8412679162496524402732) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 12544308436063486623812) (lf 1022435872601735188) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 8523817079) (lf 140752253468686) (lf 8523817079) (lf 8523817079))) (node (node (lf 14563942553) (lf 1144016568860000314) (lf 14563942553) (lf 14563942553)) (node (lf 139100905971885) (lf 9298077849736501100602) (lf 139100905971885) (lf 139100905971885)) (node (lf 1576329145188302934) (lf 1044959919126413348) (lf 1576329145188302934) (lf 1576329145188302934)) (node (lf 3162371) (lf 1153009475872096282) (lf 3162371) (lf 3162371))) (node (node (lf 88253503491431971867082756) (lf 1144039658738401380) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7896134315035445444742) (lf 1135019264605880396) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13282196222757233557544) (lf 1130522266879852612) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3440943) (lf 7969822198936891752496) (lf 3440943) (lf 3440943)))))) (node (node (node (node (node (lf 155659) (lf 3473717) (lf 972880885416919088) (lf 155659)) (node (lf 99517413499043) (lf 1144040758115811430) (lf 99517413499043) (lf 99517413499043)) (node (lf 1646665) (lf 1026933971449708622) (lf 1646665) (lf 1646665)) (node (lf 15638241481) (lf 140752723673156) (lf 15638241481) (lf 15638241481))) (node (node (lf 5033287691) (lf 3277151) (lf 891820484667686980) (lf 5033287691)) (node (lf 97318390292621) (lf 125351037141020) (lf 97318390292621) (lf 97318390292621)) (node (lf 1695823) (lf 9371981937213971415130) (lf 1695823) (lf 1695823)) (node (lf 16040730801) (lf 972880883000999948) (lf 16040730801) (lf 16040730801))) (node (node (lf 1812127763) (lf 117656804573212) (lf 1812127763) (lf 1812127763)) (node (lf 103916265447573) (lf 8486484153190006341676) (lf 103916265447573) (lf 103916265447573)) (node (lf 1761367) (lf 140747421278228) (lf 1761367) (lf 1761367)) (node (lf 7986798679) (lf 846759203250028564) (lf 7986798679) (lf 7986798679))) (node (node (lf 32437539397643) (lf 1026932874152804428) (lf 32437539397643) (lf 32437539397643)) (node (lf 138551150149804) (lf 8412643141396086767674) (lf 138551150149804) (lf 138551150149804)) (node (lf 17248788689) (lf 124807187578918) (lf 17248788689) (lf 17248788689)) (node (lf 3293443) (lf 846777895350632474) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597587) (lf 3457347) (lf 140752253747248) (lf 1597587)) (node (lf 15503515811) (lf 927836086473162780) (lf 15503515811) (lf 15503515811)) (node (lf 14564270277) (lf 9371972923417646891086) (lf 14564270277) (lf 14564270277)) (node (lf 2056429) (lf 120960775381080) (lf 2056429) (lf 2056429))) (node (node (lf 42333143965709) (lf 3359083) (lf 120959567380550) (lf 42333143965709)) (node (lf 8707709976289488486540) (lf 125352379449372) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 936862535504150670) (lf 1022399588180606988) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1153051262549885104) (lf 1153035863212032012) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 29139004497941) (lf 810742499852582956) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819308711) (lf 8043618184630142189620) (lf 12819308711) (lf 12819308711)) (node (lf 1108004270019068102) (lf 1044959918186889238) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1024123) (lf 1153018271562596372) (lf 1024123) (lf 1024123))) (node (node (lf 18143888236557) (lf 1144027563976278094) (lf 18143888236557) (lf 18143888236557)) (node (lf 175926021586976) (lf 9298122885732774887482) (lf 175926021586976) (lf 175926021586976)) (node (lf 1876195) (lf 1022431476434206768) (lf 1876195) (lf 1876195)) (node (lf 3293453) (lf 846773497706709024) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1237127) (lf 3539277) (lf 882809993186279486) (lf 1237127)) (node (lf 15637749927) (lf 98964099989532) (lf 15637749927) (lf 15637749927)) (node (lf 13758980291) (lf 1135026961187029076) (lf 13758980291) (lf 13758980291)) (node (lf 7315693613) (lf 140754334580840) (lf 7315693613) (lf 7315693613))) (node (node (lf 5301739535) (lf 3424633) (lf 5301739535) (lf 5301739535)) (node (lf 401453) (lf 837764096744439852) (lf 401453) (lf 401453)) (node (lf 114912858316945) (lf 124803965763596) (lf 114912858316945) (lf 114912858316945)) (node (lf 2007219) (lf 1153009475066789902) (lf 2007219) (lf 2007219))) (node (node (lf 1252047976952643590) (lf 837768495663366196) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 8120639541) (lf 963869282075836468) (lf 8120639541) (lf 8120639541)) (node (lf 12691900403601361141784) (lf 1044959918455324698) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 141304224719037) (lf 891794096388620308) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12819030159) (lf 981902375437156438) (lf 12819030159) (lf 12819030159)) (node (lf 46734412161093) (lf 9372080998813587701818) (lf 46734412161093) (lf 46734412161093)) (node (lf 9003074085041039229092) (lf 124809335210040) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3293463) (lf 1153035864554209312) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1187973) (lf 3424599) (lf 14765490270) (lf 1187973)) (node (lf 11611234443) (lf 981896874993221660) (lf 11611234443) (lf 11611234443)) (node (lf 114912724082829) (lf 9371927891819419615318) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449927759) (lf 1153003977374351372) (lf 7449927759) (lf 7449927759))) (node (node (lf 5436219409) (lf 3408255) (lf 5436219409) (lf 5436219409)) (node (lf 12148170899) (lf 927836089292013612) (lf 12148170899) (lf 12148170899)) (node (lf 6107586627) (lf 140752723230734) (lf 6107586627) (lf 6107586627)) (node (lf 8389566565) (lf 990899679691046926) (lf 8389566565) (lf 8389566565))) (node (node (lf 3825475609) (lf 1035930177802911802) (lf 3825475609) (lf 3825475609)) (node (lf 103916399648923) (lf 1035926878395613236) (lf 103916399648923) (lf 103916399648923)) (node (lf 1126020317460381850) (lf 140754333990944) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 14093884496544365527102) (lf 140750106050582) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 3422904355) (lf 1144034160575987717) (lf 3422904355) (lf 3422904355)) (node (lf 98530627489893313900199942) (lf 963882478497087564) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870067985174806694) (lf 17181925564) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3309861) (lf 1153049058962374692) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309881) (lf 7674701315354766327856) (lf 77978150488493595035746308)) (node (lf 125906229469349) (lf 138546787581959) (lf 125906229469349) (lf 125906229469349)) (node (lf 7047028807) (lf 1144027563506171982) (lf 7047028807) (lf 7047028807)) (node (lf 893027) (lf 1022435875957178438) (lf 893027) (lf 893027))) (node (node (lf 11476770955) (lf 3375461) (lf 1153035866970128452) (lf 11476770955)) (node (lf 103915728511141) (lf 139646433132572) (lf 103915728511141) (lf 103915728511141)) (node (lf 61029271347279) (lf 9298194966416557129828) (lf 61029271347279) (lf 61029271347279)) (node (lf 17248919761) (lf 990896381021896716) (lf 17248919761) (lf 17248919761))) (node (node (lf 10403094675) (lf 125353251864604) (lf 10403094675) (lf 10403094675)) (node (lf 134702591025301) (lf 1026915281094344748) (lf 134702591025301) (lf 134702591025301)) (node (lf 48934106488855) (lf 1022407285433204758) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577781975) (lf 1153006176934510612) (lf 16577781975) (lf 16577781975))) (node (node (lf 50031738707979) (lf 1135019264605519879) (lf 50031738707979) (lf 50031738707979)) (node (lf 1040447) (lf 9371873833230728282170) (lf 1040447) (lf 1040447)) (node (lf 14564335777) (lf 1022435873809694758) (lf 14564335777) (lf 14564335777)) (node (lf 3514795) (lf 103364428546074) (lf 3514795) (lf 3514795)))) (node (node (node (lf 172037) (lf 3227973) (lf 882808893406216248) (lf 172037)) (node (lf 3288670247) (lf 1026915279751708700) (lf 3288670247) (lf 3288670247)) (node (lf 15638143177) (lf 1135020364117508174) (lf 15638143177) (lf 15638143177)) (node (lf 2056431) (lf 1044959922616074328) (lf 2056431) (lf 2056431))) (node (node (lf 81000833945388945089052676) (lf 3506539) (lf 972891875030270032) (lf 81000833945388945089052676)) (node (lf 3288653839) (lf 1135033558256893980) (lf 3288653839) (lf 3288653839)) (node (lf 1071970524325265550) (lf 1022408384273760268) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 958515) (lf 140746884366348) (lf 958515) (lf 958515))) (node (node (lf 83418980732527781374738436) (lf 981879285692973100) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16577405079) (lf 7600977391653600460852) (lf 16577405079) (lf 16577405079)) (node (lf 1108004270018969750) (lf 1022407285701640218) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 2072827) (lf 990893083023835156) (lf 2072827) (lf 2072827))) (node (node (lf 1279039888305635340) (lf 119855693643860) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 5033730115) (lf 981886981401952314) (lf 5033730115) (lf 5033730115)) (node (lf 1876069) (lf 124809335144496) (lf 1876069) (lf 1876069)) (node (lf 3260687) (lf 7969822190140798730272) (lf 3260687) (lf 3260687)))) (node (node (node (lf 204807) (lf 3211601) (lf 1044939579771912254) (lf 204807)) (node (lf 12416589993) (lf 927843783054671900) (lf 12416589993) (lf 12416589993)) (node (lf 14698537163) (lf 1135032458745249876) (lf 14698537163) (lf 14698537163)) (node (lf 1941733) (lf 990869992742436876) (lf 1941733) (lf 1941733))) (node (node (lf 13892706443) (lf 3539321) (lf 13892706443) (lf 13892706443)) (node (lf 11879686289) (lf 918828887621337132) (lf 11879686289) (lf 11879686289)) (node (lf 14027448465) (lf 1022398488803180558) (lf 14027448465) (lf 14027448465)) (node (lf 2023603) (lf 990888684574605326) (lf 2023603) (lf 2023603))) (node (node (lf 1237139) (lf 98961684070407) (lf 1237139) (lf 1237139)) (node (lf 12416622761) (lf 1144013269855010868) (lf 12416622761) (lf 12416622761)) (node (lf 1794139) (lf 1022413883174158368) (lf 1794139) (lf 1794139)) (node (lf 139104664527037) (lf 1153035863748902932) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 104464343285902) (lf 117655797940229) (lf 104464343285902) (lf 104464343285902)) (node (lf 97926681079912863791333380) (lf 927853681478058060) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 65428391796839) (lf 140754334187576) (lf 65428391796839) (lf 65428391796839)) (node (lf 3277083) (lf 7010510435711887654948) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1253521) (lf 3211609) (lf 7969876249829001691198) (lf 1253521)) (node (lf 1417261) (lf 1135019264605519900) (lf 1417261) (lf 1417261)) (node (lf 114912724033677) (lf 9371972927815693402198) (lf 114912724033677) (lf 114912724033677)) (node (lf 909391) (lf 846764700271378444) (lf 909391) (lf 909391))) (node (node (lf 14026940559) (lf 3539327) (lf 14026940559) (lf 14026940559)) (node (lf 12550824099) (lf 981879282807242796) (lf 12550824099) (lf 12550824099)) (node (lf 14430134419) (lf 1022405086275698708) (lf 14430134419) (lf 14430134419)) (node (lf 7852564533) (lf 1153030365788028942) (lf 7852564533) (lf 7852564533))) (node (node (lf 10805780631) (lf 102263507845178) (lf 10805780631) (lf 10805780631)) (node (lf 9224227824150620029082) (lf 9372080995515052818484) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16980353229) (lf 124807187562532) (lf 16980353229) (lf 16980353229)) (node (lf 1153061709118619838) (lf 990906277297782806) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 11476983971) (lf 1035953267547095140) (lf 11476983971) (lf 11476983971)) (node (lf 118211393167559) (lf 9298140910026889052236) (lf 118211393167559) (lf 118211393167559)) (node (lf 57731273498665) (lf 124809335259198) (lf 57731273498665) (lf 57731273498665)) (node (lf 3375405) (lf 140750106181670) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1597573) (lf 3473723) (lf 990899681972748336) (lf 1597573)) (node (lf 8412526037914533249156) (lf 139647037456504) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5973352521) (lf 963883578008715342) (lf 5973352521) (lf 5973352521)) (node (lf 909387) (lf 140752723689542) (lf 909387) (lf 909387))) (node (node (lf 13624270987) (lf 3506533) (lf 140752253911108) (lf 13624270987)) (node (lf 130304812916909) (lf 117655797940252) (lf 130304812916909) (lf 130304812916909)) (node (lf 100949364581849158054887438) (lf 9372081021903331885156) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 17248886961) (lf 990899679556829196) (lf 17248886961) (lf 17248886961))) (node (node (lf 14161207443) (lf 9060679708) (lf 14161207443) (lf 14161207443)) (node (lf 134702322458773) (lf 9298194935630231552044) (lf 134702322458773) (lf 134702322458773)) (node (lf 103367511405016791359471638) (lf 1022424877619511318) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 66528440164409) (lf 1153009475469443092) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 14698111123) (lf 1144026463994478599) (lf 14698111123) (lf 14698111123)) (node (lf 17114325179) (lf 1035930175722389562) (lf 17114325179) (lf 17114325179)) (node (lf 120960776274080) (lf 1044959919260631078) (lf 120960776274080) (lf 120960776274080)) (node (lf 3211529) (lf 990906277566218266) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1220741) (lf 3162439) (lf 1153025970560024632) (lf 1220741)) (node (lf 3825541157) (lf 837768490630152220) (lf 3825541157) (lf 3825541157)) (node (lf 5167996995) (lf 1026938369496236116) (lf 5167996995) (lf 5167996995)) (node (lf 1859755) (lf 15235514462) (lf 1859755) (lf 1859755))) (node (node (lf 112709673787531) (lf 3359091) (lf 140751447769168) (lf 112709673787531)) (node (lf 11142112670088564097038) (lf 1144052852273938460) (lf 11142112670088564097038) (lf 11142112670088564097038)) (node (lf 1513254010252525640) (lf 124807187365900) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 811091) (lf 666610816484802574) (lf 811091) (lf 811091))) (node (node (lf 83572884127876) (lf 1026915282100977708) (lf 83572884127876) (lf 83572884127876)) (node (lf 16577257623) (lf 9371864822732938641460) (lf 16577257623) (lf 16577257623)) (node (lf 66526426882133) (lf 138001327013914) (lf 66526426882133) (lf 66526426882133)) (node (lf 2072701) (lf 120958896734228) (lf 2072701) (lf 2072701))) (node (node (lf 10805797007) (lf 8926462036) (lf 10805797007) (lf 10805797007)) (node (lf 14161584323) (lf 1026922977675739194) (lf 14161584323) (lf 14161584323)) (node (lf 107598678076773038304280644) (lf 140752723509296) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3227925) (lf 103364831199264) (lf 3227925) (lf 3227925)))) (node (node (node (lf 335897) (lf 3342673) (lf 140750643232836) (lf 335897)) (node (lf 368683) (lf 1026922976333217820) (lf 368683) (lf 368683)) (node (lf 8043708269824413548682) (lf 1144040757645852756) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16980484325) (lf 846758103201513484) (lf 16980484325) (lf 16980484325))) (node (node (lf 2214731791) (lf 3391869) (lf 2214731791) (lf 2214731791)) (node (lf 3557187619) (lf 8486421102795223040044) (lf 3557187619) (lf 3557187619)) (node (lf 1712329) (lf 1022413881966198798) (lf 1712329) (lf 1712329)) (node (lf 1859763) (lf 1153022669206519822) (lf 1859763) (lf 1859763))) (node (node (lf 1253401) (lf 98964099989511) (lf 1253401) (lf 1253401)) (node (lf 34638576115755) (lf 963869284357554228) (lf 34638576115755) (lf 34638576115755)) (node (lf 104576584825607806998102042) (lf 1022424878290599968) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 9445872513900345131196) (lf 6789122477532624715798) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 2214830097) (lf 1135024762768031830) (lf 2214830097) (lf 2214830097)) (node (lf 918844288368394372) (lf 981896874993287244) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 108203214755541699262988326) (lf 138002669469776) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3522845) (lf 1153018272636338212) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1646745) (lf 3359067) (lf 1153035866567475262) (lf 1646745)) (node (lf 11068262641749675245580) (lf 981897974504865820) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 130305886822541) (lf 1135024762164019286) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114718439) (lf 1153009474932572172) (lf 17114718439) (lf 17114718439))) (node (node (lf 11879587985) (lf 98965106622492) (lf 11879587985) (lf 11879587985)) (node (lf 29140480991253) (lf 1135001672419541036) (lf 29140480991253) (lf 29140480991253)) (node (lf 48933972369477) (lf 1022424877485293588) (lf 48933972369477) (lf 48933972369477)) (node (lf 16443547829) (lf 972855591146553358) (lf 16443547829) (lf 16443547829))) (node (node (lf 12416393365) (lf 1135009369605242938) (lf 12416393365) (lf 12416393365)) (node (lf 103916399665325) (lf 8043699252721969889338) (lf 103916399665325) (lf 103916399665325)) (node (lf 69825364451407) (lf 1130522264732368932) (lf 69825364451407) (lf 69825364451407)) (node (lf 17249067261) (lf 140747555454998) (lf 17249067261) (lf 17249067261))) (node (node (lf 55528357437477) (lf 1144039658134208517) (lf 55528357437477) (lf 55528357437477)) (node (lf 127007486173379) (lf 9371972922318135263308) (lf 127007486173379) (lf 127007486173379)) (node (lf 66527500738601) (lf 1022425980218163268) (lf 66527500738601) (lf 66527500738601)) (node (lf 3522861) (lf 120957419896870) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1204363) (lf 3375425) (lf 1153035865627951152) (lf 1204363)) (node (lf 6912548903) (lf 1144052852877934716) (lf 6912548903) (lf 6912548903)) (node (lf 14027399367) (lf 9298140911126400680014) (lf 14027399367) (lf 14027399367)) (node (lf 614443) (lf 124808529166416) (lf 614443) (lf 614443))) (node (node (lf 1155085) (lf 3424615) (lf 1153035867104346182) (lf 1155085)) (node (lf 130304812884109) (lf 119854821228572) (lf 130304812884109) (lf 130304812884109)) (node (lf 131405666967695) (lf 1144052852273938552) (lf 131405666967695) (lf 131405666967695)) (node (lf 1153052362330144944) (lf 7969885229540465754124) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 1220629) (lf 138547525812252) (lf 1220629) (lf 1220629)) (node (lf 9002839869819446395028) (lf 9372080991117006307372) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804250415303) (lf 1130517865746268182) (lf 135804250415303) (lf 135804250415303)) (node (lf 13872496543863466033208) (lf 6789194534027151147028) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 120409073868947) (lf 113258624122958) (lf 120409073868947) (lf 120409073868947)) (node (lf 4228259873) (lf 8043744288718243676218) (lf 4228259873) (lf 4228259873)) (node (lf 1153042465383121056) (lf 138001327194160) (lf 1153042465383121056) (lf 1153042465383121056)) (node (lf 3326217) (lf 140752253567002) (lf 3326217) (lf 3326217)))) (node (node (node (lf 188423) (lf 3375437) (lf 990910677626060856) (lf 188423)) (node (lf 7046897705) (lf 963869282075574300) (lf 7046897705) (lf 7046897705)) (node (lf 6107553867) (lf 1144031961552699476) (lf 6107553867) (lf 6107553867)) (node (lf 9224444023323630321834) (lf 17181925596) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 918813498284261508) (lf 3539315) (lf 17181671518) (lf 918813498284261508)) (node (lf 11142328850567661928462) (lf 9371756731943835041836) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 1513254010252492816) (lf 1022425976460066828) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 2023669) (lf 846761401870663694) (lf 2023669) (lf 2023669))) (node (node (lf 1237015) (lf 1135001673158066220) (lf 1237015) (lf 1237015)) (node (lf 1107986675349635222) (lf 8412643138097551884340) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 66526426865737) (lf 1022435873004388378) (lf 66526426865737) (lf 66526426865737)) (node (lf 208915598884972) (lf 1153025968144105492) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 12819112079) (lf 139646433132549) (lf 12819112079) (lf 12819112079)) (node (lf 1613893) (lf 9298194943326812946490) (lf 1613893) (lf 1613893)) (node (lf 134705812644005) (lf 1022424879901212728) (lf 134705812644005) (lf 134705812644005)) (node (lf 3162391) (lf 990899680899006496) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1187975) (lf 3473749) (lf 140751448539216) (lf 1187975)) (node (lf 483371) (lf 1144016568389681180) (lf 483371) (lf 483371)) (node (lf 12249124497688531386436) (lf 8412697199984778100822) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16980484269) (lf 8559955859918876213260) (lf 16980484269) (lf 16980484269))) (node (node (lf 3288473613) (lf 3506557) (lf 3288473613) (lf 3288473613)) (node (lf 11289668610479358230546) (lf 927836086876094508) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 6107603027) (lf 124809334865934) (lf 6107603027) (lf 6107603027)) (node (lf 8389599349) (lf 855762000834707470) (lf 8389599349) (lf 8389599349))) (node (node (lf 5972893719) (lf 927843783054671879) (lf 5972893719) (lf 5972893719)) (node (lf 11585104751532957843482) (lf 981883682867068980) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1126020867820241098) (lf 124809335013408) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 2089087) (lf 846773497035620374) (lf 2089087) (lf 2089087))) (node (node (lf 1335331) (lf 1144031961552699399) (lf 1335331) (lf 1335331)) (node (lf 1026932878649892996) (lf 1135019264605585484) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 128108608413863) (lf 15235514556) (lf 128108608413863) (lf 128108608413863)) (node (lf 3277089) (lf 140750106165284) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1006739467) (lf 3490139) (lf 140752253861950) (lf 1006739467)) (node (lf 11068532857727317475340) (lf 1135020364117164060) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 8707800064226900869260) (lf 9298185953719744233562) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040927441) (lf 846777894411108364) (lf 16040927441) (lf 16040927441))) (node (node (lf 1204243) (lf 113258757996572) (lf 1204243) (lf 1204243)) (node (lf 11363716796102272647188) (lf 963864886311043116) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 12544308436063486623764) (lf 120956211978260) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 8121147495) (lf 140747018584078) (lf 8121147495) (lf 8121147495))) (node (node (lf 14564139161) (lf 1144016568389681159) (lf 14564139161) (lf 14564139161)) (node (lf 103916332548268) (lf 9371864826031473524794) (lf 103916332548268) (lf 103916332548268)) (node (lf 1576329145188270158) (lf 140752723410980) (lf 1576329145188270158) (lf 1576329145188270158)) (node (lf 3187075) (lf 846767999745835034) (lf 3187075) (lf 3187075))) (node (node (lf 88255274378863047984037892) (lf 126452763656294) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486430125394151096454) (lf 1144026463994839116) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257893) (lf 124809335308356) (lf 15638257893) (lf 15638257893)) (node (lf 3457327) (lf 990893084902883376) (lf 3457327) (lf 3457327)))))))
set_option maxRecDepth 524288 in
private def p40321 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x451608081428f4345143d0523b89b201ea91cc04700920d0a45dc8c911761af291bc7d90f5323443d4487190e248d646087dca42b48d490a8c64a46b15d42bc8c1ea2c71c1c28991630ba548ce076912aa463213c917c8d30f4148b60aa833ea45705f4914c0f700f5489e1c4833aa44b011c024833e9a6f062c69b52238f42234c3e0522190b213fa90fc7e50f2d151e2a3879b80b61e6c439521d8f322304428521b93f227f403d5219a18e0e8a90bc17f00f521fe382857509ca154c43f888d103223b41af86190ed148562bb8c18a4270a541c2521184b60d7a907c15d02d6145288fd0cb0dd2447a906c35f240a155a905c4eb07760ff2904c23503f9481e325873ea40b206c412888090cf2324433520381f601ea88ec72d03164472900c8251035228645a88a0a2b718848ad8816a3ff0b1c15e48e391c620443b1c7290ec61ad41ad51fd8e520e343b151fba21e23528fcc7350eae1b1c1b651f7a2f618fa424c8e5109145962d19164a3eb1c0c3328760a3e71a8416183a6a3e30f942e951ef849e0d4a8f6c0ab0796118a8f5c8e5103d47a626284a8a3cf0b1c1d351e5888a11ea8f1c42900f547862f4869c8f9723443e551df8f36016a407c889101d47762ef860a8f271e4c3f751db8ca61a7243cc8790ec147660d3827c915b22b431051d78ce61daa8eac655089e46a28e9c56b0eb21b142af51d18e161daa8c4c7350db20bbc17891890acd473e278802a91af1cd42b086d906e91e2e3c588d6a2af0ba48b648798e56238c47387930f16235443c91570c221cfa8e6c1832375472e32a84d30901469e8d38866a3930d141d4487791ca21da885c7350342115488591c88ecf1ca43b351c98e6a09ac0d08372a38f19ac3b351c58ce61dc28e1c7270c960b1c39f83a72383235c46c8820a37f19d489851bd84d606648bcc39322f146ee39a82e907260dba8d9c633236546e60aa81caa36f033416851b584a20b428d9c735072a43028d8c735072a1dca8d7c735033a43528d6c71302aa0d0a8d5c713068514be0aa85298a5e1b3429451a98cea18fa8d3c8c911d14696228844d00551ce6394873922d6468e39487030cca1d8a2ecc5a30bb146862d4867907f61c3c2f3519f888a45ca8cec6e916951d0e32486e90e85466e3ba876ca333091c12085c6a32f16a42d68228914f1e4c45386208e831d048cac62111aa239445351938caa44dc114478f8f1e21fa8c8c5770e52463c39c88d50f2621dc47190f4a31f15dc21f866b0e521aa43568761221a15428c6c8d910f1462e04d819f2313114c015518784ca456639a82e922b1461622584470055460e3b0910da21a21e28c0c37b0cbe0a8a8bfc09f054945f644f88e8a2f716ac2d6802aa2f31cd41748374a2ef1c142bc8760908722d442151758ade19743ad477f8efe1ea406451738cc244c28b8c7290ec545be2d386f30cae171a8b6c71302aa0cf28b5d14d11c545a636c8530a2c31ca48b0489f9192227a8b3c25f057122a64548620a2cb0f942ec5163914222d4434516184ae0e3c163915f8ed2452415c515d8c4221f48adc8b5115945661c9836ca20344043b451578e561544356873ca2ab1374289515389d61c4c0aa85308ec31ca43b0515182fe0d4a8a7c877229b239446a47ff916a1ffa8a5c72904be0e44160876922931ffc45a88ea8f3722cc3cd411785da1b6c08b833ca28f0ecc1ff45db8092176c1144323807209040f4821686330c643638322817b00d414a80bca28b234c3ed514389d61582088c11302221b6a8a0c2e306d944fe170833c9f87103420b8fc2a27b00dc0bb807aa27716a42f0863ea27307a410a51378486090415151359ab2102c6ad5133883a107c23d51318e6a099431f40018012000427d83cca25f0124122807a826b043c09a512d821e05dc09a512b8096108c03d512985364492893d125017e19841515125806a02f23f2c8d30fc9000e00480030002016c1f38795106f234441b44d189a201ea891c793224323543a0511f8c221d0288ec3610d76155288dc1fb0f19446639786570de61d5a88bc42d00f5183e307874111aa1e4c40888b706b6187435e460f8c1e184c35e835b21db22ec4648814a1c7043409d47f18e6643b23c6c3cb0dda02ac2d085bb11261e343f8884121c6445630f8462a2272114310878f115d44460cb819b0055435e275873321ae159c22983fea21f2394408510d8f16239a885c6d90acd430e8618566a2130fd40155107870a4142871c64d21c5441610882a4a2071ca41c8866d04be1d9c880d0e506bd437e2d086ef0c8e437a87fc1550a5543f617183208b8b169c2e250fb8f8623043d650f98e261b6a87bc1f3058609e22b2c7330892159287ac7290cd610fc3b086b30aa1208e47783a70f231e4441150f385d21b6a878c3d3005543be39984eb21db113c2af50eb8e66435a874c6eb0c961cea873c73505d20db286ec35d0d5e4372872c8e71027236440950e3815609fa870c2d506b5437e0fd85baa1bb0d7c309873aa1b71ca443b88790f261e2c46a88e70e7218343b050d98f52234442650d7889e43562758566a1a71ca433682570ec6434631088e71153236445450cf8dbe192439d50cd8dca0d1c38f50cb8e56137c2a850c9858e19b41c783a30ec6431e40f90c591ca238a861c4f109e600aa860c70d0ee5) (ReplayFast.packedGroup 6 0x4372472c7292191236638391f091a71ccc8e948d18cda4582464c66d2295231e02590d68f1b19343c648c18aee43d245fc5a3253d22f638990fe916f1cb487048b5807e4512459c5a3249922c61279228915f1ca48a648ad8e5a4842455c0312411226e393920691231cc48cd4001882600022ebc5a30bad0d7e396835e8b6f16842db412d805e04b22e9c5a30ba507fe01881fe840300c410041fd806207f21e7c033079d0f3601983cc816300b405840ad805a02b2057c02d015d050e01f8142828f00fc0a34145807e05120a0c03f028104c60178130819300f40644221808208821e8c03307a1080e0188202825f00bc09743e980860fa21f5c04307d50f9e02183e687db010c1f647658e521d922eac5a30ba91f4e46c87d290b7236442d488d91b22242413c8e5104d2196472889a90a72394432478591661e12418c8b310611e9645987a48f5f22cc3d7483b9166214a41cc8b310751e0e4608782905f230441747c391821f0a3dbc8c10f6d209646088389017209440547f7904a1fda3ebc8250fad1e76446879c90d722344354861911a2182422c88d10891f5644687d4914b22d445643b1916a0ec2449c8c9118d2016464880490bb232442e488b9192224a40ec81d111520d640e8834911320744524875903a21d242bc81d10ad20f640e883c85bf222416f48a39112228a3f6c8890fd91f9e44487e68f03234c3c0482d91a620b23e6c8d30f991df6468877c9107234444147eb91a21faa35ec8bf0d7920a645e86bc904f22dc35e462191621882400c8af0c411e7e45586208763209c1d8479d90520ec216fc80105bd016e3cf805a8f2f1e7402d47958f2e016a3c4c79500b5003e3c4800e8f0b1e1400747878f0e003a3c1c783001d1e063c0800ea56b0f2c32286ed08c6027c15481f30b7544061c8866d0e52062c12f91009037206c41288ef0ed1471e39491c686b71cb41ad435d8e5a0d721b0c72d06c11cfe393873ea19f1c9c86747698e521da22abc72b0aad154639585508aa71cac2a945558e5615522dcc5a10b7116ee2d085baa237193488d529d80964a72943c655250d3d362d58f4ca4ab16a492a52b3898a3d1a944c653251149e63299278a417012c90551c58e6247128ebc73123ad474639891d08bb7090c2ed40bd81e602f28ccc5a72331451e0259146a30309948c051758e5e45d28bbc66b22ed435639990d4a2871ccc8a151418e6a450289cc241227144b601b912c826b00dc09a5129811a44a2114c049045110060258400880b012c20243ff80960ffa1fec04b07f9100e02584028edf1cc43b7476d8e621db23b8c7310ee11dae398876a8ee71cc43b950c18e62430210ac0390429158e39985628ac31ccc2b043758e6a0dd22b3c7330acd157e399855e8eb31cbc3ac40c1806a030205fc035017d07c62d681f0877b16ac1de413b806e04ea09bc037026d034602280d08bcf16a42f350e3806e438a061c035018504e601b8138827b00dc09e45c78b4e171a2f2c5a90bc9178e2d485e2842700e4109421b8072086a10bc039042d086601c821887b300ec1ec43d780760f5a1eec03b07b90f6e01d83da87bf00ec1ef436d8e6a0db21b7c73506dd0dc639a837086e71cd41b950e98e4e43a22e4c5a70b91172e2d385ca8ebb1cbc3ae475b8e5e1d6a3abc72f0ead1d563978754a52f1c9c94b51978092465a3bec77d001d4ac6073840b24954abe04b863ea55b016c09687b50f2d4aae20085ab07761b6a954c6db023a4a8a953c63704d609a436d92a589da13bc01552a38c6e18d404e917aa5433ee481983a120194a7e33285d4a53b0ee41ff529b8c8e07ec13c529985d20e4c8d652978e561ca46465295809614a2949c5a10b46323a943c2cf250d4a4682283a11f994a3e381870518e54a360df859c9feb3b841578ff4a5173e140d38e7c9e9b108421383bc9cd706940d58e6a9e8f19d422284aa9d6f3d3475b848d1e8d3e561e58f431f2a06a474b52898cea131435152878cea133c35151238e4e448a942d0c5111d4a0e373928184be413e1c8866d10231c9c82747938f262042890c6e70c861c9c890527f8dce49f6321873b8e4e1cea3f9c8b50fe549ee7ef8f3b05f240ca93cc0350076134c2425277887e432a8f5c1a91a591fe68f587f8a4eb19d426584aca4e7431c1d2473d8e4e1cf2870c25f21c149c60d48e76a4df0a1431f526d843a0b0c15c4f7d9e2e39dc0d48f7ca4d719d426586a2a29b13942ba8552a09f1cec471d14d11c53de67bc904e909722d44254f798b66411a737c5750ec139a67348e6f03523de2734c1a5035639a2891d123102149a647087910745499e28e86da912b0b5417d4807912a22d44035265870a0c82928c2c724a1498e31986a2a4c30e0c15450eda1da1af292fc8e50ff149761168d96a47b48f402d40b380b648f4059525b8cea132c34e525980ce01ac1685257806a00e434f86330549397e01b80350076397c2d98e58a4ab19c42f25253a21e207a928c2570571493e45a88948eff00f43bf524d8cca174a3ccc8c10f32016a925c4bf243b487402d521f80b6487c0fe52498dce190c2d0831f03e616e439d92479126232446d524582e201ea921c86d0f7f23443df5241914221f2914c17b245122e646c88b90d7948d60ec92350f8548fe43787b591a61ed291ed22f0f2d)) (q (ReplayFast.packedGroup 6 0x7141cc93c10d4217a4129842322564f6c200802907760cac192839306a2430c9de86db0dba4f349ef8c9f178a4b945b653cd89ca137462453c1849e4f023fec3990ff91fe63fc83a28ffb131433a8653279a1a843bd87fca7bf1bfc9ef871ca7cf4f8c5b686f118b54f8e37186e5169d4f7e46588a11ebf19a42e947fd888a4ed42f485cd04a6108c30585a709560cac19487fd07120f849ed83451ebe18fc369852b18f21b7c805c6ff0e3a4ba439e4f5f86520c9419582530846012c22293b5090e0e2431d809507260714066912b227a055c1a8838327c64f7c790900b1ebe22d42bf93e5903a1f229f1c04b0b9a430c9f092ab18f230fc6338ba916b61b7437f84df25c94f86952852aa7bf0ca419585cd04a6108c22293b5071200a41348263080214ac06684db22560d4416393dea6131bac98453df95962afc58e86eb05aa1bfc30747fd87120f849ed80c5009631ec29586d30c7e095404a92a504c61ff49eec2c7163d4f6e38191a322fa22ca3fec669057a1ff43ff889f11d6174c8d186ff193d4f6636793d78db214aa9e6c4c5088a19d49e680ed09554f3634b84450ca6131433a8399279a12ac9eb832b117a1b4c9df53d7849e4ee416185cd088a0e241a2916308f611fc2b482910b920e4c9e9921923454f5612f82bca7a731e454d8c6718de2ea436f93c38316190c95b5163883a458a9dfc24f009611149da83f507de01ec0b8852b0d8a1b6436a93bf27864f3e1ed847ea79b093c161804b098a194c22293b50cea0e243bd84ab018a4ee49e69173019e4f3c45e86d3254a4f46131863ea79f31ec5d386652346097c47587ff05794f361c483450b4e1b5436583290a5631ec63b8c6d0e06468c97393cb912623a29e4c1e103f94f1e1488214a78b00cc25d53c38c7e12ac9e0c28727714efe02585a70b8e18fc36d81eb0956025495253bd8e5e012c95591630e8a11ea9ddc5c507aa458a9dcc0ed05a14ede3738738a76b00ec01a847ea75b16ac36a84010956071c295538b84ca4eb49c553b38e6a0ba487c53b182f204f29d7c26506e14eb63638372a75745ac39f53a9886a464a178c2f106e54e9e8b5873ca74b03c406153a38cf2089c2f353a18f6a1f029cfc6f506f20b8c3ab862b06e54e7609582fca7371b7c39e53998dd24b4a9cbc2e9072a4e143b653958c8a4daa9c9c2d506b94e4621c8462a71f04ac28147d190ee1f429c6c6fd0ec94e2e32f837b0ead48c607084c1246202c29c4c6490e7d4e1e47688df0ece1d9430686a90e751db638683950ed94e163198374a70707cc18053818cbe1d5a9bfc06f026d4476336911ca6fb19e438783fb0bc54dee35a8768a6f31ba439e53778dea1d5a9bac34506794dce37f88baa6e3184c39d536f8dee1b6a9b6c3d308fd154e26f8552a6d70f2c2dd536984220c829b3c2e3254e450224cc43f0cde12629b2d1a50c7d4b5e37b92d6a6c71cec8b58764a6c3216c473535f89864d762229320a6b71bdc8cc53218cf24c829acc6f70b894d5e045802a90ff062c43f53558dd61cea9a9c5370a294d4629b84fca69f192c13c534d8422171a9a5c2e306dd464e3379192a6931bac39e534791261c7a9a2c82711a94d0e2f485c6a3ef06840cf836b23ed4d0603983d8a67f0b1c1d1533d87ee00aa99dc2e306394bd626e92f4a6731ed43ca53378422196c2e553358c221cea999c2d506c14cc629983450e3d4cbe26e84fca43b0b8c36d42f590ba224c45d84ff05ea1c7a25dd21d09754cb637e86df21b54cae373873aa65309948a05327811e4492992c20705454c8e26f9314a4931124924532187f6129298fc3b707ad4c7638486770ed54c6e2f485e2a1b7436c2a886110c2e4c6639d916b0ec14c5637490e121b615444739314904b20944285317a18a154498ac6170ec14c4e92785b6a62317a41f085e2a61f17a4986c5330e354c2e8b5873aa61304ac281873b260f218446f530587660ff2981c3cb09fa117c421885ea6031b84272853725d54bfe2b792caa5fb10bc2f152fba31a154297cc3cd25ef20d402d52f58a6e144a979c6570de61d52978c6e10b6d4bbe38d886590ca230a976c5e90e350f5632c83d50b894b3632b92cca5d70f2c90852e98f1623123a0c4350e811336266859ca5cf1b842f5871ca5cb0b5430752e3912621ea970c4e50a6e432c96fc51310ce21ea96ec5eb240f19149035211a422452a96dc4c325b315bc2cd52d784220c6a96ac8e7231a452a416c82d07994b4e325873aa5a30f2c84b50e1a31a1e2c87052cf82861efc3c452cd8de61712965c65d0ea94b263148754a58f130c962c44509494b0e2db92c189fa4afe4308896a57b192439d52b784be4ada95dc6df253f192494f914f0e754ae6227856b0abd4ade39d92b1a3f60d7a94fc4e5249b10e42a852498ad2157a3a0c72704be1d0210dc249043548a621f8550a42313f4906c85d10f54826275855ea40f0f2c2db51f18b4e17142e486c10dee092431f82830425474e33d876aa337219c289519384ae2292253c631094d458e1d98400a2c317ac38d515f8efa1e228a6c5370e35452e21c90caa28b010c95840b3805a02ca893c7272491447e396920ca23b1ca48af460f8e4e183a87fc5a322c543d621c911c90ff1cb443f50e18e4e447a86ec0492325430e39990c2a1af00d489350c98e4e) (q (ReplayFast.packedGroup 6 0x4f16080812ea7870b8436d41ed83da085a9dec12d000e02b29ddc10f026d4d8e2e083daa5cb1c4c29551e3811a02fa884c7bf1169376e03f80c9015e1eae91787aa8517196c31f828b0b8d375e09693a10285367e176802a8f5b3c643d64763a18a443c3b1481f9042207c40990c50ec5362636b86cb067d347e3968d19114a205c47587629a331ac435c8d15a2e2344e872835a99eb113c2b34c61a54a4f842938151221130e6124821696ab092c10a4b5382b64fac08387ad16971f0c0a145cd83c2080411085af0b9a182a3fec03b23c5177620b80e5249507fe33a84c50ca6111425284ab1a3e1a8421185dd03fe0fdc2ff87fd019a0f6c23f808b22491ff612983270c76108c0258445276a1ff41a88b4b225603a415347fd8e6a1cbc1948459090e0e0c3fe4b4b84a60d44182912b01d20a923fec63b054e34546ed8dd71b12367c074803f02be105c073822f227a12ec0178cf483ff131433a86531a3e1a842ee825306521b24369852b0c761b0422284a50846012c25587fd08b2121c3059163080211fc2e5802301d2449489e821103fe0a6c68c8a9516aa30e40958cf48bbb131433a865306521114252804b0956344c9da863f012a17741958b4b090211ec074916327fa4f825a5c5690cea131422286531a2618fc2528d1f0d42108c2ee8393065609542f487fd07120d145a98399064a4ef49e292e51696137426f8c6096972d2c5d68bbf1782500c5d14b4b969632746398c85251e4bdc55752e598aa2d2c5cb4b6790b623125a9c675098a194c22284a50956347c35082530846344c31f85dd0c160e4c04a8255065217a402587fd276a0e241a293e10a5607ac13186c509b6172c1df8b5307321dec9728c99162a2d9c6298aad0c964c22972d2e516962b1493e8bc0a5cb327458b927d8dfa23925a9c675098a194c22284a50956347c3508253276a0d44066912a96971b7c9dd873c90d7224c38e45dd8cea131422284ab0ca6344c31f8095094a347c350842304a617a402583e1276a0fec1fb85dd0bfe4f3c074912b038a4ffc1c98389068a1de43bd9297064a0d4437c86db09b621ac5a58b5325ca1c149fc870524fa32245e192f7156549f638285a10c8649f49b188db0aea22ec5af82d5175d4b9694b92e5193e2f1464593c315694b962d087010e3a23143c588b924fa2dbc16a8bc696a72d4c9fd93d318f52d4e6318ba5152e4f0c63b486b90d631ac5d08c3718de31b45a986fd0dc64b92435c86b192e2d9464a8bbb27ce0b54380860e90d71c144358c7d192631342ba931490d71c14a0286e328021c7443588cca80b313c62094038aea4cb2a00c7050dc614dc38e8513118a15d43c5873d18fd4ffe86193fd84c644929fdc6fd27f31c749fbc8c3218a4fd25a5c6ed0dde1b845a553f58cda45c29e0c60d22e14efe87688b6a777236c46a8893221e1c74718c6b506b5347e33a84c5088a12ac68986530d2e347c31f93c108fe19d42628445095603b4252865306564fcc9df91629a3f19d426284450956194c68981c7038a033c12793b922e61a5c25287fd08b2121c1c4872f0d8218ec36486d30e621ccc29593f322c64eec0ff847f278a02f468f8e30a7e70cac1939254a7e3041c0a053ef82ee0c1c1a953eb810a032278cc7c3028112f6017803300623c6225bc4b700aa12f29efc7110bcd344e22284c50cea16a42d38d1304a6182c21184a49a271b2c36a86370b5216b43fe84c50ca611149da86750d42093c95980452772033c0e281c7094a4f842b39163073211fc14a91591a264f166418c9b18e22ab45de93ad8e0a4bde2ba91009a27121c22c84c50b5219d432986a1064e1ff495981bf038e111425293b5008a16b436580cf27c2458c9d6840725ee093c9dc847f052a18dc1cc9159038a45ec07f8d12a5ef38646c78e2f1aba34846fd8041046603940ad93c49a27111436a8567098a169c2d48459090e0e243bd8d131c6331cc6348c7517461b7c710c6431c3719b412f88109a2716a429b8d1318ae310c2ba8e1e9c07105c7114855914621526fec1e104411ff626284450cea1ff42524dab9c1e363c2e88e2e9b231f9c3cb4d778f2e228c2fe47fd8ca6131422285cd0ffa141c8b1847f0cea12ac04593eb27be11ec02593b508b2121c89281ff1a321a8405e83290b1607141958d1f0c7e45ec9d680ff080e344c6a2cd1d0a1a387a689c4b710a21f0c6a2850d1a2535166b08d2502d2050268fcd1f082e12dc42887c31a2a14340af8141020e351268cc50722c6094c211860b065210042d785a7075618fc68f8417096e214441783cf1c06143468c4d1f9c42143468f41ff8ca61314222916308fe4fac9da84590cea07fc16186a104a6108c193912b0c1610040ab85af0b4e0eac31f8e1b1bfa3644073803308220f3c020822f25ed07fe1378653098a11148b1847f08b219d424393ef0c7e386c6fe8dab08221a5c19382911c6236446bb84b7046616cc0f081ff0fce21529f7c653098a11148b1847f08b2121c2d585ad0b4e38646fd8da90802104434b824f064e4f1c03b8e2f06a6363c6ba82f3046607840fe87e910ae12da9f6c25f06bd4fae22284c50cea03a425553df898a111433a93df09554fa6038806f06a54f7e32984c5088a17343fe850722c611fc04786370c761c1c02583e1276a19d41c4834501d2) (ReplayFast.packedGroup 6 0x16ac1ee86cb0daa04fc295850d29d2530c7038d09297613ec6bf82f9168d53a62d385ab07ba2a5c61d8c6b16ae52c45f354e782ea04f2a72c35d035a1f5440c54dd97ba2f6c2f58bd8a9b7057c28694d78286490c2a145bd8a1216f2419c833294f536c6e648338cbe20cca53862d0d861dec34e87550b02530aa53d4d729ba20cc31685a70cbe1dec34f94a71a120a5455394e38356332aa6ed4dd29ad538606a91dea9bb059c3bd94dca9bf043c09d54dd86fa1b0c13792ff027a04ec037801f021e02fc6a48ccb034e037404080ad0f431e840ec48338ef620cc2d385a90c1609446db48338852108c216842f00f201dc1be94bb0c5a16a42d6865f04de1dec3518295027a08a47038d7f199638d470b8e251a12366411b845d03c220caa6bd4d71ac9536e3a58dc6a9b31094a5654d78e96357aa6ac5a70b52094c305807706a53b262d385ad1d91529e361865f294e1d52a69d10f100521ae1a3886b2345534600f80be9b670e846d954cf86463622a66c15b0285532e021803f1a3553260b894c78d961b5429554c59c521c646e354c39c8a530671a87191b9952fe217860aa97b033425554bb8b4e16b41268216a973093415252c38c8a0f2c96154b789f6381aa5ace0709f638d2a59cd5709f63572a58c12b079633daa57c2cf0d4552b62d385ab07b552ae4518796a95323d447b807aa94f18b42d385ab0d3a1a7c722828f1afe16cc70394a588da10941ec54a3859a094c34f52258d961b5c9124957806e255aa50c6cb0dae3bae2d485ad1dd5527e0bb813c87a3016c41a83d0a93b239c409835ca69b33140d58d00a3bb372c1d08db4a28b169c2d5842707b53c066af8dc7074236ba77cc17f00f6093c12582a49dd708a419f4ed78336065c8bd4ec98496085a6dbcd651b9a0e846db4eb99c2638b42878d2493e7090c114412182420b6417e49b9891a45124abc10f011a45ea4a7c6f30eb91e6e37b934c8cb7108c8ee4317807e0c5c75e45bf8f36150a2dec41709160f9c41284b88667196c2e2431780823b340218eef06660cb476b85bd0dee33a477c85bf0846107478083171dd516fe37b80411d9a010c777949b1dd6477478083178e3227cc4dc8ec909f60c5c75c45bd80863bbc2de8ce91df116f68718eb900823b341968ed70666010c77785bf09f63bac20e85bc8b7f0104766894f05f23b2419185bf1e021c644dc45bda1c63ae419980431dde0ecca4d85bd12ae3c028eec24723b927ce38c85b313e5526e1d983da906320c4439495786660104766832d1dae1c644dc895709f60be47758ec90b860f6a199c0431dde0ccc674c1730a421496210854c866f113c25543339df2010476680431dde011c6748ce7066a0cdc199832d1dc2045c36d85231dae0eec27a876f0a4a4aac202841f089e285633a84aa8a4b010476680431dde177c7808719071e2852291c5230a4a1b6aa4cc7db0f6a04b2a4bc1e9042552560799124a9270ba4388833ca9230bbc134836ca91f172c12685c4a91b19641e985ca826b05e409a469381e603ec23f46878d261a1c31f548b808e01140e85483833a4624a415489a9020dcaa43c19d290b11242b48562a9070674a408374a3131b648c454818c7a09a413590c2a8ff13942ab5347a68e23a2a1dc3cb287551f6129817b06a54c5626f857726295096a1288c2a8f71944a3cc37926ed1a9e1ce871e8d4b1a9c31186a4a8e31de4a3854778ca6134c34e54758b462362a39c7750ed951c6339876ca8df453c2aa546da31a48a2a35c73b229e48a2860d2e90e3519ee33d90c0a36319ec8d851898ace11548c4546989d6149a985d30b22e1519e1fd870f0a4d39be3828e6ea8cb089c19f5463a35e067431e8374a8c30e54a03545f844e00aa879c73521e5517690088ef22e1516e22490d4a8b3235439e5457833a33d2a2ac44f0949514e3ba87568e1b1c34448c67307322242a28c2e10e260cf2a27c19d2375513638d88650ba5512e1fb84a4a89345c430c835a89f3201444988bb05fa13e438f4895868e2252a23c5ff288b19c434e544383b6152c2ce51d18ce64742a20c71909f950fe45387eea7974f2c8b844cd83ba1332a1ed24f10f950ee2db845f2873211444b543788520f7aa1ac77b25fd50ce1c68d1ea8630e3412d8d14a85f0f948bb857911d6212c24a5253a4a60e8aa16c7310e1a4f0aa15c25b06b519de33b9429873243028f2c4c323c9509e17190fd063605dc09b486b90d623a2446c88d11894c4e98988caa84b43143b0534d8cb64d329b3c73526cd0526012801f02924f82a11c11128315086a0a8788a83f13eca0ec1010261506e311863108fd1216242862908f911ae23c846b0c7d50660ba81369067104c17c84ad03fa1f9c419541781ca1f740ec54158f7e0502a09c02d01c21e22a07c0dd005a00fc08087950f6a503aa08c62b0c7a1202345c17b01d61ff2000c001015d19fe345867f0c7d503e0d5812ea81b160c2c086a2a8171bdc2e55409907a1f22256c4fb075a0f32253c4a70959501e33b8772a3af1c348eb54058c4618c424047bd906a1ef23bfc0850efd50060868136a7ff103c3cc51698e1a1ddc3b744738e2605548b491ac88cf197c37a875c8683119c239863e86730d043678338a7fb059408093fb8a1e050a9fcc49d01a14f4e08c808d06ce068a9e7c1190db5)))) (q (q (ReplayFast.packedGroup 6 0x344a9092aea8bf0124a2f55d18bbe0ffaae7c6750d42573631484aaab97124425c55c9847e571e0b58798ab8b195435055c38a121512ae0c0f3214556fe06a807f092254f486c84b8ab7b03d423891e2ab77188c31982a2ab730ed41eb55b781de034288bc251222d56d604d80990c7d56ce22c9560aaff03d4abf55b185ca00aaad7c675088a194c31f55ad85aa54d4a6982fc833f430c0cf802aab57192421c845e906320c41e6521d8e6a4872ad4c43508bd569e2d585a90daa1b2c29395a5883e0ffa3d6d3eb020e1eb2ad1c7a90f7e03240038140929f195c4a755a1841207c223ec47d09021964a4d559f91ba493c2dd50af81e2428e0469124813b099c04e4ef79dee42bc24690a2ab3b19c42f1559b8ce21a82accd0c522ed43fe1f285eb21fd0cae20883ad09160caa9e2c159278921ce8ef88730a89565e1eb9561076a1292acac64f0b8d4f3e08d93ceab2701fc06a80aeab2319642e3558f875a556aac6c48b2ab5562e1a080beab1300cc20891deab0f10ac03d5585884201eaa9dc0852a7555f601680e502b655f23d0c7a1015d560e3ed81d8ab03116425c557f88de02fa884c543221221b2abec03f28414fe607793f8a9f303d4a7c5567aace04b2155c7c502810a86150862b055555ee2838142aaf350241f55577804e4d8a91fc1a5247d55d62e0860aaae7007c89248319062150aa4cd49903b155c60d4955caadf10a41ed43338846100210bc2130666085aab6c4270a9955ae078956988ea02faab3d4150f65559607880beaac703c4892536f85c24dbaab0c3b3083a0f5aaafc0e108ba02baaaec081015d556e20583e6a46b056c91a8142aab3094c03d555780fe03540645555811603a405f432b8a220f9a192c32b064a1b6aaa9c411097155461298352aa9f043ca9353ff80864ffaaa6c013003601eaaa5c011003201ea186c111026d0c0e18683030db55526205848b09714ef691793bcaa8f0ed41ec554588ea0f5a97cc043075a4be2aa1c2530c15550633c85e4811f023c048863e969704045a5553f8b820f62a9ec49101914d8e2149362a92f0904a4b553b891a0322a9cc3ad0ba20fa2058c07f08ba02c2a57c655295d54de0749124893f126c24f863eaa6b0e2c45b55338e021374371871f1186214c28b55318dbe1ceaa97c38d04b61d8a233c37d08cd54b61db83dc8947193c92d44a18942128c31f552b82060be4096428180520fdc114427784ee184c140487183b221c42a155298082103c2e887970fda088291fc15b020e48d40a0412f825e48fc2a1552782f204daa92c22d03c20802a91c2530496171aa90c09501a1445e07d9116aa3f08a401080d0aa3b00cc20991de861f0c3ca4f551b85460aa407980beaa33143c6935137a26e08a2a8bc09322f5545636a8cf496a7035c5a9551399e636eaa88c0d719b5543ea008d0caa1b33bc0b28d5caa171ebc064550982b204040a054f38d961b5c0df81bb06854976a798e050822388a6b4cd6924ba35f2a83c16902c233f2a82c039006a0aa2a81c0dd2a03020405654ff9b760e846ce4c398b4e16b461c54fd826e0c72a7dc0e701b2336aa00c16d280133ce67982f91add16f61d685bca9f311c405f54f78b4e16aca714d69847208cc6b454f5806600c46b854f3883210546fc521f83c2487a69accf3034a34d2a78c177277520ce32f86c310661dec3ab54ef81ba039466054eb8f321e543d193bd8f6a4ef2a74c01f026d538e23a83dca96f32dc0d58cf2a967006402f80be99c71b2c36a85270c5a18d42528cef1ab635646ae94b319c63582a58c30b1d913356020803d19a9529e04580d0a947528c6da822f1b2d528e11e82331b0520ce3bd8832a81f477c6bdc7df03b12a963e28142906720cc552817f06fa3b2431686350c6e169c2d485ab0d86197c3aa92ff0b024ec41ee94d51a4a4fa41a9806300d63be405f808b09560ffc6bd4df19aae069469c4dab9ab6069469e4d7b9a1218b431a84a50b4e35fc7038e451c2e390c71285b30916529a61bc8a5102e0d82552c77b186e35941be88331a4a535432f877b293e169c2d586c325fe0f74764862d0b5216b492d94a30d3e0ffc1a9829502ae05c41148d091af6538c2d385a91be252dc6ba8dfb1b5616cc5524df18b4e16a45448a870bd62a2a6bdce2f1afa349c7028cc91b2e104c27d822d281d349603b8d7a986f1dec32f86c329d20df4419817b29da3b241bd86cb0c5a18d42d385ab0eaa4bfc2b583dd293e1dac71a8d251be2129461b8e1f1bf233ec70684fb0a1230d461f8577180537c62d485ab080235ee03c83529a4b1b5445e4c378b4e16ac1ee862d0d961dac31a86d5094a149ca588c371c2e338e2458509180530de2d385ab07ba12f46818e131af605940218c370a1e34940de81bb1be2338c2468b81071a303a61bc41717aa2d1c61b8c0303f212d42df54b1a9d652c470084fb1a0552c62458509296153ae67c84fb1bed52c62d38b3b179629d4a588c12a94f2cfc603812b14f120ce361865f1066529ca74c5910b0a1d52a53c77b29d6197c361883329da3864a53837d25fe53a2a76c5930b121d52a75d4a710660df4361865f09621dec97f8e3529d3539ca7581b51c8653a469454eba9ce169c2d583dd0c5a381c6848d4909f61a7431694bb1afe1a8c17c8295147a06a466554e98b4e) (q (ReplayFast.packedGroup 6 0x43cc12782d101ee03b40e650f385c60dbc184830706ea09ac13486370ef21dec9948b1f058e287c50d948306a20d3c91d968d0b1615c40e59665065e053c87983b700555a363bc877b2d1d0db63bd877907264ca458f825705c6287c50d873503065a3434886850d2e1a6c12782d101ee03b40ce8199032a4a5c646917b09be0db41b48309060a18fc2e38433192e15542d0864710fa22948c9866918663274b0791a486db0d143bc877b193e0db431e81cf095604fc197832d02aa30cc92a8c7b285e3272b49cf371d1206ac7da568da9e2060c3bd877926522c7c55b82c7068a0b8c64f86e3143e286c39a968d06d20c24182819d0332065464684df06a20d3c91d96932c9f30042b8964ead27287c50d917b2b5e30cc21f855510f6224cb4986710cfa327487892e7192d5a4e3298a1f143618fc35091850bd2583cb48c71d0dfe3272b47ca1b143e48ec55b8b1f203a3c94b478e7b035602ac7d58c0103ba194ca0284850ffa1a82b47d0252a6e03049598ecf092230cab46c7790ef62adc7908fa7035606748048e790b0615c4803847509f64012b45c64d11495a2612782d0ad0f09141a9568584ca0b8c1bb8372a6530ddc9945683887e155a7d3cfa70b1640228c4d48123120dcab40c5610ac61b64b3fc63d06e559f62f4967b8dee43c28d9d401039d11de1ca91b306e911a623484770c7d59e618a9422acef07cc1088c972ccf1bb41e596672ceb137cb3656738b66325ab38c26522f159be9278843256959b621c8554acd7023c05f5669aa3602341545667a87a16eab32c375039a18ac31e953708fd598e07980c2a0230d948085661833a3232b2fc6232cbb18c423d565b876a0f72b2cc65d23c9595e3c888ceacab0f2c80b50f18cb2171487885c6aca7082c0155631ac4e58c41eb50038726400ab28c4330c7d593e06080ab1cf559365ff8347166d592e5b19649868e322ab23cab51536591638085370e3d590e02583f900554bf62a6852525f959063188566a07f03d48514fafa8020c7a7d4cfaf07360e747d44ffd813602342404f2fa07e3cbc27d903a9f5f3ff41cf8faeac7f137c2aa563d808e01140e74b6796ce1c6a300c6010492171ab1dc19d11af235c31e8562ac73322c618857318f158de0a7802aac6b076c0e556338a9a05cc0bf8338ac63589c03c84292c6146668cc8228ac63084c2e3562f8baa219438e562d804e576ab15c72b09be22e2a17c3e5285d58a603a8245026e0c7a878c20b21e1589e2e5948f0425589637e87051875588e3298675088a4acc2529537293611fab10c4450ca64acca9b84808c4310e431088a5240221f487a52fb9cde13942ba92fb11cd587e04680c0abab15bcaea54fd85c653f408790fd16aa0c72a7ec2e3284e085403a824b29f9587632a86a2a4db19c4350926d24a94c961319324ac3717a41a2871cac3303342535489833a5222b0bc2c30d49585632186e70b71584e32391d8a7831e2c86293c10e75476616391d923cd1fae12f85b90b6e1c7438d83490696104c0fe87e30fca1fac3ca82cb074e035c9ea82b70cd20882b08c5610ac613cc22a802aac1f089c0f8560d89e2114c2af560b889245cab04c20703e1581e388815507f64c8429893a309de4692b02c6530892492436a863eac071c7c1d2853309ab074c2cb44d189aa1342b00c65504ca0a8a61bc72d186d534e0fd92f929a62252affc2c704ae4a6a3b6c76d0c6656c2afac8d50c3257d2afec4eb1179439e13290e6a37f195422791beabf713ac92455f98c8a191c56748d38eb618a446955cb8042098ca8d51f98cbe09948fc523b89ae48eaa15d35523f622da604cc43087e302297cc2d52855173611685cc969705645a551f78e6a47da868c72921a120c620988308813102497c5529846654a2145c5a7051517760b485dca5c31c0497052a78e6a4a9a955c04b2555572620b95caab87106cae4557d881a570a997c6e9265d48d60839234aa67041cabe542f8a6e54ca0a4c06902913466335942e8c2b185468c521189be4842975c6ed25d554ae0b1952aaa77036ca9d553d81b654f2a9cc4152a714dbe2d3936ea7f7057c9fd40b181b602c2a8fc0ed2a3d376e06a8dda8d17094c34544ad881a12b2a0fc15f283d4b9e37f92e6876316941d8479d8b4a1e7246cc66711b155d61269574aba3108cae8553f885254faaa2c4272a894f2611693c8aa07069ca8154758cce51d2a23c64f288d4e2e1bd938aa7471c449d153c784924f1a45fc703117d22d60ac88b491671c0c4595537811654daa53c17527750c5e01e8316a9371074a4d540781d2529a33dc3990cf51c263849406a66f1bdc99b5305883a4c128a3c41d228d44e601c9138a1a3168c86891a2ab630e5487342e785ce56c244ac6e5112904be0b2812ea4a70e2c9299534abef4804470873cabeb443c1ad43d58c0e0f52af9c67328514dde1be9376abe3500419f54738ce651caaf7d5610bc54e9e9d39170abdb1e2c39e55eb86f6461aa2ec38d031651741af55e985860af2af3d20506c1579645085d4abc718343098d14abc30e3c33695df84be57763b188d522e2239c409835b0d5e1cf290bc24f242d0c3e0bb830eabb70f5cac883daabb303d406155d788561532aeac65d0eb955d62149574861f0c3c18655d3807e057c3cc552180f201cc16852af81da) (ReplayFast.packedGroup 6 0xe2cb3b9207192e1bdcb2b9337042240441a283bf0df61c4c63d84dd0a6e2d9a803c77906da2adc46c8c01112a162c2c18b1f070a02ac8038e790a6e54dcb0f8c7b2db705540e452938e5a097c94956d98f0a1f12b6ad677240d23663bc836d2d8622542c38c010ae21ccc16185830e5a1b8c12f82c7163e4a4c2f4867d2cee481c64b93370bfe181c8088c9d2b2e1c4c2d18c3318f6453443288d8acef493c465914d2cab57f463d52938dc657143cd86630ce219d464b8c9d252659dc6195439a8724e4244ac77b06da1de4b6a8779180222541b696c3156e595434886850d2e1a6cb6b8c8d2c1a5b6455b8c01163e0e14b3180ab1d115b663998c01059e1e6c64b83dd079637fc82a9089212a0a1431f8455089e034461984911dcd5b5e1c5825f2d9959566008ab720120e141c5825f2d9a3234b068f2b07ba595464b56578746595c4044fbf90ba140a44ac77b1f7d201e32686e303f60f2c44a88070b753efe1b687791f7e5b56b6296d3868e0e0c55b96d182565a62b67c53311793efe3bd836d0ef25b0c55b8c010716097c1638b1f1f7e325c795960d191a5b360c596ab2d8f48141af4fbf86da1de4b61825f07162adc60086e3079619147df85b7111e493c43b910f11965aac1af914d2d8e32327dfc77918020f2c1638b1f06da5b0c1c582c30bd23efc2f583a1193a19c438885e32ac241c49f9903aad9713ac36d56c98cce229ab63c183228631ea7dfcc010bd21e6c64b83cb0bd6327433887112b8a178c2c995611f7d5b163bd8b6ead871dec5e356c19556062c640514d8dc64532b5fd49705d646b2b5ed18d10265aee2aa96b98c3e0d7ab22c6e32c895ade1df935189ba4d42b15c6e32c555ad616a939cad6702340d156b183065212b57d0ad08ba3aa2b56d40b063e0efc08f8502ad57062cb3a4b678dc6171c18f85e9023e2d9ab54c449090611ec07a90a329094536380914cad4f0e241d156a58d6a0bf2b51c0e524695a861df9440ad3f4f3c0d1569d8fe609f25b3cb670a011f46a42960d222106c6b3a87d103615a6e2e58bbaad3340c4a4f8f36abcf579cb3a4fc98b1a164c7e45697877e140aa8dc2111e56008ca8d56918352140ab47d5350b461bfc27c8814ad1b08741a2833aacef19141e585eb086a16dcb39c88b0f3d58ae2d186ff2c55473ea4292490336065c8e7535385ca4d4ab30c53709fd593e12a88a4ac131e6c5dc44f98dc613e29b4c42707ad4d6e26f843f0aa943ce21c90f2a6a7098cb04517f8c5218f4154515d807200d41504f1fa8163c7c2e35011a66e1e6c9b783b71e3d3fee38093529e574cdc3cd8f1f88520f5a758c4c3088a12023fac6f726d10db63bc877b193e0db45b783470fea2c7c1638ab7070e04ac8dd94df1e423ca47d491ee901317a42ff96908feb09948bc87f50d2e1a143bd877906da2dbc55b812b0caa327c1a386e3143e286c0c19187051e06740cc8195191a45ec26f91310866155443d885d100a224c281830105fa0efc35a85c92ce61c723fac7790ef60db413287f5101245e26d6c70f24a920265b78ab70caa327c1a386e306ca20240c1812b0caa099450f8a1b0e6a06740cc8195191a45ec26f95af186610fc2aa887b110220143eb8301036207cc8bf4809a9be2dbc55b812b04ca327c1a386e31802202418081f3054a478caaa93e91d623cac1598f1e9013060c80888028feb1dec3bc8b6f156e04ac32a8265193e0d1c37182e92c020a9c1b981f3013e060c18088090faa06c21b6c7790ef61cd4171836d156e36b4b428b1f1ff61a4434286970d361fd4600839306ea18dc13594952822162c0e680ed255e0b44b1182490dee171a807d5af0b4e588a3fac257058e287c50d80ab0c9a400c3fa884507260dd4a41863d04d23234b4693909ff71de43bd8b1f058e327c3718a1f14363fec269865307260dd4a4186330c7a323435084df0bd245b463d87010a6e1c6c462885b09fa0efc23d847f0b1654dc0e64ffb943e286c1c98375290609ac7fd50038156193413e4fa787260dba6d6c7790ef62adc1b682e3193e287c50d8735030636b416186910d0a1a6c7d38b1f2b82095c801836506d24574600819d03320654646917b09be18fcad7843318664abc2aa887b10ba219c807858b039e04fc8b68c7b0e0214dc2b98514a01f1b8c24283bf201e13f28aec1830156193413e87ef202321dcb3a9660a0070db46d68fa71f524eec171915d072652427d4c07500de0b427d3c7790ef60db46d6869b0d0a1a441718a1f14361cd4132837726524b5c64b8fa7037206640ca917b22624614103831905524eec23581790b2d3e9e994837704ca060c50f8a1b180259a432282072cee32348c591f69b5b060c3bc877b05c6327c50f8a1b0e6a3e9c1bb836506d22c7c1638257033a06640ca8c8d22f6137c7fd84d32b5e30cc21f855510fa1ffc6d685830b16400c7d4900f8a6e45b463d50038cde403c15e8491202536b63bc877b1f4e0d941bb8b1f058e0674646818309be1cd41b48a1f0332286c0ca917b1ff656bc619843f0aaa21f43299297202236b47ff839d23263eac32394a7036a076c64b968f26b60ce27fdcb1f2c9e2ada7d3c7790ef65a5458f82c71ff63e9c1ce9002ad2b0e4c994568d877e0f2c8f88c96a2bb0c6418e82490dee0852879d15d2ce90db61c9932906da))) (q (ReplayFast.packedGroup 6 0x21dc082d6a12ce900361b687790dd20b8439e88dd11b623843f9885d0f2220245ff8b7f17e229c426f969515ba192c7548389001a060c1ba8255058e09f40d381a9075213fc1a2853722da2faa006c36d0ef220245ff8b7f17e21ba439e88d510ee29c4b4a8add09be0bcc2aa935b0c3e10cc30b861b17a6132c33a84ab018a192c4cb899316fe1ba439e88db1126217446e87ff0fe6235439382c7269e09f415d80a5043a08b494c8beb0e0214dcb22914d117613f427f834b020a10542d9800c9d53192c53886e90e7a23843c888dd0fe6476426f86e90e7a235443b88dd0ffe15549ad861f0866185c5e984cb0cea12ac06291fe90130db437487790e7a235443b88dd0fe6493c324880917662a8ca8d8b0d1ceb095c73a480986da192437487790e7a1cdc2b8880914be37b41e59359128a2eec344867d15960e142d380ab1bc23a2404780c09bdb235443b967509be236c42e88dd10865bd24a2c3bf07964cdc5dd480986da1ba43bc873d11aa21dcb3a818309be192446d889310ba23743f9924f0e6e15c4170951b1bda0e241ba82550c5618cc31e826904d603044a28e7510122ad273ac2c7200520261c4877906da1ba44908925058e3cf4b238a9b073a14dc8a684fd101217a41df83cb23e22aaa4a2c38903061de41b686e9146a2c744a289411e7a2c0c29b964509fe0e740d48e750b223aa279ec7132372055495285910a5537b6374873d11aa21dcb3a84390c920bcc3938ded1f763cf455a4fbb830602ac1c991791d1e09ac0604f3d8dd21cf446a88772cea137c32489232ded37b60c18735146a0e4c8dd91791bde37b412a826b114e03043348e8f1632069c0d487111f7659e479e56f98bd24d62b7bc25726c55bd6b489390a6b30efc1e58bbb0c9e4d62b61c2c715b9476612b91d8aa371954132968506ee59a4a8d818303e659d4b6156f381c608f4a0756f18bd20b0c35056ef8c6a1b6ab76c39329055bae20d8872add346ecb73c265070d5b8699b8f2b00760074b7056e589be062c2aa56e38cf2178ab70c0230052114c86150678c3a1ae41ad4fb79f6e162c833437186ea0dc41718386adbf06a473a56dd879656a2b6ac12b12b55b4e0ce9178ad8b0ddc8ac56c3a6d63202b5ac5e9077e1712b50c18322f11dfe06d84b90efe2132b47c57324ed59de21a88a4acaf1e6c1c247418c9219bc3a056558cde22929b1c6e90e7a23843c888db10ba23743f991e7058e0e8c13e834906960f3c0549362abcb062c9ad551da21e21dc26f818b2d7552660d284fea7db13ac877858328cd4f76024804b0bcd4d8e0ec91c90fbe13fca8e85029e47095c8e182bd03a606ac06291b31e454afe1e58502a527060c9ad523783d208a223bc19d08ed472e3859468a2bf0e5499448358b0622f23d0d23703b1169630f826108c600b48af43cf810203740d387a0801b016c3cb8835079e169400682df104d472608181612931429601780330a05220e2bf8883109911de174847686db1de41b6877b193d414e1ce81aca043062cb588c8a9ffb047c0d591c9063d3e0e088813a9ec34634b3a4e87889e158a46cd2bf0b75202681085911f550db63bd836c900f062c823436d86da1de4b6188092d8a0d1c929877910125b1440384d306da5b0cb6985691f063232404c8070ef2134c1b696c3101215a455b8c8d1f063d8434286970316137c32986e30716097c82388d92d7a3a1c40a8c971042217437b83a32d4217127b0cab71ec232327c1cab705863d860c584df0ca60e2c12f904710321e3c2aa843f186619d435085e91d0d202640387790ca6134c1b696c3156e202434286971ec20e1455b8fa907163e0c646844909025704a424f83831641347c681b92b824eecb494f6189a6287c50d879b192e236464687330fa2098cb0248d984be0e2c32984df03163a1cb5e90470bd61fec40c8c9d0f1e1c4493686170aa920263bc8809100e0db4b6188d9070a402246ccab70ca6134c22c88d9191a137c0c5901d1f063ff40d180ff021e04547928f61025205043e2883b096e10fc2aa88812402411e1c593ec9013201c3bc836d2d8620249ee4e878316137c1af96bd10322274462878f229a15547438c7aa02351d464e480985862adc46c88091919401eaf288ca9d0f10cc30b843f18664d7c2528c9d07c22d9e37f85d291b3134c1708653143e583422495fb239611ec63d80bb077e1374380853711b24d8cab786f70c122d9c1a887fc91b31a843cd86710cea325ca4d83db193a30cc21385eb07ca4292404c25f07160b0c32984d30dc6137c0c596bd06be231440c878f0faa1554219843f239611ec619809f0cea12940d786a129360e8440448078ef6201a44ac3472d69201e1b687792d862364b62834724a61de41b696c311b25b147438347180222542c382c3100e54d42f486e3102e20549278893240e202464b48078d4257143278b1f100e325a743c2d5068e1cb4338968f193923663bc8c01112a162c2c1836d2d862adc2b888d90d221a1434b9007163e0e14b3180ab1d0e14dcb2a500798021b8c3cd8c9707160f2cb6a82cf0e66287c50d85eb193a16a438885e50bc6089cab09007050a18fc22a8453089e1574068802b029e0722803d04720a64fcc38c902e91b31de41b696c311b20b8444a85710e6630042c385830dc6401c32a92930bd2) (q (ReplayFast.packedGroup 6 0x1cdc1c28779031a1a4432790092d861ba439e88d510ee5aac18050f18b464dca7ddd0f70b8d250e29b914d2d6a13f218cc71324590c061c586490dd21cf446d885d09be4294470879111ba210c927830126d6481c1e583190bea08e49c895ab0a0613f44a180e10a8253aa180c6e90e7a235443b96750c92137c58989fb04b64d8a0c6c6e90e7a23540c68a7105630e2ca8e418d8dd21cf446a84df11c21e44887887711b6224c42e88dd0e4e1924b5584392cea24844928923031a063c1c5825f20ce0d6c45286b505b6198c334866f15622a04265960706022a6c0e9914d074e0ac46ee4f3d8bd62fea6eec5e911c21e4446d885d11ba1ffc1b486a10e320b0c27f83a7056e035c8e4468b90ba1ba439385a1240e0f2c45d871509f90da6470879111b6224c1d196f10e390c6626f936b240e0f2c9c884fd04ea1c641d14301a14a165cb018533069613f427f83c1025a1e143dc400d86da0c643bc800d17660c045868c8b0d16160c2c586e925a6236c449885d11ba1ffc3f9865304ae0b1c9a781f31bba319c26e8537229a0da427e4ddd87260ba439a89e913da1c4c8d68155117a08740e786c50daa031495395af057619bc610468b8ef20c6400684d30ca62ecc1b68301161a1ba496988dd0fe6192c17489e913da1c9c12b82c704fa4d3c04f81f3282212047589179086630840ca9193230a168cb078c868603322c32986e92d2a592c5b18aa30e7a04ac46d885d100a224c18082fd03e61aec35a85030e3a0da61df85e90b663eea18cc00d0ca61de41b686e909be0da45e28a5f0e7a236c42e880511260c64596812b068e140c27f830105fa59141df853303e61ad45d488bd0e3a1b142d9969a86331de41b4800d14be0db4374873d11b621744c0897d178a137c32984d30e6e0c64565838505c21a2c5c784452c424accb1185830b1654dc37b847f077e13f42818537023e39a45d4832101261c4c1058c608d170db432586e90e7a23843c888d510ee23743f98779087e4d6cb47818317521a2c2c591b907124762345c64b0e4e37748c943198ef20da4006836d0dd21cf446a887711b621744c0897d09be194c2698319171e4d6cb478183175205541e985830b1622f429481c90da61b5427794070d1611fca0d863d230a4abc10382a48d17451ca4d85ff0f350f4e0aa83d30c7218d422581550e260b843458597117a4f840ee86c5040e4d4c0689423063e0c9c0e8468b8a66164427e81c9077e501c24243d38e260b8423d8481077e02e427e853327c214a410382632c1e451a18cc77906d200341b686e90e7a236c449885d130225f45e284df0ca6134c33a8445094a4acc17080cf07a6160c2c5868b06322ea48dc871302aa22f40ff8c61067e07bc7914319888a19d432985372c8a453427e84ff068a17a41df811f2b8a11fc14a829106313c8e36986d52b5d1a2e0d181c50382009408d88bd175259148a683450bd20cf419c95c50e2227ca1e9d1e5077e526c27e86f70f36084429996ad0d16165a1b4c36d0dd21cdc1b4873d11aa21dc878838707a647349ad43d3a1e200341b482e906da1ba43bc873d11b6224c402885d11ba1fcc39a865309a63cf433a84451e464ed412a826904d60f4c25292b32c460654025953726da00aa878c00d06d20db437487790e7a236c42e88d510ee224c402865304ca43c479e9309ad424d6a878c2650e6a194c26984452b5e4ed4807c6cb05d20e4c8bc8199247206548bd4f3d89be2a045a28c3102560d1cb22850309fe0c0417e8c1b077e14cc0f986b5117a1c7436285b30b96309a1b4c00d09be0db432984d30ef21ba439382e30e7a237446d88d50fe62174449887706d25a148bc82550c7a09a413593b507260f4c21f935b2d1e522c79e8b031536192c1639193269e09f42d081f3035231bcb4b940a87a70e4c32984d30ef20db4a458f3d201e5884b11858b2cca072c1e99636a01f137c3748aeb1862306c1638537229a4d3c27e85e90b6607cc1df85c9184d3ff638992a69e47134c80749abaa6e12a21b4c36d0dd21cf446a88770306137c2aa843326b6134c3bc9695135618cc1358369032a3ff47918c309ffb194c9da9623094a4acc37b804b2a6e509c87885c108fd3c8eb4a836d0dd21cf446a887709be155421986110c3e4d6c46d885d11ba1fcc32984d30ef22bac163934f04fa07cc04f9427090211fc3628583077e22f498484fc9357060cb4a84d30ca60db4374873d11aa21dc26f855508664ed430b86110c3e4d6c470879111b6217446e87ff0fe60b8c39a8779201e2a045758c31058e4d3c13e81f3013e11fc4d583bf071213f428191410a6e3ff460d830922d926ae57582c713562a0439a8393032a06648bd8f230d0a18faa8dc64b23b14d6602592a50a460472984c537183547c655f83471639202629984fc801b1de41b686e90e6e00344048bff17e22cdcb2684df0e7a236c42e8805112615c4538812b06020bf4b4c850303e61ad41c383bf0e3a19542f485b30b922fda404c00d06da1de437487370c921cec46d880511262024645964b16c615c4551812b06020bf4b4c81f30d761ad41c393090e3a19541df83cb0bd23eee2e48c809d5305c48f7480986da1de4006873710122f1459683470ae2297c1c196d090130db437486490e76235443b96750306003439b96e911aa) (ReplayFast.packedGroup 6 0x60c5388187030a0f4cb26899713260d241a5834711c21e4446d889310ba23743ff924f001a1ba413796e117ee190c3f587190bea13fc27e81a5078a3772158c7810561175e1e9834706da1de4027937911aa443c46d885d11ba1fcc1aa800d0dd21cdc4a28385208e175c2c1858b0b0e57f446b84dd0a6e13fc82d89811f65235e9b98a9a8baf1de4027836d26f223548878945208e0d5439b838511ae0f4c1a388db10ba00343748e872286175c26e853709fe41842c6859120ba3ed44c0c0e512ff06948e4494591ae0f4c1a3836d0ef2013c9bc88d5221e236c42e88dd249e0d5400686e90e6e25142c1858b0b0e25fc26e853721ee13fc1c5904720ce2604b708383149606947d9498195561d040d281a9184e39cc33a9555066d25fe027838b128a160c46b83d3068e0db43bc804f26f2235488788db10ba2374927800d0dd2097c1ad86bb21ee57f45ad96e118dd251632a88d706da19241e98779009e4de446a910f11b6224c42e88dd249e003437487271d0e450c2eb84dd0a6e453487b932f0bd20efc1c590671d0e097c2b1856108661b1445285c50cde309a46bc36d009e20d69bc88d5221e16960c1904687a70db43bc804f26f2235488788db11260034b2283d317d6411c2758183106a450a1e9c36d0ef2013c9bc88db11265914470879111aa443c00685a507a6411c0c188d7112b160cafe45a586da1de4027937911b6224cb2288e10f222354887880510ba003437485a50306235c2c195fd2c8e22541c5825f16b60e941ad96e1034a1aec95f8c6e91af1ba474391430baf306c1c590670e8116961b6936d009d138626e8ffa87a75914581838b267d09763379676809f00343bc836d0dd2013c52f873d11ba1fcc12e8acb031a39d404f8b7f06d3134c32985690892120212ec36d0dd21de4027873d11b62174006865504ba134c2b484492bf611ecb5b8ba884bb0db43748779009e1cf446d885d11ba210c927897f001a1ccc3938b7f0c920f4c1a3834b06922cb44a28369175213ac389936f1776168487b92070bd617d427184e117824fb45c7866f086a56a4452846301c209742d243d386da1de40278b7f0c921954374873d11c21e4446f87d511b6224c46e8843001a1cdcb228ba909d620d452f898112fa450cb0692090306066c0cb863d00560f4c2eb83832da22cb22ebc63d08662dfc52f89451e56081c231965b2cd206ac81d83071e850f4e1d481af035a0b0c04f812b054a081c596404f801a1de41b686e907a6013c26986530ad21124afd96a909020efc04f873d11b621749a8818d1605013e1b6877907a61ba402788dd0fe64ed47a385d723e239d4b2645d787a64ed47a38345001a0b8c2eb88d70b165b4c1c9863d04d209ac0e5948b0ace500486186c500720c7a46bc36d0dd21de402788e10f22236c449885d11ba1fcc006914326e6137429b914d09fe17a42b188d70c5218c422a80c11cd63f241c491f29e8f1de47a3800ca76b0db4374877907a6013c46d889311ba1fcc00687372c8a3d1c9b984eb033a159c31e839306e14dce5818e7517d53d1e49089252dd927b646d885d09f9175e0ce800c87a700341e4c2652da50da6449885d0a6e4534b7c932e831b192c96982c704ae5a7446e404fa5a6433c56e400d86da1ba400687790e7a23843c888d5221e23743f9804f15460e2c823818d2a362c320c6c04f0ef200341b686e90e7a235488790470716097c1ad82db0d6a0b4c35d8aa3030a061c0c18c8b11b6201444a8b6311c21e44449885d11ba22843ff818d0ca6134c1e985830b160da41a283c9229a319c38981550a52072419f83e1018a087415b85d705820b0c64386630bbe57121b4c8db11260da438e86710cfa321c3cd85eb19010f4e0278779001a0db4374873d11aa443c823838b04be0d6c16d86b505a61aec5518185030e060c64588db100a22545b188e10f22224c42e89e913da063432984d32c060d141e4914d0e36319c299916d0b2e0f4c0df8f4687930d241a589eb13ce17a438c879b09fa13fc64083c5079206946eec781074e0ac61658794809f0db400687790dd21cf446a910f009e0846823818b1569013e1b686e9001a1cf446a8779009e443c15895351495013e1b6800d031a1de410882f30dd21cf446a84590562013c51a421189a609bc17082f30dd21cf446a910f11b6224c42e84df0ca64db40c5838b04be0d6c35a8ddd15561bdc108879b2c365ab26eec25f0dd21cf446a910f07160d6c16d86b50316248c26f88db10ba42944708791112623743ff924f0c861fac2f485eb1bba2ac29b6c6e90e7a23548879046a6d7168c333843f11494d8e0a984ef0239013e325825b0dd21cf4470879111aa443c46e87f309be0e2c82382c723ce5bdc13e804f079d377633887111bb906361b6800d0ef21ba439e88db100a0634645936316c6225455153638ef206345f88c8b06da003455186e90e7a235488788db10ba23743f9924f0716097c8238e7520ce0d6c58687410d760b4c35a86551842132c33a8369068a43dcb6086f704225ab287bd20707965102180c711067506361b686e9001a1de439e88d510ee43dc1b6800d0ef21cdc2b8818d06da1ba439e88d5221e54d4180418d8e6e15c432a86e90e7a23548879535031937766ee91d9843a495287bcbff2d562ad2180c35506da))))) (q (q (q (ReplayFast.packedGroup 6 0x5086020942085eb1b9417a577d8bd217ac2f18c9c911b2234973577b8ad65dec3aa97210d7e18c43b5577b8c4618a4bbcc76b0d9a157a105c6f72c1a158478f820b22212b4e569937716695dde09595aca80b134c2408485280a111cab79476ae63112432e97308c3b134c351436190f6220445d92010c3a0d82965c6f525955dd637a92feaee7010c01f8516aee31bdc42e889312855dbe26f84dd18cd0db632b836caedb17fc2e4546789d6113c87794670b024c8226ac43509a947463bc91d09baf04046eb576b84be0d6abb4cb0d26ee2d8aba4c70f2e915d9e923873aaecb19443bd875aaec70ecc1ec5761819a03f2bafc66b2d1540ee338903aa78323149e088c2a6cb19d49b254d782be535ab3bc6492ced5d762d086452eb15d6e2699446aeb31cb4336825f114951264499448aeaf132c2cd565d8caa113c33a84cb24d6496c25282cd225551b62a6865309a610bc213965d28ed4b5696a8768a5934b242bb946caeab1b8432285b8aea717a492d53778cbe4dda469c56b11a55d4690088ef10321e3c27285750ed25d3e30b8556a6734ce4098574d8ca21dec935574b831659b2ba4c3fb0a614b2633585770ed1158e2b085630d8a4b22ba3c66b0af21da2ba2c5692e7d0a4e14182930c7d5d0e3389476ae8314cc2ce573f89a6166ab9ec3e10a2d5cee2bc8b8ca0f3163483c49438dc6250ab9cc26505a15cde327825d8dee097281cc53720715cd6af1930a935711144d5573384be448ab98c56d2e435c843aa572f8b421914452572da2d649fa09cc01b02715cae32a869ea247448c1ad56558ce25952b94c6712621175e37185d68273018409c572790ee58fab92c24f22793d867b088e6a68b16849a2927eae47230cb2257218d8a157ab8fd16b22ed59563279654ae3b097c876571b86f245043159478ae331cb412d968aad7f11242b69208ad1710d4b4552dd8dc64b72b13c6f30b965afcb1348af915e443473757178dea0de49b35623898a588ab71c7112dc5250e26e8942ae2b0234ab25617a54a14b24d5c675098a26aca4d847a88cb02ac1e58647249e210c3f9920708ca400c2f484b12c2d5c4e33887112621488638092209a2b0e44336825f1a29488637184dd0a6e209c910520d89fe48342a856558bfe1a7a876c66f086a229a38bc43f2ca9186e26f812b0dc60b540c587170aaa187c30d90ed06c1466e8cd88e88b8b193c2e257118caa0a92b87c6d91b3e114c2b3570d8bd622fa987d37d261e519ab85c6650bb1413e12d864b209d5c268c6878b266b4cd4b1f5707a92208a2958c8df269120a6958873c8e2f0b54371887b11021e3c42e8805240213fc17e83610e2e1874414570588924822988c7010a6e137443388930a264c448a6551f8486547ab81c8c32e034314b604d9f85d6367ab7fc5e9096249b2b7ed5d92cc61a8ab7dc19d22855b86b70863524115bde326838d2ded5be61a3927cadef096cb73425d86da0972b3fc19d2cfe46bab7ad0c50fdd5bc637e96c0adc31ccc27587132dc15ba601c803706415b9e33584351a3d5b8637a93c2ada30e64b6156c9aac240bab61c6730ee55b061c793f4ad6f4b543b256b5907e118aaf7c6712bdd593e47587f31ce94ad6421924f0b421914b2792b4a307460c8a556b18bfe4df2b56c575260157be2ff95ef0b895a9616e82db2d3f1df43f181fcad3b50dc1ef84250d3937b61e58decad3715dc93b56998cea131435046bd8e521af245cc72d102622e2b4bc57526455a3e4749176acf319b43b156658e2249524d5c4c513563feab30c2410451594eb2988e727e9594e4099046ac9b095cb09564b8e963c92b23c38d0dfa1ca41a382d50c2a13e4a24c81528911af630a86bd11764804a24c8e92891185630e8614ac6f17ac9738865117d51b6a3688e6ac43073c0e5809301a1586e1a39252abef57dc45b56038dfa4e9e336838f274d559e832905709f63ceaa8dc64b261553ae295852909da0ffaa20d4070391509e12182d0a7db168c21f96c8a76b14dc796476f8e161dba9b7c34702564db6821949f1ea14cfe7e58f5103563ab2975c3950edd47ce0c5911ea3e3094434e51c9868e56b2889d6e706e9251626e85371289416e26296209173419c45c503b8bfe1a827fdc6531d613f262628fb3888a11fa795c13f1e553d1e21283de928b1b8c1a3812b09fe218c430880b119a2512795c345227d39ce35d84fe9bbb04040ac9566942f0c6c1878320930356d4b4f4945ad4a1c7a46bc7f711011fae21383de89ab444cad4436d807600e42e5425daca63c7a027c4df25d500361b686e90ef20034027825d09a6194c2b484492bf611ec2408c79077e027c26e8ab50e7a236c46f885d0faa13f42999487178a408426a81ae84bb013c3bc836d0dd22ffc324873b11ba1fcc55a825d07a739d458e425d809e1de41b6800d17fe0f4c5e286e90caa192439d88d5221e23743bc8a13142e1ccc393838b208e097483381830b0e1d046188675089e0cdc0678cf521861b549e8425d8716097c823906703063a1c12e8c3087a7013c3bc800d1426285cb76404f801a0db402783d326f2235488796b1208d175e26e966087a70db43bc804f26f223843c888d5221e23743f985d714e20e2c82383d32a362b721e9c04f06da1de42eb838b26f22354887825f06b60b6c35a86bb208e) (ReplayFast.packedGroup 6 0x17eea5585fa96f3452ca1e939496531294562c421080129661a383a293db10b4aac473184162e5a23ec3470dca1c72105c47d0e622de41058bad12d71decb98420b88fa1cc45bc856f04162e8c4b58bc10eee4bfc85f86bf0ae6474c5c4496b84162e8c23e873116f215bc2ba877b217d1cc63988bbc92cf19ac97d473184162e8c26e847d12ce25ac29b86e313da29645d684fd077e0f2c5da86570de64b344a188c5231a452cbc1857517122f043bb873094b311f43bd847d0ad6583422c92f3176a0f7496849ed84162e8c380847d10b2431452c8bad2ef627b252cc85910ee082c5d1914b2f0615d45c4867b178127b6b608bc088fb2efc4f6847d258927b623e91d7178125a62b9929e88fb082c5d18705172e11f4b4b8bac88fb11f45bc8b970e862354862820b17461fa638296c088fb15a42248b970dd2082c5d184dd177a14dc269865308f60efc4f6873c8417082c5d68b9708fa47445e0857724e25a6c3c788ed177a1a9e37e87608417082c35395fc841713ac8a181970abe18a4afd8a590fd22ed44b3896b172e082c09d8b2902563d442758a59172e1fa45da855f0c52259cafd896b04162ca40959143032e04ec4b4877b177d25a639b83831e6d1fa68e88bc108fa2e5c7ca87e90dea1dec97f937716f2296456284350c8a0f2c0558463107e21dcb4d8bad0ad6259632887548fd32e5c5df86431f2a0bcc2d091d117821ca423e927112d225948c8927f175a237447095fb249e210c3c88a5916f2481c9ca84352cee0f2c11c81e308be118c25a84b3015607f43f487e511121e541c785fb069607541d24f95972e3e545df8643165247445e0872908fa49c48c8927f175a2374afd8a5916f2446c21a8ac50caa0e0c95a4f9596522e5c7ca86bf1f7d3e563bd91d1178211f43288f949f7f1dec938847d23a22f045cb8bbd0dfa4bb43628fbea5db15bc2b58b792f3e2eb27dfcb29172e296409591d1178211f42438fbf16f25afc5d68577217d3efe1e590971ea2451c9d885269f2b1bb497f875516f215ac1e58a59175a04ac2bb914b09be3efc43d447d88fa2e2242dc76721c2239a23ecf950cf62f045cb847d25da216aa47c1ef067d4bb63bd92da88fb2e5c7ca847d071219ec5e0927116f2132c976859b0d4e1672976c77b177a2efc37e917123e345ac3a14f9588fa25ac4b381550e2606e40df92ed0a5e14ac1f786c50da61b545cb81dd03b62964186807b25662de4ab08675099612ac8f8862908a2162ca4780bf1f2a2ed2976c47d037e16442c792b323e111f60aa871312ce25ac9768473235a0fd41f786d905da0bac015852b234a033c0e881cf011a1644353858f08fa47c2976c1550e26259c4b592ed00f209041228247044645b436386d905da14ac29883f50056033c0e881cf011a1a9c2c8858f2bb612148f852ed92d6259c0aa919704520bac0f797a122a614a4bd1854925d95e8e0aa80250042068c0e557a18e26055419e834512d6259c33d8bc107de4bb40e780cd00f605fc5de852b0dfa1b4c47284a10caa2b12976c71302aa0cf40bd81dd00f548ce0be807b084210ac253485b977a1bf437193a7177d1a9e5cb8bbd0a96259c2c0858323a22f0437e86a716f2194cafd856f175a2efc98a8b89088a19d492d926b2566129412892328d4f47445e085830b0216145de8b970a92152c299845924e25e845d6885b172e137c8e88bc10dfa1b8c5df864923221cec5c488db25da224c353871b079617a42518bb4af4349c437e86e30ad62efc324873b2616236c1c488930e3e1c4c0aa8345068e44fc594579f8aee460a42dcb9709be29645de86fd0dc62de44b3896b230615dc5c492ed0d4e0f2c5da86570de64b34a4785e900f619d4ba6885b295e598a353c6fd0dc63f0427e885910c2431446686a722e14bb65cb83bf09fa5c0442c51f1a3e22de45cb81dd2886259c4b585330a92161403d8bbd0dc65e7c5df86490e7641a446d91d1070a224c5e082cd0dfa4bb4352579f8b0a15245bc8b9725e62ed41ef92d0a3e32de4938859523e22e24bcd856b175a47445e08577172e460c37e8bbcaf3757f42b851f18b2a0774a21896712d65e6c1f7807b23e215c4875979d889e06dc50a51f18cea19448f8974caf3714a40dd84a6af330fbc25357978dbe4c2a962c00d172d49c6331866d28522f028e2c021004a068a42dc6e309be1c6c462918d10b659d427f81a524e11cc68e986cd0d9e1afc8e287310c0e17fc327867509965e64bcb85cb2b2e458c9625799894e12ac2268332af2f193c93584cb0c0e18242d380ed038e071494693b900f605e41418209023a4d9290fc22d243d5e5614a95c08ab71b6c9e7855b03455e4e213803b008a03b490b5791a0463c9c27d9018a6274b9c2f59312af1f0e7c81b533982ca040c99c578d8a3e129abc5c65309a61a82bc4d207079650e2bc3c00d25fd233e40588cf2c895e16060961f04d60dca8edc4c50cea476abc1c4e50ae648a2b2ad615248e49fa91ed23d2a053eee32796550bfe3eea30ec6530c395e0621c88a48bbb17741d253ed8e564fb21cbc397290528562658a14ab93036cae4414980c2052281dc64f20755d1e3829746a72b1bb49ca570b8e065c2a7e4c6531f91403e31b900ea40f1bb4903560f85d6583a8fcc37b23f15dee3bb977aaeff44ac03d8045094d)) (q (ReplayFast.packedGroup 6 0x5a42027c6f518b20e545fe83cb25a2283c50586dd0d8a137c02784390aea5d7463b885f101222f2150c6530dea0a8229cc4df257d0a86362924909a6322455986f518b2137c150866d25a21bdc36386bf10fe51740c58c770e065af40aa851b19321fec19f865b24d90e5e3f687e70b990a8637a8a0d14220d441a792d10cda0d141cb923b05920ca419386bf0d8a1b0c3608303061231641ca8763103e223c1d182c3058e2c6c32a82a12b761a842f4920717fa492405d8c892256517428d93df251d0e5e37a8ab285931b1c36286c30d821afc164833d06860c241818351069e087437a8a0d14220e5437b923b072e412429ad49b0cb63de47ee43978dea19b496883e1072e0b043ff88eb0a3631dc38297470ed230bc2ba8675094a113c644451b8d8a1afc298439787c203142538c2f091a412a164c6f50cda4b443948c59141e282c5068a11072a168417986dd0d8a1b0c36086bf027e05540a58c770e0a1374998876911d623a492787ff10ce22ec28a851b05b614e429a83e1206a0c0c1a7832d247626e416493d5018a129c61783e5072e3262164c2cb05920b1c02d9529243e215c90384c11fc126e67e78ff1223a232411a89b8a06b1bd4336876911d6493c9688c59141e282c1ca82f30d8e1afc19d821d223a232446882cb05921e544dc91df0fca2034455834d272a40d42698bfca66315d42bc8c89185e4c3e2278cf5038228528e3c577238d43ce394866b086a229440b88eb26f60d6a2fdd0f317f9013e21c84df0c8a0f2c39485a116f2452c027887d10f6493c42188a510ba481c231845f0cca140c11c841901c205942fd52d18dea4b4412b8b1aa5db0f2ca1c9394a5a31bd412f969517854b1621a975ca53f0e345e1529381563a6a8c5d49b2135457e38296969c430e3436e8e20989b239c8c6969a98974a4cb424c0789be51aa5dbd767240d2e5639385a10e2e237493f49b38cf2089c25584a5019e4cf241ac8130f164dc41af4513ac4615c21cac6f7072a144c5d18c948a271bdc1ca838f0cda20d45db8c4d0a261b74362839326522a9c587873d031a546c8e188db03561acc382885d09fe5b3c63548358dee0e5428988e318990e5e33885e6872b20d437b85130dba1afc8c58c4b172a0e5c620929f18a20e548af8af104ae46c46034397906a1bdc6258b95231626cc4d8839718a20e3c28986dd0dfa47ee336930a9897462c41a86f70a261b74625928118a1312e41a86f704be462c28986dd23f6310433d8399180f301c39d88d527da1c2462551fba3f6060c3629641285147ee289918b23ef411c8fd9530a3171bdc41a85130dba51643258af1218a462c5ca915f2de231428c5c60d0c260e2c3b195f318a1440646d889311ba228437f86dd0d8e1afc2ea968d0e3920d688088d5218a5bc441a51238dba1b1498751018a261b7439e4835a20219dc41a4d0786d647dcb348207231520d668385130dee0e4c5dd88350a26097c37b8d0707121c9c36e86c5258a19243a1912311aa1ae48768c2719ea3204b6b8aaaa58b144c37b8d0707121b743628bf7258a159464052c58e7a2354a8e8aaaa56b59d48a787429fcb0e2c00690509a0f341c37b8bbb1556144c9bc88db04be2354887886713ee27ec37a82f30d8e1b1435f800d208e0e2c0c1818b030e41441ad8c8106120c4c1c286bb0d6a33d419e916d206e3f941378c27027e31bc1a496a50a6e0f8c28b4d078a261bdc37a86dd0d8e4ca458992d311aa21dc00692b5062a2c4c96988d510ee237432589fd13f21c9c0c694830fe62aac5898e7517ee095c6409623184e4d6c38b81a91a0d4ad61b79069030606742b88c8126b6588c613468d8d1a18fa880d101253f1bf428992718dba4e9a471c66d04be0e444719378a20357cc28986f70dba1b1464885a322022eec12f838b15561cf446a910f2a3a0d7c640818319ea309c924874117ed4406af986f7220214cc29b8c6f23a71b1445e51018dee57cc4fe89f922025bb464051018dba57cc37b8c910dfe144c39e88db11261c7c1a288d510ee23743f986c715560e4c8b6932918de2c4cbc18e75184e588c5fb4fbf87ea14c27cac2c322cd3cae97487428acb15a42b24bf5a2da4cc445e4bb5871a45c48b5937897471afcb684b978dba1afc43388930a2a3cac38f45138dee1bd45d18c97176a2ee41c68c93172e4e34474886710ba2aa462786fd0dba1b1435f91011a2a440c63f86bb030615842b38cf50c6230945fa88bd18da14dc988851307ca323a5fac5330b061614a4c8fcc972f1bdc37a8bf518da324c5d18bb517721b1445e85490d7e05542988aa9192e0e3437e866d04be5b04a2e876311d6239c63f88c30ffe204c5cb90470bd2060c2b08567118e1604314926c97eb1bd437b8aa9176a2ee45d18c97071a324c37e86c510fe15e463f8c2519ea060c5e0d6c121ca411a5dec66b0aee1d825dac6f70dea2e8c64b8c930dfa2aa436296c111d61fcc5da8c7f033a4924b428bf51cea2c425dac6f70dea2e8c64b8c930dfa5b04474889310ce0e3c62786c70d7e137c9648c25176a31b42ba84e12c8a04fc1a2839306792ed636386c507262eb68b6815525320c241a797492e0d259e21f896697471bd437b8c4f0ebe00348eb4b978dee1bd46498c4f0dba1b1438d914d0a6622f46364b8997622e6c5dc804f16f9) (q (ReplayFast.packedGroup 6 0x1b0435f8e21067644fc62a821d029e19c411388d1230a2bdc31f8265249209545cd8ff1988e51745464bbf90ee4c5a150c4d30ca61bdc36186c1088a49acad786752c46129414382a097134a1496e493f9f9e013c37e8729072a1bd436286bf17122efc0ce968519ea19b43b088eb1fc224fc7f88991131a5bb27f8c6fd0cda1d84475924f0b42481c96e85e91fe124fe0ce9685127a24fcb764ff18e52234412b821d2ebe49546154fe18b422f7cafc8af7275230325dfcb890dea0e4c2b8838f20f92e267e7804f072a1bdc37a86c5177e3f847f88b7d17622e24b5690358a6622f45d34ff19fc22efc0278fcf0dfa0e5437a86dd0d8a1afc1c6876511d2224c7f8903517f217ac8a6871b2d9e2fa281ac6f51f9e1afc1ca804f177e3f841c686fd1fe2097c5f7876511d25ca45f481550cda013c37e876511d2224c475884b0ffe3f3c39483950b421bd436e86c50d7e448c28d88bd17a20f842998717087e125438d86412dfd3fc637e876511d6493c47492dd1fe25ca43b288eb249e481cb5b85e918ca4df4bae8435183d3fc65fc96b719093f865df804f1f9e1bf41ca85a10dea2f7c5cd8c470c8a10e41c687652eb223aa5dfc04f0dfa1b145df838d0eca239c4098fe10b4a33d27f0c04f0dfa1d9447588a11f9e0e5437a8fe11fe22f4481a8bf90bd622cc1f283e122a62fa281ac8e90dea3f3c4c689911126013c37e86dd0d7e5ca45f495fd02aa454c1f983f90a66152c38d85e924aa087411382251192444403d80c503ba07227f8c04f0dfa1d9447588e91fc2493c7e783950dee1bd435f83cb240e4b742f48ff1185619c4b9485e31832526cafe90990b0642527f8c04f072a1bf43b292c511d53f867e783950b421bd45ef8c0d0c8a10d4bac4bbf9f9e1bd452e86f51f9e2df437a8b9b072a0f2c322897512f2013c37e87290b420bcc7f08b8d0cd610d43b088eb11de493c42188a50f22481c9ca92dd23da56a40f185e90bea17dc5df8ac9096212d40fe86712b8a1f941618795071e0d2c1d14fe18dea25ec4bb86c70d8a1afc67a844f261e28542658197038a38841a189b3177d3f76b8088d49f9f013c37e92709ef3191c8c94e3185be1e1a683d32906ee341a710d1f5172f2e5c4744bad8d8a1afc2934b979126227c02783950d8e1afcb86968d25cd2846219975c93c3013c29b84dd172d26e632a96850d821b0c33895b506ee0e5436e86bf2c024c940f99643263616e24b9c04f0dfa0e5436e86c50d7e17ac38d85330a5525c637e896d871a1d923cfc38d137117ee3828a968a6b03cc8f1430385864f52108c4330acd013e1ca804f2e5a0c0c02785fb04220e5432185351732457c5d291911716132c4b9896f071e468cb0387308bcf0fecba493212746054c8d24565a1961e3c9c34535860617ec1ca86f70d8e0e3cb60866d23461d9c38285770aca305c1c9929902aa45b499491390a360c2429a4565860625b42fd86c70d7e0e4c2b29239136e314c61d84cb2c0d1596361804f0cea0e5493f88d510ee159437b86dd0d8e1b141c99623175a49fc3218a971bda1e7a181c96d0bf608445d7804f0dba0e5439e88d5218a179c60e917718c61bdc36386c50d861b0435f838f25320e4c0aa916d0a360c2418185348bcf132c33a804f0dba1cf446a90c513c21b1435f838f2d82468c3828c8318c64c84ba483fb08a211340a9945f0bcd25b602785fb04220e5432185a105e61b743628a111732296c39e88dd11aa238492790c50f2238841e59395240e25b45c58e310fd22e924b6c23903e6210c4b8896d0e4e19ac21a96772b52118c12a81e30832038404f80ab03fa2b1c3f28655054a1e54161838f03aa0e9a718d4670e620e3c39c4e21a4922dea508c6c5033a159c31e96d28bf70844af98c5b001a2f145088c8b156a17eca438bfe8bf70e5402786432be6316c36e873b11ba210c927845907964e540f985fb163a119405591148bf709942fd4a11abe608445088bc498b303849254a11809e57cc62d83950c861c9c2d086f70dba1b0c55a873b11ba235443b8ded17fe28446188675233e588a508c43f26b6060cb4291931639159632a96852262060c219963e842357cc1ca804f0c861b742b28a1119161cec46a910f042128460278a0b9c420e524dcc7670eca1864718479f97da457c5f345658716013c1ca927f11aa443caf986430e4e168436e86c504be386c82381830aca2ffc8768cf5186113561e584d48bf71954b4283772cd1173612f8716809f1bd402795f3193d013e1c7804e8543526c7e4404f8dea0a84644839518b24b44336804f178617343618c2f0cea26e42d087290bf62c6c3cf86f72c451e7e37a8c5909be19b49688729141e282c1ca85a10dba2ff41e58439114a1e7c453885f111620fc29c84fd272a481c9c8845f02ca106c0fb80a9249517eeb42919f030617ea4dcc6450c8e2ff48cf8b1a8b9b1ca42d0843f0b9a229432396951635173621f857709be21f42a842a18dea013c5e192d10e5231641ca85a10d8a0a845fe83cb0c8a0674b428cf5163630bc55980ab086a43b4b5a42c9877e3f22150c6f5009e521c5e1404f85921bd49688c59072a1b7436282a117fa013c6448ab30b9a10cc21a8567185e0714404c67509960cda2e6c645079619b439485a12eba229c40b885f107e411c1ad84630d76) (ReplayFast.packedGroup 6 0x13c454838d1712191421b820b0dfa1ca42d086f50d8a26844d18c2b1832454c1fc866d2d82097c47588a5249e10cc90385670bd244441138dac919b113c67a87f10cea285426581c5094a526c839858320dd10de10586c5009e22a41e2924909ba14dc28386fd072a1bd436e8437131a0f2c4f084fd17ea21841c488cd2c8a0d144c889a113465bb450849918d8a1afc987913e931b1b149388b7d28ae2f4221bc3950dba10dc1c6820b0d8a492437a8bf517a2113c67a930f099628540e2820b0d8a33d40cb844f0dea26444c686c70d7e0d0c50089b317f12fd602788a909ba14dc37e83950dba19141e592c309fa17d42fb885f10b221849278843218a214c466939522e25dccb2280310c2e0d2c2318c5908bd2e265c491a294235cec5d348b38bd622ca1dec6790dee1b1435f83f7077a50dc2f1493f809e0e542f586fd0dba1b1435f893e941714dc4f045e78d8a132c2f349e3871a4c2a4f0c3cb0e864c1c99744378c864a02105c4371416082a21bc04f04160f1437e86f5086e15d44f19215142231cc33289e094230f142ba804f0cda1bf41c8917111d61ffc1c8825f0dea19b433c89d7072a132c5fa92b3095628445f44bf58cf21b1c35f80c5019a0b0410e925527be1814895835102960cfa4f1c04f078a10dc2bb820b072a1bd436e86c52d9e055428d83e117ea280c615866d078a15dc37a838d1152137c02786fd072a1b7435f917111d623a492787ff10ba224c38f871b0bd2278c87b8bd094071bf45014bf5809e10dc0aa851b07c21b14b67820b072a1bd436e97490dfa19b44f2825f28ba2aba4f2c5eb289910de37a843717de082c1c6804f0dfa0e5435f866d2d8223ac47487ff112627942f485eb13c632124f2c6f5009e22a437e86dd0d8a1c6c8a696cf18c9278e33892552f1610ee10e8f94886f082c1c6804f0dea278c4f288a90dfa0e542d082f30dba1afc322866d2d8223ac47488e7249e1ffcbac8893240e4e5496e8435086e10ec2f485f7190a307c92a9123043a31948b384dd058e5a9445c497387124402468d6cf0e3522ee92387428417013c1ca866d041622ec1c788d0917725cc1e28575009e1bf4b6088e9112623ac3f983c50dee1bd445d921507264ca454c8b012c4639d45f4497391520f1402786fd072a1bd435f96c111d2219c44989730a0e14dc26e914d2c8a48542f485eb068a19d464283932926178c5cbc13f2e7925ce02786fd2d8223a444986f511763192105c3c5009e1bf437a820b1f9e2ec4b60857511d22e9c4498978841719b402783950712234445483c5009e1bf437a8977176225ecb6085770aea23a45c68ba70996224c0aa960712e6082a501c5eb25de22ca500cb97234522a61ca88a9009e26ee37e8975ae5a5b0249fd3db23460f84474852711264c32454c04f0dfa1bd4b6088eb072a24fc5ef8645078a1ca42d086c7115230347f08577086a15e46239759187a2e6c1bb967e9153013c37e86f52d82239c40988eb071e24fc5ef86c51152311c67a8183033a411c5cd48a98dea19b41ca8645009e1bf439485a10872434cbac88a915ee2e6c12a96c4927f013c1e283950dea1b149248fcf188e15dc2ba8c0d187a1114261935f18aa0e3c2f593db07c219d425248d18dfa5cb48b843c5809e1bf41e288c98cda1d8245dc39312f10f161ca972d1376013c49f86fd0dea1b1446888bb119219b412f83c50a6e49244ba8c64878b1afc1ca804f137623441c6938d11d21bf4449866d10ba23ac3ff86dd0e361c7c2f485f50bee0d2c8ec83c49193013c37e88d1071a4e34474889310ba23ac3ff89bb072a1b7436386c50d7e0554b67871b0e3e17d42fb834506960cfc336821d078b0e344649167007a0b2c8818d150216021435d82db078a00bc0198500878b1e543c083c509f922ee5fa804f11a20e349c688e91126217447587ff137624fc37e83950dea0bcc36e86c70d8a1afc5018a01117631cc0aa96cf0e361c7c2fa85f7068a0d2c336833f04be087415c82c10596477c3c491031a2a1ee40c1810b010a1aec16d945b0efa32141e2945d025a140245dc6f517ea2804501804f11a20e349c688e91126219c47587ff13761bf439483950b421b7436386bf09ba4534b2284e11176483c2fa85f7068a04fc16e866d067e050412f821d0f8a0ae416591de97eb013c468838d271a23a444989bb127e1bf41ca86f50dba1b142f586650e364534b67924918ca278612f8975a8ba2a62468c9bb009e1bf41ca86f50dba1b1446889750e6217ac8fa88e911261c6c8a6903492eb013c37e97030dea013c1c98e2113761bf44bc8c7313c223a4b6048d19376013c37e86f50d8e1afc1c7938d11d2224c4ba8393265227844bc8b0111a25a3447249798dba1b1c3628bf492eb013c37e838f271a23a444988eb10961ffc4dd893f08b20e5437a86dd0d8a1afc4bc89750cda19c4b948ba72d9e1c6c38f85e90bea17dc1a585e52f16178c9be821d05860f845c682b9057e187c06384951fe31e644dec851098126ee02786fd2d8224fc02786fd072a1bd435f88eb0ffe26ec2f485eb18aa19c492a978b043a0b0c336838f11a2459c57b9695173526ee4748893009e1bf436e871d0dea0d144dd83931736097c336804f127e1bf436292491fe126ee336893f0ca61bd44de89bb009e1bf436386c50d86)))) (q (q (ReplayFast.packedGroup 6 0x2fec62b83cb190e1bdc36e86c5041630b433a87f1089e132c19b84a52aaa526c006873d211e3a6c46e88db01c2493c42e830884170ef41ca804f0bd6066c2d280a717f60c5462b40a78cee029c2d28211077a17a40cd804f072a082c9be8a0b18cd082e33b80a7077a1694108819b062a3082053c0a70d7e19c42f485e327ba49541de85a504220e542f4819b009e0c5450583f926fa0fdc4ee820a87f3269c60d83f90417089c88840a7877a169410883950796190c02785f70bea066c36e86c519ea159c21983150e8626944d48a8111ba236c421885d08c6117c10580a7249519de2d282110d7e19c49ee83bd03361b744e08c490cee2a3c39e88dd0fe639d457c86c11a0e5a12360c3bd0b4a08440cd86c5072a168402786430dba2e741e28741030633d46074677877a066c2d282110dba195457c92d311ba1fcc73a8a8e8b4b0e5402785eb0bd2066c4c886771892321c33885a48cef194c1ca804f0bd617a40cd86f70d7e19dc62b86710bc6526c26986a10d82303c22285048d83194c2f48395009e17ac0cd867718ae19c426986a1077a49fc46e88d510ee5e0c24b8c3e8cef0e541de804f0bd6066c33b86750ce230b4321927f172a235412b825f10ee2c6462587308cef17a4a3b819b0019179632986c30d821314ad78fc90d4207bc047828704d9141634985048b4b0034a3b45618ae6301a2a0d0190b663f5a282c6c30d8218fc23f808f050e449224bc19b13821afc2f49255048619c49ee85e3072a0ef432187270b424df41f98c0f087e053403d82cf092d053636286bf0a96053429544e3887e138c2e68b9c89c75a1424bd19315f110de38092f4878b47dc5ce43bd83361bd402783950bd6327433885e918ba0034a3b8c010d7e125c34e862924aa10dc35284e3095630cc37b83bd29360f12271c0ed284d125e1ca819b0dea013c2698c010c8a132c61984b10dee1afc1de949b18ba168424b96dd107e138c12b90ec89c70f2c704449783361bd4027839509a630042658c3318ba191425886bf0bd217ac64e92550ce2286c50f8b1f0caa1a7c161824324765b740ab86f5033619bc21a86bf009e0e542f485eb193a495410e83bd07c2317450c8a1d0bee17d417986c7108220fc445925f10924e5424b80c70f2e1f9c0fe81e30572052c1a88389067910de32a800d0d390f161ca804f0bd617a41e5845903361bd418a8ab7193a1a94338869d0caa2c7cb319292877b17ac64e86712ef90c5621a839507961164321819b009e1bdc362800d24fe282c46e88db249e210c42e920725ba118cb6e85e901c20ef4184949b2cb60f741ef8f4d07890c261ca93950062013c90385f70bea066c00683cb05e61b7482b8309062a40f47a290f706961c6427190930b0a3f040d5892325590f1635f8bad2b3a31d21dec4b1212e596c1ee83df1e9a1652189d2e92a6108460cd867717c2013c1898b7f1326265c37a8c01072a1afc93f88dd11b6235447087ff10ce224c8878791077a0e2412f835b0d761ad416e867104222fac29b914d2c8a17a42fa85f7069617942f1821d07c2145c0a087c523be0b2c1d380d7056d08463628395009e066c33b86f5180249fc46a910f06262dfc1de838904be0d6c35a864323ee060c46d889311ba1c9c2d0912317a619bc2e688a504222fc21dec395009e066c33b8be10dea300493f831316fe1b1c35f83bd22da0c247f243bd97d61374380853711b6219c449914d2c8a17a41a286710bc62e5c89f43138dea0c4c35f819b28c23002189c393033614145f083bd009e1bd49948add086e2fac1e28a710ae215049cc961f11b623848268e8f10ba1e4418985d71fc606ac13a83a6886f066c2828995133210dc2f38bd2886f066c2828be1072a10dc5f8843f24fe150446a81832e4d141635f9460877b066c35f83bd28c22f821dec5050712066c1ca870913322fc44ca927f11aa21dc2a08183032a0664b1f935b08662f4c1de802b04d25244189960e8a831b1c1ca819b26522b7493f88dd0fe6190c37a837506de095418a857114e20b1c0068f511f3e06a413e4505871210de0cd86bf28c20f164cc89952905082e2a081290a09066e02786fd072a10dc4ba83c50af219ac0cd85a5071a013c37e917111d2224c47587ff04161b142b08567086649241ca86f50dba1b1c35f88a92d9e57f40aa871f0b0a07241a280c5067e087412f82c091535d745f445a58d8a082c1e2819b0ace18f42bc84870dea5b4c5d3820b0d8a159c31886290ac21b0c36095fd02aa16142c1858103924abc351419b84161b1402783c5249215e437e83950b421bd436e819d032e066c2d28b7d174e191421a96cf22a622a41f08a030e6122a64bb91532c86089c1c790d326a62b222d2c04f0dfa19ac1c6917111ce204c2d2443784161bd4362843711523f3c466819d13422fa45e88b7d28ce0e3449f8bf89343082c4c8c6c52491233667a856708922f42454c04f11521bf4466898d9fba1d0a466c437131a0e3c1ca86450416013c37e85a10dea1b1c46689a113462e3460c9489235e0ddc21990d315d1233645483950796082c37b86f50d8a1afc67a930f119a0674299852b174d26364548395079610dc027820b0dee1bd436386c50d7e0e345c4898d089e33d498788cd142a065c2658533008a071429589d718e626cc1a1498d872a) (q (ReplayFast.packedGroup 6 0x1cea1dec1cb0126073a1d8c04f007200dc18f4395898e52f21acc04f142d0c5612096288593199c87f41e58082487a0f1c5eb28e9013e5d1804e83371aec2ab41898e020f9433389e4814f4b4c8e091e6809f066c0f1818917c2013c62483950dea317432180a70dba0d62027c19b03c6013c57c86f518ba0e540c48be1014e1b7412b81e4809f078c0cd804f0dea31741ca8a8f0c860b241bb8b9d07620c5462443b1872a029c0cd86f503c631740c48be10dba190c1acd27f11ba493c2db83bf04210b260cd81e303122f8405386dd0dea31741ca927f0c86237492785b7077e0b241088c488593078c0cd804f0dea31741ca8a8f24fe23740c48be10c86168436187270592303c33a919f173a0c560c583c48593173438b8b9d04aa45620f2c6430e4e1684969818d11ba027c92787170b6e0b24607418983361bd40f18c5d0dba06241ac88c48313078c0cd8a8f076223548878877009e029c36e8315187e1c0438e8345072a1bd462e86430b421b1435f8189173a09ec12f90f5181e312433a84cb261e0cdc67a81c5227d06260cd86f503c6317454783950c86029c36e83b111ba493c2db83c3009e5d5446a8877062a30fc3808727138626fc1798355077a31249e693452cda079408581891c610ef60cd81e3138a2704b7643b183361bd40f18c5d0dba4af218ac39503361bd40f18c5d0c86029c02785a10dba1b1c3628315117a14cc392834522da0e4c5ce827b22410c560cd81e3014e013c36e86c5181e0c5462b86ff11a10d663c592bc862b066c0f189c51382179a184c42307fd0a862d08f7884f71cb4b8e42118ca6134c224856908f5082e900835a83c7029c0cd804f072a1bd436e86c50416084464692491802481c0f1924f18f6232cb6792c30d661c6a108c6f50336082c05383950dba1b1426f82111802078c96196cf18f5084637a819b0416003450d86f70d8e1b1432984d3042231ec0a68155117a152428d949b04f62f1c1c9929922da196c89794770d4a18c4349427b84161bd40cd800d156e0a84619827b2bc908460cd820b0dea00341508c3304225e0a13dc20b0dea066c4409201100e2ada108c87b1126029c8a6804e8417066c0068309009e066c05383950c86084413d82a10e4e168436e873d11ba236c46a889310ee45341058c1b2bca10fc9ad8ba903065a148c98b028417013c37b86dd0d8e1b1435f96cf02aa082c38d87250a361bfc1a2916d067e0e2432d951d28ee19c439843098d8a013c0cd80a70422492437b86dd0d8e1afc39e88db1126453463396cf02aa1c6c392851b0dfe0d14643833f0ce2196ca3b427b8d8a0844924819b1546084415083950c86029c0cd804f0dba09ec52f8a81061249fc974820a84f70844150819b04f62a02184c561153509ee1ca86430e4e168436e873b0b9a2372139c4df2585098645d920684230e5432180a70336013c36e86c5176e08445fd95310dfe236c449914d0e365b3c5f5420b8dba1b1c36286bf2d9e05541c993750e49078e0538395009e1b7429b84dd2585029e0cd86dd05e60e5402783bd014e169418482110416270421c86430e4e168493f88dd249e078c4b48c3f092e09842e69193173a2be40ca89b884c3066c36e82f3072a013c1de80a70b4a0c24108820b03c61684393864324fe138c46e41e3872a078c2d985a50dba013c0cd83bd014e0c2410883c324fe23843c888d510ee236c449886711ba1fcc42182f30416270c4df84390d7e19c42f485e307c2153c32187270bee303c9be8c3f0e024f349a285550216060c139846104f62e740c7835904c21c642ee427bad0a2be412b82c704f509ce05385a50dba0e54027819b077a0c24108843924fe235443b854f05e6082c2f4937d187e4f342aa87270e024d1408581e3078623843c888db1126219c35f86710bc60f842fb85f50102098438c853d0102060c08589c3137e09cc5ce82db06b21df41d182cb0f1109ceb428af901562a3a130c19b009e1c044e189bf0dba1b1c35f85170e3e04fc0ae834502820cf43e083930f020b6c5ce41e3814e0ef42d286dd072a013c0cd8309042249fc46a88db1126219c46e8843249e0bcc10589c3137e10e435f86710bd2178c1f086430e4e17dc2fa85a10b7656ac23180e1062a078c1308c0f26fa30fc38085170e3e05749254261814e0ef42d286dd072a013c0cd8309042249fc46a887708720bcc2d085e90bee1c9c32186710416237492785bb108656ac23181e30aa212c44b4848f187e59dc13984972b8a2be20f1c9c3137e153c9e684e709d230fc9be8c0f21da09840f182732d3d0c561ca83bd014e169436e804f03360c2410882f30416270c4df86bf0ce217a42f183e10a9e17dc2fa86c50a661c5418a93cd117a30fa18ac64324fe2374421843908c656ac070924f0b76235443b87270b420ec42a88555268a020408581e50f0e1e0c3f3885103fa0c5425f420b8c861c9c2fb85f50bd2168426f83cb0e86282c95a88dd11b623546f6924f1086217443b93950d1656ac9c8853909fa42948a5810b01c202040b2820b025a277c3dc937d0f4a26a40568315891e09ccb4543098bee17ac2fa82f317f628245028c5704170f2c26f86430e864ad446e88db1bda493c421885d0d1656ac9c8853909fa042c07081652559029e1de8395009e17ac0cd85a5014e) (ReplayFast.packedGroup 6 0x58491e4885822a545a3fccdbd1b420e846aa476f99ca37cc15a8d968e935b5449045d9885a1a4a268cb6d16ca17ac5b44489956a2aac2f58ab085772dbc55b812b18b9077e31586330d3d06b607b968881434a641c99157048a055438982e924721c24050817f057606640ca81ad2e0e05ec1a88077201e518c39a88bd029a073c9f0852929d613b47fe81e903be1274a2185970e923a0c1c342bb8726455c0bb817f0e124a64122871305d248e40aa83751bda4d8c13581ac83bf0ffc25081ce835b1c4c11396432c2d0286384900f25320e4c8ab8245068a087438982e92472518c1a9804f2e2e48747fe84ed09de45e40cc92a5044e1fe405081ad0e2648e40ef96d118ba327c33486e30dfe5cdcb3d85e92c5d077e0ef876f193e325c33486ff0bd6401c97341df801a5b4462e41ad8e260e4cb61839302aa0ba4a31929922ae09141a9871324721c2402793672e2e0c1c8078ffd22f21fe410e921d03324a9411380a103be060c27784db26520d1428383550bb2237446a87ff10ee06b45478aa3146a1ba495a935b04ae0b1c0c686691bb60aea0d6c5d911aa21dc46d889305e606b40068c5b18921b7c37f92e72cda1c74628967d17c106b62ec88df0faa235443b88bf0ae21164268848915e63d4c0d68f4f15ea075444288878f860512244cf7109123dda2ecd37911362be2244c8dd11aa228443b8af5110e20ec33484b7091612242ec85550dfe322a57ac57f0afa12242aa4af38e4e04040ac88b50f8e1f0416f87b502624de437488db11c243c43c88b1d058e38840c648bf9ea23dd485f810102b222d43e087c90f6a2074098857f0afa2c5c9bc40a18306136c99488bf0142235245fc8bf26f25b0c64e48bf98a62bcc62a85538c9654c2050d32910ee0284af98c9c814302846218c570aaa46c460440a18dd2497c43b8507001a1dbc58c8c8715620b1c12b818d0aa658fc9ad80a5014215fc30b88872a160aea3fcd2990726455c122835316364a64384804f201e1c4c90e82e9072648e47fe917903324a94113932922ae0d1410e87f9117e2c5457a870313ad2c6e94c8709009e1c4c174839324724ca4b8b9157068a08743fc88bf16353a0e2c58571039e1984250951f280e0a92718c7c5028938261c391589bdb16941144d07a2260dba497c6232b9920866838eac8e130e4c8ab8345125e005494c824504521c24174806906a64ca46f680672d12013cb748379030600dc10e94631c121fe44f489211426286c00682c70dc65c240c68f27104238860d583a88ff319b41c787f89c1322fc49d47f9858e1fe49284ded938224b493e89b6925f005494c839322ae0914174815506ea08a431e81cb00ce00440e880d107f64c842c78528917f0e4c8ab83452532087445f93b30c5a403ca148ded128122fe45f83930e260ba491c94631c1200343b789411ffa2c3449791789c131c4cb688af8925f06640c1839325321c4c17492390dc600343b789411ffa4a9411381e9163219a44978add2f0e3c8c58f8aeb0e7a2c5e8a7935a925f0e4c3b791572532087437f84ed09b659b495a887d163e493c450971b0ca24b742ea8d25162617a4aed9626917f4a641c99157048a0ba437e88bf00d224b41a986e32dd20de49d3893c917f24bc37e84db0726455c1a29299043a1c4c174923902aa3ff48bc818303324a9411381e9117e5b0256bc4292b2d22fe47588e71142463456b8af32cda58dc45f8acf15e217a4ac84ad791ce4634474889311d6228437e86e32cea5c2438f85330a520f84b858ad7286a2c5a497c6fd0726455c1a29299043a1c4c174923928c624bc7fe917903324a9411381e9160e5b04b1b88eb160a22843279343117d37b62d485a7201e24ccb1b89389a33367c87c4d1389ca500a683cfcb0356069c7a893bb1f3d31366268bbc996342c477d848d214d31667798493213d312e85b90ab091a3bfa616c6750096011422291e8985710d468c4bf59d4e3e640d48f4e976f1bfc8b046a78cd61a9a5d6c3e50e612e5e21f92fa972b108421584a4942f58348889610942b095c8ff4a118c960e3c9d593f4940706742b14a01996250fa4f2c047009614c24ebc6e9274d270e1ee949b09863ac4a9b84a691a30f2c46849bf817e030c32a808e93730e7c82849a1809656124ccd24109d11e4e82a8f3709f6418230cc38d25f10afea9a87932bfd0ade15f8619056d265e12d8391132719b433b49918e0a5d424bac66504b61934868496983a64b6a49fc6f1273923460958f42919b0d9419e48bb8676070c19f48a983563a0a424c4e52d0521068d1917d117d206e20f840089d31c1c27448118e665bbc2b3480189ba1c1435e47f5844e4f7a3cfc451019e12ba3c3c38d0aea1c14272818b0aae5d44b5c478383164cca37ac5a10c86465493f46c18d6e1aac35886b90c1d1a4e2d485a70c151a2e12d838d0cef204433b86af1a2519de8b886a91021199e309835a8bcf191499545e38b42191421a88008bbb1e3c476888124021e7a2ddc24d04291696177826906e9158604780bc8a7b431443b84e50aea5d3c73744e98cce4592273c4e50aea1c1486d44e38de204ac17f42f18276537c17844c786ee5a1417187f529e24b5a24bc08d0055118632193b687f31cccb6543c58d761acc1c8881b06b90f0e35d86b30d5a0e34af197352bea))) (q (ReplayFast.packedGroup 6 0xa941bb91ee86272234b0a41f5a5d24b9a0eac45d17c1063e053807d0b4e16a40c7826f03aa01ccaa1862d0c4a358c0d680f90d41075613786372d1207541c3834f060a465c18991790d961b5c1b281f4862732ac6a782751a95075631b9158831f029c31b85a70c4a16b40c7831303aa3b241258215060a0a9a189c6cb0c6e1b5c1279197072645e40fac1b50685075631b8625054a2504807418f814e01f46b18d53031e0ddca6a418f814e0d1403e85a70b522c4c58c8b1f0c861b9c58e86ff06261c72053c6370dae189405385ed0bea314c0c782a5070e0e141d8900e831f17b42fa80a718a600d40ea8335031e09bc0fa43358bda17d4629803505e63f8a0eac035244a1b2c36b85ad0b561b0c4ab808d063e00ac1c181151199063e01a85ed0bea314c0fa85ed0bea33cc780818f0dae1b0c36586d51021063e01a80a70bda17d462986d70d86063c18f8fe2831f4a5c2f685f51b6e029c629807d0b4e16a42d5811f29c653d458d81d5156e2aac5258ab10c861b9c93f965506ee237446d8a5f249e1ffc449818f0b6e0cd48ee86950ff24b9c55a47f98b522ac41d08167073a369c072841103ca19a48b343358b4e2aac93f88d5221e16a455889231aa2353c237839b0cd2097cbb586f508825a920eac09f006a17b42fa80a700fa169c0c581d503661f5c470900f178e49fc5dd41d5a9ea36dc8ee81d703aa1a546988d9b1ada370c6df839f08221fe40f283351b0934c66db869529ea0e841ce8d6b1b4e368c3fc841103ca360c19ac335048e5282679cd311a660e846964b1b8bda17d46db8a09801a31224fec7ff142927de0068af88beb01f42fa80a70d961b5c4fb82951fca0cec1c989fc940b47ac67749fd8dae27dc0538d5507620e0a4fdc243232d27de6c480a70dae1b0c7d783868bdb16a42d685ed13e62c5a2facde30be31a5c6f245ed8b5216b458b83d909a3091c114446f846e08ec6b540a780fa029c61c94bb09a1029e01c86cb0dae11bc1249197014e0cea237c46f00fa378c1268b1b18a511be03e85a70b5a302423785bb09a347741ec8d6288df302403e820d16363a0c1068311181218b436b85a70c4a1b0c349842d0d46003462e912718a10f6631686250d3e164c350422188de0f620b6c5a90b56148420040a78b5216b44f98d89244a1b2c36b85a70d8630e460493c7063a04340e388bb254501f62f480a700fa18943169054814f36842d3807d192a1b7c2d48c910be617c44fe86cb0dae0b0c0b68b1325a623843c882210486029c19d87192d4d08864fe85a700fa32544fc85ad02da085426881f5a01e0e120b6c16d0b4e01f44fe89f9192a088438c81f51b7508866ec81f5981235520b6c5a700fa32542d485e913fa362464885f30be2368436586d70a6605cc05381f524360b3c8cb922702d907d62d3862d0c4a10ac826869c82db16a42d38c910cd20b0c36f89fb13ee2c4c168864b25a6095c069900711ba0d2c1a387f30ffe1e5c13c92510fce5492053c2c30b52169c64886ff0dbe27ec4fb86cb0dae0b341218b130676192c969818d04ae19a41c488dd11b6029c3f987ff1126037413c92510e3e4334a92834b1b2101f64fe8da10d961b5c2d486430dce41bc161807d140a282464d85f50bee54c446e88e10fe61e440b682cd048641cc19d818d04ae0e2413c9035074e16cc0fa8719069603743cb87ed0442362c8a28d8e82db16a403e8c9b0bd227f4847906f244a36242f6862d0c4a412c34e8dbd298203ec0b6958689a31b5c2d385a90d860c6c26883471b7517b660485a92092379203ec9fd20de36242d4908f1b421b9c32192250dae169c2d686c30bda33cc8498c3918124f1c124831d042a04340b6826f22f648ec03e8cb71baa49fc918845d2b3d424e6798d6f13fa41bc2d4908f212616a4847900e99e716a4847900f03e627f483785a91b12423c6799093870a355691286cb0dae0b3414a91971aaa0cea679c1f30b521b5c2d386c3063636ec26890e319e5423e50385eb14253cf679e8bfea0df17a4312862d20961a7a4fec5e90c5a18942d489fd0d3e41248375073963a17ac58c506f8bd2189431689fd20ab1a7c2d3904c93fb41544fe85e90c4a18b434e8de5181235fc2d994d91c0d27f62f486250c5a415434e824f0b4e16a42d68c9113fa385c2e882291b3127f62d389fd13f203ec12786cb0dae1b442d486c3083e486c90b94c9255541562d3904b209b003462850078b4e27e416182cf16264b4c470879107460e2c803504b8b524126006903d98ae17ac62d5035a4d249fa803d00f177536862d385a9192e32742f58c9e9b1316a42d689f31b11355636586370dae18941528fe5059a0cfc6aa814f1b413f9631b8625054a0b348cb4fe3a01e0e0a7f0c8110ae13f5e38385d49f9f0be46ba4f99819e12aa7cad7670b6d3de67068df708ba32fa7bbc247232d3dc636586d50dae1b4436181bd03724aa27a6c5a70b5655ba758c00d18b90c262d485ab06113a0e8ee8d629c4339046f6cc3f181e15cc6244dbd8dae1b0c18f85a70b5239146bf8dcd1a120be42684da1838e4a8a6aac6cb0dae16a42d682291175314ea7f8d529813169c2d6828f16d3092410a4b1ba32e2c5e36586d7067606f419f4b159af216cc6ff4af58c6a169c31285ab084a2bce24083dc917f355c65e8d3901ba) (q (ReplayFast.packedGroup 6 0x1c1798ccb054a0dfa077c0f501de32f466c8b5500fe02b26d0c2a7045a06ac65e95bd1bfd35aebca8dd28be317c411642a79b4235ac6ab8d8f245e34e41538cbd035236946d181030f6a04b40288dbb2a0136866c7922f1a720a9c65e81a91b4a36846d14da581be2d54a804da19ad6355c1798d9d82f647ba6b5cd39054e32f41168d8f245e540c5aa888d9b4617c634d8e06854f34e40818d6b045a363c3da8d991aae37c40b0812d05e63b246b882a7111a08d411c8da30d323812153c22d0b5216ac2038055054e38142f8840f1b3a37dc3e283ff0f5e121c24e93eb19b1366611688bf8b1237fa446c22d01ea374c44683131b4522360178d5702c2038c3cc87dd1be20762116c11f0daa1b5c2d685ab1b4a362c1168da31b2e355c1cf8de9055e33640228da1117e00d4045888d005522fe6d08d971b4a362c1168da3045e01046cc802f197a2d5445f4da1845a368c6d28d8b1b2e355c1cf8de9055e071466c4d979bfe32de2c58e0696ab169c2d6826f04ea2d546b8422d9b1e36dc9178da119b236a465e807f045a355c65b8d97015a36ee13781ac9b2f06a40dc8d38996f08b46ab8da50c5a18946ff858b1b2e1a72116cda9197a36946c58db7008236640178161196e06ac6b8822d281d36a612780f31ba60a541684da19b5200bc6d28d8b1b6e36846b8822d1b3201046dd8d5702c21e643ee8cbd1b7b06ac0ec4da19b423b226ddcda529e536de6fc80e701b603846d18cd9197a36a66768dd29b4b09148cb4d99880e36626d0c3051ba5367668b85a90b56101c6cc82a71c0a103c6fb84010a0e22d2648c4070d961b5c36885a90d8637ec20694c7192136662d385a92a8649726c7cd8f065237a4365862d0ee60e3c03e4d979bd2381c6c58697055a368a6c7c7c11b1d364628385a90b5614342888dfb158a37da6c7d5091a2d360e02082330f2935ae020803f1b160cb468b4b17843a0d1458b4d558bd638122f8c4070be2103c698c16d1bed30e636b86c318120c7461c4cf38d2e381a676c08b0179332ea588ec919ee0bcc0d58161025932de6048dd299234aac6fb4b1b8742355a411c82323452c6606b80e319ad28161d8895a919b00dc2d685ab0126043c015488d838e0472416c5a70b561b0c97f83dc8beb17d46ac47f98ff2106c20c8e188ff3380c717476f8b4e16aca5245f59a9a17446b14335866a39122f8c415083637ea2f6ccbd198613ec65243359b32174470b41d58c6e1b5c2d385ad0d8653f41b94199860e527a0c7c195033245ea053c42f04c101f60c7807d0b4e18942d485ab0d861deca1a875507ba15ac19a80a70d32132c26b85811c0a0ffcad38e411c5e38542848ded18de0f2c5f540a780fa0cd431286c30ef616ac2d3943507ba029c41980c30eae18b434e825104c210bc0ea93ef0bb350046c44381940a06ac0d38cec866b1dec31686250d860aa4a7686a2855318b4312869f0d4636dc153c2530bb109861288692831f09840c7807d10660aa42d485a7091216ac3619435207a598c1ee82a7079602ac65e418f8c4a01f43618261031e1a6c3aa8833055216a42d384890d961b542d58c91286a132c26b85812cc60a9c1ff8c270a4e02ac65f83e518dd063e03e85e90c5a18940c742a98b4e16a48398b12854f169c2d48f3d17ed098603e85e90c4a18b40fac77b0d3d029e31685a70c4a16a403980710c16029c2d3807d00e616a4038860b0c4a18b407d818f8ef61a72053c4d90d4101f60c78eb1014e01f472240a7831e029c2d385a904a6182c153842f03ea1a5c130842d18b909869f78de483eb094c2ec862d0c4a3ac4351418f814e01f40c78261068a0aa412985d927de17c4316862503ea1a8a154c6cb0c5a1b5436b86250b5216ac36182a900f2018c12789570d421a7c006858d09960ffc40885271c410aa69f78de2854f169c2d482530551098613085ed031e029c1a282a701e60c4e14a9688854f18b431281f50d3d09860c78035201e029c129818f068a18b431282610bb207d490986a283eb169c2d4800d03e90986053818f00fa094c1a2862d0dae169c31285a90b5a1b0ca6a85d9064207cc9e386a3001a314462b831318b5063e05386370b4e18942d485ad031e0cd41a782610616085418282a70bea55d41c045f5814e063c19a8261060a17b603e8de28703169c2d4860b0bb21a5c21781d484c3029c0c78335069e01f42d385a904c20e049f78de30c16176421486350c4a11fc6b78cb71ba6375422e8add04ea17c46ce438184c2063c19a86d70d864992154c4290c1507d66288c5718b607d493f41d58c6a189423f8e251996381c21681d484c3029c0c78335069e01f431a86370b4e18942d482a9054a0c1c1c0860b085210bc34b869900ca01b423f8261071637d49468f710b3910b6a5a8d0884c32f1c5dd8b7f04c22e721c0c6370c4a063c19a82a9014e0c1c7f2826f05e601f46648d7d1b2e34149e487e30f7e0e04194876f1be60e2c52f94f30356358a1c0d5091a4d0cd6053807d0c6e189476494d524c20e046f1418f831e019c807418f831e029c03e833504de5a24163862d0b4e18942d485ad1b6a32cc1298f770b76182c2118429085e00b406e8d831ad6101c2168da51b4636a4020822d0d46369c1d681690f2a003422e882c866b029c31b8625201e00e403489410552) (ReplayFast.packedGroup 6 0x5ac062862d0c6a12c42548381000a169c2d5956f0b5229ec2d38a791ac620b62f58a7c870318d41f0862d018a12c4254816b000a0e0441691451c6e0f8436586d51c52149c2848a74905b03c4365862d0c6a1b548a28b1708ea030c4198a7f0b16159c293876b14ee29d403e8d1314f90e060b5800507c218d431680c5096212a436586d50b4e16ac1ee914514e611642938a75070214dc53e43819bb6330a0b6ce290a1e348a0b5c005111a05b40b594f71abd05ae01e80c50c5a18d42d385ab195600b41c080d5228a357c6a98d5d0ede32dc0cc8fc31ab612a46ac83dd2ade354424684591ac605ac38c88be82db223406280050c5a18d40b68af5228a1dbc65b84a919963244a008b1b03fa20b2648c005018a2bd465b8c91199618d43b7862d095232f4002876f228a33cc0d48cc3198233646634cf3800a1dbc8a28cfb1a0633f466cc48d1829332e65b91450d961b542934cbd997e06a467c4cb78b4e526a648c00515ea1dbc69e80c51a76123469d8635000a1dbc31684a9228a34fc36586d50a4e350c60ac509105905b606280050c5a18d42d4822102da12ac8a3416d911a05b25aac077295905b6002822116aa169c2d58c15228a538c6a08c9108b205b2648ccb71c1a383c64890d92b9132de70e953b0f62215cae48e289923036c9f54c158b4e16aca718e3696ab08842d48487228e07f2110c5a70b561094110488d818a001431686350b5222345aa808d2afe12ac8a381fd0d962d5408a86d50b5200143168635018a0234abf84ab228e14c458b803b182a16a40029147228a2c6a614ce371c2214446914c158c5a18d406284ab0d9626740dc818f0ee637bc5c18c13872201f25aac00516aa2bd657a94ac96ab0314002862d0c6a16a43b784ab228e2d540fec1fd1c3e12347094b55800a45142d491470daa1b2c29381b5163620b2466c6e70c863e52416c0050ede162c41688cc96373ae458d85090a1a346a58dce0f0a223482466c62d0b4e18946098c190c861b9c39d88dd249e47842db488d911a00f406280050d9618b431a86d50b4e16a46b08cef005e23342558d5b228e036c2488d59226a357c8a28d5d0a4e05942848c13182a16746a9874b1832190c373927f11ba493c2db85ef24952c5e2d385ab011a11d49a09568822b011c08a82a6919b1dbc6af48bf8b4e16a46148c230bde12ea446c27500091eae2c98e3c84eb043c116d4ad00ee04da0fec491092638320b6c5ab000a169c1ee40ef8f5602b2005c42102d900166ff800b000a33dc13a8d392a9e03bca008c9081df03bc4468df881df001467b82751a72553c1168e0703fa001467b85f119b23804248862d096218d42558dfb021e03bc0e986cb0daa169c2d485ab027e14ac2028c13133a30546fb81cf117e255cabe83890a8632f40068b892b7d22fe43687bf028909d60028cf7280209d2446c5871c0d09d6700888d1bf6060c36b86c30d961b54408822d1a2e09d43e2883b1c0e161c6fc841701ca374c3a5857111571164260422d800a08b467b488d8b06381a40dc6cb0daa011c025852c901b01149ab47b9803e50623d9d4e9224917c602288cc892f16a42d5881a84eb041c6c88142845b056c0fed4011a2d040e917950081df38040028cf7006e18b431a85a90b56141c6c885091a2e37dc02384051f3245ea002c0ef1b7e00146d18d971635002e65b8d56800b002c0028103197a06ac6cb8d56820703bc6df8103162e22aa081c00b000a35ac6f8400b81de36fc08f823b046e368c61c8d70800b08b46fc80ef1b7e058c0028d170202040c65e81fd025a002c0738d891b4507f60778dbf0b4e16b417982f91ae2374c14d82188207001468b8101045a37e40778dbf02c6169c070800b025a0bcc17c94cf1ae1002e080803f1bf203bc6df8163005e16a42d587b30f721efc8ef8407081637dcabd8400800b08b46fc80ef1b7e058c08f802f0dae16a436180470be2223440687b9117e001466c803d0f2a1f940818d71063e0be4a95812d1a7203fc00581fd04020a9c65e82751b4629141a68cf31aa90a9e2d685ab006a125a081c22d1bf222fc01785f101de36fc0b1800519b200f43ca922f111a1ee4023811f0b4e16b42d580391872368c5aa82f3025a03fc0038103005634e40468cbd015a09bc89c82a696ab03bc08f8c391b46169c19182a7855e362a002c22d1bf222fc44687b90be2011c0778dbf02c600bc2d385ad16aa368c0028d710072221469c8103025a0bcc19194bb0432374c6c58e0504de0a6c6c18cbd245e0a9a002c88d0f722d546d1822d1bf222fc2f8804701de36fc0b1802f05f254ac0968d39000a002c4428795006a1f9465e827503f92d560778dbf023e30e46b8952b038234e245fc0db01ca33640dd8d56911b08b46db888c915727ec6c5488d845a37e42f880ef1b7e058c01791df0082362c4468079232d2236017822d1bf217c40778dbf02c6477c0218df7107616a42d583ff090e12fa2f8c407082e102c6988dfa854f020406f80ac845b08b445f8d56845b03bc6df83a1111903be6c7922f045a17c46d18d991aae368407180ef02c20a9c3f287b5073e37a46e9836516aa428c894826f106635c41c182f31156002c0964b55854e17c46d18d991aae374c1cf8de906ca038c6d081611b1e1ed491786370c4a32f45aa80ad277a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27ec64842218b5216acad2416d811605b413a81c7044109d6a7c8d228443022c022803522f6074c0a781ca82db022c022803522f603fca7c816c82d705ac0a1416d81a6034409f805100aa000c243849d185238440a183ad02d71f1441c83e68167038c0728b191a62369c04594f91b5d001620591de800700148a280050b4e16acab7800502da169c2d594e30005015e2d385ad29464f1c6b4400380060f641198221016605ac02b80030456465a02bc05700a608ac2d385ad19e232bc6b481ab1d920854179826f04e90f6600180b319de3b241828de284eb4ef4ac14221800602cc002816d0ede05ac2d385ab29c652c40bb949b1ad24eec19682210a5a332413a83d88a5b52c46b4832d00a608e465685ef1a1e34bc0d39234844338bc11c8d74800702cc002816d0ede1fe40b585a70b56000c70c822129c605dc66193bb1a7e54cca008d208443000c5798e0f02d600140b6876f1c32039471785a70b56541c67e802f27fe1f741ee8475137a330a001c0050b4e16ac665800502da1dbc0b5852d02da00143b787f901662bcc001888d02d605a41a28799152608844e7879500b648bc42b88ab16aa33e4a788d3a96ab1dbc5aa8177098230525aaccfb0916340a4e7c88d02d605a41a2822100b6215c4e74a93a9ee00123ccc16d000a1dbc3fc80b315e622340b581690b4e16ac017805b0f32215c3ee89bd29c6273e002876f198232fcaa48cc6937b36f40b54003911a05ac0b48345000a1dbc01d85a70b5652b41ee806500ee11d4a7782210f2a016c91788570972383466088ab182a34f40d580af2b26000c66d850f110a3472455c1a72ab908860178031005a0884652488d9a360cb4a65452d81a61fb4a77808b2ad102ce002816d0b4e16ac44680b30a5a538c664452d800a05b444680b302d633cc3b787f90b4e16ac1ee949b08b211d465f8cc3198232d4021871901ca14b4a008ca5005e3fc2296ccbf0086330c36586d50a5a329c28789cf10e5223631b85a70c4a16a42d6822b111a08f411f82390466366c6b68d85042a302489b488d9b9608ec11b8db51afa176461c40b3800a05b43b787f9016638bc7118dcb02d6037401680050b4e16ac1ee949b08b23854021888d137909d60b580050356069c68282751a8d02ce002816d0ede02cc6e1816b01ba00b467987f9196e37049ff88510b4e16ac45583dc816705ac06e802d19e600140b6876f0ff2169c2d580b316aa33f4a5683dd293601dc22c8e0f27764ffc69f87a3034e2a4a5aac16b01ba00b400285a716aa069ca4d876f0b4e16aca5683dd00ee116460a8ff10086532ca008cf8982b33ec9dd8d3c96ab1c64002876f02d618b42d386250b5216ac5aa40b382d633cc002816d0ede1fe431685a70c4a16a42d581ab196e02cc38c8b5587ba15bc5568aa715661a743bc807d073a1182059ce0f047e05ac0d580dd005a001402193ff0f4600b43ca87b50b4e16b42d594ad07ba01e422c80af0166001c137812d042a3f3a579ccb7000905b600294d902d92a5612987fc952702bcac9808119ba17c469f45efa96235a46b9850f065a343a110ccad296232d20b6c0050b4e16ac312816d0c6a2bca0b6c16b000a08840b680e51c3905b660a816d1c7508b65418a8907ca29ca0b6cb550b4e001436a822d293605aca838221182a1fe43658e291a02384401780431526350408a852d02da17ba549c5a7000a08b4a4d8e11008634040178e29044238745aa816b2a0e34cca0b93ff2b8608cc6e3832d1b2517be2d385a9152a17bc5494d339a4605b491a4b55800a08b460a822102d62d546a081a51a0117be2f785eb10e52d5631686251bbe5e54350422d96aa04f411683071bbd08b66998c15000a088431686d70b4e18942d686c30d424f1c18d80bd003e08b2699c13d16ab2d540024d3181c603746594d2782d2056c6904d1b808601046c64d1782da384267bc6e1262533ce0b481671b8933be11591971ad11fb6072951087b3351c7118d272d4638bca8c8e1482d71fb460a83d902d522fe69f88bf1a8d0f661ec8cd993f653ca45fc7191a6505ae0b588bf0fda162c66f4c159e9a001258bc10729ad1fb60b580050b4e16ac669956f29b22bd42d58d5b0fda038465585a729c6357a3f6cb1713f630546a680411ac6356c20c8d4b047200c466c87970fda35346b182390b4e526c2fa8dfc99b345146ae815f2a1d30566b18d5b083233bc60a8cab01c22bd466c816302ca3544bc98d5c99b32c5c6a589fb1a9a01046b18239006200ec2d385ab0f2a48bc66c8d2d199655c266cc9fb1a9a01142d685ab012622140158d0d01fe5082665c45907b932f64fd86cb0dae0d0a648c1c506853056aaa84751abd2c5ea6c8af51812354a57ac62d0c4a1a8245fc8bf1ac929ee129913c917f001445f8a7b228a1b2c31686350daa169ca4d8527094a385c7128e351c86122c60a4a7ba28a165253cc5ad0b560114045802b0daa1b5c0dd81b7023922fea6c800484c318b431282610d4520b631686250d3905ae00285a902d6121c8a394ad084a07f2254ce23091a38521c0c1591bad0cd619a89cc82d705ac1c0800529b2169c2d580052ade03143168635196e12a470a85a70b5220b21c0c16b018a001431686350b4e16a41f083811e9a53642548e23105b29ec4168a78911b1034ae3438187c2) (ReplayFast.packedGroup 6 0x4a0c4b0499384be264a33bcb190cee013c4c1865913621b9c163838f209e40d44b0834505c60ec233bc64b1632253433682570dd60e3c33b8709a6162584382870913592d563278af296332c645aa88e312dd2e8e2f48e5f1ca52d5637e89d6963300d401d838f26f2237446a924f218a4fd48d186fd13fe2c64382899f13a23f249be96b1131217a490389f0963345dc38489d095e700e401d976c9257194c32a892a952723ec095894894f3481c4a44a05927a0db449949ef868a40d232cc039007619642e549cfa4321d9a4dec03b202e1d2c80249bb8c9a47b24bcc64f0b9115b632e8035007611242b68482916310e497d4773868a1dca446c03f259d22160fd965490eb193c2e5486d9e2a5b7c7bd483d9cae3c4c0d38f0a901b256c1708a048ff30d1c79747ed87ca45523f1c3850bdd1e664b1836d12ed1dce17083b08edf284c4e08069006e01ac036895b06a61d241a3870913ba15349da474d8b42229c3f7929a8e8b1bb496145f59e5645321fcc713009e0b841fc45f18796437a1b6c6f306d917be02782e12dd1170e20e97628a8700b401e94e089f3036cac444f7a762013c186449780ea01e409e8137009e58b21f5c72f0e6a0e0a17bc287264d09ce4748893219905ae52d82730dfa013c51b83470dba05ac52e8a5126f2236c449871d0bd2296c139816b14ba26ec52b8a51009e28dc1c183eb14a61bf439483470dba1b1435f871f0a66149c29590e3092e1cc42d182f7065225e217bcf2909f64de481788db0b8613e417b8fd8892f438c5288a5b0dfa4df46d68a4f065a4c547948a5509f657ecb64416b87d6294c52d82730dfa013c51b83470dba1b1435f86f302d6294452b84970e3e4b9c38e85330e6217a4293852b2936438c6d6832d1e5d125e37e970287d7296c13986fd009e28dc1a38a512e065912139cba314bd07862b0861c82d729443798a570ade29341e5856b14aa1d343a28a5b0d8a1afc0f0816b07d609cc8c5852687d7294452b8a4d079617ac398931d0ce2496c52f969d149e15dc84c416b83c21d343a28a5b14a21bcc52b86dd0a6616040b585eb288a1cc21ecc645287509ce52d8a510de6295c36e827283c317a43798a5714b6294436e81e104e7294c26e8537258615bc52641e194a2474c2f486f314ae1b74299816b8ad615bc52a827314990136026908b091a421a026c4930922420a007c0b3001e34340b58003077e18d431285f11a3a036c668955508f6162c694400f801e14b402640519b5e036466f404d801e05ac069804d03c20fac02883d92d110fae01a8a7887b3003c0b5804d03c205ec36b85a70b5a1b0c02893c7052a0c848f7427580060efc21641e19b120134007816b006a29e4028404d801e05ac0698003077e18b431a86d70c4a1b0c0269419003e02fc892847b29ce078418d82950b1618720f0c16b001e0134a0c80d3003e4494a7386cb0dae0834775404d801e529c007804d28310146a7d8cd701b6369a026d4b1068a003c0b5803500a201540698003077e1b2c31686350daa18dc31285a90b5a16ac00d801f01fe02fc892847b1066066486b88b10b16473c2c2804d095614ac0e8876b080a0e2403e8431163617a40a187c50f9220e443a81e129ae151427b86fd04ea30649648c6484eb1bf437493c10e3907860018e0f03c23862026c0d302d618dca58801f0332435c4fd804c83c30cac716404da9e6003e0b580b30daa1b5c2d385ad0a8634b408382750166150c696810707d602cc696816b006a034c2d385ad02da334c06c80851a9e4f1c34c8d4b13f6003c0258497083e0f64a63400f800602cc6ac83ad1ac601340198d4d03c2003c41e80c72a71150e059816b0bde150c6ad45ef8166036c0738cd31a9e071465e4543ab7a357a1f5c0b302d6007ca7c8d5e84eb356c06d80e719a6353c0b69537278e047413782750166352c4fd8d4d00a20bcc9e494150fc509d6a4f8d8882db00d42d685ab101905ae0b580b302da09d42c785811abd09d607080b31ab61644712416d8d961b54295816b016609d40b685430bde0fac68685f18b12348a2f7cd5d0b1238a22a1c003077e18d431284830b12161c6b243eb81be02cc02880550006169c2d4852d1a9e356434c89fb075a143c2fa83eb17ca31a441b83cb10da150a296c5930b1238f20b6c16b01be035407080b302d909d60b580df01aa0384059849702db356c66d8cd91b4d05ae0598cab02d632fc0b68cc101b6039c6508cd9196505b62c794c7092d05ae6538275198e1444652810100060eb40598cab02d6122c0b68cc084eb329c3b78003075a329c13a8cc101b632842f88ca9020e331c245816a84eb02cc655816d8b123312059c0550006037406b80b302da53bc650869913f633246578275197e0eb42e8852d194e17bc65481070ee60faca0494cc8ee709d465f876f8a22331a2f7c00304ea32fc1d685f1194a331c2889579116914b606e816d016653bc34c8cc901ae32844fd8caf04ea32fc2e885ef008a221429645ef8006169c2d4803913de16cc656452d82da037405980d7194227ec65794ef0d32332413a8cbf0ba2071c365862d0c6e1b5c2d48cbb06ea1cc43b98c1282db02cc072816d0fda33b46ea416b80a201540b5416d8166035c0b6869b19cd0f6690b8d8884eb1274110416d82da1b2c08a80b30dae)) (q (ReplayFast.packedGroup 6 0x26544c1894903ea47441a3854d276a261212ac06b00d20afc008925926ee0d4c00a803b00da0954490890111ea47441e583470a9a40e44824255857e004492c825526ee1c3400a82d38ede25f212ac645057e004492c93770dc216840348037007601b41c5825505a60f2c1cb977b23a225442a689c7025614dc7a04397802a256c3a491c885a700544e0977b135d095612f80152d9a120c4e08669263a26d2008c5a1057e0db400a8035007201ac03682d3058e004432882792e9a1d541d8804f0c1619c43518397138224b4480898313365dec8c082a50c8a19bc4d7845b04aa120e3958620872f0b4c1638651057e00443aa804f0d7e00541cb88910e91116e00a806912fa15748e895d6872f00dc7a84363868e5dda008c397000615ac2b785a1057e0db439780150022005c035806d0ca25d3422b83b10bd2182c1b18671132a27044d389e90c7e1914903866f086a1cac12a96728763005434f92570ce625021cbc56f057e0db4035806d072d0d8e15f931c85a70afc1b6806b00da0b4c2b78363072f19441cb86730d3e4c743054397802a26541e589c086c70afc01d901885a70afc034803b00d6194413c8755009e0d4c80b8fff068e25241e5894c857f00543bb800d13810ae6323874c850b19d4265945484ff0e4412f91f284f315bc93c41f59526260a043c2d51a2900560fa827f050a005437e808712b21dcc4724087871e19b40fa80150dfa5b0447587ff142a23bc3c888e710260a141379259058e09fc01b803506da021c4a985ef06f2243c3cc83a7057e22b406b897f1ca9021e1c7866d03ea005437e96c111d61ffc50a85a10c8e434c043865104ae0b1c15c88ef0f221fcc142826f24b201a4033803700d601b41d3827d04f2035c1698f210bde06aca5442d3806e00e401d806b00da0afc16990190a82116c81580af072e1e9a169c433006a00ec3a5848311f6116c4de42bf8356592c7934015850a07d41c7825704fe0054b6088eb11ce23bc3f988130f2228341b689f112aa17bc1bc891512de584c456401584fe2834381865106da1cbc142838f03ea095c137866d002200544f889ff12aa191c2d486710bde0de44b7826d2ca2347a142c1f504de4964163838f04ae19b413f872900725be41428703141a1cbc1b6865113e227fc32382bf03f616a4338874d12de3f4c7ea843306c618fa142c1f52df209fcb6088eb0fe657fc506836d13e107d613f828505a619442f783b103ea4574a8282c304ca1c220fac28504fe0b4c2f78651140a249c49d86e10dfa49640fa43b1850a17bc1d88927127616d616a856d8dfa34521d8c27f050a0b4c32895050c6645741618035007245fc1c885ef06da19b401d83b112a6255437e96c111d61ffc9ea80c50ada1a6c23f89492eba10d4255894a8adb0a148ae82c304fe0b4c2f785b507630b0c1c882850cda0b549299535068e345440b92010df61c1438187ff11de27444ff93d522ce1d9c10e925523421a5c34c899f0922417a169c93d141a457432a82c32a0a17bc13289592c3625da142c27f050a24f4506865504fe00d401c86fd05a625dc1328377054a25641c796c105860d1c90c42d38dfa19b413f8037006a00e401d839104be34543b1881f27ea1abc16982d51186239c4ac8813266e0ec41af89f512360d141d183a50e3a0b2c0d3897f17450a162e586770ef60a122aec06b00d20d4c01b803b12de251c3fc8960850b0dec419856d05860a142ae870992de251c37e8347071e48649fa455d85861944397866d002600441c8825f103e16d416a88b71a2a205c37e87050e061ffc4e889ff27aa459c1d38671018a08740e9863f1b5a055434c81c90b3615740d145b584be19b41c8881f00d200d447a8955074e1bf40e9945d12a215ac410456d8ca20db4336803500720a9492b82550c6617a438483910ec6223c2da895311ea255437e945d12a215b453c894c8b6b19b41c88037006a00e401d82d51a2a1bf448a89f10fc63c6c7308f450b6a347c30e845b13111f8e09589b68e1309fc4b78799128e1bf437083472e061c7233bc93b24b209fc50285cb124e1bbc32886fd03eb0d1cb6088e9112607d22e5c6510cda09fc1be837924b228141c7892904be1d8c46182e1076224ec1a286fd0dc207d638e92e70bd224e433881f48b9304ac2eb427f8cee192458c803900761c243f1886b04fe193c2e48af3129a26dc49685cb0bd226d487486fd0cda25cc985427f8e122c6449687e3163226c412b866d0cee1ca4034806700d601b493f86f511ba493c13f80ab08b6437ca54427fa4fe23743f9867704ae192458c827f03f625323f1c7090cee116402e89330e6e1f8a02ec05d0026004400b973692670b8c1d883450cee258c499890f11ca02ac354818c92c70e3c17183b1068a2c6481a82c712591c2601b80390e12013c4b1837721f9258e384803b266e19dc3248be512c619b41c786e726161bf44b74be58cee26b63248993871e264a384c6770c922c641c7886b1c362c64435866d071e19dc324870890d71bac4a64677963219dc4d68983125a0e3c495803900762f94321894d0dd626c42e48af3136e17a44da86fd10d52f964a686eb23f600d401d8fc90e06266c4da942b232216a433889612c1626ba4d6c677163200e401d892b281624b42f78377135a190c4d849ad9362) (q (ReplayFast.packedGroup 6 0x17e45788ae5285e2bf21b7d5f316261bf4174949106de0e3cb6088ef0f2220345178abd068e40b41d293e9225a428c4548f32963317a423e4af38dd24cd2549c4cb0b3913d612f839106bd0d665df885883ab013c5498ac306f20754171854f0e5e028436d835915e60854014802509e92bce1ac804f00ea092c186831c954b1deca3d4a93adae50d456a4a7987964b049ca48018de20b54400424d849a094c18f4a1b8cca271a50bc5ff0b8928561c6917121ca4e4a509c2632b412836047958a940f057c2a29243009927e638187050dfa27e2502c93f0256414a43cc73f0e7a1834354887894030b8418d49ff84920c6a1aec6bb06b927e60508c708b87170ca9687eb0a4d27d6b63935a93e3062c41449ef887251bc95e46ad83161ab24f6c241246d27a639786710ca218fa356d047240200e447086ac93bb0ef44c344cf899e52f23cfd0fb2aad181611286052cc90fee388867927ba46841fd8155044e1e7c4a3853093a31cacbc049c98182030c00f937e938f0e34aef42ff806200bc17f49c18bd251da4dec1db03ba01ea4dbd47522fa45da4dad59910b11f4639f914f2f050bfe42e8805214a1aec17f46ad8d5a1cf20c7c6610e6611242b493d10fa10046008818e936700447b849a1802226824d8c0111a3126be0088a16935700444d949a7802248ca4cfc0112efd266e0089364932b00448c44989802259724c3c0111b3d2616008911093070044b87497d80223ff24bcc01126b125de00891ce92e70044b76496f8022403a3e8c0110fa1258e008948292c30044b03495b802248ea173c01105cd067e008819e92b3004490b4955802252024a9c011222d25460088ed6929b004477c494b802231824a4c01127c1251e00892a492830044953493d80224aa249dc011254524e600891a4926700448c2492d8022430a495c011225d24a6008912a80570044015407b802201ea493c3650705115e04d8456924313a48be9746885700442159202923705740a04497892e01d403c8137027a009c10783da90d700c443540058086001237ac7270de9079601881e483131b840c445cd8e56173248ac6e9180d0c560278314921f1b4c13c44f9807a13e21e2c66d078924163719350872b11141ca45398dda14e2480c6452f1123ee32292ec91eb1914b33412d82b204b2455c56f2cb10bb617693629123013c99d431b809e0c6a190c04f06410c76027831c8df3013c37c44658dda1192435c2d52d49208637090f6901b013ca7e47f98ca650123f1c65313551e9e2b496a88f431bacafb461b8e56186a38bc72b0e2d1e6632795ee8def1bdc78f47738e665812204c03308111dbe008842f04a248aa3a6c7a12a7904b6080812c876f0edcab7474985225702002c0e500090b4e22e82d28e130564080851107ce2a92333c78b10260b5433393548df705a40b3871e8cef4924a4284492bf64c14905841f084244cc24285970cc242ba32cd14b287a481a144c29d0512128218fc04f063d18863108ea3081a3a72310c40b082e3a7a2f7c003197611746f545ed8022367c8d645cb89ca4b222aec01113d91506288923487cf1ebc41c80c900120f9a27bc411006603940b38794875711641d583d688b703740728ea687631bf43818c82872f1b7c3748c4486db1b7c375919c85a70374455427982f213da05cc6691fad01b679d81ab1d1901ae0118027034501a60348fbd07363ec2034c3a12f1d019e20983cc80bb198413380b9054901360af81428077409cb318eac80732064900878f11c21554308873e806f00440239244806b41d4747845d20e10056301869c802357cc0268015006a11640088941058e09e402e89f88023004401a8649002a00dc4be838b00fa01340348067007601ac036933724361b9c49092b7031627a41fc8a1313ba282c4e04035802a0134027806900ce00d401c803b00d601b44ca8659243609e416182c7128224ac152863d09a611fa13cc015006e25f41c58011009a0bcc4f7880c806f0044393804d009e00540348067006e00d401c803b00d601b487e837728e22504325825704f227a416989950cb2486c2d086e70e76237438b8fc9134d0b4e026804f006e00e487e801528e22484008837712820afe73a87f311ba4e2213cc011009a013c01b803921fa0ddc00a94711282192c4908279132a39d43f988dd0e7d09e613c803500763f2213cc01528e2269c13c9487132909e600a94710cde01340278037007243f41bb894104ae0b1c008864b1242496439380351cea02ac21a8a008023004400a95f3143507d631e847e809b013400a95f312b50136008801500d2019c035806d2be6286c0fa85e9009a486c93f88d5221e54d4169425589ca15520fac011002a286c50983470dd609544fc8b5503e90956008801514360d1c375927f11b62354449910f0e3a54d4380897d014227720fac0150022284c50d900b140d013601c803b12f1005e3aa865f06fd004e0268ee51dd2122c771401186da1cdc00a806900ce00dc009801700d601b415f8011243627c4487977b04f247444c389b1139213d42a6853703ea02ac502937712a60d4c09583471e5907d61b689b1002a01ac034806700da486c01b8035007617b472d812b12a6013ca164011802a00443868a1280230afc00a8069006e01ac036801124b209e49bb835304aa) (ReplayFast.packedGroup 6 0x5e346a84deb8c5a1894130869c9bd31bf41c682d5289243326edc17f23dd3766347863e873742041cd90449b77194c6dd46178c6a254486a45658aca438430b88e70ecd375e022804b094d3756113802a9ba7137c9064dcb831627d24bac43912e937161c28dc3859a0b3c03d49dd93ba0cf26e0c1cf06ca072250ac183142936fe32996989b7b0e2cbb54dbba8361a8a6dbd27f0c86173446e4db587ea35ea460d18f0e7a235443b90c5118136ae872896c9b530c7c1c34da7871e0e2c52f4d919b223cc26d2c44b01a1368e36f8b5e9b431b1c19d4d9f9fea0ab41598ecc87cf102c1f34d999e7e3a4c0d48f929b2f4354875845501a11d36042874c8e4b3c247b28f6d1eb63d7420887249b2306ac7404d0f9a1e3c9a1f3c8b507ce1f126c7ce9b03563d126c6cf4903563a826c5c107299936164c3833c8e9b03943a649b3837e26ca6c1c72b26d5133e33a84ce85ff1bc417f46778ad219da6bec1592839334e0788cd293d316a44f44d7b8cea4b1a487c6cd121d25e601289788bcb19d42f24d75805e4ce24c4d287131135c694890289ad7069c6624d6380f60b9c1264d5984460cfa6abc37d2a6d28be3618a2e9aab50040e4426d84c609b2678c3651a751e7e7568f511dfa1e7c7ba40078192001c0a1479f8f3e22d2034c06919e240521b3c72f06f60d9a6a8c4a724ce340e31a862d09550d9e68181a280231cd41b380110db5111e31e81f11271109e9798427088e1faa6a6d0b51ea23bf485490271eea42fc06c8ba29a9742c4755845d2129351e76282af1f45350e6a1848314ee15e45484d4395362a8c2b98a809a7f58e469f85770aea305a69fcc1d0af2318a594c5ab0b5218d43168b288603261c1804d1981fa346228ccf371f6a06947c644518e0a1d848d3851884db523c136409d88a2027269ec02103de435a68fcfcb1d5a069c7cf4cd3a9a2506262ccd1f2139312e6698fac96232c4462c8c4a9a770e141c1829b063d34e606d8ba29a67036c0738ed299cf478c0e44be581be038480f406d80da3ee23b8cf7d17ca339c7874017802e0e0a367d2eb0ee21b3c9c24d319cce06ac7844d2f846e08c47e84d2d82c2056c7844d2986aa064268fc4931de13466a5c807a9a1f06ac73e4d059f5a3b1c1578fa49a0720cc9e74cfd9f8e3a9c0d58f4e888f121432e92f30902111c1ed4cf9834a3e42679c15902c63d92678cfad073a4002677c1a91d19339e0d58e6c99cb1b3c08e4cbb852a598a436ccbb10d9336e6d58cfa99b33d447e581a51f3d335e1b8838499a73c9c0d28f8499970e8480441f58c5607d2664c3851079331e7d58e7b03563c92661c6250c6a11ea660c2e1063932fe131892c80eb01e403a4cbd80e601bc2a6407580ea153214bc29724dd32ee7358f0d034e397265bd407039912a62548ce4994b094449b4299850e0a6431f4c8399063292438c42108051c9617c81e48e471c8c3548724882b0b8418f440f881e21c210bc02f006600b472c41ed842e07b420a4ca5994a3c0c0ae8f10996b039401f815b2b1235ea659c987067d32be2558401894e11342004c8382c2320a20ac5ad0db50f4601885b3082a0f42656c049048601ea655c16302ca4102654c0e101aa3bca653c0e101ca39da652c16302c205647ab4937808a24da169cf851cfa0b4c80c4ca19da654ec80d4c919922328407080db1c91328673880d51d85324606e80e501ae3932641c16702b63c12638c04501d201ea124c249049e0c7a634c15d1e11318636f89ee9873012c20e807a986f041ca6d40ef81de555a27bc7b509ed30a632991e4982b22d49d093c498271efca844c07ab1238c20b7c6d30d9205bc0be852a8a1f189431a847e87db143c9fd940907d925f6174897c907b39a441e4be5834e0694730470989261c225d1c40b09161c225aac15f0f5921c62498870962742d4756845d212d2c46625849109163bba587c4e525be5e0a582c6f1271d2bf602785a90e224f0a2aec37b22e903e60bd80f90ab9265e325899695e318f4319977890e3035438445db88ea478a2e0c16910e10a4e0f485db009210a42e09139052624ccaa34879977e235443c47878bba1e1a28ad20f074a056c0b4851495cb31bc88d8bea95ab5b640a04ac38ad6158a55ec575229528be3128754926f03b403d4935877a068a498c04700920ce2454d48b03a2072c075807a91130124123807a901b1bb43788b648f4f097c61b44838aea15dc53a436f8a1a281a165d54b2a9a068a090c25b0c9a120a01ac12115860e4c01a4121abe62c4c1658af1161e591c55e804f0ca21deca1a875502422b52165caf1162257cc4718b1283ab1bf423e41218ad628bcb6b8b04806b57cc5898b0f0dfa00d458889d715e100d65878121158628bcaf98b13126e0e340ea8afd15e214dc43f9647160a2af42b589af009e583401082cb0af22b941b7865d15aa0f74060803520f241fa1b7c56b2c1a1d544e187a715aa030483c8034859715ac83e41d58e2604845618a2f2be62c4c5789647157a0754582856b2dc104860908b0f0dbe1b945888abd06f20dba090cb0f2be62c4c0908b11126e028457e84e712c62c12090c36f06f22af41a395f316261bf45178931126a0e3cb6088e911de20144498791024211f486683a3074a106c11e816905860b2c8ef805b0f8a2224ba680a10282)))) (q (q (ReplayFast.packedGroup 6 0xefc1e08781142e1f0464e950907ca145a2f1c7f3114239d458f879b0bd217fc80845158796178c4308904896b31743718b6f05764722259c56909a6317400687a0843f269448d84590966087c48d89a50cda15e43828eb912da239c40988e9086a23acbae88a10722097c22c906721e65c6432089a9009e224c433885d20d626b41c289c50f36250c2f494751931087e48d8459134a087c259cc7704be0e4437e96c12dce021c473864d0c8a2d644098b0118da0d7c3cd93370306181c98f8ed6843f246c4d2866d086a45dc475975d0e0a021c1c8825f11de1e44473881311d2224c433885d114215e422c82dd1a2a419cb7386bb0d5e5c64320898f009e14544d490a5135a27144a18a0f1932248461589b7043e12cc25a8d76938b324c64783e5086d26b6338871126221e6464949a9989e2bdc3cd85e90bfe51d462a498f8e0a0e0c5a68b6b0a6e52647db491b92362fa463b86fd2d8243944c7491b934a45dc47388131236263ea42898b830613d248dd17711ce204c474889310ce15e45fe898f13160e34823976b030e061416d8bdf2c8a138421b891b07c65b624d2c66d185e3064380825f07223454b6080870ec61aec4738b43111e1fbc42c88c31026411c0c19485181a2f44b22914d1cea20842f48c2515d11d0639682d50de24efa249c5790c1d12061c786492f2d06260c484811d9a2ea2240c481171e2e74006874109262dfa3a0c6e90c921cec46e88db0fe621744498e7515962f143808537120a278486683bf17764cdc59644818e0a12043a04677a3e245da240c653089215a433b84d30902501c3828ead0af232c23a0c7410e0a3a74756474193ae2dca307c6a722d64e6a0c4c18904be183c60d8c7907161b7c3608beb290a060c414460f87220634a42818309ea480447782b111c630ea158c6fd27e906364d688e317a906260c682b11dd6183c3a081890ad2134c3d0d7450b2a076ca36474194261d020c4cbff17c22fec1e3838b0a6e188c9bc87a10312236c59b977117ed183e77586710c1e084492484d328ee511c1db460f8ce20f1c30786df1389183e5098c5a878f097c5ff8be10dbe14dc1c584dd26f220a446d88e110ba224c3c89499229a470c1d385e915ba0b0cb9542dd87223922158c25f1daa26a44d28c31181e1c0436f8537071613749bc860f1052236c47082db05ba060c0c3885d11261e44a4289050bae526438f8bd3078e0f0409483a706920ac23a0cc5b0e82315a5e4c6710e224f7430292fd12b61672509c6e9138b0e2c360418d97923ba4775838b1dca316c4e28c570dbe1b045f08653249211242b4948512ee134c36c84810306027c8238ec3031a205c3218af91142314450984e89dd719bc12f870507225772774ced51dca303a76ac25f0e0a19b41c888e313264fd43b1864911ce235440990c903063b525e4c6711dd61c449ee85a9179219bc1c58ee51dd21c0436f89c70d822f82775c71127ba19dc3fa89769dd3316cb1289c697932f24772c8e300192f266078993132e192456f818f1791284e10e8a1294371c0c50d4ee3af061e3c46f939a9daf56e42b34c258f36309276ad48517913b365d28ec98dbe580a762cc8d10922204900880684f7443c1c5906704f5124e2b4867709265212761d1f718b5124e85490bf0a22124c7ba81c11df93ae61c1906a9d5b275c5c048498ae62122755d215116e2d82753c08716c12dae45b8b6a9b6f16846db4ea39f92458c6bd435d86ba5aea750c4e50ae648a43c792b09d3f19b48e688ae9d3b5c7c9c44e838726258a73fc8e7231a5a842ab4e7b8cda5a844574e719ce245c273bc19d2a2a46fa738c38912c70674a4589629cdb41947b3850d20d539ae10e95f09cd31bb41ec43618e5a0d82424c18b1091399e272974a9cbf17a48ed45098e0a49fc32188dd11b64c6445088930bd622cc284871a88d30fc4b714341870620f2048c0c3224a0d0423584690ca6024423d47418dbe168c3a046c18d821d026d5c6df21824e6a42ac38b223d17f620c85fd10aa13026b5cd5f1ad6350269acd351aa533e679d8cf91f7122de1c88dab116d3976436874b1079396e9458fac9caf0e34a4e87669cab593c4644e499c925d1a729c38d259139360e6832903910b961c1838505ca081c18f49518daa1b2c4a84e49a1ca13d2722cd0f1f5939062ef828115890bbe13482ef03e12776b1e89dc92a31b5c4a8881085670acc15a8fe88c5318a4318869c9c6b18e42554e319cfe3ca40d48f869c5f1ccc3148631089259aa6c2c9311b09143e00183bf0a1d38b6017802d1cad2da6304860700f507ae0f58b68884b109498f4e23a3320c8a710c6290c621a8270fc6510eb5356636686d91ab122262148888997f106c20b90b2937326e480642058e66113c65f8df681df08140f8407f80fe03ba67bccf70e610d0607a95d9264e0d0270dcc29152a36fa709c0f523c5383e02793c29c0f261ca324e05ab461f62609cc130fb1380e37e94250e393806370871c9bff2d44b238c628d17192c34549fd93fa23aa6fec263005537ee26295af1ff618cc143961c9bf31ccc8ea4dd98d0637626fbc655235135ce31486310d450f4600183d1081235ca6fad5370182576404884aa9be73d4c75781ab1f9937c67d08eaf03523d4a6a3cd4707423b541578fec9bdf0e3c93996c09aa3) (q (ReplayFast.packedGroup 6 0x4f6c5dc88e90bd20bd42e2804f16550a065d38bc70cda2e6c1c78b7d040a2ec4227870512f616a44048285019e0fdc35696c111d61fcc73a8ac904c637e2102c7050aea4b5208dc0670cf6046a0c6cfb91d1a069c7c8411b80ce132c10280670072046c0ee81db031a0a048ed92b31af64a242118ca485030e2c140418d8b161644758818d1af630a48b18605187106361c5818d0dfa4fd41e988e918ca311c5f7860d10ba14dc48285a906065aba19bd06520a2417c20b928d03723b743bf8f90850307746eb85710b2a41fc03a81bf134d046e10280670072046c33a82810b3616742b88075088a476c95986531af64a247518b950666182ca9b91630a0a0a44a46428187163ac4336928f22e2239c40982811d460634403860c85033ac41408597165232f432083038cea26fcaaa8e3485030e2c336928f22e223a444988eb0ffe19d42b88479256635ec06283e10d1217a418186a08237375c38886050236166c2ce8bc90ae205fc0a591db256635ec72080cf07ee32ca08dc605071619e475882811af60e5408d8fc9293617fc81d82d10f361ac463b8c650303097c259411b9bae1814234867905020e5403d814b2566033c6bd83f7130e1114758838b0e2216a419b859708ea046c0ff81c5067e06044d585df0266044c2f283830d621b6c69b8c648237052c6bd83f72566033c38885a9078e27741a181a306a2177c08d83830bca374436d43378296160c0bf81791b0a34ec0e2851885033ac43888571031a165c37e83d32d824bf47538c4717de23ac0bf8179009e0b8418f924f0f3207cc9ca8c7e840b019c10281db07160a044048989037e441a140c58b2f3a3a1a102c06700720a043998dd70b3a165c2b4833710120a141c58eb1019e5554336928f22e2239c409898b19ea260c36286cd0daa4aac1028077070a0c3441e4689a7b631cc64c914d18a90cde22787331bae16a433c8711066e129406780cd2aaa0fdc1f886ad130e089c3029665125217fc344814b0df218fc19f855b04c629ec66442819bae1ae403a844f0cea20241428b95019e2b140148281125a0714b1946b9889e375c33c871125fa0cdc252814b02fe033c1fb8e070d591ac6382887f1d4d1ab64c2892c8c8335ec8b18c288c1b2fbc1c5825f0cda4a3c3b18ea72d821fbc4758e750ffe228458584cb0cea19543069275094a0314aaa84330c7a0af4bae82c3220a31fa306cc8507c2458c459933718fd0f4e1c5825f100e0f4c63d84b38cda1bf4a2e43d390321e3c0c589911cce30020c6cc77193e322494f887e8073019c33d8067031a00e45d48b9d001a13745e2937911ba236c927885d112616dcb22914d16fe20842f484a317750f1e0a596348073019c0c6807d0996375c01c8c3f09661ba49bc825f071620242ee88dd1052033c5f587f3030639d41028b0280730f1c01c92b3018a0f4c9cd88db11aa224c88785b70bc7201c62445b7801a397c8a643d398b64084374800d07164adc41a92890c1a1fec181403989021b7c01c86490e76237446d88d50fe6217443b910f1cce312429b89e1120a39d4a9a8c81077e2c3499b8b62878f132c6eb86751012177406783d3078e1b7c95e88d5221e23743f9864900fa47dc73a9535030633d410284f309e22be455f97370a6e278401a43c797c200341e343d380fa316c5ff86e90716192439d92b711ba060c3f9820507a512ce3568c6680730e2c01c448197fe322c40384e50b6d06360c684b286bf19b4240418d80ce0d7c0c685dd04be19b4471962528ba30d20c6c35f031917762658dd70cea15a43b9897704c6416a234c60308d1171e36f871a8b6f4814ba5403997e2097c01c44b389664e9c25ac6fd0e0a2e92259c6e90dbe2e6221ec7050aea139443c435f8e0a578201cc4e5031600e41af4067abe6019a0cdc5dd0336395a13fc00d181d078e0c583c3071a00e4864914f06b9062637e8c6280cf062403381e3178e2e9c5c689671761078e033818903c631ec7628c3283c7078c0c592150f0e306421f83c504fd078e90a8c65183e1c147558c890e0a25b4477879111d223ac45087f307220b740f1804f0c9e10f43cd85c7161607cc16383a7034e09da21ec5e90bfe10f20f1cc7f03c632143889729188d10f6a3a8c8480cf0624033843d17662ea45c78ee3178910f621e84b50cda344c5cb8b8a887b2e7c5c28493175d019e356806688071adc35886b906c21552033c4b30312322c61086df07161b045f884d31412019c9bc8c4880cf308436f838b0d822fc412f8c6711ba236c46a924f0ffe2284449910f208e36f4a9a8187030a0b6c5b1804f00ce3204a2383d5190e100c1f2947520b217a4b2b406797e2194c33786df0e0227ac4f3864303c61bd4643843d0e2249b43be85e9105645342db80670e3512ce25988c1275a305c36f825f072227c2259c1890bc63bac25945e3983a304438095e0896b23045c144b391c630d21e0c70525ee2f3210fc3cb08ca217c48241898312087c5e38ba7171a1c142bc88c911d623a4927885d11262f0c1e08b7d1caa2b245cd84dd0a6e4534b2290cd0bd22084b048b2a8783219c92486cd17365ca45d68436843f0624396821f18f630cc50c8a1d04be0e2c3378c9f0e0212cc6008c5d09ba14dc25a804f0a2a325c2f1881710be21a4823976b0bae24140c3818505b6) (ReplayFast.packedGroup 6 0x1e2c9a444b398222b8c3828a1082730674a43910b2d022654060858b027220f2178c19d290e5a044ca82f10b1652cc41e4361833a2652094c26502525b4c5b08c8d183e31948bb88e9112632241a39645188d04a6094948709662824a43836089eb239c3c5939b26922d7a25ad1772de2318a259c129290e3084240cb3d18221c1437593a682530f24504812907920d82221d2e908f90d861b0917711ce0db4af6436196a2318c375960282530f246088b3d179a4e2446d885d0252307215dc00d17c109ce5b786e5057631740a0c5371ba504a62e48c04824304a433d803984e600e4094812102820d82201c6512e410d86328840284e71dec01c41418cbe05045d48ba5096a1dec9bb8b25040b5b04474925b0303224c58c41418ef64ddc0a0820503022f145968945173906060cb865f26ee12d4419872f0996496c1b086750aea26fc56b90b71d5e060422e9098830306045b94205964e2e4c4a28bae833700345ce418196f62c8429b838f04e64fd2090c1290cf604a401c819b03021decba682c3040a30fc63c844302422c0c1ee8bea88871b8c9bb836316b508163bd86512e9a065c92d825105a21dec03e872f040a0d862b78dfa840b4ddc0cd854f06c20814380861b2dae2cda1f1c00d187d0f7612d90030fde21dc88790f486c34ddc1b0819a878f235c73a4181807204a40cd83c70ca21decba6925b04a2065c9d682d10ef64ddc0c0818b16ae0e3416a812b2dae53944b48be6878f00e4094819b0ca21decba6925b04a2065cb1282d126ee4eb40438b4682435dd41bf917480cf10e4033812086c34f9c0c58b4f17c2316c61f82d51cce1394380836083370f741e3844318ce1dec328974d24b609441f193770335110e1e383dd0ca21decba6925b04a20f8c3bd865124b617a49bb8dff0e0a0e344008b5f0dc614dc38d825f0cda1d8c46143dd878e31241ee84418ca21dec201d74d24b609441f1c19705a10f7613796250ef6021c23c43c78ad60f163f886c505010f06aa78f8485b3446c64041e1a9be478c0364197997a13320a0c56b0fe2234c3628016826b4cfc09a8d1e825300e43868129007205045c78ba9173a1dec0cb8bb30ae649dc43d885d10ce2f142eb8905086e04ac1df83e5165a1cc40279775142e2dfc9808bba832f2e742b5960d2e62158c14092f307ba2dfc0cb804f177604ec4688b2c828304a401c81e1078205045c18ba505af15dc13dd69b0f1e23b435341b38de64e0c43a4141807204a40f083c112ce15d4394895f12ba2e2c3bd86e30a6e0f142b7977525e62c8c3fc812b013e374c2eb827b0886110442c886305ae0b643c088530fae1f0427081b302b605021e2c6510aea137c5b896ad249a2e1c240887a878307845c88967170107860f08b91173e1dec2b5960d2e62158c14092f307ba2dd40cb804f174204ec4688b2483c30f0425a872f0af20f1c26e86510ef60f142b7973122ea4bcc5178baf0ff22eac29b82c90e6219c40f043c589ba15e41e28baf16ee1b8c29b917711d2217444984fd0e360efc1e585e9259a2eaa1e3cb93078b1dec2b590be87832e045c2877b0ad658342b1973105024bcc1ee819716e2013c5c3813b11a22c8a094c0390e1a04a216ed43f1ce904a60948038850319443bd875483372d8c64582d503350616335818484f714dc9108cff2762389a0cdc347119e24fa0c3c34726d906160c5843f0aee066a094c3c704be04a40c2877b04f615bc96581870716372c1e08b62830f306c0c38c2084f71dec0c282dd05025b5c1e0827b2ed10f0609586f12c9256b216ec40317a5061e6188b450e02186a0c2cc0f187e312442488812402178a094c1290ade1dec2698e1f25964bcc1bf87f9052a187435286712cbe10a430580750b2904a61e3877b0722097c0c281871b9604a45f18c632c8e5b9c5a8864d26ee2bea094c12905b909ee73a864d04f61fba16ec66d07221c142bc974710fe22dc47588e71026419c5af8bed26ee5c645844187830a19b41c8825f0a0a0f0443f84b32c8e1d8c59e87ef26ee39d457141858722097c27a818517aa30d421a818b0aee0f1488f418587221c142bc887f116e2f5c72a847882531b8c37e839109ba0b742bc85372e8e061c0c288e911ce217443388b90bae429421b84e12ee60b6c09483e315a9141660896cd179513d61c88c0510fe300a259cc1d18165b345e743c792d60f1c12f856b0e5a1dec469856325e6060c27a85050cde12cc1c59047102e20543f9885d0bca10d473a85152e5e31ba28ac5150bae00d4095837d16c917969798bf717d619442d0870109ba1d543a0804f166d12ce337825f0e5a2ffc2598c948a0b306c6188bd3184e411c1e5881510ba241227ac25f0e5a303c5f08c510cde12ce21a86450b42456c82343c7872215ac3bd856303060f1c2b1818309ea205c97986512e4210cc25982dd17ce4b1463544b3979e5d74611448190ba224c379894288f32d249bb8aee88073084b6b8c0e87a72bac73a8bd2878f1bf4b29428184be2f4c5f88beb0316139421f857310a908162408c788237097ca1940678d56100a01cc0670cf600e408d8ba7178e1c140338b9b09ba08142ee8d7b17862ec41f085370aea466cb604205978e0e3c5d38b9b09ba19b4382872916fa08145d882810e62168c14283e12ac22f0c29b8b892d82))) (q (ReplayFast.packedGroup 6 0x17a412882bb0c7a111449c915918020e1c147966d2c1e111c43e8c9d043a228405c41718b0204d209cc19d018e048409c8255099619d421e81710e7a235443b839312de0ba41d48d0724b649ac0c18251057610cc2aa86b3274d095626586751bae095415c85a90c0a11a41c982e9237a0ea44de8d0724d60aec2ce8195089a24e46ed82270601095673b838706c104e60ce80c7024201f409c84cb0cea0bc45b68b5b2736235443b839305d20ea4683925b24d6060c128825508660aea178c0c70cea132c090819d027201f4375934911b6235446f88e1100a224c43b87d50f220e4c17483a91a0e496c935818304a20aec21982552c7e31e44ef89db01bd0aee2559131236d09ce3838701193504e603e84cb1bae0ea44b9925b18ce322c2f487010272511c1448bf1219e110c5b141d784ae27420cec1d7018e0484139819d057227e421e8171274d0ae61d884f52d8106762658dd7033a39dc4aa838705e109ce09080c703ae01f41448273001a0e4c1748d0703060ae40b88c7916b6277c5f589db0e7a10e446d88d511be2384402889310ee1f543c880de8573139415c8b6d18c22cda15cc4e50dd627bc15d42898cea4acc751919f2a6d09ce2658dd7001a25cc62441d78242053c063418998c62d44b7c8afa82e31b7c3758b56829f132c6eb867907260ba48de83a90c0a11a468389bd032a049c34b814f070e4564a48863d289600aa0a7c4690e220ba433c85a90e6a0994873899b2c1e089c3fa829b05120cec1a181711a3104e66408c8b16c6120493f41298e2246f4b719541024e0fc41128195029e22a2093c7112dc655041fb8dd4818f57cc09381890252048409c845118f630ccbc18c330cde15cc21f84e50e5621f443d884b1142219cb4a8b1f078e0a846008c9709a6511c64e83e5018e10dc62e41af89a646f48bc86332822525430e4139824e062409c8c3318f615cc21f8273193d04e60938189027230641c781af09be30f20d7d2c90dfa31da09cc189024204e41c38e9e828304ac0a0413984ca39ea093c18902520484093804f03ae06bc21f813905722c0c33782570c9631e42a986f511ba31bc3f98d831f7631d215cc3e3035f5a54575889b18365a545758257058e192c46e88db11aa1fcc42e887704fa0f4c04f8c3109a6194c0d784330c7a0bf20d7c47f077e2414607412783121cac0948121035e12545ad8c1b087e19bc0938b030c9643a4163825711ba360c15c87f318ea31bcbad9372824f10fc37589db13be099463c939b11b6235446f88e1100a224c43b87d50f224c240934495892a2d14bc1878f11be4e6c5b644959d4212d2063c573087e0f94a3a84e90932125411980c70bf912d661883472692236c4499645181d12ce29981d30b3906be0c4843d11822cec37581af274d0ea631586551c110626094812103123a0c6469215071e0e4c8404189824206241d48e8318ce12ccb4a8b0d058e095c624939911ba1fcc9a788db11262174624804f0ca6322c8a68905128616cc64044b398422fc421a86490e4e19bcb4a8b0d1cea095c3f787f3114e237435592d2875304840c48e8309665a541d488d5218a12d2259ce83180a30443748705274d0afe8bb86a718c506260c481211d060afa240c70108850afe5b18c6718924de409588db10ba175c6454189825204841c98e8303120afc1c3838f20a10afe1329179032a2d4461a813b02560e3c79f418983123a0c8bb88e70f160afc9bc8b48857f14148bb418983120e1ca2784b283130994b698480825304840948189057e114475843c7878e4932228c54f242a5a5422889670cd60e3c3b388e7231a5a6c61e4515871e479a228c54f242a306457484e50cda39bc1c78257058e23ac47388ef0fe646343c883a70aa2184413e81a7834e22ba15fc189024204a415f800d2d2a09fc61f83e3af061f443c7864b11be4e6c58e42fda2f2060c12a42bf8312048409481d791825a5421e8ae1142206be37e8c16831304a409081891d620b8cb4a8e83183e319490a917711d61ffc58587050cd60e3c92888e5043a0d14644839306720cec09f8711190a26dc1f2871908a10626090812903120034b4a8c49001a521c15d82bf15f1062609081af03ae0bf47418189035e04840eb82fd1d06284457d42fda2ee239c3c5937905fa226c57743a991364e6c58442fda90e0bee44d939b27122b620ebc1d7182226744b941d78e0a3a0c5088ae2835f04a409cd695024104a60908129035e04e475883870a9e485417d8b5903ae2d0a17dc54f242a0e1c17d81d716025be463b42fb870e3a7c60c41d789ca45dc21f88e7231a47342ab41af824204e4758812904ca153c90a81d716b206bc5a141d78252153c90a81d705f619ac1329179030630f4b4d887b11021e3c40287d711da2ef43b386b514090bee21f826509ca39fc8bb41d782523064617834704ca45e40c1853d1186591460641af89ca45dc21f8e7e827304840948139001a2d3c9a488d510ee09fcbc183e2824f5a8406fc3470aaa1acc35d847d219a0bec17e841b0472049c2df81d7035e037c1d44139824204a446081391676344c5a04139824204a446086eb2692139c46a90c52de2305a094c129070e04e428a8b0b16c23234b7c8c888a2b04e450484b30cd6145455d8b510c961c142bc8da32631145625a850591ce) (q (ReplayFast.packedGroup 6 0xaa17ec3bd057d0bee389827a85ef3ecc6d2847e85e3055401d42d98e260b6216ec8732dd6104c84642d9811a028415fd1c5129205440d142bba96e354a15cc149107a0a26050838284f705549eb916c84e712443bf427182aa510212bcebf055e3dfa10fcf8b1e6a06a474241f7a45a1b6c024894703d234f20d3c4170b7d052609e813b276205220c4c4170a89061e7c78f3903523a2a0a5c0f305ee11aa0a0c1a91e6d04ae9cb8120824f3cc47c481a91d0102e605c8f90818f3c8473c81a91f0102e66778f3a807757cc05c8273007645d401c80df024e57ac88c80c70282069a063c273007645d488c803901be049caf5812b0ca21d5c3639785018e052c59d8b3316ae2d1c33585770571052e4b3857516822cbc59c9301167d031e0638e8c825709cc01d9175223200e406f81272bd619443ab86c72f0a061c0a5812b1d1a062405585771795062674680ab17962f5413d8be682572f8c095828882971c140c489670aea13940a5835905f50626382828905ba0e6c33585790b924d843b04187830e06220d9c3470dfa37ba0d8c38f0a2a431c9fa41af8e0e1fb20a5cc231816446c5e741298e0251d44328720818f2cd40558aba818304a4586403b818e09cc06092f30242095caf5814b007606c410f81f70aee5a6c3c788ed035e259c35381b283ef07dc60b936f1675087e0d882fb12ce30ecb7c8b4683634bcc0d7818783620bc201dd2f301be06bc0c4828900762f8c5a8812ba236317a01dc12b166a2d7c5ae80ab0f1a087c138803a825704ac0c38c7d22362fb2144cb492df231120c4cabb16122b8c5778afb0de21bf429b83470af24d1c15f414b8242031c12b827301824bcc06f95eb029606bc0a0c14103120cecbb78361051106265818af9163a2b7401a85732601052e0d781a68283309c5a28bd315d6446c60740c1818e048413980df04ae57ac2b787530ea2030416c81410e5219ac0c4843f0aee06c44b381b30d4e239c8c692292d361adc0a58bd4836715dc5f382fd187506c62bb866b12ce0aea0c4c1b103660624382839b0a6e45dc47588e9108621744498943219a2cd45ae843513750e6e2bc87051caa2fb20d9cc3517ae15e40558eae83632aec5848aef128a2bea0a0c2d903661cac21f814106765dbc1b08b5b17d60a2409580ab03620e4c0c185a52c6219bc0a580270276328a1b0d7830ae621ec42e83610bae04ac1e38b3686c30f1c5ff433b9bda2f8461f93cd078d050621f93e716062be458e8abf0ae605020d9d3e7161a322c5b18c6717e231240d3853702560d1c9e684350156193427f885f10c6210c4058463077e06ca16cc2d905ba0bc417d833b182e2f2c59d80ab02560d1c740949f1cc10cee26f87050aea0cec5978bcf06b304ac1ac85d6867715d417ec4df078d0bee59c96f918150bc65668ae715be2ae457084390dca14dc09585751ba50b7659e8c051822251460e42d998622d1460d8c0f0256175c42f87f307a50aee57f8ad115da0ae637e918285132b945ad41af89a61fe40d790a3197a165213ec3892591030606080c32bb232ecb7e8023004201cc03886a50ce258c430542738ef6031a12bc0c702422a94093c121018e049c22041f78aea42fa0f0c343067a349449541a7961a2d8c5f882d9189106761cd9028832f132c32886752e9a053e8da869c8297193412b82dc824f1dec1bd91f9271615740dc819703c1045ea6f969281bf15ac50140c7813e19ec063409f818e048405c804f013e0e4c4b19329252e037c0528127029619b408b838f058e053c0ce8be917f215d441181a71d21067612b80ab0c9a10e473a8cb9287d053e1c78bef190a39d4b7a91a282974a5c58f8c8d193a300421c864d0b46095c33482dc82730e3c9fa914924a1049e0528675099611143298d7b1d463f2428783f707e20f6c81d86010575045e5858b0111622b6a04fc0b9013e0484063896f01be0a244fc839326525b04473878b05f5037e1c99329014a132c4b18117288e049a052c6752a6e4acc6fa409f8242031c05c83932652258c4b7809f01be04e409382890c960b1c12b873f11ba236c92787f31142224c73a934f04fa02949b98bff17f62fdc13986690bd64b9c0fb92f10ba645341a58408824f132c6eb860508d226f4093413996062c7401a8af91416588c56e409f8242031c05c800d0cea132c1c9932912de1c9c0278af90c960b1c12b889b11ba1fcc4508e75269e09f40f9809f022e0a249b98bff17f609cc2d18669114a10cc25283e122c63d7c43a85eb17ed045e2658dd707261c443028469022e26f434b976100f60d440a5913e825302ac5f841278a265d5a08bc711237a25bc1c9804f0e6a049c0948351022d037e33a84cb0b4e128c32794470c12181c93582bb1f52329420040b98272031c09080b90726067463b8b590dfa0d1c06f838f1bde132c1d4903703a649ac6ed859c81bf04840638139017206745ac8c770dca1bf41c9896318ca27544ec82e91a0e060c4b7814f05122fa4b60843911d2239c4778805112646343e987912cea037a12ac38f2101067638282e90726341c0c18963099619d433688af19122d841a3838f11ca5b0458588e911de224c3c8847d14b217a416195c4817304e4063812100fa31ec50f839305d225cc6838c8d030606542728eb1099619d41d4869d0d46) (ReplayFast.packedGroup 6 0x22ac37989c284e740fc96c961e84a31b1c36286bf2916074428d811d019e118c2504187822e026401d97310ad6061c2cd85631c264cfa0c3d0e329be4ec409e8077030d01be1bf806f19f1052e35286a3084619c41ff411785e20ea416c827304f603dc01d80990b0a1624294804b022e0fbc4de825123b6496c49781b71b2e15c208bc03b04f6161408b803b029609ec2c2852904e602642838289080e10748328f3b1ece415c7c884fb162d0a262c28529009603dc0ed89bd195a09446d6846a84f709ec01d8273051200ec04c850700da03cc19bc06d20d23cec7dc8cf91ece22d48f185db2b7a1f1422c905720be20ec20880e5098109ee13d803a84e700ec144803b02aa09ca16cc09920d109ce04c906904e600ec04c85070b0a162416c94e71c5a02e40db9033201a3d9c8328f3b20be34cc11d8101082e057216cc585022e1614294804b0b120774228857108b20bec1c481bf20d63b7482f8491066d0afe6c88fb0857307240458440854b5554944940684f7089c9d892e484e702641d492a0848f56f4036415d82ba2232121cfc71e2e3f147638f5916220f9a113c6c50da61b3436a8f8283ef367c0d3d0151fd60ad476941778ade5cfa063c61d09a619c406380f58c56498a063c6a50caa36ecaba82a4813302640638d9d0076026406381551bb61a4434281630132031c07a803a82c71c4c21b95fd0a561b4c36a844c81eb093c0aa86910d2e39340e593b923de34940bb871327e6454402285290a5653ac36986d50675031e01d80c701ea164408bc1b905f503d606380990d221a1401d80f502aa1c4c0508d8902c6045c1f583832b6a1d1c1b084eb2c1a27944d8416380760284389815501ea031c04c80f32b82478c04682cd2e0a068c8e284ef07ea14c42a589a081eb00ec0aa8583018e02643488685007610dc38980a11b1257f445e86d31301031e04c86910d3600ec06380f501ee16440aa87130142362417d85290a5606fc36c922d0486509c0b1877b03b60f8c1c18c3913e612140f495ca82c7026407b82430b2200ec0aa87130a561b4c294804b03a61a4434d86850ac259ac22c89bd080e3edc76d905d04e63e3207ac0c700761c4c24a803b0e26450c07a81490a31031e2c580990d221a1401d814b01420d040aa8d890e26031c36985830a55031e07980c6829700ec3898148818f052cb35409980760ae4389809909d657f48a990ef2412450cb0689e508420ffc22a89af0c0a261c11391511175026601d871302aa026406381630b2205ec29586d92d0e46b20b1c03b0132031c389859104f5031e04c803b0e2605540df80c728fa16449f9947d0b26349416c40c78076028415f803b013207dc0df81b90e26055415c8507029216442c981db03ba031c294844302c60f8c0d38079048e0b66ae794ea834f30e40d341f7837e05540fb947d0b224fcc45e85290b2613b469295cf07fd07de05081f7057f1dec1c141f781e206fc38981550b22164c45e8529086e1b4c36c86d509da48b40fb83e30042134411495cf00f20ffa04cc03b0142055416c80992c7a072c1de806b05fa17b40bf968681330b6401d80a10e26055415c8481238a071415f811707d60dfc1c183610caa1d1c4198019003e02649f48d2504ae266c4a694ea857f0284035871302aa5acc046801b09de0afc298915108424fa430283ff2566478a240c03b0e260ae42408495829221b2240c03b02aa072402282d9057203d4138955501d214640bb8e1a85b300ec050871302aa0b640e5806b13b90b6601d80a10e260ae416c83eb06fe0e0c32a874701ea05244368cc7238a07141b0825701320a947118d4681eb02841c1837f10660fac389828d01ea11fc046836088ff055413881c92b5e033418144698bbe134216cc2b905b103d6328872f01e90f1e3e1804c80df04f409d806f2ae50b667da8ccb206103d634180f514190ae601d82b90ef6087a12bc5a90ce2113210fc8950ae1061e27585290a561c3c4634163843e061c0638e3102c60b6412b81a91c96398c24887ac85b33c7475982af1e410ae601d815505b21a541e3850f057219f4329803b2bf6160c21b88bd0da611321e3c03b02aa0ae401d85832bf60f1a15cc03b0ef6162c2348713057111a62c1858b0076194c0aa8713117a09c40e4852902921b4c36a8c2d06760292231c26308810b662c582d8888f45bc1ed42d988d200ec23195fb09a6160c16c844708fe14ba16cc04905b1118e01d84d32f1619c40aa846288ff36fc329846d2b36451a234c03b02aa11a21a0ce5d068111a62c3858b08d111ae38994ea88d300ec6d68dbf08c657ec2c185290096451c16c844688c7194c6df803b0392501c17b85830a51114686a86171c5d110e06c80e71db1058e0b18442889b1c4c0508980888f194c710847e88870574783429f851a0a7c31f44418056251c7df41a7a062402411d87931e6e402476d906120ba00bc0b280e7007a069a1fac5290096252219dc3f5019e1284131833a886f1afc362852a8803036c1fbc49127d5050674481411f190fc68568f4b09f642221f1c04b07e608944de43d3997e106485d43c78a52012c16c43a9851200ea1cdc417081642821b3c51f24cd0d863a3836706fd0d6662c848b09223bb217ed63d02aa1c4c17e42f7a28e0bdc23f807325390cee4a3894b19ca))))) (q (q (q (ReplayFast.packedGroup 6 0x16a42d583331636314c2d485a7001e0a7c00194d52a860bcc03991e308b2058c26088510f6e1f0c0a18d21026233aa03cd513226e0792020c04100b7143c36189510ae1010602d8957008233b46aa4041a80208640cc81c70392501c22c86d50d9614ac12881a1057e0a7c00180330c5a1b5c36885a90b561b0c24392c706664aac03c91970082090c3c484bb117e1efc6ad8d1d1c3235146c541c78daa1b2c36b86c3102209ca02dc6370dae016c6049795052a0e1c66b831706520c7a02dc59d0d961b5436b86c306620cdc08a88110ae2116436b81150c5a18dc3128d3b06ea1a843bc8229053606840e386d70d861b543658811057e0a5c14f80030066340c7bb830919aa149c02d82b910ae350c2608cda866f0cc436586d7062e33c419e4331857e0a5c2ce829f00060efc365862d0daa18942d485ab06620454295833708b21a843bc94d506660bcc67181630982215c3f0809f03b10cde31691e32c3e01cc03886932b890cc631686350b4e18942d483170d420c8eaa184230652129465b43178dae1b5408e816d03910c0e12793ee85e318b431286a285bb000c6b785b31bc508662d385ad05360c4410c42d9800635947128d7f1a1235246e6823709ee54aa166c9fb1a3507b600183bf0d961b5436885a70d86092c18281ec857f02cc6ad80e71a9d07966b781e51b0d06860d0846f046a35b2128cd2704a10ae66b08db31b910a7e00184110826386214bd5072a1909ee90c8764826313ec09841a188de366a0cfc6350b5a16ac0d0819e84e727244198570848735a4020824284a335740af8d0c8487003c00183bf24ba00cc25d8e191a8a0b72020c041007e3442114c6d70b4e16b42dd8da882c7000c68e8e0d1c32058c67d42278742371a112cd41198a06a468042178036018409b42138ca2514a0e7d13f14020ce43889660830f0194031869282ef0e3c1c58b7e82e301e41684163a83e1ef425641578d021a320a4c00300f6465c0ab8cd508120f4470a4135a69a357a093c40b07d2046641284be822f1a1414b409da2de4b34109802907ad0266338860a80d71c4c19f403b80d602740bd80990076554469293e923de0554389892b1b5a1a942c784cb29d5027608b8099013a04d4035803b013204649f4815502ee049a0a2c6fd27961c7a08bc1190e5e01ac04e817f007615242b5856f27d20d4c0aa80a100c6049c08b87530ea20dfc419894d0c66098c133844d128e0c940e541178076026403581170139049eaaa8ce6823300ec03580a10706027404c811782aa4fa428393b1066d027604e806b013200ec69281550e260284294852b044e167408b849d29d64fe40498095012e20f44f48382822f026401d806b0e2605542958227086e349404e81c9039e045c2cc95fd0ae21c4c0aa806d15261d4ca75867102c5045e97f892700d9027601d809d011b023405cc1550e260284afe80b8813b027401d81550e2609c417681c90a5214ac0b680452a6e55543698661067502e68e283f4813b00ec871822725c901be32f974d0996496c94382cd2886267c49485490a5101ae08b809900760284035806f03720bec8b685850d8e005c3ac406f80d607740ed803b0e2605540a48099022e0284397806f090e05140938187013a15242c785851bae2fd49798a2f20d2109c4de837f002e1d3c10b822b0d8e094428d922d037e196c6568118813b00ec04c81170e2605540a4806b00de051417680a10a5e0bec295804b07de02e40df89bd06fe02746ac8440828b121c38981550e5e09ec32f8833028a15242c785851bae4bcc83490430eaa26f4146829b052a1b1c28d822b094248b4a4d865b097a061c85a811982e204620c3ccf318d105c620c84112135051613d88330cbe07740aa843725fe53b41814119862e34cc925406f80d607740ed803b0e26055404c8117014201bc2a4858f0b0a4bcc83480170d8e146c916865b195a1a92037c09900761c4c0aa814900de37c4093806b022e141c21b852905f614ac97f81bf0db213b4ab0922d042e0f8cae883ff259a101c20f832317ea05140b881191952036c7284171995631a20a2c237047e3f9a08cc31723be492c3e28491028a3af2037c03b0e2605540358099022e0284037858f0b0a4bcc834837f002e0a54363851b245a196c352406f8e26055421b85290a564bfc27693a50cbe4e04a768295029501ae01d871302aa052404c811701421cbc283818700de01ac4ee81c5044a4b6c5499369023201b499f817106fe1d4467e8d5119220ae208cc0a1238a1c4cb5994b323c6384c08c807112c208a49164225813201bc01d871302aa061c050806b13ba07140a48c83022e1cbc283822500da4cfc1bf87530ade1d44419898104e605c49b48cfd19220a2412182b906cd090e6488cfd04862c446988d8d028a5024ac742738e2605542ce85290a56107c1ff86d90bc248b2112c03b030e028403791c500d61c4c0aa8099022e1cbc04682732d660fd4419811909de15242a5922d0a620ffc2f082252a9a03cc05d8457053e4a8215cc28904de0afc0368c83038a0cc418b82b9051e39141d08d04857334bc60387248513363c7e0406f80760264050871302aa045c39781c9008a0a24138806f2aaa20cc0a482ed19b20ae4238826308fd0a2604c803b02921dc213dd563274a008c97f856f0cba) (q (ReplayFast.packedGroup 6 0x2e413f843f014222f426d85550316066a05cc03b256636d406782e70e2602e445e894b23723c8c0f781ff06310476093811d0ae25584098811d027a15c40b1812f2ac20efc142813515322acc5468a7f136a241209ac13502d223a4473885d0f161d0c532890514d905a6053816914a629d433591fc82d345dc0b48a7d10ba236c9cd4169920a45dc53e416392e615c20a8c883097d052631586330d3904f608e80b30ae255848e58477024102ce059857080cf062c033413b8dbe142203bc13b027a009c03b41318e2651a203bc07707ad047608e81278ef2167208ec11d0ae2049c0978729014e05245468a6f15322acc26e8537026229fc2bc91771c56424447482f520c60f2c524897315524cdc1c241318a6e1b8c26e828507c219b41c796c1028a23a41a3885d10ce04c42eb4149826a052409c8a6d14ca124c530414980021ba405381390cda0e3ca8d89c7144a46fc5264139814e263209ac0a714c60d7c54541319bba145a097c07f0b39049e04f811d843e167208dd39b26f24e245ee4115830a30ba086c6ff069217cc38e40d5801a316a059d5fd013d029e37e85fa80ff0034547407d8cda046a03cc66d0271015e25883d280a3035403f4041850607aa01ec9310601003e20683ec801715cc58740038dda29e2000c00f00060efc0008e3b001600f42698cc28017002c2c88040807b000c005800f007a331402b8051001e002ca738003077e169c6ef81990622531458a8bf280af003c714800b0006340427d807900a311743d58e1c8003003c00183bf00a2015c661800080a3002c2c8858f085e37aa000c00b001e000c7148413007a331402b8e1d08ba03842608851109e20bc91780510002557c6808081294e3502028c00f007a000c7148413001600cc028941929ce043469195d31bbe06641888dc7046e35e2028c00f1c52000c680822509f6059402840578a5a002a028c00f0d8616a42d382810b562f6c5ec8bdd17be1b84321873b11ba228402883e1066622cc8e8807c80a3003c714800b000638441d68831036a345a01ec00f2aaa337c01e8e290016334c6808165000613ecb8a8d41274a104c0e980330d96377c65d829b1b5e01446bc96d1046a01f42a38d750dfa0be46f7400b801e1b0c140805700161634020400b801e000c1df8cc300ae16a42d58d5f1c3a02cc05381150842002c1ff8d23090e340c0ad811d03b255546b5954f02690476001841101661f7c41d84be822b003c71b8e3b0006387431686251c220eb424586a1024e17444fd8d92814f003c2d385a9014e10bc6d79543044d01e62d385a929b9016e5ec846117b5015e020877900fa003c0018033077e18d436a8d5f1c5202cc209816900ae1a54265869b0abe38dc71d82212b4e36bc69f92151c223c041cf823d2736010c6ef879711aa07b445190c5162a468c2fc4057801e165a020ce3d001f01042c28041001e162c40d81870096012402385a900ad010600781870096012402386cb0daa16a44f280410b02161c02bcb1b06690106316800f008a18d402584af0daa1b2c4f28187008e169c2d480410b062c6c4e989cb139a26742f584a88083003c36a86cb13ca0184032854d0b3900467548342801f003c2c38de50082015c0084041801e161c31280410b02004434c925b2b4e08842c4805b0576000c1df85a9085a08b470b405b801e161c31286c300821d5c00886990c5a51dc36586d50dae56f47f040418022003c2c386990c4a496c2c095a70c5a1b2c3b5805b0ad601e4a61804080f3003c008805b1066135c07d824f00f60d444b7837e80b70044604800f0b0e1a64316947709ae18d436a86d70ae2159c0cf83831b8a0d4418f40419a7e390a008c00f0b0e1624154400f801e160c31686250022029c34e40118c5a1894a06400f8c4a1b0c007856f0082162c3ab82f10022015e18185d880231894361875710664e9431686cb0ed6000c1df86d50b5216ac02b81b5002206dc13a852b0072340c5318405045a3de202bc62d0d961dac03e8833274a18dc36b805700b626cc13a837514c629441c685ee80b74e9431b86d7136606ec1ba893b02a2048202bc62d0d9618943618833274a1b5436b86d1127a03ac0a782f08083003c3bd859c801f016c020800f0b163792020c00f0b1618dc03c8041022a015c0de8cd680f303c42c581750f66015e14a82f080830104bca82f080831b54365852b0c5a1dac14f80030dae16a42d5811d02da340c2028b1b008207f466e8cd1199e027c08084fb025d010600183bf085a300a007c05b001e50042ce800f12ae010402b80791b1203cc2d685a90d2e1b54365852b00060efc31b86d70b565c94218840521ba340c1a181ff2aa901e6020800f12ae015c31b8625054652c46294057aa6e0722007c0410dae169c2d6800f022a34d402b80790d2e4f1c1908ea92a260b74521407998a618b431286a1022a18b431a85a70b520c8a02bc6d7022a34d42d385ad05e24f1c190882d04c2108c16694d505b1003e14b8041053e18dc2d386250b5216b40078317054e03fc6f28131278e14d4ae0845904de01e436b85a70b5a4f1c19080f30b521a5c36a86cb0a56003c14f8003006618b431a86370da21b0c1278d252556129458d90dd280e015c0a4888d1a4213ec675413180820c5c15380ff15ea1b54365852b052e) (ReplayFast.packedGroup 6 0xd1401c429786f200ea149c83b0f9d09f61498be90ef609f41498be928f600ec53242938e6e57cc04f8a64850702742cb427f8f164e6a13ec12114c909e6a1a856f09a6187437987f92cbe1a94338956f0852008c3058071224909d6338925508761a7a0f6c6510e5e50d48ba856f0c3a1bcc0f687f8807300ec01c82e1063102ce3a58583016509ce372826d868e0512130c0a715361c0455a425184ce37f2098c577210104be11c8fde825319d4657400b95462a045588a9b07ca002a08ac655025d02e620d85c0813b02e43868001813a02e42b7856b0ef62a4c0008aa314ce2a1453b866b022a295454f86fd2c8e0e34520917126ee23ac51686152e310456394877b152629dc5428aa50142290454884dd0e0a2a7c29b8e3305ea5a3a04ec0b90e1a098405c856f0ad61cbc04e877b0ca22a4c08a859d09ae22f40aa87130d8a094208ac129022a1dec549813104da29b416b8a6084db029c3bd826d09be2a4c8a5878f11da394c4b88a7c8263294c4b38a4e822b1dec5498a8b14e61bf408a88bd0262136c13e41298ef62a4c3958a5f14e22a3c5408ab5025222f40aa859d0d8a13b429484b1084a569412f866f142e2aac2d0864509a904a63718a811536350c38093010a6e2aac908800b0de60efc1f28a171561027613080b90ade02743a5807f014246ec05381830cda22bcb608a651ec22a0a04ec261017215bc55280a1072647e404e826d014e04a45318a3914da299426f8347177e5c8a094c0a1014e04a48a5878f11da2322094caa5145228f4b7c8a8a813b02841c991f90ade2a942b58a71151e292c54d976f146a2ad429b90650ea2027455581fb000502765258ab5068e2a3c29b86f10ca2410469293e92a4602742f485ff156204a40cb8a8084db2a4c2414261817200ec000877704c24744090426186f21db212bc77b26ed094629494eb0ce2095c0e4826127f1000601d804f017215ac397825100721dec32893770b3a136426b84cb02aa1c4c29494eb0ce2095c30281c905a24fe404b869f012a0002130c097012a0472128c03b154a02e2123c6f30e221e62121c24719f104e6584937716bd02e605c858723ae02ca062c0932b6d02ce05c8587018a04e40598aa1156e2a341288a7f156657f41218a9884a3132c05c40b38172134c0594139817204e4269979a827302e426984cb0b0e027c128826104da15e45328139150509b6539813914c1098613090bd04da04e429b8a6484db183c5394261952e29b4545867714f909463938a9b151e2ad453887010a6e137450587431c662aac46d864f10ba224c17a8943009e292a121c5370af242f2000c0010cfd055e0008156822f000408b423580021132116c00106cd024600080908453000414c422780023762112c0011bed08860008e0e843f0004b354219800226020ffc0010525063e000818e83fb000448741f580020fe20f7c00104f107b6000856083d700042ad41e58002266a0e3c001233d068600092ae833f0004187419b800256ba047c001011d061e000849e830b00049e7416d80020c320b4c0010941058e000832482a7000434341358002148a099c001284504460008110825f0004898411d800218fa062c0b909a6153c2b840b9823a15a405c80c515422a14097875f001a1672097c569150a2a8c0978a55071a4de446a90c523462a740998a770cd6097c3b14133a6be1fa4548412fa6f2235486296c10e0a028454841278142350a062c127017204740978ab7151a04cc52e838d018a29fc2bb9277221a471a062cab7071a097c3368ab30dfa19d49598d7b2d8203141f088eb11d21ffc4508893057a0b0cbc585e9229a174c54c935d155d04ce5468ab715661bf409982d714fd04ce00086752566467c0628a330cda0e3c4fe96c0825f02e408e8569025e054c0b18185026615dc5278a7d0dfa05b2099c16909be04cc3358134830b457c9598d7b018a0f840c2935d030e1bf43818aac830f1ba40c3816d0e61061e332838f2d821ce49ed88eb0c2617a43ff95e91b7d06160538a5302db19b45da4135826a216a0b1c11d017204bc0a9856902c602840b4c0a71a864c8a0b1c00122be1ba4222867522e6028433680a714560e3ca8d415382a6294433689c70dfa2a2a0a9c1530e0a13942ba84e7177e1bac37388d5147a2a1c44d84c7145104be05c812e82a70284541413394fa4cb4540411594e6259c54140cf898e310205cc0b9023a15a4a388121073204c205cc11d0ad2027c05c8133019e311c64486e30dfa00ec2ce865301422ec41c6815502620b84294866d2d82097c5e088eb11d2060c3ff889303920314160821d06320d140ff871d04e20bdc2f493f2819f04cc05c809f023a15a42ce80a1019e04540a996f0822b04545e140cfa56636d4067415391ce463440981630316054a0b1cb9b2d362e320a9c38d06b904ce05c811d0ad204cc1cb80d52c0631144718bae827b054c1fa4133813e02e409980a11d9223040f18b8a8267027c08e85690b3a36d49598133019f00ec06782e70e2604c445e8155129607fc1368f22826700046bd83ef1b6a19d432984450e6a467c31f9623014a09a413581f50076133c173802b009e06544bc813316d2125c03d4135871204c617e91b881ab028404f40b981723ac42ce40b9813e04742b4859d141203549cd88d510ee))) (q (ReplayFast.packedGroup 6 0x7612190688037160483440198032006caf9805f0e6e007402580470b22011200cc01b2be6017c39b801d0096011c00c858f008b14a404f40198092006caf9805f0e6e00740258019008a011c588809f0372141c114821720d2353405e879e809357cc02f8737003a012c0248473013d006e14f95f300be1cdc00e809f003a00ec00d8019014207d40d1405f80be018c00e804b003600640228047024207248a981a280bf018c02f801d00960114090927523a201844d1406380be012c02281a924ea268ca388061803a012c0228047013e14a42c785911621017e02f856b003a00ec027828080bf007401d804f0502017c030806303c201941658229053f011c02281c88453007402580470255078600e8aa5007506a61c9963c817f191414f401d8452247c3bd8229123e017c16e81a903722b0c48681e125e624440258019003a011402380651206085c1ed86ed055212c416680bf11fa10e41e583d9212a3dac7a18e971dce103c84242cd89a60aa616e8229123e06a40dc8ac3121a07840258045094e0b0447f41e185ba08a448f804b003a011402380650b1216142b784a71206085c29483d711fe241c2b982a8835308a448f806100be006c0d480192916068c2b5804705021afc363804f03c106a64b1890d00be0b344928229123e012c0228063071e1dec93a91f911fe23cc168857703510b361149169123d08a616e81d30096011493a88ff2be60b4c489822911f20e4c0508963120e350c16c890c845357cc49287030cd60124166838d11e611848b8891111ce23bc333879111ee0e943cd82e1068a17a418c822885bb57cc4928045008e0724b1e818305a60e4c48988f90e062f0216cc91707ca10fc970890285a7012c024867127bd0b36335868a85830d6465841cb926a072a15fc4df0e810476330826302390a963398772853f137c21c9302851b00ec52341c188ea334a0d4c2c72025069e33881a58ef607b209fc2c7000904d610e80788223190ca9840e9826a46aa034c30b292d001681380051ec6044481185850b02500480f8f2701d2312c0e080691da503a609f8111204616147d680051ec6500479381610b02407c072902903b21f643ef8837107603a42a485212036122cac7958d2a920eac80c413f8a0e03a608890230b0a160480f80051ec6500479380691da607046258fad01ca05840ec87df1076069404580e9027e121ca0341a5800a3d8c08890230b0a160480f94011e4e01a476981c118963eb4072816103b21f6c91781732ada0b4a09fd5552ad21164aa9901880d33eb4814813f00d23e120adc121013e5c6c01d4069800a3d8c0e181a700d104fe0b081a50e9904460028f63008e14cc04e81b51f0a00147b180470a6602742c4901f082e40a40dd8ed31a6602be248800f810a0324004c7b110ae12fa002c13f0012409c002901f0b02003c04e8045053e06a2007c009204e001480f8581204640a4286809d053e241a002c005001e00248138217013900160028ed3001e00247d6954f02f240a47c2849116a6141c28885252035001600780091f5a03948138045015e54dcaaa80e9013a4ec423a954f02f25a1480c90291f0a00140908cb50a8208ac4d0901a800b002481380af001e555423a90190066011404e93b1009e36e4a93811101fe05e40748fad02b6141c2a4851f0286553480d87c504560012057c045001e00248138e7d015e0a3472d40af808a003c0048fad01ca12c40ad81d90fb648bc152955f015e406422c9561203640a42ce854107810a96004902701023e14146d54f0139003e0048fad01ca056c793800f1a1e05a660981d8801f3c9c0048fad01ca003c811923f001240a47d68f8502d2141c288901b051a071480a839d200205fc292428d801240a47c28fad01ca056c7698491051a38140ec428d801205a4283813f035340346e0812082d300248148fad01ca056c09f8db9116a1f143e487bf107620743ec81d9201a06a480d81691da612442bf857b071e153c80a93d306ca00ec090804f045905a6a9b955501d2198414681c502d258820d4cba3057e5522007c00909625d02004c2c1203e00247c28107204e161481490230a1a105ca6b804d0f821f1491787cd0f5e003c7939791035239f4ab584750116558465041a9820e2f9404081a92a0206441c0826f06aa0bcc1bf900c801f409c2c29023205214340048f85020e01343e287af0582407c0ba8217054a39f45f2800f01d60fdc769400f882e057c01f850d009a1efca09822b0f8a20ec50384c108ba406461c87fd203640ac24585f3001d0a968138585204600247c2810720521434160901f2832007c02687c51076559422c95c9054a3b4a15fced308b25552004c009204d06160c296b28013529c793800920320b0480f85852052408c2868417036e3b4c6998709116a406c3e2956110761164ae44009877e529c00497910b0a409a004c1b70582407c16682bf08223b4c69984b910a2213441787a9079a002406442cd836e3b4c2489028857f116422e82be8583162481342bfae2a39f20d3c329065a07040d342bd84a624a215dc64b12290ae626c94ae845326dc483408f8ca6111433a9289011e08a4a4a42a980263adc27d8ef6825700ec2c585850a520484095939f013d0a9e04e859885471bec1a583a4853f011c94a4299843a) (q (ReplayFast.packedGroup 6 0x16bc3f18915150102063bd803b005a292c55a83470b5e15740f681a7146a09e424481fb04363ea48f786811fb500c60008596805b07cc01680310076297a018c081079610e40c8827504ca02b443e887b0f1e217446f80830bce00c455b40ad83220994082808080630dec32f966e805b00b413a81030b6602fc42c803117c229c4041c4df160900c605f8859107e00b408185b304ea07e42d8803105aa064413786ef087207cc26f9391160a059427e845f01c2106c4918795245e540405680832bcd02fe0f9827505aa1bbc2d0872b09be209c0168103022221dcb55914b087216c42f4825f114e173c558818915364df4540848f156a1c5405f41898a0e0982088d10f10ee2f8453887830c3e5b92081c2590c3e0a6443b810317c25b9453841038532096430f861304ea0b540c8826f005a1bbc0f988770b421cac26f83cb11ea4e5447d8b792d56209c08888970a161c54422886108be0594070810303110a6613a888f05324e540f9425984b2137c0f9425984ea0b5437785a10e560b6412c882685b309d44478299272a2a3cba592050f050a6640182d517c2138c538425984ea443c3c18a7104ea443c3c1802d0b421cac21c8645114e2a3c1e5939511f62de400188970836142c422845f01c2123c0a8419184ea00ec5478a71146a17c444c87f72bfd00b60f9802d010300ec538402d84ea481c44b88610a720494480888f10ee59d404083cb09be2c1488786590e8a10e437783d9082e19142d0872b124600b43e79535032100b6070802d10761e9425f80ad091e122c453879d04b21e1213ac03b1495059626f83cb0a72059427e424794420d1c5184229948228b4b7c8a9e844728e451296f914d9085e5528213842600ec51e8a8b2bd65be45144213a8e607ce01d8a8e83bf02840534135ac8a4b8c55e40ef844603ba08dca41068e2a7a088c6ed11b213f2081c10310dd021e02f80798e26088202dd5f3010e2f840888bdb0cd21c0c1c78bdf22e2239c3c5811b1662016c44d8ace80b701e45b984c700b5044609a8110810f021c088411ba6922f7a00ac67109ae0052043c08717be046c09acbe100f22a945b9411b810e2f7c3ba931c810f2f743388ec928522f8203cc07917b6021c5ef89930c86046a03cc1df00f22f742f5811b82362f62043cbdd071a1cbc0ef80790bd21bf4388825f0cda021c5e096c1103e1d8c59888eb11ce1fbc57e87ff1026298c09a818b17b2012cb2684f309e21944567827524da119c1288559044d077e5ee86fd071a23a49fa407982362f6403c82dd17bd01e65ee88930dfa11f4598811b17b238041a286e103be1c44170888b04ae2b3cafc85b903e60c7c735807883bf2f7444986fd113e2f6c33285d5043a2f7408d8bd90dc21bf438e83450ebe0d5401c8a6282370e3408d88e70426077c5ef4213871a0f0c8d18bdb0e221e6436e804f16622f7416a86fd0d79046e3c5821302362f7a109c111048e2f6c1c691a311ce204c09a41df848e468c5ed413594c604d4403804a826b15ac114960d0042009410b41118076298a06ad35300bd012e0258b9301aa044462340d5988a1c3462480d515de1bf454281df068a312402581350071077e06a927d15dd035606a837d05b103560258b9301aa077c623821315de119c5a48c4505aa0a642b68c488533077c62380d504262bbc32f87750eb5084e0ef8c4701aa084c62487751c3d084e0258b93071a03540ef8c47129e31040258b930ca231143ae94d3009e2d220efc04b17261cdc088d5f318920b9c14c40d5988a57cc624804b17260e2c12f866d0dfa271c3b18087188e1fbc2b78a8517ae39d415384788097012c54240cf81ea03e40ef404b807631140258c490dfa5b04473878b01aa311c5088111019e2bba06acc450096312437e96c111d61fcc01d804f01aa084c5778e752baa2f5a109c2570075012e01d82e3009e03541098c4705ea30d4385804b2b61084e01d804f04260356542803b2be60de406a429996920a6416e8c4085eb57cc2838737013e2a12178c6af0d5250c2173c2f305b10a661aa875f188e0e44336899704be2bbc3b1879b118617a454285ff188a0e5c1d88c430e3a0a6442042dd8c86264a16cc03b1509082e10591d1151d082e54585330dfa0b9c16c820b05ba230c862917123462a2433583fb14e50b7637e90cd0b8e28f45528a8c84172a2c37e853314a21c4c6f48a3d05ba2a3439781ef2d8223a447788930e361c8c357834519820df4514825b04150b7637e86df2782171a16cc2e715161bf429985e905b245c416e88eb11d2239c54688931026433451e804f154a29443bd8651286a4ddc92d8a631452419cb8c8a7285cf0e340508a5085bb2a2c36f85e905b21bf4299917104da546c4738a3d14521e2c3cd927f150d0b66332866b15124df453942a78b0e162c2c1828280330064153428380320a0a059c0190165094600c825080030064000409d8032027207cc01901f10b4e00c89bc859b00645b442cb8032370a154c0191ac5063e00c818e853f006454a425d803210aa121c0190edd08a600c89ae83cb00640f2421780325cda0f0c01904b906a600c8984834700644be407b8032256a032c01912b1018e00c895280c300643fe405f8032251a025c0191281012600c8938808f0064499402b803200aa022c01900f5) (ReplayFast.packedGroup 6 0x186376816480b3098c07740558b0202b2029c16b2b2a295a026d3270121010e12180630b2900fe35f8da080671c4c0f7402f8d921b4c295401d807634a41bf401b803a006c06e8fb88037007400d8edd01b6018200dc01d00aa034c00d906500663d9c021802f036e022c7c88e6d20d255a4ab38b16805f007474680e100c10076019801d003639b200ec053003641940198f6700863cec080801d29ae00bc115805900a600740728851003600cc021956720d202740bd858920d6417c01f8edd01d630e40db812a807f006c83280431e7600cc7b387092b9256cc82c402f80a6007400d906500663d9c0218f3b02020564017803f0f121efc026405980a600740198f6700863cec080802f2066057400d906500663d9c0218f3b02b2055cab39108803b006c83280331ece010c79d810102b2016420b84130836049c82f905720da007407c903302861f1c3e0880f0f6a01a493d8d7d0a7e0d32034d53f08da41a2029c01b20ca00cc7b380431e76014c82c80690f864ff2034c0431e7600cc7b381590fba214403481d91f7101a683480690b12417a034c01b20ca014c82c840d20d6122c25f4053803641940218f3b00a601a4834956700663d9cab0845908ea3a3403b80b11f2203943d1959302a503960198f6700862d2c79d40b1820255c4911804c80ef006c0c8406980663d9c0218c151e75014e00d80331cd9006e0198f6700863cec0ac81ed1f7203740b4801b00a6416200dc1ed008641ac00e905f00da006c02c8fb901ba00cc7b38f3b0202056424585111746050c76e87c52aaa20ecac04053808607b467c806d00361084029874901e601940c48fde80a7006c0f68fb9000a26e4950822f064e3fba00dc1ed1f7203740198f6700863cec0ac802f007e014c76e801b003a417c034906b0922492a00dc1ed1f7203740198f6700863cec0ac802f007e006ca07405380a6006e034801b20bd01a60f68fb901ba00cc7b380431e760564205841120b2415c1d9816903da010c036954520d1014e0f68fb901ba00cc7b380431e760564017803f281e1e240368cf90f7e54dc01d81c5116a4ca428381208087010c02980618222417a029c0e5008600cc7b3810d1f22014c06980f701d603c40028edd1d1a0184832815f082e01a4243848d20b24c1482b80770f821f149178543058a02c203bc10d1f22018483280331ece057c9f8406980662d547b3406183da010a029c04303da419420b80331ece00fc029815f00c23a34a0987bf021a4fc47c8406180a6010c834906500663d9c0af810d1f22041c0e0905700c23b7427c82aa80c304340728043006654dc0df93af1cda04840004053a0d2419402181750456014c0308e8d0382415c03b845900d241b449490590b7a41aa034c23f00d240ca03bccd300850186115804302ea044c22c845d20ae01dc0ab8061061604bc836411380a6419420b80331ece04347c88107098239b41e38850821b529c02140e58086379ca0c811300f2539a034c23d047208cc8068fdf1fde0a440344043803205e40198f671f7241ac6f380dd0086141c09b954f03de009c07f8f910a3e533491a90590f8a41a40c688390b02551482f90570916563a021cfb901ba0064835817900663d9c7dc8de7026e553c0f78027003e03fc7c8804320b21504288818d299a41a4a7c87c52a8a417c41c832b20ad010e210810d158900ce072906519d2039483281c320be4164205804303e63ee406e818702e605546f3854d2ada10bc82b906d0066053ca07816702c240cc79d832f033d053e11f8233029d070e072906502e60554aeb418782aa07cc0c381c323ae056a072c1f30a66006206ec0dd01ca3a320a7c14f206507ce0da81ed20d606ec83485891f22419476e905f082e02be06d80ae83db16148344191813a41a20abd033046e055c7ef4189846e40ca0c3d40119f103966f380e501c6035c82f900d1dba5554a9b8661050e061ca034157a066379c118823b047e3fbc806906d2aee07fa0a9c1b71db9053e1968fee824f103420990590766415a088c58920d10436387854c820b29fc2748aae817b32ec32e80bd0896008c0798295264e054c0ab844708f5040e083836e817f2aac0168aa280030004af98a9a800304143bd8a97020a194452980010eae013c2da8a3e8003040c0828a5306fe02fc3af80008207294c0828103017d04165298a99014e578205fca75017e041413e96f704ae28aa082c04f286902fe05f8a3e8207029c54b810304ae28fa081c6510ef60812000c04f0ca21dec0cb926b050203dc65e8000817f2a0cb238a96815b16240004089a4fe2354887904711b6224c46e924f0dce0e2c321973304be19a42f5810d0dea2334b0a8089075e21aa041c4c50cea194c0a79288805b00ec01640818dfe0e2c3a0402d8102297c52582d5005a07cc26f85af101a16840418ab51af60f84262844509be203439580ad26422a6c1308827118616da056cab10cd22ac455a84892c5622745b3408394be2ad454082d50b421caca9a8817102a173487886431562069c55b4081805a153c39a803b0102020c132819b024d020e040803b0a9e00b42d79623024d020601d8081156e190c0f98a4b0b5e203401680ad0c66099451a8083110a0a9c4e040ad956e1cd426f819b28d62a02041c03b01022adc32181f3005a)))) (q (q (ReplayFast.packedGroup 6 0x1c640398075806a2b4c96e8b0680e7096c456835b12fe39ca011c03b001600140118a9f0ca200ec3bd97310ad60a345368aa715865c8416a86450b42060c21987a6804700ec3bd87370dfa008c0618a151585008e025964701dd002e005802300cf00ec3bd856b11a605ac00b402380762952005c0050ef6022c12b97750ad629545608b770156012c5d583cb0ef619440488e9b07be548403b40058ef64bcc02a9447000a195c00594790ade4464397812100f213b437b830513da00e2010c3dd00ce0b0c33186a2800b1dec979800b00aa15bc32b872f000a00840ee80cb01ba32f403c84ef09da0782010c0050ef61bcc97980550016095c88c82e10102511c32b856b0ade034401180210dee4664182820f06320b4407586a50c0e0b4c6b840058ef64bcc005825700aa1bcc0398005013a076c16686a52b2a083c16840058ef64bcc005825700e61bcc02a82e10102511c2b7872f019a21c403a82d100090336a2180790a920b3498f85c480e71dec979800b0cae51e402a856b0ade1bcc397807303ba037465e80790e265b6c277931f2d660864966868101f902063bd872f032e13340668d511979002e040800b0ef64bcc02a856b288e00ec00a838f024e04a4096caad14b62a2c2d18703057d04a633686e5036612cc1364127953e012cb238a548103002c01d877b25e644641bd856f04461dec979856b22320dec114877b22320dec10b80811462091c09a810b814228aa040c77b25e60154a23843901022ab433292fb01422a5a040d6f90029002e005803b1569002e3bd93e325e601542b59447001602040258b6317660d8c5514081807603bc5478a5f1562137c2d1808080171dec88c837b0ef64bcc02a94470ad644641bf82170cae00ec55880a10dfe2a6c29b800b24b6181c09480cd032d035e37e917111ce204c1ad82db115a042c30c88eb0ffe207ca9788c305e20a8c3f78615058e4f5447281b1010a0d2406b81d90fb21f6c3d487cb0fca4fac0c996f70e2e0f3c323820104ed0476179808b0ad604e208cc1192ab500165888005058e289a034c12d00d103ee10f8d4a819f1b1437992b9017d03165dd8c512dae2fda020c0c5008203d4097404180820b8c08e804f019e553c1b99739034632f2067c0c501b901061718fa705c60c8408e80c5009e033c994914105a20104039944713da068cb1980dc819f0dac8ac40c5818a049c8ac8393237609a407d813d0b32033c0da81ce827b51c402a40c5899604f44488593237603141c991b2827b136426b8112825f0e4c8a0412d85663b2c1568ed081f70b8c07d811d2e7101ae089806a82570914120831a824f0e4c9a5954f05c60c74190817f049601ea08ec24f13fd044e1a78351008904460e986fd068a37ba086ca2b22be28a2080c38f02020e241c58a5f265206b451a82c700fe0012084c385003504061c78da7071201fc08091f9035a04fc51a410180fe0ba40bd8d07036e0d4c8f7824503ed03e620b810281e3105c31095611d2903be01d8014805b2a8c2b8802d04ae5482075cd43052e048206ec09d0b3d024e00f80250e2604f2037c15528a200ea00ac015148201bc51d95f314960a3416b8a3c80df024c00a8a412be6292c15380dd146e03ac51f80ef147203c41c683fb148a25d40aa806f144103c60778093002a15c2077c0eb147e037451b80932be6292c2b7935f1492286c52240eb81260a3400a8a412be6292c2ba8d13149215bc51c8a3d08722af4371853710f6374c4338ddd09c10376af98093054e015400a8a41149619d406e8a490ca215bc34e8a3d147217a40508a3f0aea2af432c887b1486217444986f312860a3206ec0dd014228fa06ec015148257cc5258d130519024e06e86550cea57cc5258093149203ac51c81c7051a28dc37e866d176a28f2075c28d2be6292c072c6fd06bd024e26586752e9a5d943bd81a525e632ec04940dd851a57cc5258a210cea132c06e8a4901ca291433285a30c96005452086df25a6237482d81d71471039614695f3149600545208d1307f628fa06ec2810ca21dec0d286f30122024eb4e8b131471005600a80dd0fe213ccb068e87089e1ccc33a8809012600ac0728a39023a416a072c015050a0a3451e80dd21de28fc29b80e5018611642fa89e12ac217a42e28a4281bb28f4af98a4b051a030c37e856901b9039651e95f314960a3406186fd0d8a492406ec98d1471030e524856b078a005614680c31492037451c86510ad65d94140877b0d7e1b1436386dd0de628f452180e50c62114c00a914301d622f40d4814d06fe152402c82b9008903ae06e8a3901862924328877b0ad60a0435f86dd147a1bcc52180e508a65bec00ac3cb0c8a1684af98a4b0dfa28ec21a866b0e5228fc2bc84dd0a6e0b24522801507fa56742f49207111e225c8628853114e209c430974709c20d5c08481e705be14043dd812c81cb030c524856b0ef6100a06ec0c312d62922061c0c3147e57ec1468a390c9257cc5258a3b0cd61bf436f80dd11aa431473889e3146d037651c87431479030e51d8a3d2be6292c2bc828d0d4e14dc4748867035e5c4c52240bd8706006a058c56915e102b6444829f067d026610d952101790246aec966301865bf4352807300e20262045c04f12c901dea1b8f470d4901a67f99013055e3b7a031c6e1176d) (q (ReplayFast.packedGroup 6 0x140c299811f0032093416940c3899600c2060c073156a1b7c28382610b5e190ca988a8f00fe236c5058537112629c438d85e92e86122205fc533028902f605080208163027c09085910ed9000e0018104813f000c04f40af80060b92055c0031a7502a600183708147000c48c409d80060e1204cc003156502460018aa08117000c519408780062a62042c00314b9020e0018a8c8103000c557407d800629fa03bc00314dd01d6001891c80e7000c55b406b80062aa2033c0030705018608b971080af000c2b8400f9dc2036c83b4007837e06f40ee81b902f6162c2c8806100ae003c7608f9b1eaa3e7406d84910a1a001a030c1dd02f6162c2c88593215a01842038cbf04a60112030c5910b26162c85681bd1ede057c0dc8f97020e42c428681430f8a1ebc0df8ef1010a07740bd8c3720ba06641f88061090e0b048a3949b1872093c81d4061aaae032475280d906264072007c1bf037a07740bd858b0b22015c0308067001e3aec77d810702be14340a18edb0f8a20ec25b84bf08b2039c0708ecf1976393a033c58b02f607742c981bf058201cc2c88061037a019c0af810700ae3c6403540738b1606f40df806702f607742c982c1057a121c2c8806100ae3bec61b8edb03323ad427d8ee718724c148a382451b5901ae42880db0922130471c806b204a0abc1938ff680d7116412786910d0a30e407d40679d7612447b9400f81b6003a030c057217202bc77a405787360af402b400782be12fc428884d0f861ea4003405985d60162021c59904ba166a020c0b1054900d60018386805b4ca4b42837703720102011c54907de5e640dd85288043000c084401d800602f2009c3950105002e1dc802a800b099c131808680071dec8eb80430026002c3bd800325fe00ec00a801d000a15740b5838d034e04b2002c01300060014011401d8026010c001801d007600543bd917525fe0014b23816b06f6008a001c003004100760218013042600b2001c0430026000c00e802d8076005452885b51515007600180050086002c00e8439005a00d4553864500fa296a01ac013002a002c02180050dfa0d1cb238c4d026a295c52780010c8a0f2c1fd8cf6803b000c02180130076005452685b514d9000e009804306f6000c01682228007004c01d837b0086004c002801500062a9cb7c80348007004c00a800b042e10e41bd80430c8a0f2c001887d10f6493c421885d05fe437c903845f272201844788a31083217dc07082d72495000e00980150016085c1bd8043157a042cb4d96750796191421c84df03f617c447d8003112e02a4051884510c2117c29c8417024a12fc149801c8087004c005854f000a00ec05f402d8076004e3bd802d05c2095c552801301160154027800b071e019c06e8081008601ac10584df2d364b2444086b50dfa4804bb58a5a8097012c02240678016004c552838f0ef600b4328808b00aa095c39781dd0b0a065c02185772102019c035c00104c2172a021c66d149e289c53e825b01ad00b63bd8651154a004c045805504ae002c3978121005a02740ee838f032e010c033813080871dec045802d013a077432882572eea00140488aa50242004c02a872f071e065c03390771d2641ec20b80e1097e21343d495571dc206dc021406783ba06f49ec852900f2024c02d83bb02e2052a02dc1dd05a6012e18a806a808706fc06887b91b3100b63bd808b154a0484328804f0eae1614016800b00262a943bd808b00aa04843289775000a1fac2c2850704ae0244397954f008633f46f982890066329c2bb8411075a0462021c04f05c208b2019cd8d1f8900b639796db1aae00cc3b840218ef6006a009c77b04ae008451a8aa514be096c02786510eae0b84005808b151e137cbba8a71000a2aac02a854f0e5e2ad40098001260214dc07597530e89004e54784df14e210e455586450b42013c395854f0a0e510c38980790b8605b427680130bd219644808745240e39a4054853f111e054424788a6802729c454783cb0d4a1a7492d802d049219c454083ff126e004a010c77b2eea095c00580050042010c21c8aa5018a2b2c5ce89bb108e1fdc73a404380421decbba947b16fd00863bd977504ae008456e825b0116016c1aa800b0316015402782e1010205dc4fa8bd28043002c3bd808b00aa095c32880212dae2be2011c77b0e5e45d42b7827901321fe200bc59b0b2a35cc314817d0085002e002877b0016008cb9880df0ad6234c045837f002e2b0c01d80ef00ce197c067818314e22aac16a9721150219142d084330cde1e9a011c00b000a1dec3978c8100462a8c01d8121009e022c12b97750a0e01545f880c10096510c1e5865101221c4c0aa816d0b86396474c8e65024615f49f281468047002c552803b1545002e0058aa50ef6037c01d839323f208a2005c66d0ef6008c039811d0016096c039877b0046022c2b5804b00aa5dd412b838d000a1cbc5f68c7d0dda01d41e5881710be23ac456835b0d761ad427e87690a6602749d28a9f024202ac03c815501e254b40818e6480eb119454f40738ef6008c045856b00960154bba825705e6002c1c680050dfa1b8c8b888eb11d2239c477924f10ba224c40987910ca20244039871b0a6602740e983a705861a8c33881b100e901ce371877b0bd2052431486a513d20b0c1d383a308b6) (ReplayFast.packedGroup 6 0x2a8c54080cf1561000e3b088eb11ce22848c6878b00060db439d861128fe29dc54e838f1241005eb4a803b079202846a18487043a09841329179032a45641c9873504de005c010807f0caa19d4b60838f03ca23ac01487ff05865e5415b80511d1d005e13283c90e6a08940cd84cb00ae005a008c26522f20654b4a803b01420f24174873503e200446a18049044900468de826522f2065417481f100565a5401d839322b21cd432a81e5006e5e54167801101a200f4010807f022e1a6c34b8047076a59942e28d4b14d601dc0358a68807b3fe484082b51dfd00deb88940700d1004635f8011007d00a61329179054e58ec8c381150caa00a401b86a12f16132c22b403780b200a41329179237a0ba4b4a803b00fe0a9cb1d85e90d2a01f414d820903d202043018711007a0d0c9f48036810355d430594bf090a349422b8339036a030a03ed6950076077c07782652c1e0bbc10e96c1071e23a4420889303aa2ab2035c38f08c1019603580008073015c99f40238992008a010c58b016500760298038801744ec04d800a8037033407680f4801b003400d80210b220774089801c804315240588000803700348c3801a801b57cc00d817d004203dc03291ef0a920ddc0064021abe6006c0be802106a60ddc000806785a6152404f4021869e09142c8801b00ce09941c99179036e07da00dc591017a006c2c883930041006eaf985910b0a41fc04f8100802b0054af989f700350056af980151d922c24518806b807607d404f4015abe600547648a3103c602845634063946228b46898a2a803757cc00d8021146a014e050809e803757cc00d80bd013e00847418a2c8037006c00a80a10139005604f810c801f013c0b1832701a9003604f8001abe6003c00680530002018c03980990dfa0e3412f866d2d82035c47488e70116224c4099535002a02143cd406380e60e3404c806b00fa02048d185eb11d2224c031407d813201cc035838d0e2202243ff808304be19b4338925501ae087404591670caa0b0c936978b099601dc962807c81131bf447593f4810717a4388807300d616d400a924f01120244399822101060edc903821100ed02262f4807300d61b8437e838d0aea4e3447488e71126463438d85330c0a180c16980c32f0601f2042c5e900c74534041405380a6003c00680730132020cb23801500c61e6c045825b071a19b406b406380e602640419647002a07d4048806b00c617ac040937d05ae01f2031c06b00e6020cb23801503ea024417087130dfa0e340428e01068a0c6410e825f0cda035cb608841011623ac0408655249e1ffc936920709a601da029c00d013201cc37e800f071a17a4029806b0b6a005417081f50122020c03180859196230c92790c5240e468c5de807701024d7c03e406382aa1b842f48e010e360d1429983190cb614a2029c5e9001a026403986fd001e0e3402986950c0e17fc30480810cca468c42088e9043a224c23e801505c201cc1698319010600c41a286e3017d014e006809900e61bf4007838d0042007499b93f70852003400e82e10bd2026403986fd00c601e4277815500b6014a031c01d001a0b842f48713013201cc37e815500a605bc0ee80ac80a7006404185330dc61c6a020c77900fd0036af9800f00a609bc0208923156a018c555808915620034060800080c7032406280008083003c06c88d52736003c06c88d50081014e02987790041014e0298021001e265c03f4053801e28d402980d911a9014e9cd8a3080834de4545400fabe6297c0078a4d010a039452d400f94b657cc52f86fd0082295404280dd00a61cc4af98a5f014a0a9c042905b001e2942029c0e12be6297c05282a714b61bf40208a5501be0214029853300c6295c2e385e90f36294482d9315149d038652d808504fe2312031d27f25d2018a029d5f314be199426980df14b60214018811100a6295c230813b07120bec000405383b607740b585af07aa0b34169820f00a5037e06f8a4f098600540428a5b0dbe57cc52f866d1b4e09b40d9853303a600c206fc08514b657cc0208a5f14aa1bf406f40a594b61bf4042804114aa029406ec0df149d029694482c323b617a452d86fd010a134c1c782b111d223bc44987910b8e14cc06e81d3074d01060528a5f0ef20102052c5dd149e57ec000836908921ccc0428a5b0dbe05ac052917711d2239c43388930f164b4c93f8a2314ae294429b914d035e17a43988671051502961b48579149e19d40c780a481bf4c54528400f8cf24d7c000915f031e2952004c1dd001e002436789632ce202a413580cd0996350c06890811dfe0ad40ce94271ff1003e367815a80131b3c0ad86cf12c604048408d43090e3e4c07085890b0a037c83b907b0376105c0078ee100121002070c10120fd037e08085890b0a3da47c9907720f603e428681111535036e54b95f3013d036612f83912cf1033e4cc9782819b03d48da8148806b00d400d400d87f62a0400680a114bd0036547800d003601cc1aa8067004207d455180c51b6e2aaa064cab50e0201cc5478537019200543cd85e91b550326547800d05e6006c03380c515362ad40398265098e00541a38a8f2c8a2314b699179231a1e2c551818315e503160508073156a1b7c547800d003a4cdc0fa82e10f360efc2148aa309be1cf446d885d09fa))) (q (ReplayFast.packedGroup 5 0x576c7058d2b1b02373c7238147046e16cc3e387e70405004e0f781330031004601d82e100220c741a8804f002e57cc04f80530e26004c2a4800d0226006c28c96931bc2061200dc03b06420c741258017013e003403d8549009e160c02b806d0ca631c407980b72db61a8c31781ea802b02ec02b4013abe6027c0aa8529005e014c00b803b05c20044190831d04960d44027807b006207740108c390b8a004c31186550ca608540268057238a0502009d5f3013e0554294803b05c20044190831d04960d4403d803103ba30e402781550a52092caf9803105a60fcc1f781dd004222f4276802f002e27b40748013000e052c2ca96890522506c02b4013800e1a72008c03b009e005caf9809f00a61c4c0aa8013012600bca0c80190506030c347868300220864b6d4013abe6027c3898155001200ec17081ef02f2189c3178137004a004c00e812b08d201ec34e85831bc1004eaf9809f0e2607bc31786272a9e15240aa803b001a044c6f081c901da5032004c52903fa14c2001c0331be63b1c7ac8d391e2d000600080a10006021c0048003002e02440398575071e0e4c00982a720f9004e1c98003001209540394009a8e20002001c017002600a400080090006018a009c017001200a40538013002a2a7a009c0090052029c00980db002b3f742a94013887a0026af98ab50dbe005c5518001008200ac01680a107262a6c272801314e24aec4f78d430306132c054800900360732009d5f300262aac00080a1008200ac0168015002e2a8c39a84d3288e00d45408d4305762a3a01ac08f1d45004e0008041005600b400a95f31136237400b80350cea00dc0098a70806f0004af98ab501422a6c5058a8e806b2a8c3938a81087e0a82015c02b008200d2015c003000100a60508000804305ec15e4017abe63a0c0324011802256dc04a82268023025c24d95b6800751c41c9826522b2000c14783c9014245e40c1819505360a74b4a803b04c203bc00b80110041005eb4a803b04ca1cd46a1926b0cea00a40f24011802201fc55a8aa300e64aec0638a70802319b401b861100220db498c40118cda1d84477879111d2224c051809900ea0e3c37283470366075415190cd0056273a001d69500760284130826522f2060c1e480ef0022087400b800300425a5408a8433006e01fc55a8aa300e64aeca3f8a7110f60604a3b40378cda1d8447488e711de224c8c6879128fe024454f89091216046c1c7836d0366075415190cd04f600ae29d96f28043036c0438a9b15220e3c3728347036619b42b289cf04e6380c07180b88007098433186750ce2000c0438a9b1522230453a40038006) (q (ReplayFast.packedGroup 4 0x55401d802f0126002c006808d000e030c138400782aa1c4c170804f0266016c20a8023000e501c0e8400d81261c4c0aa852b09da094401786552be6005c170804f00c25c44318869b046a00c4099805b082a008c0d0800703a1002e00895f300a6027404f80930e26055429584ed04a214a401780030caa0a9c01d82e1060a0c4414d8207063227b41f1800b10d9000eaf9809f02aa005c01d82e1001a01e427780030a52006402d841f084610742ca8057001e57cc04f81550a5200ec170807909de006402d841f08460044029809d052a1a92007d41b28ed000e00895f300a6027404f803b001a01e4277801302aa005c170851d0a92152c02d804b0396005420a800f019602d4001805d0071000e06980710a96141c021825d00ae33f46f9803308b2000caa48d2d1a62221c4284015abe6027c01d800d00f213bc0aa805305c2152402d854b0096004404e801305360a3c103805f0196005407e400d80760044af9809f00a6027400981550e260b84369802f0a62003418f80ab06320a3c1068067003602bc234401b8d4a005602a933e801b57cc04f8155005e152401d801100a602740098017001a044c6858d67035638fc00a8ccc802709bc0aa87130a0e0b8402782f306220c1c0048319002600bc0bc8549026e009c01280ff08d2) (ReplayFast.packedGroup 3 0x400895f300a60274001829b0011000e00895f300a6027404f80070a92000c2a582cb0b1a1644153803b000a5c441828311041a01bc4368045038a03f2002c63b00090026af9809f000e1524001858d0b2205543898053002e00ec027800b001214c420a86d302260614b0c827080170044af98053013a027c00385490006152c165858d0b221954153801700760b84027822d0c5e18e4350800b004e007c006810f049a0aa463884cf2ba236c467082af1b29003601295f3013e004401d82ed08d20c1c00e400b82aa0b8402596b3099e09c2003c0112be6014c04e8003013e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40321 : (runProg 6 (evenMask 217) (s40321,get4 s40321 0) p40321).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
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
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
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
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5993 := (m.poolC false [5, 30] [48] 0 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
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
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6627 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h23 h30 h32 h46 h64 h78 h79 h87 h91 h96 h106 h111 h112 h120 h124
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s40321 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3560,(R Z7642 u64 64),(R u1 Z4 1)⟩,⟨Z888,Z4701,Z888,Z888⟩,⟨Z1815,Z5707,Z1815,Z1815⟩,⟨Z2696,(R Z6618 u111 111),Z2696,Z2696⟩⟩,⟨⟨(R u1 Z180 1),Z3741,(R (R Z7795 u64 64) u111 111),(R u1 Z180 1)⟩,⟨(R Z1102 u30 30),(R Z4858 u78 78),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1974,Z5827,Z1974,Z1974⟩,⟨(R u120 Z2892 120),(R Z6838 u64 64),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4010 u78 78) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1314 u30 30),Z5163,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2160,(R Z6154 u46 46),Z2160,Z2160⟩,⟨(R u57 Z3002 57),(R Z7036 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z595,Z4420,Z595,Z595⟩,⟨(R Z1548 u96 96),(R Z5532 u106 106),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u112 Z2491 112),(R Z6400 u64 64),(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3319,(R Z7333 u30 30),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3615,(R Z7678 u46 46),(R u65 Z29 65)⟩,⟨(R Z941 u27 27),(R Z4752 u78 78),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u68 Z1853 68),Z5731,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2736 53),(R Z6664 u111 111),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z236,Z3789,(R Z7823 u46 46),Z236⟩,⟨Z1123,(R Z4881 u78 78),Z1123,Z1123⟩,⟨Z2016,Z5954,Z2016,Z2016⟩,⟨(R u120 Z2908 120),(R Z6868 u64 64),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨Z446,(R Z4046 u78 78),Z446,Z446⟩,⟨Z1339,Z5328,Z1339,Z1339⟩,⟨Z2224,Z6214,Z2224,Z2224⟩,⟨Z3076,(R Z7108 u30 30),Z3076,Z3076⟩⟩,⟨⟨Z645,Z4546,Z645,Z645⟩,⟨(R u32 Z1623 32),Z5553,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6458,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3373,(R (R Z7396 u64 64) u111 111),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3674,(R Z7726 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z999 68),(R Z4791 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 Z1888 53),(R Z5762 u106 106),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2753,(R Z6702 u111 111),Z2753,Z2753⟩⟩,⟨⟨(R Z279 u78 78),Z3854,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u23 Z1155 23),Z5107,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R (R Z2056 u48 48) u56 56),Z6006,(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨(R u121 Z2931 121),(R Z6928 u46 46),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z4186,(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R u91 Z1392 91),(R Z5370 u124 124),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2258,(R Z6278 u46 46),Z2258,Z2258⟩,⟨(R (R Z3183 u30 30) u46 46),Z7147,(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4586 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1717,Z5580,Z1717,Z1717⟩,⟨Z2602,Z6506,Z2602,Z2602⟩,⟨Z3424,(R Z7467 u64 64),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3713,(R (R Z7759 u30 30) u46 46),(R u68 Z161 68)⟩,⟨(R u53 (R u23 Z1039 23) 53),(R Z4838 u78 78),(R u53 (R u23 Z1039 23) 53),(R u53 (R u23 Z1039 23) 53)⟩,⟨(R Z1948 u46 46),Z5791,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2789 117),(R Z6747 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3879,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5139,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u57 Z2091 57),(R Z6088 u46 46),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2948 57),(R Z7008 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4382 u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1472 u30 30),Z5395,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2344 u111 111),(R Z6338 u111 111),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R Z3232 u64 64),(R Z7234 u46 46),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4638 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1765,(R Z5671 u106 106),Z1765,Z1765⟩,⟨Z2658,(R (R Z6556 u30 30) u46 46),Z2658,Z2658⟩,⟨Z3475,Z7533,Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3569,(R (R Z7648 u30 30) u46 46),(R u1 Z14 1)⟩,⟨Z897,Z4707,Z897,Z897⟩,⟨(R u4 Z1822 4),(R Z5712 u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u120 Z2705 120),(R Z6627 u64 64),(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨(R u1 Z193 1),Z3756,(R Z7804 u46 46),(R u1 Z193 1)⟩,⟨Z1107,(R (R Z4863 u78 78) u106 106),Z1107,Z1107⟩,⟨Z1979,(R Z5835 u124 124),Z1979,Z1979⟩,⟨(R u120 Z2896 120),(R (R Z6844 u30 30) u46 46),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4017 u78 78),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1327,(R Z5169 u124 124),Z1327,Z1327⟩,⟨Z2194,(R Z6166 u64 64),Z2194,Z2194⟩,⟨(R u121 Z3036 121),(R Z7052 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z608,(R Z4502 u124 124),Z608,Z608⟩,⟨Z1553,Z5537,Z1553,Z1553⟩,⟨(R u112 Z2495 112),(R Z6412 u30 30),(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3327,(R Z7352 u64 64),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3629,(R (R Z7686 u64 64) u111 111),(R u65 Z33 65)⟩,⟨(R Z966 u87 87),(R (R Z4758 u78 78) u106 106),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u68 Z1860 68),(R Z5744 u124 124),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2740 117),(R Z6674 u46 46),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z244,Z3803,(R (R Z7829 u46 46) u64 64),Z244⟩,⟨Z1127,(R Z4892 u78 78),Z1127,Z1127⟩,⟨Z2026,Z5966,Z2026,Z2026⟩,⟨(R u57 Z2914 57),(R Z6874 u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z453,Z4134,Z453,Z453⟩,⟨(R u91 Z1373 91),Z5335,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2237 u111 111),(R Z6230 u64 64),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7118 u30 30),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z657,Z4551,Z657,Z657⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),Z5558,(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6474,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3382,Z7429,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3680,(R Z7734 u30 30),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1008 68),(R Z4797 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1905 117),(R Z5767 u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2761 53),Z6716,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z303 u15 15),Z3861,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u32 (R u23 Z1187 23) 32),Z5113,(R u32 (R u23 Z1187 23) 32),(R u32 (R u23 Z1187 23) 32)⟩,⟨(R u112 Z2061 112),Z6022,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u121 Z2935 121),(R Z6958 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z523,Z4266,Z523,Z523⟩,⟨(R u32 Z1412 32),(R Z5374 u106 106),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u112 Z2273 112),(R Z6290 u64 64),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3199,(R Z7157 u64 64),Z3199,Z3199⟩⟩,⟨⟨(R (R u79 Z753 79) u111 111),Z4598,(R (R u79 Z753 79) u111 111),(R (R u79 Z753 79) u111 111)⟩,⟨Z1726,(R Z5653 u106 106),Z1726,Z1726⟩,⟨Z2609,(R Z6522 u111 111),Z2609,Z2609⟩,⟨Z3430,(R Z7479 u46 46),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3721,(R (R (R Z7765 u30 30) u46 46) u64 64),(R u68 Z165 68)⟩,⟨(R u117 Z1067 117),(R Z4843 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1957,Z5802,Z1957,Z1957⟩,⟨(R u53 (R u23 Z2819 23) 53),(R Z6769 u30 30),(R u53 (R u23 Z2819 23) 53),(R u53 (R u23 Z2819 23) 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3883,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5146,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u57 Z2102 57),(R Z6100 u64 64),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2952 57),(R Z7013 u111 111),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4403,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1481,Z5411,Z1481,Z1481⟩,⟨(R u112 Z2376 112),Z6350,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3237,(R Z7264 u64 64),Z3237,Z3237⟩⟩,⟨⟨(R u65 Z840 65),Z4646,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1788,Z5678,Z1788,Z1788⟩,⟨Z2666,Z6570,Z2666,Z2666⟩,⟨Z3496,(R Z7575 u111 111),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3589,(R Z7656 u46 46),(R u65 Z20 65)⟩,⟨Z908,(R Z4724 u124 124),Z908,Z908⟩,⟨(R u4 Z1831 4),Z5717,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2724 53),(R Z6638 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3776,(R Z7809 u111 111),(R u65 Z208 65)⟩,⟨Z1114,(R Z4868 u78 78),Z1114,Z1114⟩,⟨Z1986,Z5856,Z1986,Z1986⟩,⟨(R u120 Z2900 120),(R Z6853 u111 111),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4028 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1331,Z5181,Z1331,Z1331⟩,⟨Z2207,Z6182,Z2207,Z2207⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7071,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z620 u15 15),Z4508,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u23 Z1568 23),(R Z5542 u106 106),(R u23 Z1568 23),(R u23 Z1568 23)⟩,⟨(R u112 Z2499 112),Z6432,(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3339,(R (R Z7361 u30 30) u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3637,(R (R Z7693 u30 30) u46 46),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z978 4),(R (R Z4765 u78 78) u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1865,(R Z5751 u124 124),Z1865,Z1865⟩,⟨(R u117 Z2744 117),Z6684,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z251,Z3809,(R (R Z7837 u46 46) u111 111),Z251⟩,⟨(R u23 Z1136 23),(R Z4897 u78 78),(R u23 Z1136 23),(R u23 Z1136 23)⟩,⟨Z2030,Z5981,Z2030,Z2030⟩,⟨(R u57 Z2920 57),Z6890,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z464,Z4165,Z464,Z464⟩,⟨(R u91 Z1378 91),(R Z5353 u106 106),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2241 u111 111),Z6246,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7127 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4566 u106 106),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1680,Z5564,Z1680,Z1680⟩,⟨Z2573,(R Z6480 u46 46),Z2573,Z2573⟩,⟨Z3390,(R Z7443 u64 64),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3691,(R (R Z7740 u30 30) u64 64),(R u4 Z152 4)⟩,⟨(R u68 Z1015 68),(R (R Z4816 u78 78) u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1913 117),(R Z5778 u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z6730 u64 64),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R Z330 u87 87),Z3866,(R Z330 u87 87),(R Z330 u87 87)⟩,⟨(R (R Z1229 u87 87) u96 96),Z5129,(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨(R u112 Z2067 112),Z6034,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u121 Z2939 121),(R Z6979 u111 111),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u79 Z532 79),Z4282,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u91 Z1423 91),Z5382,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2316 u46 46),Z6306,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3203,(R (R Z7169 u46 46) u64 64),Z3203,Z3203⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z4610 u124 124),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z1738,Z5661,Z1738,Z1738⟩,⟨Z2623,(R Z6536 u30 30),Z2623,Z2623⟩,⟨Z3451,(R Z7500 u64 64),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3727,(R Z7772 u46 46),(R u68 Z169 68)⟩,⟨Z1077,(R Z4848 u78 78),Z1077,Z1077⟩,⟨Z1965,(R Z5808 u124 124),Z1965,Z1965⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6787,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u68 Z371 68),(R Z3979 u78 78),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1280 121),(R Z5151 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2126 121),Z6118,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2956 57),(R Z7023 u46 46),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4411 u124 124),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1497,Z5521,Z1497,Z1497⟩,⟨(R (R Z2399 u78 78) u106 106),Z6370,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨(R Z3261 u111 111),(R Z7282 u64 64),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨Z859,(R Z4682 u124 124),Z859,Z859⟩,⟨Z1797,Z5686,Z1797,Z1797⟩,⟨Z2674,(R Z6590 u111 111),Z2674,Z2674⟩,⟨Z3530,Z7599,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3595,(R Z7666 u64 64),(R u65 Z24 65)⟩,⟨Z915,Z4729,Z915,Z915⟩,⟨(R u4 Z1837 4),Z5723,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2729 53),Z6654,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3783,(R (R Z7816 u64 64) u111 111),(R u65 Z218 65)⟩,⟨Z1118,(R Z4874 u78 78),Z1118,Z1118⟩,⟨Z2003,(R Z5866 u124 124),Z2003,Z2003⟩,⟨(R u120 Z2904 120),(R Z6860 u111 111),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4041 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1335,Z5186,Z1335,Z1335⟩,⟨Z2214,Z6204,Z2214,Z2214⟩,⟨Z3072,Z7087,Z3072,Z3072⟩⟩,⟨⟨(R u79 Z639 79),Z4512,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u91 (R u79 Z1598 79) 91),(R (R Z5548 u106 106) u124 124),(R u91 (R u79 Z1598 79) 91),(R u91 (R u79 Z1598 79) 91)⟩,⟨(R u112 (R Z2503 u111 111) 112),(R Z6446 u64 64),(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,⟨Z3353,(R Z7387 u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3645,Z7707,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z986 4),(R Z4787 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1879 53),(R Z5756 u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2749 117),(R (R Z6692 u46 46) u111 111),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z264,Z3835,(R (R Z7843 u46 46) u111 111),Z264⟩,⟨(R u23 Z1151 23),Z5077,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R Z2052 u48 48),Z5993,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z2927 57),(R Z6900 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z490 u106 106),Z4170,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u91 Z1388 91),(R Z5363 u106 106),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2246,Z6262,Z2246,Z2246⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7134 u30 30) u111 111),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u79 Z734 79),(R (R Z4579 u106 106) u124 124),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u65 Z1698 65),Z5575,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2582,(R Z6492 u64 64),Z2582,Z2582⟩,⟨Z3417,(R (R Z7452 u30 30) u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3707,(R (R Z7753 u30 30) u64 64),(R u4 Z157 4)⟩,⟨(R u53 Z1030 53),(R Z4821 u78 78),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1924,(R (R Z5786 u106 106) u124 124),Z1924,Z1924⟩,⟨(R u117 Z2785 117),Z6740,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3875,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u57 Z1245 57),(R Z5135 u124 124),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u120 (R u112 Z2076 112) 120),Z6070,(R u120 (R u112 Z2076 112) 120),(R u120 (R u112 Z2076 112) 120)⟩,⟨(R u121 Z2944 121),(R Z6995 u30 30),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4306,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1459,Z5388,Z1459,Z1459⟩,⟨Z2326,Z6322,Z2326,Z2326⟩,⟨Z3207,(R Z7201 u64 64),Z3207,Z3207⟩⟩,⟨⟨(R (R Z780 u15 15) u48 48),Z4615,(R (R Z780 u15 15) u48 48),(R (R Z780 u15 15) u48 48)⟩,⟨Z1761,(R Z5666 u106 106),Z1761,Z1761⟩,⟨Z2639,(R Z6550 u30 30),Z2639,Z2639⟩,⟨Z3469,(R Z7512 u30 30),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3735,(R Z7787 u46 46),(R u68 Z173 68)⟩,⟨(R Z1098 u30 30),(R Z4853 u78 78),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1970,(R Z5815 u124 124),Z1970,Z1970⟩,⟨(R u117 Z2844 117),(R Z6819 u30 30),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z378 68),(R Z3996 u78 78),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1302,(R Z5156 u106 106),Z1302,Z1302⟩,⟨Z2140,Z6142,Z2140,Z2140⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z7030 u64 64),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u68 Z587 68),Z4415,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1533,Z5527,Z1533,Z1533⟩,⟨Z2418,(R Z6386 u46 46),Z2418,Z2418⟩,⟨(R u120 (R u112 Z3298 112) 120),(R Z7297 u30 30),(R u120 (R u112 Z3298 112) 120),(R u120 (R u112 Z3298 112) 120)⟩⟩,⟨⟨Z879,Z4690,Z879,Z879⟩,⟨Z1805,Z5700,Z1805,Z1805⟩,⟨(R Z2689 u56 56),Z6606,(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3536,(R (R Z7631 u64 64) u111 111),Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3563,(R Z7643 u30 30),(R u1 Z8 1)⟩,⟨Z890,Z4703,Z890,Z890⟩,⟨Z1816,(R Z5708 u106 106),Z1816,Z1816⟩,⟨(R u120 Z2698 120),(R Z6620 u111 111),(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R u1 Z181 1),Z3750,Z7797,(R u1 Z181 1)⟩,⟨Z1103,(R (R Z4859 u78 78) u106 106),Z1103,Z1103⟩,⟨Z1975,(R Z5829 u124 124),Z1975,Z1975⟩,⟨(R u120 Z2893 120),(R Z6839 u30 30),(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4012 u78 78) u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1316,Z5164,Z1316,Z1316⟩,⟨(R Z2161 u46 46),(R Z6158 u111 111),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z3010 57),Z7038,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z599,(R Z4474 u106 106),Z599,Z599⟩,⟨(R (R Z1549 u78 78) u96 96),Z5533,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u112 Z2492 112),Z6402,(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨Z3321,(R Z7339 u46 46),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3619,(R Z7681 u64 64),(R u65 Z30 65)⟩,⟨(R u91 Z945 91),(R Z4754 u78 78),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u68 Z1854 68),(R Z5740 u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2737 117),Z6666,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z238,Z3799,(R Z7824 u111 111),Z238⟩,⟨Z1124,(R Z4882 u78 78),Z1124,Z1124⟩,⟨Z2022,Z5957,Z2022,Z2022⟩,⟨(R u120 Z2909 120),Z6869,(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨Z447,(R Z4047 u78 78),Z447,Z447⟩,⟨Z1340,Z5329,Z1340,Z1340⟩,⟨Z2230,(R Z6218 u46 46),Z2230,Z2230⟩,⟨(R Z3077 u64 64),Z7109,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R Z650 u78 78),Z4548,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z5554,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6462,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3375,(R Z7419 u46 46),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3675,(R (R Z7729 u46 46) u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1002 68),(R Z4793 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u53 Z1891 53),(R Z5763 u106 106),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2758 53),(R (R Z6706 u64 64) u111 111),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z280 u78 78),Z3858,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1182,Z5109,Z1182,Z1182⟩,⟨(R u112 Z2058 112),Z6010,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u121 Z2932 121),Z6940,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z515 u15 15),Z4187,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u91 Z1393 91),Z5371,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2264 u48 48),(R Z6282 u111 111),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),(R Z7148 u46 46),(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4587 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1718,(R Z5584 u124 124),Z1718,Z1718⟩,⟨Z2606,Z6510,Z2606,Z2606⟩,⟨Z3425,Z7468,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3715,(R (R Z7760 u30 30) u111 111),(R u68 Z162 68)⟩,⟨(R u117 Z1056 117),(R (R Z4839 u78 78) u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1949 u46 46),(R Z5793 u124 124),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2806,(R Z6754 u30 30),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z351 4),Z3880,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1268 121),Z5140,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2093 57),(R Z6090 u111 111),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2949 57),Z7009,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4398,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1475,Z5396,Z1475,Z1475⟩,⟨(R Z2345 u111 111),Z6342,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R Z3233 u64 64),(R Z7237 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u1 Z817 1),Z4641,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1776,Z5672,Z1776,Z1776⟩,⟨Z2660,(R Z6562 u30 30),Z2660,Z2660⟩,⟨Z3488,(R Z7535 u46 46),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3570,(R (R Z7649 u30 30) u111 111),(R u1 Z15 1)⟩,⟨Z899,(R Z4721 u124 124),Z899,Z899⟩,⟨(R u4 Z1825 4),(R (R Z5714 u106 106) u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2716 u124 124),(R Z6628 u64 64),(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u65 Z202 65),Z3757,(R Z7805 u111 111),(R u65 Z202 65)⟩,⟨Z1108,(R (R (R Z4865 u78 78) u106 106) u124 124),Z1108,Z1108⟩,⟨Z1982,(R Z5836 u124 124),Z1982,Z1982⟩,⟨(R u120 Z2897 120),(R (R Z6845 u30 30) u111 111),(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4019 u78 78),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1328,Z5170,Z1328,Z1328⟩,⟨Z2195,(R Z6168 u64 64),Z2195,Z2195⟩,⟨(R u121 Z3037 121),(R Z7058 u30 30),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z609,Z4505,Z609,Z609⟩,⟨(R u32 (R u23 Z1555 23) 32),(R Z5539 u124 124),(R u32 (R u23 Z1555 23) 32),(R u32 (R u23 Z1555 23) 32)⟩,⟨(R u112 Z2496 112),Z6418,(R u112 Z2496 112),(R u112 Z2496 112)⟩,⟨Z3331,(R Z7356 u30 30),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3632,(R Z7687 u64 64),(R u65 Z34 65)⟩,⟨Z970,(R Z4759 u78 78),Z970,Z970⟩,⟨(R u68 Z1862 68),Z5745,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2741 117),(R Z6677 u111 111),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z248,Z3805,(R (R Z7831 u64 64) u111 111),Z248⟩,⟨Z1128,(R Z4893 u78 78),Z1128,Z1128⟩,⟨(R Z2027 u111 111),Z5970,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u57 Z2916 57),(R (R Z6878 u46 46) u111 111),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z459,Z4142,Z459,Z459⟩,⟨(R u91 Z1374 91),Z5338,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R Z2238 u111 111),(R Z6232 u64 64),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7119,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z663,Z4552,Z663,Z663⟩,⟨Z1659,Z5560,Z1659,Z1659⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6476,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3384,(R Z7430 u46 46),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3684,(R Z7735 u30 30),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1010 68),(R Z4798 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1907 117),(R Z5774 u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2762 53),(R Z6721 u30 30),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u79 Z309 79),Z3862,(R u79 Z309 79),(R u79 Z309 79)⟩,⟨(R u32 (R u23 Z1190 23) 32),Z5114,(R u32 (R u23 Z1190 23) 32),(R u32 (R u23 Z1190 23) 32)⟩,⟨(R u120 (R u112 Z2064 112) 120),(R Z6026 u64 64),(R u120 (R u112 Z2064 112) 120),(R u120 (R u112 Z2064 112) 120)⟩,⟨(R u121 Z2936 121),(R Z6968 u111 111),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),Z4270,(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨(R u32 Z1413 32),(R (R Z5379 u106 106) u124 124),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u112 Z2275 112),Z6294,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3200,(R Z7159 u46 46),Z3200,Z3200⟩⟩,⟨⟨(R (R u79 Z754 79) u111 111),Z4600,(R (R u79 Z754 79) u111 111),(R (R u79 Z754 79) u111 111)⟩,⟨Z1729,Z5654,Z1729,Z1729⟩,⟨Z2611,Z6526,Z2611,Z2611⟩,⟨Z3441,(R (R Z7485 u46 46) u64 64),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3722,(R (R (R Z7767 u30 30) u64 64) u111 111),(R u68 Z166 68)⟩,⟨(R u117 Z1069 117),(R Z4844 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1959,(R Z5804 u124 124),Z1959,Z1959⟩,⟨(R u53 Z2820 53),(R Z6775 u46 46),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3884,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5147,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u121 Z2121 121),Z6102,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2953 57),(R Z7015 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4404,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1487,(R Z5415 u124 124),Z1487,Z1487⟩,⟨(R u112 Z2377 112),Z6354,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R Z3258 u111 111),(R Z7268 u46 46),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R u65 Z843 65),Z4647,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1789,Z5679,Z1789,Z1789⟩,⟨Z2668,Z6578,Z2668,Z2668⟩,⟨Z3498,(R Z7577 u64 64),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3591,(R Z7657 u111 111),(R u65 Z21 65)⟩,⟨Z911,(R Z4726 u124 124),Z911,Z911⟩,⟨(R u4 Z1833 4),Z5719,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2725 53),(R Z6642 u111 111),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3778,(R Z7811 u64 64),(R u65 Z212 65)⟩,⟨Z1115,(R Z4870 u78 78),Z1115,Z1115⟩,⟨Z1995,(R Z5860 u124 124),Z1995,Z1995⟩,⟨(R u120 Z2901 120),(R Z6855 u64 64),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4032 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1332,Z5182,Z1332,Z1332⟩,⟨Z2210,(R Z6194 u30 30),Z2210,Z2210⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7072 u30 30),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z621 u15 15),Z4509,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u91 (R u79 Z1591 79) 91),(R Z5543 u106 106),(R u91 (R u79 Z1591 79) 91),(R u91 (R u79 Z1591 79) 91)⟩,⟨(R u112 Z2500 112),(R Z6434 u46 46),(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨Z3341,(R Z7369 u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3639,(R (R Z7696 u30 30) u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z980 4),(R Z4766 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1871,Z5752,Z1871,Z1871⟩,⟨(R u117 Z2745 117),(R Z6685 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z254,Z3823,(R Z7838 u46 46),Z254⟩,⟨(R u23 Z1137 23),(R (R Z4901 u78 78) u124 124),(R u23 Z1137 23),(R u23 Z1137 23)⟩,⟨Z2031,Z5982,Z2031,Z2031⟩,⟨(R u57 Z2921 57),(R Z6891 u30 30),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z469,Z4166,Z469,Z469⟩,⟨(R u91 Z1381 91),Z5354,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2242,Z6250,Z2242,Z2242⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7128 u30 30),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4568 u106 106),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1689 65),Z5565,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2576,(R Z6482 u111 111),Z2576,Z2576⟩,⟨Z3412,(R Z7448 u30 30),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3692,(R Z7743 u30 30),(R u4 Z153 4)⟩,⟨(R u68 Z1016 68),(R Z4817 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1914 117),(R (R Z5780 u106 106) u124 124),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u120 (R u117 Z2782 117) 120),Z6734,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨Z334,Z3868,Z334,Z334⟩,⟨Z1235,Z5130,Z1235,Z1235⟩,⟨(R u120 (R u112 Z2070 112) 120),Z6042,(R u120 (R u112 Z2070 112) 120),(R u120 (R u112 Z2070 112) 120)⟩,⟨(R u121 Z2940 121),(R Z6981 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u91 Z535 91),Z4290,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R (R Z1446 u96 96) u124 124),Z5384,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R Z2318 u46 46),(R Z6310 u30 30),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3204,(R (R Z7171 u64 64) u111 111),Z3204,Z3204⟩⟩,⟨⟨Z758,(R Z4612 u124 124),Z758,Z758⟩,⟨Z1744,Z5662,Z1744,Z1744⟩,⟨Z2634,(R Z6538 u30 30),Z2634,Z2634⟩,⟨Z3452,(R Z7502 u30 30),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3729,(R Z7775 u64 64),(R u68 Z170 68)⟩,⟨Z1082,(R (R Z4849 u78 78) u106 106),Z1082,Z1082⟩,⟨Z1966,Z5809,Z1966,Z1966⟩,⟨(R u120 (R u117 Z2834 117) 120),Z6788,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u68 Z372 68),(R Z3980 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1288,(R Z5152 u106 106),Z1288,Z1288⟩,⟨(R u121 Z2128 121),(R Z6130 u30 30),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2977 121),(R Z7026 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4412 u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1498,(R Z5522 u106 106),Z1498,Z1498⟩,⟨Z2412,Z6374,Z2412,Z2412⟩,⟨(R Z3263 u111 111),(R (R Z7287 u46 46) u111 111),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨Z864,(R Z4683 u124 124),Z864,Z864⟩,⟨Z1799,(R Z5695 u124 124),Z1799,Z1799⟩,⟨Z2675,Z6594,Z2675,Z2675⟩,⟨Z3531,(R Z7602 u111 111),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3596,(R Z7672 u64 64),(R u65 Z25 65)⟩,⟨Z916,Z4730,Z916,Z916⟩,⟨(R u4 Z1838 4),Z5724,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2731 53),Z6656,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3784,(R Z7817 u64 64),(R u65 Z219 65)⟩,⟨Z1119,(R Z4875 u78 78),Z1119,Z1119⟩,⟨Z2007,(R Z5867 u124 124),Z2007,Z2007⟩,⟨(R u120 Z2905 120),(R Z6862 u64 64),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4042 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1336,(R Z5190 u124 124),Z1336,Z1336⟩,⟨Z2215,Z6206,Z2215,Z2215⟩,⟨(R Z3073 u64 64),(R Z7094 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u79 Z640 79),(R Z4514 u106 106),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u32 Z1611 32),(R Z5549 u106 106),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u112 (R Z2504 u111 111) 112),Z6450,(R u112 (R Z2504 u111 111) 112),(R u112 (R Z2504 u111 111) 112)⟩,⟨Z3355,(R Z7388 u46 46),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3647,(R Z7708 u46 46),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z987 4),(R Z4788 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 Z1881 53),(R (R Z5758 u106 106) u124 124),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u117 Z2750 117),(R Z6694 u46 46),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z270,Z3837,(R Z7844 u46 46),Z270⟩,⟨(R u23 Z1152 23),Z5080,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R Z2053 u56 56),Z5994,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z2928 57),(R Z6913 u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4178 u124 124),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u91 Z1389 91),Z5364,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2250,Z6266,Z2250,Z2250⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z7136 u30 30) u64 64),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u79 Z736 79),(R Z4582 u106 106),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u65 Z1700 65),Z5576,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2585,(R Z6494 u30 30),Z2585,Z2585⟩,⟨Z3418,(R Z7457 u46 46),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3708,(R Z7754 u30 30),(R u4 Z158 4)⟩,⟨(R u53 Z1032 53),(R (R Z4823 u78 78) u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1931,(R (R Z5787 u106 106) u124 124),Z1931,Z1931⟩,⟨(R u117 Z2786 117),Z6743,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3876,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u57 Z1253 57),Z5136,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2083,Z6078,Z2083,Z2083⟩,⟨(R u121 Z2945 121),(R (R Z6997 u30 30) u46 46),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4310,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1469 u30 30),Z5389,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2328,Z6326,Z2328,Z2328⟩,⟨Z3208,(R Z7214 u64 64),Z3208,Z3208⟩⟩,⟨⟨(R u112 (R u79 Z791 79) 112),Z4617,(R u112 (R u79 Z791 79) 112),(R u112 (R u79 Z791 79) 112)⟩,⟨(R Z1762 u106 106),(R Z5667 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2646,(R Z6552 u30 30),Z2646,Z2646⟩,⟨Z3470,Z7520,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3737,(R Z7790 u64 64),(R u68 Z174 68)⟩,⟨Z1099,(R Z4854 u78 78),Z1099,Z1099⟩,⟨Z1971,Z5816,Z1971,Z1971⟩,⟨(R u117 Z2846 117),(R Z6825 u46 46),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4002 u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1310 u30 30),Z5157,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2151,Z6146,Z2151,Z2151⟩,⟨Z2999,(R (R Z7031 u46 46) u111 111),Z2999,Z2999⟩⟩,⟨⟨(R u68 Z589 68),Z4416,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1535,(R Z5529 u124 124),Z1535,Z1535⟩,⟨(R (R Z2423 u15 15) u48 48),(R Z6390 u111 111),(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,⟨(R u120 (R u112 Z3304 112) 120),(R Z7303 u46 46),(R u120 (R u112 Z3304 112) 120),(R u120 (R u112 Z3304 112) 120)⟩⟩,⟨⟨Z882,Z4691,Z882,Z882⟩,⟨Z1808,Z5701,Z1808,Z1808⟩,⟨(R Z2691 u56 56),Z6610,(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3538,(R Z7633 u30 30),Z3538,Z3538⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3566,(R Z7644 u30 30),(R u1 Z9 1)⟩,⟨Z891,Z4705,Z891,Z891⟩,⟨Z1817,(R Z5709 u106 106),Z1817,Z1817⟩,⟨(R u120 Z2699 120),Z6622,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨(R u1 Z186 1),Z3753,(R Z7799 u46 46),(R u1 Z186 1)⟩,⟨Z1104,(R (R Z4860 u78 78) u106 106),Z1104,Z1104⟩,⟨Z1976,Z5830,Z1976,Z1976⟩,⟨(R u120 Z2894 120),(R Z6842 u30 30),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4014 u78 78),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1325,Z5166,Z1325,Z1325⟩,⟨(R Z2162 u46 46),Z6162,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z3011 57),Z7042,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z605,Z4478,Z605,Z605⟩,⟨(R (R Z1550 u78 78) u96 96),Z5534,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u112 Z2493 112),Z6406,(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3323,(R Z7342 u64 64),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3620,(R (R Z7682 u46 46) u111 111),(R u65 Z31 65)⟩,⟨(R u91 Z952 91),(R Z4756 u78 78),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u68 Z1857 68),Z5741,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2738 117),(R Z6670 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z242,Z3800,Z7825,Z242⟩,⟨Z1125,(R Z4889 u78 78),Z1125,Z1125⟩,⟨(R Z2024 u111 111),Z5958,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u120 Z2910 120),(R Z6870 u46 46),(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨Z450,(R Z4048 u78 78),Z450,Z450⟩,⟨(R u91 Z1368 91),Z5331,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2235,(R Z6222 u111 111),Z2235,Z2235⟩,⟨(R Z3078 u64 64),(R Z7114 u46 46),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z653,Z4549,Z653,Z653⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R Z5556 u124 124),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6466,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3376,(R Z7422 u64 64),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3677,(R (R Z7731 u64 64) u111 111),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1004 68),(R Z4794 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1900 117),(R (R Z5765 u106 106) u124 124),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2759 53),(R Z6710 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z281,Z3859,Z281,Z281⟩,⟨(R u23 Z1183 23),Z5110,(R u23 Z1183 23),(R u23 Z1183 23)⟩,⟨(R u120 Z2059 120),(R Z6014 u46 46),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 Z2933 121),(R Z6942 u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),Z4188,(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨Z1394,Z5372,Z1394,Z1394⟩,⟨(R Z2267 u48 48),(R Z6284 u111 111),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3196,(R Z7151 u64 64),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z745 79),(R Z4588 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1720,(R Z5585 u124 124),Z1720,Z1720⟩,⟨Z2607,Z6514,Z2607,Z2607⟩,⟨Z3427,(R Z7473 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3716,(R (R Z7762 u30 30) u64 64),(R u68 Z163 68)⟩,⟨(R u117 Z1058 117),(R Z4840 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1950 u46 46),Z5794,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2817 53),Z6756,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3881,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 Z1270 121),Z5142,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2095 57),Z6094,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2950 57),Z7010,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4401,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1476,Z5407,Z1476,Z1476⟩,⟨Z2346,(R Z6346 u64 64),Z2346,Z2346⟩,⟨(R Z3234 u64 64),(R Z7247 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u1 Z819 1),Z4643,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1782,Z5675,Z1782,Z1782⟩,⟨Z2661,(R (R Z6566 u30 30) u64 64),Z2661,Z2661⟩,⟨Z3489,(R Z7538 u64 64),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3585,(R (R Z7651 u30 30) u64 64),(R u1 Z17 1)⟩,⟨Z901,(R Z4722 u124 124),Z901,Z901⟩,⟨(R u4 Z1827 4),(R Z5715 u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2721 53),Z6630,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3763,Z7806,(R u65 Z206 65)⟩,⟨Z1110,(R (R Z4866 u78 78) u106 106),Z1110,Z1110⟩,⟨Z1984,Z5837,Z1984,Z1984⟩,⟨(R u120 Z2898 120),(R (R Z6847 u30 30) u64 64),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4020 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1329,Z5171,Z1329,Z1329⟩,⟨Z2196,Z6174,Z2196,Z2196⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7064 u46 46),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z618,Z4506,Z618,Z618⟩,⟨(R u32 Z1557 32),Z5540,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u112 Z2497 112),Z6422,(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨Z3333,(R (R Z7358 u30 30) u46 46),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3633,(R Z7688 u30 30),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z973 4),(R Z4760 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1863 68),Z5746,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2742 117),(R Z6678 u111 111),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z249,Z3806,(R Z7833 u46 46),Z249⟩,⟨(R u23 Z1134 23),(R (R Z4895 u78 78) u124 124),(R u23 Z1134 23),(R u23 Z1134 23)⟩,⟨(R Z2028 u111 111),Z5974,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u57 Z2917 57),(R (R Z6880 u46 46) u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z461,(R Z4150 u106 106),Z461,Z461⟩,⟨(R u91 Z1375 91),Z5339,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2239,Z6234,Z2239,Z2239⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7123,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4554 u106 106),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u1 Z1663 1),Z5561,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6477 u46 46),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3385,(R Z7433 u64 64),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3689,(R (R Z7737 u30 30) u46 46),(R u4 Z144 4)⟩,⟨(R u68 Z1012 68),(R Z4814 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1909 117),(R (R Z5776 u106 106) u124 124),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2763 53),Z6725,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u79 Z316 79),Z3863,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨(R u120 Z1221 120),Z5127,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R u112 Z2065 112),(R Z6028 u64 64),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u121 Z2937 121),(R Z6970 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u79 Z526 79),(R Z4274 u106 106),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R Z1418 u27 27),(R Z5380 u106 106),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R (R Z2292 u106 106) u124 124),Z6298,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3201,(R Z7160 u111 111),Z3201,Z3201⟩⟩,⟨⟨(R (R u79 Z755 79) u111 111),Z4604,(R (R u79 Z755 79) u111 111),(R (R u79 Z755 79) u111 111)⟩,⟨Z1734,Z5655,Z1734,Z1734⟩,⟨Z2613,(R Z6530 u64 64),Z2613,Z2613⟩,⟨Z3443,(R (R Z7487 u64 64) u111 111),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3725,(R (R Z7768 u30 30) u64 64),(R u68 Z167 68)⟩,⟨(R Z1070 u87 87),(R (R Z4846 u78 78) u124 124),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z1961,Z5805,Z1961,Z1961⟩,⟨(R u53 (R u23 Z2821 23) 53),(R Z6778 u64 64),(R u53 (R u23 Z2821 23) 53),(R u53 (R u23 Z2821 23) 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3885,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5148 u106 106),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u121 Z2123 121),Z6106,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2954 57),(R Z7018 u46 46),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4409 u124 124),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1495,(R Z5416 u124 124),Z1495,Z1495⟩,⟨Z2382,Z6358,Z2382,Z2382⟩,⟨Z3259,(R Z7271 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R u65 Z845 65),Z4648,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1790,(R Z5684 u124 124),Z1790,Z1790⟩,⟨Z2669,(R Z6585 u46 46),Z2669,Z2669⟩,⟨Z3505,(R Z7584 u46 46),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3593,(R Z7659 u64 64),(R u65 Z22 65)⟩,⟨Z913,(R Z4727 u124 124),Z913,Z913⟩,⟨(R u4 Z1834 4),Z5720,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2726 53),Z6646,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3780,(R (R Z7812 u46 46) u111 111),(R u65 Z213 65)⟩,⟨Z1116,(R Z4871 u78 78),Z1116,Z1116⟩,⟨Z1998,(R Z5861 u124 124),Z1998,Z1998⟩,⟨(R u120 Z2902 120),Z6857,(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4038 u78 78) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1333,(R Z5184 u124 124),Z1333,Z1333⟩,⟨Z2212,(R Z6196 u30 30),Z2212,Z2212⟩,⟨Z3060,(R Z7078 u46 46),Z3060,Z3060⟩⟩,⟨⟨(R u79 Z637 79),Z4510,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u91 Z1592 91),(R Z5545 u106 106),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u112 (R Z2501 u111 111) 112),(R Z6436 u46 46),(R u112 (R Z2501 u111 111) 112),(R u112 (R Z2501 u111 111) 112)⟩,⟨Z3351,(R Z7373 u46 46),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3641,Z7699,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z982 4),(R Z4767 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1874 53),(R Z5753 u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2747 117),(R Z6686 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z257,Z3830,(R (R Z7839 u46 46) u64 64),Z257⟩,⟨(R u23 Z1146 23),(R (R Z4902 u78 78) u124 124),(R u23 Z1146 23),(R u23 Z1146 23)⟩,⟨Z2034,Z5986,Z2034,Z2034⟩,⟨(R u57 Z2922 57),(R Z6897 u46 46),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z487 u78 78),Z4167,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u91 Z1384 91),Z5355,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2244,(R Z6254 u30 30),Z2244,Z2244⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7131 u30 30),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u79 Z732 79),(R Z4570 u106 106),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u65 Z1692 65),Z5572,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2579,Z6486,Z2579,Z2579⟩,⟨Z3413,(R (R Z7449 u30 30) u46 46),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3694,(R (R Z7744 u30 30) u46 46),(R u4 Z154 4)⟩,⟨Z1023,(R Z4818 u78 78),Z1023,Z1023⟩,⟨(R u117 Z1917 117),(R Z5781 u106 106),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u120 (R u117 Z2783 117) 120),Z6736,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨(R u4 Z335 4),Z3873,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u57 Z1242 57),Z5132,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u112 Z2071 112),Z6050,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u121 Z2942 121),(R Z6988 u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u91 (R u79 Z538 79) 91),(R Z4302 u124 124),(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨Z1447,Z5385,Z1447,Z1447⟩,⟨(R Z2320 u46 46),Z6314,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3205,(R Z7184 u46 46),Z3205,Z3205⟩⟩,⟨⟨(R u32 Z770 32),Z4613,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1750,(R Z5663 u106 106),Z1750,Z1750⟩,⟨Z2635,(R Z6546 u30 30),Z2635,Z2635⟩,⟨Z3456,Z7503,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3732,(R Z7783 u46 46),(R u68 Z171 68)⟩,⟨Z1088,(R Z4850 u78 78),Z1088,Z1088⟩,⟨Z1968,Z5810,Z1968,Z1968⟩,⟨(R u120 (R u117 Z2835 117) 120),(R Z6789 u46 46),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u68 Z373 68),(R Z3986 u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1291,(R (R Z5154 u106 106) u124 124),Z1291,Z1291⟩,⟨(R Z2131 u106 106),(R Z6132 u30 30),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2979 121),(R Z7027 u46 46),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4413,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1499,Z5523,Z1499,Z1499⟩,⟨Z2413,Z6382,Z2413,Z2413⟩,⟨(R u120 Z3292 120),(R (R Z7289 u46 46) u64 64),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨Z871,Z4686,Z871,Z871⟩,⟨Z1802,Z5696,Z1802,Z1802⟩,⟨Z2680,(R Z6598 u64 64),Z2680,Z2680⟩,⟨Z3533,(R Z7604 u64 64),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3613,(R Z7674 u46 46),(R u65 Z27 65)⟩,⟨Z917,Z4731,Z917,Z917⟩,⟨(R u68 Z1848 68),(R Z5729 u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2732 53),(R Z6658 u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z225,Z3786,(R Z7819 u46 46),Z225⟩,⟨Z1120,(R Z4878 u78 78),Z1120,Z1120⟩,⟨Z2010,Z5868,Z2010,Z2010⟩,⟨(R u120 Z2906 120),Z6863,(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨Z436,(R Z4043 u78 78),Z436,Z436⟩,⟨Z1337,(R Z5191 u124 124),Z1337,Z1337⟩,⟨Z2217,Z6210,Z2217,Z2217⟩,⟨(R Z3074 u64 64),(R Z7097 u30 30),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u79 Z641 79),Z4520,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u32 Z1612 32),(R Z5550 u106 106),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u112 (R Z2505 u111 111) 112),(R Z6454 u30 30),(R u112 (R Z2505 u111 111) 112),(R u112 (R Z2505 u111 111) 112)⟩,⟨Z3357,(R (R Z7392 u46 46) u111 111),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3651,(R Z7711 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z989 4),(R (R Z4789 u78 78) u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u53 Z1883 53),(R Z5759 u106 106),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u117 Z2751 117),(R (R Z6698 u46 46) u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z275 u78 78),Z3840,(R (R Z7847 u64 64) u111 111),(R Z275 u78 78)⟩,⟨(R u23 Z1153 23),Z5082,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R (R Z2054 u48 48) u56 56),Z5998,(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨(R u57 Z2929 57),(R Z6916 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4182,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u91 Z1390 91),Z5365,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2252,Z6270,Z2252,Z2252⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R Z7141 u46 46),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u79 Z737 79),(R Z4584 u106 106),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1706,(R Z5578 u124 124),Z1706,Z1706⟩,⟨Z2600,Z6498,Z2600,Z2600⟩,⟨Z3420,(R Z7460 u64 64),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3710,(R (R Z7755 u30 30) u46 46),(R u68 Z159 68)⟩,⟨(R u53 (R u23 Z1036 23) 53),(R Z4824 u78 78),(R u53 (R u23 Z1036 23) 53),(R u53 (R u23 Z1036 23) 53)⟩,⟨Z1937,(R Z5788 u106 106),Z1937,Z1937⟩,⟨(R u117 Z2787 117),(R Z6744 u46 46),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3877,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u57 Z1254 57),Z5137,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u57 Z2086 57),Z6082,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2946,(R (R Z7000 u30 30) u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u4 Z554 4),Z4377,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1470 u30 30),Z5391,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2330,Z6330,Z2330,Z2330⟩,⟨Z3209,(R Z7226 u64 64),Z3209,Z3209⟩⟩,⟨⟨(R u112 (R u79 Z793 79) 112),Z4618,(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨(R Z1763 u106 106),(R (R Z5669 u106 106) u124 124),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2647,(R (R Z6553 u30 30) u46 46),Z2647,Z2647⟩,⟨Z3471,(R Z7522 u30 30),Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z175,Z3738,(R (R Z7791 u46 46) u111 111),Z175⟩,⟨(R Z1100 u30 30),(R (R Z4856 u78 78) u124 124),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1972,(R Z5825 u124 124),Z1972,Z1972⟩,⟨(R u120 Z2890 120),(R Z6828 u64 64),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z384,(R Z4004 u78 78),Z384,Z384⟩,⟨(R Z1311 u30 30),Z5159,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R Z2157 u46 46),Z6150,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z3000 57),(R (R Z7033 u46 46) u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4418,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1544,Z5530,Z1544,Z1544⟩,⟨(R (R Z2424 u15 15) u48 48),Z6394,(R (R Z2424 u15 15) u48 48),(R (R Z2424 u15 15) u48 48)⟩,⟨Z3317,(R Z7306 u64 64),Z3317,Z3317⟩⟩,⟨⟨Z885,Z4692,Z885,Z885⟩,⟨Z1813,(R Z5705 u124 124),Z1813,Z1813⟩,⟨(R Z2692 u56 56),Z6612,(R Z2692 u56 56),(R Z2692 u56 56)⟩,⟨Z3539,Z7638,Z3539,Z3539⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3568,(R Z7647 u30 30),(R u1 Z12 1)⟩,⟨Z895,Z4706,Z895,Z895⟩,⟨Z1818,(R Z5711 u106 106),Z1818,Z1818⟩,⟨(R u120 Z2704 120),(R Z6626 u64 64),(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R u1 Z188 1),Z3754,(R Z7800 u111 111),(R u1 Z188 1)⟩,⟨Z1105,(R (R Z4862 u78 78) u106 106),Z1105,Z1105⟩,⟨Z1977,Z5831,Z1977,Z1977⟩,⟨(R u120 Z2895 120),(R Z6843 u30 30),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4016 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1326,Z5167,Z1326,Z1326⟩,⟨Z2189,(R Z6165 u64 64),Z2189,Z2189⟩,⟨(R u57 Z3013 57),(R Z7043 u30 30),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z607,Z4490,Z607,Z607⟩,⟨(R (R Z1552 u78 78) u96 96),Z5536,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u112 Z2494 112),(R Z6410 u30 30),(R u112 Z2494 112),(R u112 Z2494 112)⟩,⟨Z3325,(R Z7343 u30 30),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3627,(R (R Z7684 u46 46) u64 64),(R u65 Z32 65)⟩,⟨(R u91 Z958 91),(R Z4757 u78 78),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u68 Z1859 68),Z5742,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2739 117),(R Z6673 u46 46),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z243,Z3801,(R (R Z7827 u46 46) u111 111),Z243⟩,⟨Z1126,(R (R Z4891 u78 78) u124 124),Z1126,Z1126⟩,⟨(R Z2025 u111 111),Z5962,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u120 Z2911 120),(R Z6873 u64 64),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨Z452,Z4126,Z452,Z452⟩,⟨(R u91 Z1372 91),Z5332,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2236 u111 111),Z6226,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7117 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z654,Z4550,Z654,Z654⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5557,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6470,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3378,(R Z7424 u30 30),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3679,(R Z7733 u30 30),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1006 68),(R (R Z4796 u78 78) u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1903 117),(R Z5766 u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2760 53),(R Z6712 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u23 Z291 23),Z3860,(R u23 Z291 23),(R u23 Z291 23)⟩,⟨(R u32 (R u23 Z1184 23) 32),(R Z5112 u124 124),(R u32 (R u23 Z1184 23) 32),(R u32 (R u23 Z1184 23) 32)⟩,⟨Z2060,(R Z6018 u111 111),Z2060,Z2060⟩,⟨(R u121 Z2934 121),(R Z6945 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),Z4258,(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨(R u32 Z1407 32),(R Z5373 u106 106),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R Z2268 u48 48),Z6286,(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨Z3197,(R Z7155 u111 111),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z748 79),Z4590,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1723,Z5586,Z1723,Z1723⟩,⟨Z2608,(R Z6518 u46 46),Z2608,Z2608⟩,⟨Z3428,(R Z7478 u64 64),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3719,(R (R (R Z7763 u30 30) u46 46) u111 111),(R u68 Z164 68)⟩,⟨(R u117 Z1059 117),(R Z4841 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1954,Z5795,Z1954,Z1954⟩,⟨(R u53 Z2818 53),(R Z6763 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3882,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1271 121),(R Z5145 u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2100 57),(R Z6098 u64 64),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2951 57),(R Z7012 u46 46),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4402,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1479,(R Z5409 u124 124),Z1479,Z1479⟩,⟨(R Z2347 u111 111),(R Z6348 u64 64),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R Z3235 u64 64),(R (R Z7256 u30 30) u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u1 Z828 1),Z4645,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1787,(R Z5677 u124 124),Z1787,Z1787⟩,⟨Z2665,(R (R Z6568 u30 30) u64 64),Z2665,Z2665⟩,⟨Z3495,(R Z7566 u64 64),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3586,Z7654,(R u1 Z18 1)⟩,⟨Z905,(R Z4723 u124 124),Z905,Z905⟩,⟨(R u4 Z1828 4),(R Z5716 u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2722 53),Z6634,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3775,(R Z7807 u64 64),(R u65 Z207 65)⟩,⟨Z1113,(R (R Z4867 u78 78) u106 106),Z1113,Z1113⟩,⟨Z1985,Z5855,Z1985,Z1985⟩,⟨(R u120 Z2899 120),(R Z6852 u46 46),(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4026 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1330,(R Z5180 u124 124),Z1330,Z1330⟩,⟨Z2198,Z6178,Z2198,Z2198⟩,⟨(R u121 Z3039 121),(R Z7067 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z619,Z4507,Z619,Z619⟩,⟨(R u32 (R u23 Z1562 23) 32),Z5541,(R u32 (R u23 Z1562 23) 32),(R u32 (R u23 Z1562 23) 32)⟩,⟨(R u112 Z2498 112),Z6430,(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3337,(R (R Z7359 u30 30) u111 111),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3635,(R Z7689 u30 30),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z976 4),(R Z4762 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1864 68),(R Z5750 u124 124),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2743 117),Z6682,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z250,Z3808,(R Z7834 u111 111),Z250⟩,⟨(R u23 Z1135 23),(R Z4896 u78 78),(R u23 Z1135 23),(R u23 Z1135 23)⟩,⟨(R Z2029 u111 111),Z5978,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u57 Z2918 57),(R (R Z6882 u64 64) u111 111),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z462,Z4158,Z462,Z462⟩,⟨(R u91 Z1377 91),Z5352,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R Z2240 u111 111),Z6238,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7124 u46 46),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4558 u106 106),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u1 Z1666 1),(R Z5563 u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2560,(R Z6478 u46 46),Z2560,Z2560⟩,⟨Z3386,Z7439,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3690,(R Z7739 u30 30),(R u4 Z145 4)⟩,⟨(R u68 Z1013 68),(R Z4815 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1911 117),(R Z5777 u106 106),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z6727 u46 46),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R u79 Z322 79),Z3864,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R u120 Z1224 120),(R Z5128 u106 106),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u120 Z2066 120),Z6030,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u121 Z2938 121),(R Z6978 u46 46),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),(R Z4275 u106 106),(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨(R u91 Z1422 91),(R Z5381 u106 106),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2295,Z6302,Z2295,Z2295⟩,⟨Z3202,(R Z7162 u64 64),Z3202,Z3202⟩⟩,⟨⟨(R (R u79 Z756 79) u111 111),(R Z4609 u124 124),(R (R u79 Z756 79) u111 111),(R (R u79 Z756 79) u111 111)⟩,⟨Z1735,(R Z5660 u124 124),Z1735,Z1735⟩,⟨Z2618,(R Z6532 u64 64),Z2618,Z2618⟩,⟨Z3446,Z7492,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3726,Z7771,(R u68 Z168 68)⟩,⟨Z1076,(R Z4847 u78 78),Z1076,Z1076⟩,⟨Z1963,Z5806,Z1963,Z1963⟩,⟨(R u53 (R u23 Z2822 23) 53),(R Z6783 u30 30),(R u53 (R u23 Z2822 23) 53),(R u53 (R u23 Z2822 23) 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3886,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1279 121),(R Z5149 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2125 121),Z6110,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2955 57),(R Z7021 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4410 u124 124),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1496,Z5417,Z1496,Z1496⟩,⟨(R u112 Z2388 112),(R Z6362 u30 30),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R Z3260 u111 111),(R Z7279 u46 46),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R u65 Z849 65),Z4674,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1796,Z5685,Z1796,Z1796⟩,⟨Z2670,(R Z6586 u46 46),Z2670,Z2670⟩,⟨Z3527,(R (R Z7596 u30 30) u64 64),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3594,(R Z7663 u46 46),(R u65 Z23 65)⟩,⟨Z914,(R Z4728 u124 124),Z914,Z914⟩,⟨(R u4 Z1836 4),(R Z5722 u124 124),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2728 53),(R Z6650 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3782,(R (R Z7814 u46 46) u64 64),(R u65 Z214 65)⟩,⟨Z1117,(R (R Z4873 u78 78) u124 124),Z1117,Z1117⟩,⟨Z2000,Z5862,Z2000,Z2000⟩,⟨(R u120 Z2903 120),(R Z6859 u46 46),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4040 u78 78) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1334,Z5185,Z1334,Z1334⟩,⟨Z2213,Z6202,Z2213,Z2213⟩,⟨Z3062,(R Z7081 u64 64),Z3062,Z3062⟩⟩,⟨⟨(R u79 Z638 79),Z4511,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u79 Z1595 79),(R Z5546 u106 106),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u112 (R Z2502 u111 111) 112),Z6442,(R u112 (R Z2502 u111 111) 112),(R u112 (R Z2502 u111 111) 112)⟩,⟨Z3352,(R Z7384 u46 46),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3642,(R Z7704 u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z984 4),(R Z4785 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 Z1877 53),(R Z5755 u106 106),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u117 Z2748 117),(R (R Z6690 u46 46) u111 111),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z258,Z3833,(R (R Z7841 u64 64) u111 111),Z258⟩,⟨(R u23 Z1150 23),(R Z4903 u78 78),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨(R (R Z2051 u48 48) u56 56),(R Z5990 u30 30),(R (R Z2051 u48 48) u56 56),(R (R Z2051 u48 48) u56 56)⟩,⟨(R u57 Z2926 57),(R Z6898 u111 111),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4168,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u91 Z1387 91),Z5362,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2245,(R Z6256 u30 30),Z2245,Z2245⟩,⟨Z3158,(R (R Z7133 u30 30) u46 46),Z3158,Z3158⟩⟩,⟨⟨(R u79 Z733 79),(R (R Z4578 u106 106) u124 124),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u65 Z1694 65),(R Z5574 u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2581,(R Z6490 u64 64),Z2581,Z2581⟩,⟨Z3415,(R (R Z7450 u30 30) u111 111),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3696,(R (R Z7747 u30 30) u64 64),(R u4 Z155 4)⟩,⟨(R u53 (R u23 Z1027 23) 53),(R Z4820 u78 78),(R u53 (R u23 Z1027 23) 53),(R u53 (R u23 Z1027 23) 53)⟩,⟨Z1919,(R Z5782 u106 106),Z1919,Z1919⟩,⟨(R u117 Z2784 117),(R Z6738 u30 30),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3874,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u57 Z1244 57),Z5133,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u120 (R u112 Z2073 112) 120),Z6054,(R u120 (R u112 Z2073 112) 120),(R u120 (R u112 Z2073 112) 120)⟩,⟨(R u121 Z2943 121),(R Z6991 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z546,(R Z4303 u124 124),Z546,Z546⟩,⟨Z1458,(R Z5387 u124 124),Z1458,Z1458⟩,⟨Z2321,Z6318,Z2321,Z2321⟩,⟨Z3206,Z7191,Z3206,Z3206⟩⟩,⟨⟨(R u32 Z772 32),Z4614,(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R Z1760 u106 106),(R Z5664 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2637,(R Z6548 u30 30),Z2637,Z2637⟩,⟨Z3458,(R Z7511 u64 64),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3733,(R Z7786 u64 64),(R u68 Z172 68)⟩,⟨(R Z1097 u30 30),(R Z4851 u78 78),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1969,(R Z5814 u124 124),Z1969,Z1969⟩,⟨(R u117 Z2843 117),(R Z6792 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z377 68),(R Z3988 u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1296,(R Z5155 u106 106),Z1296,Z1296⟩,⟨Z2138,Z6138,Z2138,Z2138⟩,⟨(R u121 Z2981 121),(R Z7028 u111 111),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4414,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1531,Z5524,Z1531,Z1531⟩,⟨Z2415,Z6384,Z2415,Z2415⟩,⟨(R u112 Z3293 112),(R (R Z7291 u64 64) u111 111),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨Z877,Z4689,Z877,Z877⟩,⟨Z1803,Z5697,Z1803,Z1803⟩,⟨Z2681,Z6602,Z2681,Z2681⟩,⟨Z3534,(R (R Z7627 u46 46) u111 111),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3614,(R Z7677 u64 64),(R u65 Z28 65)⟩,⟨(R u23 Z924 23),Z4732,(R u23 Z924 23),(R u23 Z924 23)⟩,⟨(R u68 Z1851 68),Z5730,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2735 53),(R Z6662 u111 111),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z228,Z3787,(R Z7822 u64 64),Z228⟩,⟨Z1122,(R (R Z4880 u78 78) u124 124),Z1122,Z1122⟩,⟨Z2013,(R Z5872 u124 124),Z2013,Z2013⟩,⟨(R u120 Z2907 120),Z6864,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨Z440,(R Z4044 u78 78),Z440,Z440⟩,⟨Z1338,Z5192,Z1338,Z1338⟩,⟨Z2223,Z6212,Z2223,Z2223⟩,⟨(R Z3075 u64 64),Z7107,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z644,(R Z4542 u124 124),Z644,Z644⟩,⟨(R u32 Z1614 32),Z5551,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u112 Z2506 112),(R Z6456 u30 30),(R u112 Z2506 112),(R u112 Z2506 112)⟩,⟨Z3359,(R (R Z7394 u46 46) u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3671,(R Z7723 u46 46),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z990 4),(R Z4790 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u53 Z1885 53),(R Z5760 u106 106),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2752 117),(R (R Z6700 u46 46) u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z276 u78 78),Z3841,(R (R (R Z7850 u46 46) u64 64) u111 111),(R Z276 u78 78)⟩,⟨(R u23 Z1154 23),Z5087,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R (R Z2055 u48 48) u56 56),Z6002,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u121 Z2930 121),(R Z6922 u30 30),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z493,Z4184,Z493,Z493⟩,⟨(R u91 Z1391 91),Z5367,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2256,Z6274,Z2256,Z2256⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z7144 u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u79 Z739 79),(R Z4585 u106 106),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1712,Z5579,Z1712,Z1712⟩,⟨Z2601,Z6502,Z2601,Z2601⟩,⟨Z3422,(R Z7464 u46 46),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3712,(R (R Z7758 u30 30) u64 64),(R u68 Z160 68)⟩,⟨(R u53 (R u23 Z1038 23) 53),(R Z4825 u78 78),(R u53 (R u23 Z1038 23) 53),(R u53 (R u23 Z1038 23) 53)⟩,⟨(R Z1945 u46 46),Z5790,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2788 117),Z6746,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3878,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1256 u27 27),(R Z5138 u106 106),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨(R u57 Z2089 57),(R Z6086 u46 46),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2947 57),(R Z7006 u111 111),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4379,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1471 u30 30),(R Z5394 u124 124),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2342 u111 111),(R Z6334 u46 46),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3211,(R Z7228 u30 30),Z3211,Z3211⟩⟩,⟨⟨Z811,Z4619,Z811,Z811⟩,⟨(R Z1764 u106 106),(R Z5670 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2649,(R (R Z6554 u30 30) u46 46),Z2649,Z2649⟩,⟨Z3472,(R (R Z7530 u30 30) u64 64),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3739,(R (R Z7793 u46 46) u64 64),(R u1 Z176 1)⟩,⟨(R Z1101 u30 30),(R Z4857 u78 78),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1973,Z5826,Z1973,Z1973⟩,⟨(R u120 Z2891 120),(R Z6829 u30 30),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨Z387,(R Z4008 u78 78),Z387,Z387⟩,⟨(R Z1313 u30 30),(R Z5162 u124 124),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R Z2159 u46 46),(R Z6153 u46 46),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z3001 57),(R (R Z7035 u64 64) u111 111),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4419,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R Z1547 u78 78) u96 96),Z5531,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R (R Z2426 u15 15) u48 48),(R Z6398 u64 64),(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩,⟨Z3318,(R Z7322 u30 30),Z3318,Z3318⟩⟩,⟨⟨Z887,(R Z4698 u124 124),Z887,Z887⟩,⟨Z1814,(R Z5706 u124 124),Z1814,Z1814⟩,⟨(R u120 Z2693 120),(R Z6614 u46 46),(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3540,(R Z7639 u46 46),Z3540,Z3540⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40321 ok40321)
