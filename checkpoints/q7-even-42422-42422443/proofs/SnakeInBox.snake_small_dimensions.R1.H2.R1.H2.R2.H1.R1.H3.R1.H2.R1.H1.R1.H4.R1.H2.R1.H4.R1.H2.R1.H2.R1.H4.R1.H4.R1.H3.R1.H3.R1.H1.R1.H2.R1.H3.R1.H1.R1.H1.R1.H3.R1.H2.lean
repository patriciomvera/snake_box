import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s30563 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539279) (lf 7674593220167616217120) (lf 90117)) (node (lf 12013854883) (lf 1008900880973791260) (lf 12013854883) (lf 12013854883)) (node (lf 97926681115943860034904068) (lf 117655797940302) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 57731273252903) (lf 6936642381429482881036) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1384581) (lf 3441021) (lf 990899681167441956) (lf 1384581)) (node (lf 11611234443) (lf 86867056181278) (lf 11611234443) (lf 11611234443)) (node (lf 121509793849541) (lf 15436021862) (lf 121509793849541) (lf 121509793849541)) (node (lf 16980484269) (lf 6493920524759159963662) (lf 16980484269) (lf 16980484269))) (node (node (lf 14026940557) (lf 1135001673023848492) (lf 999903583497863228) (lf 14026940557)) (node (lf 1466419) (lf 9371756733043346669614) (lf 1466419) (lf 1466419)) (node (lf 12618104419007622332438) (lf 1022418280549646358) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 13872496543863466164280) (lf 1044956069359321102) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14563942553) (lf 688133) (lf 14563942553) (lf 14563942553)) (node (lf 1548349) (lf 126455917625396) (lf 1548349) (lf 1548349)) (node (lf 123710025162911) (lf 1022425979412856888) (lf 123710025162911) (lf 123710025162911)) (node (lf 3326231) (lf 990910675210141716) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1335429) (lf 3293529) (lf 7674674284960909033504) (lf 1335429)) (node (lf 125906229502117) (lf 138546787041308) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217821732469624815622) (lf 14362001492) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870067985174806694) (lf 6936696424625011425292) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 11476787339) (lf 98965106622492) (lf 7010609516003201613862) (lf 11476787339)) (node (lf 97318390243469) (lf 119857371365406) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854107422429315212) (lf 1022418279878557708) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974931) (lf 6789122473134578204686) (lf 974931) (lf 974931))) (node (node (lf 14161207443) (lf 981883683873701940) (lf 999917877283455038) (lf 14161207443)) (node (lf 64324987297813) (lf 11677630510) (lf 64324987297813) (lf 64324987297813)) (node (lf 8191327264458147414166) (lf 1022421579755667488) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980353213) (lf 7010483405318030360596) (lf 16980353213) (lf 16980353213))) (node (node (lf 1302559) (lf 1026940570734198874) (lf 1302559) (lf 1302559)) (node (lf 139100905971885) (lf 14362001462) (lf 139100905971885) (lf 139100905971885)) (node (lf 123710025212121) (lf 124809335242812) (lf 123710025212121) (lf 123710025212121)) (node (lf 3162407) (lf 6125057705276382412822) (lf 3162407) (lf 3162407)))) (node (node (node (lf 565253) (lf 3457381) (lf 7674728328156437577760) (lf 565253)) (node (lf 127005338427555) (lf 1026938369496236060) (lf 127005338427555) (lf 127005338427555)) (node (lf 5973286981) (lf 981902374564741206) (lf 5973286981) (lf 5973286981)) (node (lf 128108541313192) (lf 6936768482219049484300) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 918828891648401540) (lf 8053293063) (lf 990896383437815856) (lf 918828891648401540)) (node (lf 61026184060967) (lf 8264952087519248678956) (lf 61026184060967) (lf 61026184060967)) (node (lf 123709085556937) (lf 1022413881966198798) (lf 123709085556937) (lf 123709085556937)) (node (lf 8389599349) (lf 999890386271125518) (lf 8389599349) (lf 8389599349))) (node (node (lf 47832447049751) (lf 9060384822) (lf 999917878491414608) (lf 47832447049751)) (node (lf 34638441930803) (lf 98961684086836) (lf 34638441930803) (lf 34638441930803)) (node (lf 123709622509769) (lf 1022431475628900388) (lf 123709622509769) (lf 123709622509769)) (node (lf 3162371) (lf 6789149498030877360148) (lf 3162371) (lf 3162371))) (node (node (lf 122606352326799) (lf 125353252028516) (lf 122606352326799) (lf 122606352326799)) (node (lf 140200551768223) (lf 138546787582006) (lf 140200551768223) (lf 140200551768223)) (node (lf 123709622460577) (lf 1022431477910601798) (lf 123709622460577) (lf 123709622460577)) (node (lf 3473717) (lf 990893083158052886) (lf 3473717) (lf 3473717)))) (node (node (node (lf 204807) (lf 3482023) (lf 1044957170078908448) (lf 204807)) (node (lf 7046897705) (lf 138546787581980) (lf 7046897705) (lf 7046897705)) (node (lf 5302231115) (lf 125358956118106) (lf 5302231115) (lf 5302231115)) (node (lf 1958059) (lf 8560136003903971360780) (lf 1958059) (lf 1958059))) (node (node (lf 1140973581) (lf 1134993975837704197) (lf 990896383974686776) (lf 1140973581)) (node (lf 8781505959783715651750) (lf 123156845821996) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698569923) (lf 1022418280415428628) (lf 14698569923) (lf 14698569923)) (node (lf 8121147495) (lf 990896381156114446) (lf 8121147495) (lf 8121147495))) (node (node (lf 3825410071) (lf 1135019265344110668) (lf 3825410071) (lf 3825410071)) (node (lf 66524279136297) (lf 1144013269855010868) (lf 66524279136297) (lf 66524279136297)) (node (lf 14967070931) (lf 1022418282294476848) (lf 14967070931) (lf 14967070931)) (node (lf 3260685) (lf 7674692292762348781588) (lf 3260685) (lf 3260685))) (node (node (lf 10625473221738958618640) (lf 17046757502) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 855787295642878112) (lf 125358016593996) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 107598678076773038304280644) (lf 127558584352872) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3178821) (lf 999913476552523798) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 155655) (lf 3375445) (lf 6789194540624220913696) (lf 155655)) (node (lf 88253503491431971867082756) (lf 11677319196) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 918844288368394372) (lf 15033172046) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 135805726957799) (lf 990873291277369356) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1646737) (lf 3359103) (lf 1044956070835716132) (lf 1646737)) (node (lf 1400971) (lf 112160789856286) (lf 1400971) (lf 1400971)) (node (lf 130306155323589) (lf 17046683768) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449927759) (lf 7674512145478718750734) (lf 7449927759) (lf 7449927759))) (node (node (lf 7674638256168252850316) (lf 95666571952174) (lf 990910677894496316) (lf 7674638256168252850316)) (node (lf 12148170915) (lf 981880382318624814) (lf 12148170915) (lf 12148170915)) (node (lf 135804653084887) (lf 1022425977131155478) (lf 135804653084887) (lf 135804653084887)) (node (lf 1024123) (lf 6789077440436839301140) (lf 1024123) (lf 1024123))) (node (node (lf 1302667) (lf 138547391594580) (lf 1302667) (lf 1302667)) (node (lf 68723570745373) (lf 139650057355316) (lf 68723570745373) (lf 68723570745373)) (node (lf 140202699579551) (lf 124809335210040) (lf 140202699579551) (lf 140202699579551)) (node (lf 3490079) (lf 1044956069761974292) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1335431) (lf 3440987) (lf 8560118000500578123808) (lf 1335431)) (node (lf 8412526040113556504708) (lf 13690830876) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127008023044291) (lf 1144034160575987796) (lf 127008023044291) (lf 127008023044291)) (node (lf 57731273498665) (lf 990879888347234316) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1155085) (lf 8926167068) (lf 990896382766727206) (lf 1155085)) (node (lf 103915460010125) (lf 125354929586206) (lf 103915460010125) (lf 103915460010125)) (node (lf 12322785372643846045710) (lf 1022424876948422668) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 2023669) (lf 7969714093854136991758) (lf 2023669) (lf 2023669))) (node (node (lf 46731190509587) (lf 12080685108) (lf 999907982081310788) (lf 46731190509587)) (node (lf 101716973740197) (lf 119858445107246) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798001593970114710) (lf 1022435873407041568) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14093884496544902529086) (lf 7969714097152671875092) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 34636696838159) (lf 14630838362) (lf 34636696838159) (lf 34636696838159)) (node (lf 69823216672799) (lf 15033172022) (lf 69823216672799) (lf 69823216672799)) (node (lf 15101321433) (lf 1044959920737026108) (lf 15101321433) (lf 15101321433)) (node (lf 3309863) (lf 6789149499130388987926) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1613957) (lf 3457383) (lf 7969885240535582031904) (lf 1613957)) (node (lf 1035923583082487942) (lf 14630469660) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 7047159881) (lf 9298167937122211463254) (lf 7047159881) (lf 7047159881)) (node (lf 893003) (lf 6936804511016068513804) (lf 893003) (lf 893003))) (node (node (lf 43433863667727) (lf 139646903238684) (lf 7674737344151785357360) (lf 43433863667727)) (node (lf 34637770711055) (lf 1144008871808253996) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912656949392) (lf 1022424877082640398) (lf 114912656949392) (lf 114912656949392)) (node (lf 8389566565) (lf 990888684574605326) (lf 8389566565) (lf 8389566565))) (node (node (lf 84023517546408279848181766) (lf 442375) (lf 122060556402776) (lf 84023517546408279848181766)) (node (lf 34638441930775) (lf 98961684283444) (lf 34638441930775) (lf 34638441930775)) (node (lf 123159866687640) (lf 1044959919126413348) (lf 123159866687640) (lf 123159866687640)) (node (lf 3449251) (lf 6936768486617095995412) (lf 3449251) (lf 3449251))) (node (node (lf 12819095695) (lf 15435874311) (lf 12819095695) (lf 12819095695)) (node (lf 1564857) (lf 1008918473160163404) (lf 1564857) (lf 1564857)) (node (lf 1859683) (lf 1044959921408114758) (lf 1859683) (lf 1859683)) (node (lf 3178809) (lf 999902481436082198) (lf 3178809) (lf 3178809)))) (node (node (node (lf 335889) (lf 3506547) (lf 6936804524210208047140) (lf 335889)) (node (lf 15637749927) (lf 94568603549726) (lf 15637749927) (lf 15637749927)) (node (lf 13758980291) (lf 138553095848026) (lf 13758980291) (lf 13758980291)) (node (lf 1071986468854513834) (lf 8560145011103226118156) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 2214731789) (lf 810742499852582956) (lf 990900782021263416) (lf 2214731789)) (node (lf 8781505959233624260750) (lf 126455380754476) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48933972254741) (lf 1022424877485293588) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523800663) (lf 8560172033800502018062) (lf 8523800663) (lf 8523800663))) (node (node (lf 5972893717) (lf 123154362794062) (lf 5972893717) (lf 5972893717)) (node (lf 11511308765289750265880) (lf 9298122882434240004148) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 139103322218715) (lf 1022424879364341808) (lf 139103322218715) (lf 139103322218715)) (node (lf 3244303) (lf 8560136008302017871892) (lf 3244303) (lf 3244303))) (node (node (lf 10805829785) (lf 139646903238776) (lf 10805829785) (lf 10805829785)) (node (lf 13624713411) (lf 139651667968076) (lf 13624713411) (lf 13624713411)) (node (lf 130307766132933) (lf 6789041407241773760524) (lf 130307766132933) (lf 130307766132933)) (node (lf 3342661) (lf 1044956069896192022) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 286731) (lf 3359063) (lf 7969786161343779700768) (lf 286731)) (node (lf 95119098552483) (lf 1026919677798285340) (lf 95119098552483) (lf 95119098552483)) (node (lf 1026932878649892996) (lf 983118) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 135805324288167) (lf 6493929530858903093260) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 7379454317793767374980) (lf 3473791) (lf 990888686185218086) (lf 7379454317793767374980)) (node (lf 33538393350157) (lf 10603839518) (lf 33538393350157) (lf 33538393350157)) (node (lf 130306960629957) (lf 1022395190134030348) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449731119) (lf 5903633721598635327502) (lf 7449731119) (lf 7449731119))) (node (node (lf 5570207763) (lf 1135002772669693998) (lf 7969876249829001691198) (lf 5570207763)) (node (lf 1482805) (lf 1144009971319881774) (lf 1482805) (lf 1482805)) (node (lf 122609976631495) (lf 124809469149206) (lf 122609976631495) (lf 122609976631495)) (node (lf 68727329366077) (lf 990874391325884436) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 119857371824266) (lf 1026938371845161046) (lf 119857371824266) (lf 119857371824266)) (node (lf 1548461) (lf 117653516173366) (lf 1548461) (lf 1548461)) (node (lf 1144037465621479582) (lf 882808887701962812) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3244321) (lf 6936696430122569564182) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1597579) (lf 3318163) (lf 7969840204539308245024) (lf 1597579)) (node (lf 56628540203047) (lf 639004) (lf 56628540203047) (lf 56628540203047)) (node (lf 1035945575462789254) (lf 15301640276) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 13282128667113555558440) (lf 6936714439023520940044) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 81000834017446539126980612) (lf 125353251864604) (lf 990906278371524646) (lf 81000834017446539126980612)) (node (lf 8707655931444491223180) (lf 138549069316126) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1712209) (lf 124809334849548) (lf 1712209) (lf 1712209)) (node (lf 2023651) (lf 7305649321597894688782) (lf 2023651) (lf 2023651))) (node (node (lf 83418980840614172431630340) (lf 1135006071070359604) (lf 8560226106682844512324) (lf 83418980840614172431630340)) (node (lf 101716973625493) (lf 125356003328046) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106603545) (lf 1022408385884373028) (lf 48934106603545) (lf 48934106603545)) (node (lf 17114783967) (lf 6789140490831622602772) (lf 17114783967) (lf 17114783967))) (node (node (lf 1288063580368977934) (lf 15033171973) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1564831) (lf 15301640246) (lf 1564831) (lf 1564831)) (node (lf 15101321377) (lf 122058542178366) (lf 15101321377) (lf 15101321377)) (node (lf 3457327) (lf 7969741119849947774998) (lf 3457327) (lf 3457327)))) (node (node (node (lf 319495) (lf 3260777) (lf 990906277968871456) (lf 319495)) (node (lf 3288670247) (lf 123153356161052) (lf 3288670247) (lf 3288670247)) (node (lf 15638012103) (lf 126458199326806) (lf 15638012103) (lf 15638012103)) (node (lf 614443) (lf 7969822179145682452492) (lf 614443) (lf 614443))) (node (node (lf 81605370723245044590043142) (lf 86870478733342) (lf 990910677089189936) (lf 81605370723245044590043142)) (node (lf 97318524477583) (lf 1144008871808450604) (lf 97318524477583) (lf 97318524477583)) (node (lf 1728595) (lf 124809334865934) (lf 1728595) (lf 1728595)) (node (lf 7852564533) (lf 990893082621181966) (lf 7852564533) (lf 7852564533))) (node (node (lf 711652314142883974) (lf 139646903238710) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 34638307581975) (lf 98964100202548) (lf 34638307581975) (lf 34638307581975)) (node (lf 1794139) (lf 1022420480646676518) (lf 1794139) (lf 1794139)) (node (lf 3211529) (lf 6936804515414115024916) (lf 3211529) (lf 3211529))) (node (node (lf 122608365592727) (lf 1144040758250029158) (lf 122608365592727) (lf 122608365592727)) (node (lf 12685090993) (lf 112158239785036) (lf 12685090993) (lf 12685090993)) (node (lf 811043) (lf 1044959922079203408) (lf 811043) (lf 811043)) (node (lf 3244349) (lf 999903580947726358) (lf 3244349) (lf 3244349)))) (node (node (node (lf 598057) (lf 3424633) (lf 7969822192339821985828) (lf 598057)) (node (lf 12416589993) (lf 783713202218582046) (lf 12416589993) (lf 12416589993)) (node (lf 14698504331) (lf 126458870415456) (lf 14698504331) (lf 14698504331)) (node (lf 7315693613) (lf 990900779068473356) (lf 7315693613) (lf 7315693613))) (node (node (lf 5436088337) (lf 94567060324396) (lf 999913478834225208) (lf 5436088337)) (node (lf 1369121227842846736) (lf 139649520484396) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 102762974708232082422267924) (lf 1022435872601735188) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7986667575) (lf 999907978457432078) (lf 7986667575) (lf 7986667575))) (node (node (lf 10268893333) (lf 638983) (lf 10268893333) (lf 10268893333)) (node (lf 101716906541208) (lf 8486511179185817124916) (lf 101716906541208) (lf 101716906541208)) (node (lf 138553499295962) (lf 124809335144496) (lf 138553499295962) (lf 138553499295962)) (node (lf 3227925) (lf 8560145015501272629268) (lf 3227925) (lf 3227925))) (node (node (lf 1335331) (lf 1008893184392282140) (lf 1335331) (lf 1335331)) (node (lf 8338874188302428700867) (lf 688206) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 134706081079461) (lf 7969633027961332547596) (lf 134706081079461) (lf 134706081079461)) (node (lf 3293511) (lf 6936714450018637217824) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 548899) (lf 3178841) (lf 6936804522011184791584) (lf 548899)) (node (lf 125906229436579) (lf 1135006070465789980) (lf 125906229436579) (lf 125906229436579)) (node (lf 47834057990211) (lf 1144052852273938510) (lf 47834057990211) (lf 47834057990211)) (node (lf 9076870068535266394310) (lf 999881590043754508) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1155211) (lf 86870478536732) (lf 7305739406784581795878) (lf 1155211)) (node (lf 97318390292645) (lf 1144001175227105310) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854109071898132676) (lf 1022407284762116108) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139654017630382) (lf 990874390923231246) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 12013707411) (lf 98961281417223) (lf 7969930293024530235454) (lf 12013707411)) (node (lf 33538930286613) (lf 11677581358) (lf 33538930286613) (lf 33538930286613)) (node (lf 122609976533143) (lf 1022413883174158368) (lf 122609976533143) (lf 122609976533143)) (node (lf 1711436586065690684) (lf 6125039689778361270292) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 33537050976269) (lf 117655797940229) (lf 33537050976269) (lf 33537050976269)) (node (lf 16980091053) (lf 123151745450038) (lf 16980091053) (lf 16980091053)) (node (lf 53332287299617) (lf 1022431477239513148) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195173) (lf 7674566193072293806102) (lf 3195173) (lf 3195173)))) (node (node (node (lf 7158066364012550996100) (lf 3490145) (lf 7674701306558673305632) (lf 7158066364012550996100)) (node (lf 88859811120685952419553286) (lf 688156) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5436416071) (lf 17046683732) (lf 5436416071) (lf 5436416071)) (node (lf 128108541542600) (lf 7674593209172499939340) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 774698310208405636) (lf 1089564) (lf 7674674293757002055728) (lf 774698310208405636)) (node (lf 1433647) (lf 8264925065921484406828) (lf 1433647) (lf 1433647)) (node (lf 101553310987325458780586000) (lf 1022399588314824718) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1859763) (lf 7010510423617259749390) (lf 1859763) (lf 1859763))) (node (node (lf 810731505810817156) (lf 1144013270459334708) (lf 990910678565584966) (lf 810731505810817156)) (node (lf 9002857885867424759956) (lf 138550143057966) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103971162662587912732344344) (lf 1022420480512458788) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2089213) (lf 7969732111551181389844) (lf 2089213) (lf 2089213))) (node (node (lf 14966595743) (lf 1135030260460388448) (lf 14966595743) (lf 14966595743)) (node (lf 17114325151) (lf 1144040757645852726) (lf 17114325151) (lf 17114325151)) (node (lf 15101305041) (lf 1022435875822960708) (lf 15101305041) (lf 15101305041)) (node (lf 3260721) (lf 990888685111476246) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1368199) (lf 3391851) (lf 999917875270189088) (lf 1368199)) (node (lf 3825541157) (lf 15435874332) (lf 3825541157) (lf 3825541157)) (node (lf 14564335817) (lf 139652339056726) (lf 14564335817) (lf 14564335817)) (node (lf 1941707) (lf 7674692288364302270476) (lf 1941707) (lf 1941707))) (node (node (lf 783705509597364358) (lf 10604290078) (lf 7674692312553558081592) (lf 783705509597364358)) (node (lf 96218744414351) (lf 9298122878036193493036) (lf 96218744414351) (lf 96218744414351)) (node (lf 6107619411) (lf 1022405086275698708) (lf 6107619411) (lf 6107619411)) (node (lf 16443547829) (lf 990895281644470286) (lf 16443547829) (lf 16443547829))) (node (node (lf 963857191810515078) (lf 13691297868) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 93696104730989123407757334) (lf 1026919677798547508) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1558312547387064394) (lf 1022435873809694758) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3326217) (lf 990893083023835156) (lf 3326217) (lf 3326217))) (node (node (lf 18144022470673) (lf 16912539772) (lf 18144022470673) (lf 18144022470673)) (node (lf 12416589985) (lf 119860458373196) (lf 12416589985) (lf 12416589985)) (node (lf 1859747) (lf 1044959922616074328) (lf 1859747) (lf 1859747)) (node (lf 3244351) (lf 990900779739562006) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1384583) (lf 3219847) (lf 7969840206738331500580) (lf 1384583)) (node (lf 3154485291) (lf 9371729702649489375262) (lf 3154485291) (lf 3154485291)) (node (lf 12249124497688531386436) (lf 1035953266674679908) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16980484325) (lf 122060555780108) (lf 16980484325) (lf 16980484325))) (node (node (lf 11879456911) (lf 11543814188) (lf 1044956072177893432) (lf 11879456911)) (node (lf 11879702673) (lf 810743595673223214) (lf 11879702673) (lf 11879702673)) (node (lf 48934106488855) (lf 1044959918052671508) (lf 48934106488855) (lf 48934106488855)) (node (lf 139654554501334) (lf 8560226076996030562318) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 10805780629) (lf 139647037456462) (lf 10805780629) (lf 10805780629)) (node (lf 1564851) (lf 8486529193584326639668) (lf 1564851) (lf 1564851)) (node (lf 123710025195735) (lf 1022420481854636088) (lf 123710025195735) (lf 123710025195735)) (node (lf 3162391) (lf 990900779605344276) (lf 3162391) (lf 3162391))) (node (node (lf 11208532131) (lf 810742494416699420) (lf 11208532131) (lf 11208532131)) (node (lf 55531042086981) (lf 1008923970718318670) (lf 55531042086981) (lf 55531042086981)) (node (lf 8707908163813707907236) (lf 5903624713299868942348) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3490125) (lf 8560027928508030550048) (lf 3490125) (lf 3490125)))))) (node (node (node (node (node (lf 155653) (lf 3244369) (lf 990883188224344096) (lf 155653)) (node (lf 8338730055520019054755) (lf 11543085084) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 112713432342723) (lf 1135024762163740750) (lf 112713432342723) (lf 112713432342723)) (node (lf 108203214782563847118798918) (lf 7010429357724455305228) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1646725) (lf 3473789) (lf 8560226089090658467876) (lf 1646725)) (node (lf 1433771) (lf 10603642910) (lf 1433771) (lf 1433771)) (node (lf 112713566560397) (lf 138553901154406) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906480301) (lf 6789068429939049660430) (lf 15906480301) (lf 15906480301))) (node (node (lf 11879587985) (lf 1144008872278605868) (lf 990899682778054716) (lf 11879587985)) (node (lf 3691421747) (lf 918829986595913774) (lf 3691421747) (lf 3691421747)) (node (lf 122610110882003) (lf 846759199962005526) (lf 122610110882003) (lf 122610110882003)) (node (lf 13872496543863466033208) (lf 1044957168870948878) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 14564139161) (lf 1089620) (lf 14564139161) (lf 14564139161)) (node (lf 33538661785629) (lf 9371981916323250487348) (lf 33538661785629) (lf 33538661785629)) (node (lf 140202833862815) (lf 1022431476971077688) (lf 140202833862815) (lf 140202833862815)) (node (lf 3490077) (lf 999917874464882708) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597573) (lf 3342681) (lf 7969822190140798730272) (lf 1597573)) (node (lf 6641602578041397330052) (lf 139646432886812) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 98531217821735768159698950) (lf 117655797940308) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1908841) (lf 7010483400919983849484) (lf 1908841) (lf 1908841))) (node (node (lf 13624270987) (lf 8925921308) (lf 990895283255083046) (lf 13624270987)) (node (lf 130304007577765) (lf 8486511167091189219358) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854109071898083468) (lf 846753702403866636) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 811091) (lf 6936696425724523053070) (lf 811091) (lf 811091))) (node (node (lf 1466515) (lf 1008905281637974068) (lf 122060556189758) (lf 1466515)) (node (lf 93091568025198314593337380) (lf 1135002771931168814) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076798002144061571222) (lf 1022424878290599968) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1139544861982818492) (lf 7231844334202947633172) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 18144022421519) (lf 1026940570868416602) (lf 18144022421519) (lf 18144022421519)) (node (lf 1564735) (lf 117655797940278) (lf 1564735) (lf 1564735)) (node (lf 15101321437) (lf 122058407960636) (lf 15101321437) (lf 15101321437)) (node (lf 3211559) (lf 990882088041611286) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1155205) (lf 3506533) (lf 7969876233336327274528) (lf 1155205)) (node (lf 783718705347707014) (lf 1035945568885194780) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 7047028805) (lf 8412724221582542372950) (lf 7047028805) (lf 7047028805)) (node (lf 128108407095464) (lf 7674638245168773726220) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 1171471) (lf 9060679708) (lf 999903582692556848) (lf 1171471)) (node (lf 34637904994319) (lf 98967589650476) (lf 34637904994319) (lf 34637904994319)) (node (lf 123709085556881) (lf 1022418280012775438) (lf 123709085556881) (lf 123709085556881)) (node (lf 8121131109) (lf 6936768483318561112078) (lf 8121131109) (lf 8121131109))) (node (node (lf 84022336846697872777953286) (lf 125353251864630) (lf 8560262142076933308496) (lf 84022336846697872777953286)) (node (lf 31339772796967) (lf 12080037940) (lf 31339772796967) (lf 31339772796967)) (node (lf 123709622509721) (lf 1022435873675477028) (lf 123709622509721) (lf 123709622509721)) (node (lf 3195139) (lf 7010510426915794632724) (lf 3195139) (lf 3195139))) (node (node (lf 10671546511) (lf 125352379449351) (lf 10671546511) (lf 10671546511)) (node (lf 1564861) (lf 139646433427510) (lf 1564861) (lf 1564861)) (node (lf 15101272225) (lf 1022435875957178438) (lf 15101272225) (lf 15101272225)) (node (lf 3424567) (lf 999900282412793878) (lf 3424567) (lf 3424567)))) (node (node (node (lf 335879) (lf 3359091) (lf 6789194542823244169252) (lf 335879)) (node (lf 11342766245) (lf 139646433427484) (lf 11342766245) (lf 11342766245)) (node (lf 6107537483) (lf 126458467762266) (lf 6107537483) (lf 6107537483)) (node (lf 1859787) (lf 7674701295563557027852) (lf 1859787) (lf 1859787))) (node (node (lf 2214731791) (lf 1134993975837704199) (lf 999903583229427768) (lf 2214731791)) (node (lf 8781442908838841073806) (lf 9298167914032467279916) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 981902380672499858) (lf 846758100450377748) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8121147479) (lf 999903580410855438) (lf 8121147479) (lf 8121147479))) (node (node (lf 5972893719) (lf 9060384846) (lf 5972893719) (lf 5972893719)) (node (lf 66524279136281) (lf 8265105214304626065460) (lf 66524279136281) (lf 66524279136281)) (node (lf 14967070923) (lf 846773493613166640) (lf 14967070923) (lf 14967070923)) (node (lf 3293453) (lf 7969840197942238478356) (lf 3293453) (lf 3293453))) (node (node (lf 87046200935750735069642768) (lf 138546787581957) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 4765294659) (lf 126457528238156) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076773038304280612) (lf 5903597691702104670220) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3195205) (lf 990910675344359446) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 286727) (lf 3391829) (lf 6936768493214165762080) (lf 286727)) (node (lf 88255274378863047984037892) (lf 1144009971319816220) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412634141899923931268) (lf 1135030259721961550) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407277777095) (lf 999880490532110348) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1384601) (lf 3383707) (lf 6789194543922755797030) (lf 1384601)) (node (lf 1417261) (lf 9371864810638310735902) (lf 1417261) (lf 1417261)) (node (lf 114912724033677) (lf 139654889193596) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449927727) (lf 7969660050658608447502) (lf 7449927727) (lf 7449927727))) (node (node (lf 1204243) (lf 11677319173) (lf 999917877149237308) (lf 1204243)) (node (lf 12148170899) (lf 1008901980485500974) (lf 12148170899) (lf 12148170899)) (node (lf 122610110881943) (lf 1022431474689376278) (lf 122610110881943) (lf 122610110881943)) (node (lf 1040507) (lf 6936651393026784149524) (lf 1040507) (lf 1040507))) (node (node (lf 1794207) (lf 139646903238740) (lf 1794207) (lf 1794207)) (node (lf 1423171020843745308) (lf 1144013269855305780) (lf 1423171020843745308) (lf 1423171020843745308)) (node (lf 1144037465621479638) (lf 124809469427768) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3522847) (lf 6125039690877872898070) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1597575) (lf 3473755) (lf 7010609512704666730528) (lf 1597575)) (node (lf 8412526040113757855876) (lf 112158239719452) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 963880284776317062) (lf 1035951066443415636) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 66527500755017) (lf 999887087601975308) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 42334217805837) (lf 117656804573212) (lf 999903582021468198) (lf 42334217805837)) (node (lf 130303739076749) (lf 9371972897029367824414) (lf 130303739076749) (lf 130303739076749)) (node (lf 12322920481182758551566) (lf 1022425976460066828) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 2007267) (lf 990879888481452046) (lf 2007267) (lf 2007267))) (node (node (lf 46732801187861) (lf 12080021511) (lf 8560181070686570725444) (lf 46732801187861)) (node (lf 101716973740181) (lf 9298140893534214635566) (lf 101716973740181) (lf 101716973740181)) (node (lf 1777753) (lf 124809335013408) (lf 1777753) (lf 1777753)) (node (lf 1720444884832141374) (lf 990879888884105236) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 1288047087694561294) (lf 119855828107354) (lf 1288047087694561294) (lf 1288047087694561294)) (node (lf 69823216607263) (lf 1135030259721961526) (lf 69823216607263) (lf 69823216607263)) (node (lf 123710025179297) (lf 1022424880303865918) (lf 123710025179297) (lf 123710025179297)) (node (lf 3440941) (lf 6936723451720333836310) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1105927) (lf 3178857) (lf 990900780410650656) (lf 1105927)) (node (lf 1035923583015338118) (lf 1144034160575987740) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13490512069) (lf 8486529212276024311894) (lf 13490512069) (lf 13490512069)) (node (lf 909411) (lf 7010591487311040937996) (lf 909411) (lf 909411))) (node (node (lf 81604190059559036492267526) (lf 810734803405406238) (lf 7969930285327948841008) (lf 81604190059559036492267526)) (node (lf 91277957943849737030778894) (lf 112161729380396) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 123159329734800) (lf 1022425976594284558) (lf 123159329734800) (lf 123159329734800)) (node (lf 8389566549) (lf 999895883829346318) (lf 8389566549) (lf 8389566549))) (node (node (lf 118207768879251) (lf 1105974) (lf 1044957173837004888) (lf 118207768879251)) (node (lf 31339772698647) (lf 963869282075787316) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311374549144) (lf 1022413883576811558) (lf 119311374549144) (lf 119311374549144)) (node (lf 3514795) (lf 7674638249566820237332) (lf 3514795) (lf 3514795))) (node (node (lf 14966579343) (lf 15436144742) (lf 14966579343) (lf 14966579343)) (node (lf 12819243169) (lf 1026932871938080844) (lf 12819243169) (lf 12819243169)) (node (lf 827491) (lf 1022435876628267088) (lf 827491) (lf 827491)) (node (lf 3227961) (lf 7674701301061115166742) (lf 3227961) (lf 3227961)))) (node (node (node (lf 598033) (lf 3252619) (lf 7010591500505180471332) (lf 598033)) (node (lf 11879653541) (lf 9297933719155262193694) (lf 11879653541) (lf 11879653541)) (node (lf 14698520779) (lf 139652607492186) (lf 14698520779) (lf 14698520779)) (node (lf 1941613) (lf 990899679556829196) (lf 1941613) (lf 1941613))) (node (node (lf 3288473613) (lf 810742494416699399) (lf 999907981276004408) (lf 3288473613)) (node (lf 1450033) (lf 9371981911925203976236) (lf 1450033) (lf 1450033)) (node (lf 12544308436063486623812) (lf 1022425976996937748) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 8523800631) (lf 7674737325460087685134) (lf 8523800631) (lf 8523800631))) (node (node (lf 3825475609) (lf 125353386082382) (lf 3825475609) (lf 3825475609)) (node (lf 11511308765289616048152) (lf 8412697181293080428596) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 139103053766861) (lf 936845486160740400) (lf 139103053766861) (lf 139103053766861)) (node (lf 3326223) (lf 7674701299961603538964) (lf 3326223) (lf 3326223))) (node (node (lf 10805829777) (lf 139647037456504) (lf 10805829777) (lf 10805829777)) (node (lf 14161584323) (lf 117653516222542) (lf 14161584323) (lf 14161584323)) (node (lf 130307766132901) (lf 7010402336126691033100) (lf 130307766132901) (lf 130307766132901)) (node (lf 3162439) (lf 1044957169407819798) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 548875) (lf 3408215) (lf 990888685782564896) (lf 548875)) (node (lf 125905424130211) (lf 1035926877187244060) (lf 125905424130211) (lf 125905424130211)) (node (lf 1630279) (lf 16912449614) (lf 1630279) (lf 1630279)) (node (lf 128108608413863) (lf 7010438364923710062604) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1138699) (lf 3506559) (lf 999895885439959078) (lf 1138699)) (node (lf 33538124849165) (lf 1008893184392724510) (lf 33538124849165) (lf 33538124849165)) (node (lf 121509793800333) (lf 1022398488668962828) (lf 121509793800333) (lf 121509793800333)) (node (lf 17114718439) (lf 6124994650483552600078) (lf 17114718439) (lf 17114718439))) (node (node (lf 3422740499) (lf 1144009971790233646) (lf 999906882167013438) (lf 3422740499)) (node (lf 31339638579221) (lf 918829987132964910) (lf 31339638579221) (lf 31339638579221)) (node (lf 122609976631447) (lf 1044959918186889238) (lf 122609976631447) (lf 122609976631447)) (node (lf 1711436586065756268) (lf 999881590580625428) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 18143888187405) (lf 1035945571099918422) (lf 18143888187405) (lf 18143888187405)) (node (lf 2072765) (lf 119852807864374) (lf 2072765) (lf 2072765)) (node (lf 1144037465621446814) (lf 1022424880169648188) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3277089) (lf 7010483406417541988374) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1335443) (lf 3375457) (lf 990895282852429856) (lf 1335443)) (node (lf 88858040197222780681601030) (lf 138546787237916) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1035945575395639430) (lf 15435874388) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 108807751456828358694338600) (lf 7674584201973245181964) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 81000834017453136398098436) (lf 125353386082332) (lf 990910676418101286) (lf 81000834017453136398098436)) (node (lf 8707709976289488486540) (lf 139648580960286) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 53331750412365) (lf 124809469067276) (lf 53331750412365) (lf 53331750412365)) (node (lf 2023635) (lf 7674584203072756809742) (lf 2023635) (lf 2023635))) (node (node (lf 83418980840616371656237060) (lf 1135006071204577332) (lf 8560262135479863541828) (lf 83418980840616371656237060)) (node (lf 134702591025301) (lf 9371972905825460846638) (lf 134702591025301) (lf 134702591025301)) (node (lf 66526963769431) (lf 1022413883442593828) (lf 66526963769431) (lf 66526963769431)) (node (lf 17114718431) (lf 6936714443421567451156) (lf 17114718431) (lf 17114718431))) (node (node (lf 10805829783) (lf 15033475168) (lf 10805829783) (lf 10805829783)) (node (lf 2089151) (lf 1144039658134208566) (lf 2089151) (lf 2089151)) (node (lf 123709890961617) (lf 1044959920871243838) (lf 123709890961617) (lf 123709890961617)) (node (lf 3178801) (lf 990883187553255446) (lf 3178801) (lf 3178801)))) (node (node (node (lf 581639) (lf 3309929) (lf 999913477223612448) (lf 581639)) (node (lf 3825541159) (lf 1135030259721961500) (lf 3825541159) (lf 3825541159)) (node (lf 14027399365) (lf 1035945570093285462) (lf 14027399365) (lf 14027399365)) (node (lf 109412288176133264657432618) (lf 990893082486964236) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 96217938927759) (lf 918821194462494750) (lf 122060556075056) (lf 96217938927759)) (node (lf 131403519221927) (lf 11543412780) (lf 131403519221927) (lf 131403519221927)) (node (lf 5839167571) (lf 124809469083662) (lf 5839167571) (lf 5839167571)) (node (lf 7852433461) (lf 999900281875922958) (lf 7852433461) (lf 7852433461))) (node (node (lf 7895918115861830975622) (lf 139647037456438) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 93696104730989123407855654) (lf 1144013269854961716) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1558312547387064394) (lf 1022424878693253158) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3227913) (lf 7231952420594004721684) (lf 3227913) (lf 3227913))) (node (node (lf 8191210140627843072142) (lf 1089656) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1548473) (lf 8265105227498765598796) (lf 1548473) (lf 1548473)) (node (lf 1876195) (lf 120960775381080) (lf 1876195) (lf 1876195)) (node (lf 3277117) (lf 7674728322658879438870) (lf 3277117) (lf 3277117)))) (node (node (node (lf 79791760605869320014184452) (lf 3449251) (lf 990893084097576996) (lf 79791760605869320014184452)) (node (lf 15637815465) (lf 8264925058224903012382) (lf 15637815465) (lf 15637815465)) (node (lf 1679437) (lf 15033368672) (lf 1679437) (lf 1679437)) (node (lf 8389501005) (lf 7969930265536739541004) (lf 8389501005) (lf 8389501005))) (node (node (lf 5436219409) (lf 94566926155820) (lf 990910677626060856) (lf 5436219409)) (node (lf 1369121227708629008) (lf 1144008871808794668) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 12544308434414017740820) (lf 120956211978260) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 17114783975) (lf 8560181040999756775438) (lf 17114783975) (lf 17114783975))) (node (node (lf 10805780631) (lf 1105998) (lf 10805780631) (lf 10805780631)) (node (lf 1564861) (lf 123157382692916) (lf 1564861) (lf 1564861)) (node (lf 1135030266232520908) (lf 124809469362224) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3277077) (lf 7969876226739257507860) (lf 3277077) (lf 3277077))) (node (node (lf 2617548835) (lf 10603446300) (lf 2617548835) (lf 2617548835)) (node (lf 1613893) (lf 8053751886) (lf 1613893) (lf 1613893)) (node (lf 134705543946405) (lf 990869992742436876) (lf 134705543946405) (lf 134705543946405)) (node (lf 3342663) (lf 7674584212968361459744) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211609) (lf 7010591498306157215776) (lf 77978150488493595035746308)) (node (lf 99517413531813) (lf 117653515976732) (lf 99517413531813) (lf 99517413531813)) (node (lf 56630687948871) (lf 1008923970718318676) (lf 56630687948871) (lf 56630687948871)) (node (lf 9076870068535266394278) (lf 8559964867118130970636) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 11476770955) (lf 94566925828124) (lf 7674674288259443916838) (lf 11476770955)) (node (lf 97318390292621) (lf 8265105202209998159902) (lf 97318390292621) (lf 97318390292621)) (node (lf 8117504253868195217548) (lf 1022408384273760268) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 974965) (lf 999881590177972238) (lf 974965) (lf 974965))) (node (node (lf 14161191059) (lf 98965106835508) (lf 990906279982137406) (lf 14161191059)) (node (lf 31339638464533) (lf 1135002771931119662) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804653068439) (lf 1022418281220735008) (lf 135804653068439) (lf 135804653068439)) (node (lf 14020088513050675347516) (lf 6493974571253223391252) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1279039888305586188) (lf 117656804851798) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12685058221) (lf 688182) (lf 12685058221) (lf 12685058221)) (node (lf 193520556769360) (lf 972880880249536572) (lf 193520556769360) (lf 193520556769360)) (node (lf 3227941) (lf 7969714098252183502870) (lf 3227941) (lf 3227941)))) (node (node (node (lf 106501) (lf 3514795) (lf 990896382364074016) (lf 106501)) (node (lf 96218610196643) (lf 8053751836) (lf 96218610196643) (lf 96218610196643)) (node (lf 5973286983) (lf 139646433427540) (lf 5973286983) (lf 5973286983)) (node (lf 128108541542568) (lf 7969741114352389636108) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 918813498284261508) (lf 229383) (lf 8560118009296671146032) (lf 918813498284261508)) (node (lf 26941189349415) (lf 95669054717996) (lf 26941189349415) (lf 26941189349415)) (node (lf 12396576851988690042896) (lf 1022405085873045518) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1728691) (lf 7231871352502177021966) (lf 1728691) (lf 1728691))) (node (node (lf 98966046916740) (lf 112159112134710) (lf 999917877820325958) (lf 98966046916740)) (node (lf 9002839869819446395028) (lf 139649654702126) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103972048106303450790821912) (lf 1022421580024102948) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 2089185) (lf 990882087907393556) (lf 2089185) (lf 2089185))) (node (node (lf 88521357582479) (lf 1035953267681312868) (lf 88521357582479) (lf 88521357582479)) (node (lf 12819226783) (lf 983094) (lf 12819226783) (lf 12819226783)) (node (lf 123709890896033) (lf 124809335308356) (lf 123709890896033) (lf 123709890896033)) (node (lf 3309873) (lf 999895884366217238) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1630343) (lf 3457387) (lf 8560262115688654241824) (lf 1630343)) (node (lf 7046766629) (lf 983068) (lf 7046766629) (lf 7046766629)) (node (lf 15638077641) (lf 1144031961552978006) (lf 15638077641) (lf 15638077641)) (node (lf 1941675) (lf 7969840193544191967244) (lf 1941675) (lf 1941675))) (node (node (lf 783713206245908614) (lf 10603446279) (lf 990895284463042616) (lf 783713206245908614)) (node (lf 105015105872015) (lf 9371909854331165917228) (lf 105015105872015) (lf 105015105872015)) (node (lf 14698602707) (lf 1022407285298987028) (lf 14698602707) (lf 14698602707)) (node (lf 138554908639412) (lf 999902480899211278) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 1253401) (lf 13690830855) (lf 1253401) (lf 1253401)) (node (lf 93696104730988573316399126) (lf 12080283700) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14967087323) (lf 124809335062566) (lf 14967087323) (lf 14967087323)) (node (lf 3178765) (lf 999900282278576148) (lf 3178765) (lf 3178765))) (node (node (lf 53328528793629) (lf 17046683653) (lf 53328528793629) (lf 53328528793629)) (node (lf 1515697) (lf 8412724216084984234060) (lf 1515697) (lf 1515697)) (node (lf 1876069) (lf 14899970147) (lf 1876069) (lf 1876069)) (node (lf 3277119) (lf 999907978994302998) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1646727) (lf 3375485) (lf 990895283120865316) (lf 1646727)) (node (lf 11745468587) (lf 98966650126366) (lf 11745468587) (lf 11745468587)) (node (lf 12249124496039062568972) (lf 15301804132) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 15906676941) (lf 1044956069225103372) (lf 15906676941) (lf 15906676941))) (node (node (lf 14026940559) (lf 11543085063) (lf 1044957171689521208) (lf 14026940559)) (node (lf 11879686313) (lf 8043591159733843034158) (lf 11879686313) (lf 11879686313)) (node (lf 12618104419557713788998) (lf 1022405086409916438) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 66528306077753) (lf 990910674807488526) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12416393365) (lf 119855827861588) (lf 12416393365) (lf 12416393365)) (node (lf 1564843) (lf 125356405981236) (lf 1564843) (lf 1564843)) (node (lf 140202833862875) (lf 1022421581366280248) (lf 140202833862875) (lf 140202833862875)) (node (lf 3211543) (lf 990906277163565076) (lf 3211543) (lf 3211543))) (node (node (lf 11476967587) (lf 94561624227868) (lf 11476967587) (lf 11476967587)) (node (lf 97926090784102505085681668) (lf 1026938369496236110) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9003056068993060733092) (lf 6051198665889813790732) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3440975) (lf 6789149504627947126816) (lf 3440975) (lf 3440975)))))) (node (node (node (node (node (lf 286725) (lf 3260753) (lf 999890387479085088) (lf 286725)) (node (lf 1351717) (lf 94566053412892) (lf 1351717) (lf 1351717)) (node (lf 125907571876035) (lf 1144031961552699470) (lf 125907571876035) (lf 125907571876035)) (node (lf 108203214782563847118798886) (lf 7231790286609372577804) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1253521) (lf 3506557) (lf 8560262117887677497380) (lf 1253521)) (node (lf 11745452171) (lf 86869472100382) (lf 11745452171) (lf 11745452171)) (node (lf 121509793849485) (lf 139653412798566) (lf 121509793849485) (lf 121509793849485)) (node (lf 1957999) (lf 6936642382528994508814) (lf 1957999) (lf 1957999))) (node (node (lf 14027071633) (lf 95661135872005) (lf 990906279847919676) (lf 14027071633)) (node (lf 3691405331) (lf 95662746550318) (lf 3691405331) (lf 3691405331)) (node (lf 119311441748119) (lf 1022420479572934678) (lf 119311441748119) (lf 119311441748119)) (node (lf 113643491687329514818043960) (lf 5903633724897170210836) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 7969822190145161576596) (lf 1106004) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 68723570810925) (lf 12080578612) (lf 68723570810925) (lf 68723570810925)) (node (lf 140202699612375) (lf 1022435875017654328) (lf 140202699612375) (lf 140202699612375)) (node (lf 3359007) (lf 8560262109091584475156) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1138823) (lf 3359067) (lf 990893083829141536) (lf 1138823)) (node (lf 8412490009117514285188) (lf 1026932871938015260) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 118210990497987) (lf 14630469716) (lf 118210990497987) (lf 118210990497987)) (node (lf 66527500755045) (lf 7305631306099873546252) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1400971) (lf 112159246352412) (lf 8560136018197622521894) (lf 1400971)) (node (lf 103915728511117) (lf 123155906297886) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535523106831) (lf 1022420478901846028) (lf 44535523106831) (lf 44535523106831)) (node (lf 679987) (lf 7305631307199385174030) (lf 679987) (lf 679987))) (node (node (lf 1728659) (lf 1026919680013271092) (lf 7674737355146901635140) (lf 1728659)) (node (lf 93091568025198314593337364) (lf 1144009971320127534) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076770979996205891734) (lf 1022425977802244128) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2089087) (lf 7305631310497920057364) (lf 2089087) (lf 2089087))) (node (node (lf 34636831121431) (lf 14630821978) (lf 34636831121431) (lf 34636831121431)) (node (lf 34638307647519) (lf 14630469686) (lf 34638307647519) (lf 34638307647519)) (node (lf 123710025212065) (lf 124809469460540) (lf 123710025212065) (lf 123710025212065)) (node (lf 3227943) (lf 999889287296352278) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1220741) (lf 3359079) (lf 990899680899006496) (lf 1220741)) (node (lf 8486285992611741450374) (lf 14362001436) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5973352521) (lf 8486511197877514797142) (lf 5973352521) (lf 5973352521)) (node (lf 909421) (lf 990888684440387596) (lf 909421) (lf 909421))) (node (node (lf 25840603766799) (lf 138547391594524) (lf 7674728336952530599984) (lf 25840603766799)) (node (lf 61026184060943) (lf 9371756731943835041836) (lf 61026184060943) (lf 61026184060943)) (node (lf 123159329734856) (lf 846754801915494414) (lf 123159329734856) (lf 123159329734856)) (node (lf 8121131093) (lf 7305703364793423233038) (lf 8121131093) (lf 8121131093))) (node (node (lf 84023517438318590189256710) (lf 442373) (lf 122060556337232) (lf 84023517438318590189256710)) (node (lf 31339772796951) (lf 918833285667848244) (lf 31339772796951) (lf 31339772796951)) (node (lf 123159866687688) (lf 124809335046180) (lf 123159866687688) (lf 123159866687688)) (node (lf 3227907) (lf 990883187419037716) (lf 3227907) (lf 3227907))) (node (node (lf 12819095703) (lf 15435874309) (lf 12819095703) (lf 12819095703)) (node (lf 12819308721) (lf 1144052852273938486) (lf 12819308721) (lf 12819308721)) (node (lf 15101206689) (lf 124809335324742) (lf 15101206689) (lf 15101206689)) (node (lf 3473719) (lf 7010609507207108591638) (lf 3473719) (lf 3473719)))) (node (node (node (lf 598023) (lf 3391859) (lf 7674638258362913259556) (lf 598023)) (node (lf 11879653543) (lf 1144052852273938460) (lf 11879653543) (lf 11879653543)) (node (lf 6107553867) (lf 1035947769116541018) (lf 6107553867) (lf 6107553867)) (node (lf 1859755) (lf 990896381021896716) (lf 1859755) (lf 1859755))) (node (node (lf 3288473615) (lf 1134993976576671774) (lf 7969876246530466807864) (lf 3288473615)) (node (lf 8781505959783715651726) (lf 125355869110316) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 48933972369429) (lf 1022420479438716948) (lf 48933972369429) (lf 48933972369429)) (node (lf 8121147447) (lf 7305793436785970806798) (lf 8121147447) (lf 8121147447))) (node (node (lf 2214797333) (lf 117656804573262) (lf 2214797333) (lf 2214797333)) (node (lf 11511025036863824265240) (lf 117659824472116) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 999920078253867210) (lf 1022420481317765168) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3162383) (lf 990895282047123476) (lf 3162383) (lf 3162383))) (node (node (lf 10625756950164884619280) (lf 138547391594616) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 5033730115) (lf 13691191372) (lf 5033730115) (lf 5033730115)) (node (lf 107598678076771388835266596) (lf 6124958620587021942796) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227973) (lf 999917874599100438) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 548871) (lf 3424597) (lf 7231916398394055458848) (lf 548871)) (node (lf 88255274414891845003001860) (lf 98959670804508) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1026930679425286276) (lf 15301640270) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 131407277777063) (lf 8559955859918876213260) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1646745) (lf 3408255) (lf 6936768496512700645414) (lf 1646745)) (node (lf 33538393350181) (lf 963857187447881758) (lf 33538393350181) (lf 33538393350181)) (node (lf 121510062301325) (lf 124805308178464) (lf 121510062301325) (lf 121510062301325)) (node (lf 8523735119) (lf 990873291411587086) (lf 8523735119) (lf 8523735119))) (node (node (lf 1543675923) (lf 11678031918) (lf 122060556173372) (lf 1543675923)) (node (lf 1466531) (lf 11677384750) (lf 1466531) (lf 1466531)) (node (lf 119311441649815) (lf 1022435872735952918) (lf 119311441649815) (lf 119311441649815)) (node (lf 1007707) (lf 7674521155976508391444) (lf 1007707) (lf 1007707))) (node (node (lf 1794195) (lf 139647037456468) (lf 1794195) (lf 1794195)) (node (lf 11658900734476825231388) (lf 112155823800374) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 1008928926708973726) (lf 1044959920468590648) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3178785) (lf 6493974572352735019030) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1204363) (lf 3490139) (lf 7305757417884556427296) (lf 1204363)) (node (lf 1368103) (lf 117653516173340) (lf 1368103) (lf 1368103)) (node (lf 1035937878814244998) (lf 15033172052) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 66527500738633) (lf 8560009903114404757516) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 80999653353768227677749252) (lf 123151744991239) (lf 999907980068044838) (lf 80999653353768227677749252)) (node (lf 6936768500368374268044) (lf 126454441230366) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12322920481182758518798) (lf 1022431474018287628) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 2007251) (lf 999887087736193038) (lf 2007251) (lf 2007251))) (node (node (lf 83417800140907063963435012) (lf 12080701492) (lf 7969930296323065118788) (lf 83417800140907063963435012)) (node (lf 99517816152213) (lf 123156980039726) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332287348821) (lf 124809469231136) (lf 53332287348821) (lf 53332287348821)) (node (lf 1720444884832075838) (lf 999887088138846228) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 1288063580436160534) (lf 1144034161180262490) (lf 1288063580436160534) (lf 1288063580436160534)) (node (lf 1432179319744348190) (lf 1144037459110920246) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 15101321425) (lf 1022431477373730878) (lf 15101321425) (lf 15101321425)) (node (lf 3457325) (lf 7231871356900223533078) (lf 3457325) (lf 3457325)))) (node (node (node (lf 122887) (lf 3211625) (lf 999907979665391648) (lf 122887)) (node (lf 1384489) (lf 1035951066443415580) (lf 1384489) (lf 1384489)) (node (lf 14027399367) (lf 125358687682646) (lf 14027399367) (lf 14027399367)) (node (lf 909387) (lf 7231952416195958210572) (lf 909387) (lf 909387))) (node (node (lf 81605370651179753903570950) (lf 86865042718725) (lf 990906279042613296) (lf 81605370651179753903570950)) (node (lf 97318524510375) (lf 963864884029276204) (lf 97318524510375) (lf 97318524510375)) (node (lf 123159329702032) (lf 1022431474152505358) (lf 123159329702032) (lf 123159329702032)) (node (lf 8389566517) (lf 7305739393590442262542) (lf 8389566517) (lf 8389566517))) (node (node (lf 118208171548823) (lf 138547391594550) (lf 127558248792168) (lf 118208171548823)) (node (lf 34638307680295) (lf 1008905279020580916) (lf 34638307680295) (lf 34638307680295)) (node (lf 1008925627905540248) (lf 1022418281623388198) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3383707) (lf 990888684977258516) (lf 3383707) (lf 3383707))) (node (node (lf 14966841503) (lf 1135033558995271782) (lf 14966841503) (lf 14966841503)) (node (lf 1564849) (lf 1035940071327039564) (lf 1564849) (lf 1564849)) (node (lf 843875) (lf 124809335406672) (lf 843875) (lf 843875)) (node (lf 3277113) (lf 7969849206241004863510) (lf 3277113) (lf 3277113)))) (node (node (node (lf 335897) (lf 3375481) (lf 7231952429390097743908) (lf 335897)) (node (lf 12416524453) (lf 9371720695450234617886) (lf 12416524453) (lf 12416524453)) (node (lf 13758980235) (lf 9372081016405773746266) (lf 13758980235) (lf 13758980235)) (node (lf 8389501029) (lf 7674737324360576057356) (lf 8389501029) (lf 8389501029))) (node (node (lf 5435957261) (lf 94566925910060) (lf 7969930289725995352120) (lf 5435957261)) (node (lf 11215841098488869093392) (lf 11543707692) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12544182333624451366932) (lf 936830092997951508) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 7986798679) (lf 7969885230639977381902) (lf 7986798679) (lf 7986798679))) (node (node (lf 5972959257) (lf 638981) (lf 5972959257) (lf 5972959257)) (node (lf 12416622761) (lf 119858847760436) (lf 12416622761) (lf 12416622761)) (node (lf 139103322218701) (lf 1022431476434206768) (lf 139103322218701) (lf 139103322218701)) (node (lf 3178773) (lf 990896381558767636) (lf 3178773) (lf 3178773))) (node (node (lf 15100813471) (lf 1144052852743716988) (lf 15100813471) (lf 15100813471)) (node (lf 13624729795) (lf 119852807913550) (lf 13624729795) (lf 13624729795)) (node (lf 134705812644005) (lf 7305550241306580729868) (lf 134705812644005) (lf 134705812644005)) (node (lf 3211591) (lf 6493992592248802672672) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 286739) (lf 3424599) (lf 999895885037305888) (lf 286739)) (node (lf 99517413499043) (lf 12080021532) (lf 99517413499043) (lf 99517413499043)) (node (lf 47834058006599) (lf 17046683726) (lf 47834058006599) (lf 47834058006599)) (node (lf 135805726941383) (lf 7969669056758351577100) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1006739467) (lf 1089543) (lf 8560081975002093977638) (lf 1006739467)) (node (lf 90673421238059478307651620) (lf 10603888670) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130305886822541) (lf 1022399588180606988) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040911023) (lf 7010438366023221690382) (lf 16040911023) (lf 16040911023))) (node (node (lf 10134659219) (lf 1144009971924451374) (lf 990900782423916606) (lf 10134659219)) (node (lf 33538661834773) (lf 112161863598126) (lf 33538661834773) (lf 33538661834773)) (node (lf 118211661586583) (lf 1022407286104293408) (lf 118211661586583) (lf 118211661586583)) (node (lf 14020088513050675347516) (lf 8559964871516177481748) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 33537319477269) (lf 14362386518) (lf 33537319477269) (lf 33537319477269)) (node (lf 12685058221) (lf 639030) (lf 12685058221) (lf 12685058221)) (node (lf 1144036915530088606) (lf 891816086956720188) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3293473) (lf 7231844335302459260950) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1597587) (lf 3408225) (lf 999902482107170848) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 117653516222492) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1646665) (lf 983124) (lf 1646665) (lf 1646665)) (node (lf 13282196222757367775272) (lf 6789149493632830849036) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 112711552835723) (lf 126452897726492) (lf 122060555993126) (lf 112711552835723)) (node (lf 8707709974640019669132) (lf 1144001175227400222) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535523155985) (lf 1044959917515800588) (lf 44535523155985) (lf 44535523155985)) (node (lf 2023603) (lf 6789149494732342476814) (lf 2023603) (lf 2023603))) (node (node (lf 810731505810817156) (lf 1144013270325116980) (lf 122060556238916) (lf 810731505810817156)) (node (lf 6936804533563976614036) (lf 126455514972206) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 66526963769429) (lf 1022418281489170468) (lf 66526963769429) (lf 66526963769429)) (node (lf 17114587327) (lf 7231862348601457147924) (lf 17114587327) (lf 17114587327))) (node (node (lf 10805829775) (lf 15033171975) (lf 10805829775) (lf 10805829775)) (node (lf 12819226783) (lf 15435874358) (lf 12819226783) (lf 12819226783)) (node (lf 15101305049) (lf 1022425980218163268) (lf 15101305049) (lf 15101305049)) (node (lf 3211569) (lf 999890386807996438) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1171591) (lf 3342697) (lf 8560226086891635212320) (lf 1171591)) (node (lf 7046766631) (lf 15301640220) (lf 7046766631) (lf 7046766631)) (node (lf 14564270277) (lf 14362280022) (lf 14564270277) (lf 14564270277)) (node (lf 1958125) (lf 999900281741705228) (lf 1958125) (lf 1958125))) (node (node (lf 6420178585566483398790) (lf 86870478929950) (lf 7010609525898806263864) (lf 6420178585566483398790)) (node (lf 105015240155279) (lf 8265105209906579554348) (lf 105015240155279) (lf 105015240155279)) (node (lf 6107603027) (lf 1044959917650018318) (lf 6107603027) (lf 6107603027)) (node (lf 16980549861) (lf 7010609502809062080526) (lf 16980549861) (lf 16980549861))) (node (node (lf 963853893275631750) (lf 112159246368844) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 93696104730989123407855638) (lf 981883680853753908) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 190223699632210) (lf 1022425978204897318) (lf 190223699632210) (lf 190223699632210)) (node (lf 3260681) (lf 7674674278363839266836) (lf 3260681) (lf 3260681))) (node (node (lf 1318945) (lf 1106040) (lf 1318945) (lf 1318945)) (node (lf 1548465) (lf 8486466156383682871372) (lf 1548465) (lf 1548465)) (node (lf 1892579) (lf 124809335472216) (lf 1892579) (lf 1892579)) (node (lf 3309885) (lf 7969876227838769135638) (lf 3309885) (lf 3309885)))) (node (node (node (lf 1187975) (lf 3506553) (lf 8560118002699601379364) (lf 1187975)) (node (lf 15637881001) (lf 95668115193886) (lf 15637881001) (lf 15637881001)) (node (lf 44535388921869) (lf 138553498501216) (lf 44535388921869) (lf 44535388921869)) (node (lf 8389500973) (lf 990906276626694156) (lf 8389500973) (lf 8389500973))) (node (node (lf 9731956877) (lf 981879285692973100) (lf 999917876880801848) (lf 9731956877)) (node (lf 11879702701) (lf 810743594062610478) (lf 11879702701) (lf 11879702701)) (node (lf 12544308436063486509076) (lf 124809334915092) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 17114783959) (lf 990906276760911886) (lf 17114783959) (lf 17114783959))) (node (node (lf 12416393367) (lf 9060679758) (lf 12416393367) (lf 12416393367)) (node (lf 1548467) (lf 1008905280631341108) (lf 1548467) (lf 1548467)) (node (lf 138553297944780) (lf 1044959919931719728) (lf 138553297944780) (lf 138553297944780)) (node (lf 3293461) (lf 999906879348441108) (lf 3293461) (lf 3293461))) (node (node (lf 2885984291) (lf 1134993975837704220) (lf 2885984291) (lf 2885984291)) (node (lf 46734412161093) (lf 138546787287118) (lf 46734412161093) (lf 46734412161093)) (node (lf 9003074085041039229124) (lf 999877191997177868) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3440973) (lf 990882088712699936) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1138821) (lf 3227993) (lf 7231952427191074488352) (lf 1138821)) (node (lf 125905692598437) (lf 442396) (lf 125905692598437) (lf 125905692598437)) (node (lf 98530627489893313900199942) (lf 1026938369496236116) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8781695141208057757862) (lf 6493974566855176880140) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 13624254603) (lf 98964972404764) (lf 990893084231794726) (lf 13624254603)) (node (lf 95119232770189) (lf 117658348077086) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707800064226900869260) (lf 1022413881831981068) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 958563) (lf 6125039686479826386958) (lf 958563) (lf 958563))) (node (node (lf 1237139) (lf 98964972666932) (lf 999913479236878398) (lf 1237139)) (node (lf 33538661720085) (lf 1144009971320078382) (lf 33538661720085) (lf 33538661720085)) (node (lf 135804116066455) (lf 846764697520144416) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980549853) (lf 6789122476433113088020) (lf 16980549853) (lf 16980549853))) (node (node (lf 1279055281669775372) (lf 1135024762902249558) (lf 1279055281669775372) (lf 1279055281669775372)) (node (lf 16980091061) (lf 8053751862) (lf 16980091061) (lf 16980091061)) (node (lf 193520556769312) (lf 1022435875286089788) (lf 193520556769312) (lf 193520556769312)) (node (lf 3260709) (lf 990879889018322966) (lf 3260709) (lf 3260709)))) (node (node (node (lf 172037) (lf 3375461) (lf 999903581618815008) (lf 172037)) (node (lf 127004935774371) (lf 138546787287068) (lf 127004935774371) (lf 127004935774371)) (node (lf 7047028807) (lf 8265123247394833252438) (lf 7047028807) (lf 7047028807)) (node (lf 1049465172316979368) (lf 990883186882166796) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7527046280383705464964) (lf 1105948) (lf 7010609521500759752752) (lf 7527046280383705464964)) (node (lf 34637904994343) (lf 9371729710346070769708) (lf 34637904994343) (lf 34637904994343)) (node (lf 12396644407632502259728) (lf 1022407284896333838) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1108019663920054450) (lf 7305658328797149446158) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 98966248267908) (lf 9060335670) (lf 122060556255302) (lf 98966248267908)) (node (lf 9002857884217955877012) (lf 1144009971320422446) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103972048137830297584074776) (lf 1022424878559035428) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2072801) (lf 8560027921910960783380) (lf 2072801) (lf 2072801))) (node (node (lf 105014166282391) (lf 15301910628) (lf 105014166282391) (lf 105014166282391)) (node (lf 17114325167) (lf 16912449590) (lf 17114325167) (lf 17114325167)) (node (lf 15101304993) (lf 124809469526084) (lf 15101304993) (lf 15101304993)) (node (lf 3391797) (lf 6936804516513626652694) (lf 3391797) (lf 3391797)))) (node (node (node (lf 57349) (lf 3506539) (lf 122060555943968) (lf 57349)) (node (lf 3825606697) (lf 16912449564) (lf 3825606697) (lf 3825606697)) (node (lf 15638143177) (lf 123159932829786) (lf 15638143177) (lf 15638143177)) (node (lf 1958115) (lf 990895281510252556) (lf 1958115) (lf 1958115))) (node (node (lf 783713206178758790) (lf 10604306462) (lf 999902483717783608) (lf 783713206178758790)) (node (lf 131403384938639) (lf 8265123224305089069100) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430134467) (lf 1022408384810631188) (lf 14430134467) (lf 14430134467)) (node (lf 2023543) (lf 7231979438893234110478) (lf 2023543) (lf 2023543))) (node (node (lf 1677910037) (lf 13691314252) (lf 1677910037) (lf 1677910037)) (node (lf 1515577) (lf 98964100251700) (lf 1515577) (lf 1515577)) (node (lf 14832853203) (lf 124809469280294) (lf 14832853203) (lf 14832853203)) (node (lf 3195149) (lf 8560117993903508357140) (lf 3195149) (lf 3195149))) (node (node (lf 53328528793625) (lf 17046741118) (lf 53328528793625) (lf 53328528793625)) (node (lf 1515681) (lf 123158993305676) (lf 1515681) (lf 1515681)) (node (lf 57731139018789) (lf 15235530972) (lf 57731139018789) (lf 57731139018789)) (node (lf 3350935) (lf 7969930271034297679894) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1187973) (lf 3391869) (lf 7674701308757696561188) (lf 1187973)) (node (lf 11611234467) (lf 9297969747952281223198) (lf 11611234467) (lf 11611234467)) (node (lf 121510062301387) (lf 138553766936676) (lf 121510062301387) (lf 121510062301387)) (node (lf 15906676909) (lf 5903624714399380570126) (lf 15906676909) (lf 15906676909))) (node (node (lf 10805715085) (lf 94566053412869) (lf 7674701321951836094524) (lf 10805715085)) (node (lf 11879686289) (lf 98967723868206) (lf 11879686289) (lf 11879686289)) (node (lf 12618104419557713788950) (lf 1022407285433204758) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 66527500640313) (lf 999917874062229518) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14563877013) (lf 123154362794068) (lf 14563877013) (lf 14563877013)) (node (lf 1466539) (lf 1026919679140855860) (lf 1466539) (lf 1466539)) (node (lf 123710025195679) (lf 882806688678707256) (lf 123710025195679) (lf 123710025195679)) (node (lf 3227927) (lf 999913476418306068) (lf 3227927) (lf 3227927))) (node (node (lf 12013838499) (lf 963864884028997660) (lf 12013838499) (lf 12013838499)) (node (lf 97926681079912863791333380) (lf 1035945568885194830) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9003074083391570215076) (lf 6493920523659648335884) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3457359) (lf 6936723457217891975200) (lf 3457359) (lf 3457359)))))) (node (node (node (node (node (lf 90119) (lf 3342673) (lf 8560036935707285307424) (lf 90119)) (node (lf 55528894341157) (lf 1144008871808172060) (lf 55528894341157) (lf 55528894341157)) (node (lf 125907840311491) (lf 14630469710) (lf 125907840311491) (lf 125907840311491)) (node (lf 108203214782563297027211302) (lf 7674512144379207122956) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1384593) (lf 3539325) (lf 122060555976740) (lf 1384593)) (node (lf 1400995) (lf 1144001175226859550) (lf 1400995) (lf 1400995)) (node (lf 121510062301381) (lf 16912449656) (lf 121510062301381) (lf 121510062301381)) (node (lf 8523735143) (lf 7010429358823966933006) (lf 8523735143) (lf 8523735143))) (node (node (lf 14027202705) (lf 95666571755566) (lf 999913479102660668) (lf 14027202705)) (node (lf 1482931) (lf 95663149203502) (lf 1482931) (lf 1482931)) (node (lf 122610110881991) (lf 1022424877619511318) (lf 122610110881991) (lf 122610110881991)) (node (lf 13872496542763149099064) (lf 6493929535256949604372) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1302675) (lf 8926462036) (lf 1302675) (lf 1302675)) (node (lf 68723570810909) (lf 138550545711156) (lf 68723570810909) (lf 68723570810909)) (node (lf 140202699612319) (lf 120958627897400) (lf 140202699612319) (lf 140202699612319)) (node (lf 3440927) (lf 122060555845652) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1204359) (lf 3391835) (lf 999900283083882528) (lf 1204359)) (node (lf 8412526037914533249156) (lf 1035940071326973980) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127008023060679) (lf 119854821228628) (lf 127008023060679) (lf 127008023060679)) (node (lf 57731273498697) (lf 7674566187574735667212) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1663115) (lf 9060335644) (lf 7674701309857208188966) (lf 1663115)) (node (lf 130304007577741) (lf 9298167906335885885470) (lf 130304007577741) (lf 130304007577741)) (node (lf 12322920481182758551622) (lf 855760901658624012) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 111830139851395718072385586) (lf 7674566188674247294990) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1220629) (lf 1026919677798285319) (lf 7969885260326791331908) (lf 1220629)) (node (lf 93091568007182266614972436) (lf 117659421818926) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 9076798002144061472918) (lf 1022431475360464928) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1720444884832141422) (lf 7674566191972782178324) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 34636831121423) (lf 14630469639) (lf 34636831121423) (lf 34636831121423)) (node (lf 69823216672815) (lf 1144034160575987766) (lf 69823216672815) (lf 69823216672815)) (node (lf 123710025179345) (lf 1044938474623098940) (lf 123710025179345) (lf 123710025179345)) (node (lf 3260711) (lf 6494001593950499291158) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1351813) (lf 3424615) (lf 7674737335355692335136) (lf 1351813)) (node (lf 1035920284480454790) (lf 1135024762163740700) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7047094345) (lf 123159664394326) (lf 7047094345) (lf 7047094345)) (node (lf 893027) (lf 999895883695128588) (lf 893027) (lf 893027))) (node (node (lf 43432789811215) (lf 138547525812252) (lf 8560172052492199690288) (lf 43432789811215)) (node (lf 34637770743823) (lf 11543167020) (lf 34637770743823) (lf 34637770743823)) (node (lf 1008921229187940496) (lf 1022420479036063758) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8121131061) (lf 7674638246268285353998) (lf 8121131061) (lf 8121131061))) (node (node (lf 84023517546404981246148614) (lf 1089590) (lf 1044956073788506192) (lf 84023517546404981246148614)) (node (lf 34638441930791) (lf 112162266251316) (lf 34638441930791) (lf 34638441930791)) (node (lf 1008925627905540248) (lf 124809469263908) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3416479) (lf 6789194534027151147028) (lf 3416479) (lf 3416479))) (node (node (lf 14966579351) (lf 15436128358) (lf 14966579351) (lf 14966579351)) (node (lf 12819308705) (lf 13690847308) (lf 12819308705) (lf 12819308705)) (node (lf 8302034753247350751392) (lf 124809469542470) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3522871) (lf 990895282181341206) (lf 3522871) (lf 3522871)))) (node (node (node (lf 204817) (lf 3424627) (lf 8560081973902582349860) (lf 204817)) (node (lf 12416524455) (lf 6641602572536254922782) (lf 12416524455) (lf 12416524455)) (node (lf 6107521091) (lf 14630715482) (lf 6107521091) (lf 6107521091)) (node (lf 1663147) (lf 999903580276637708) (lf 1663147) (lf 1663147))) (node (node (lf 5435957263) (lf 1144001175831429150) (lf 990899682509619256) (lf 5435957263)) (node (lf 8781505959783715618958) (lf 9371972904725949218860) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 46734814781461) (lf 1022421578950361108) (lf 46734814781461) (lf 46734814781461)) (node (lf 8523800679) (lf 999906878945787918) (lf 8523800679) (lf 8523800679))) (node (node (lf 3825410069) (lf 119852807864327) (lf 3825410069) (lf 3825410069)) (node (lf 94300641405253634983526424) (lf 963869284357554228) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 123709890977997) (lf 1022421580829409328) (lf 123709890977997) (lf 123709890977997)) (node (lf 3211535) (lf 999902481301864468) (lf 3211535) (lf 3211535))) (node (node (lf 10625756950164750401552) (lf 138547525812344) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 13356277955) (lf 138552156323916) (lf 13356277955) (lf 13356277955)) (node (lf 134706081112293) (lf 6493893502061884063756) (lf 134706081112293) (lf 134706081112293)) (node (lf 3293509) (lf 122060555862038) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 155659) (lf 3490133) (lf 7674638256163890004000) (lf 155659)) (node (lf 88255274414894044227608580) (lf 1008905279020367900) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1026932878448541828) (lf 15435874382) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 135805324288199) (lf 6124994649384040972300) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1646761) (lf 3441023) (lf 7674638259462424887334) (lf 1646761)) (node (lf 26941055082509) (lf 1008893184392675358) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323533) (lf 124807724097604) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523735087) (lf 999880490666328078) (lf 8523735087) (lf 8523735087))) (node (node (lf 3422724115) (lf 11678048302) (lf 1044956072446328892) (lf 3422724115)) (node (lf 1466515) (lf 1135002771930923054) (lf 1466515) (lf 1466515)) (node (lf 135804250415255) (lf 124809334931478) (lf 135804250415255) (lf 135804250415255)) (node (lf 2072701) (lf 7969669061156398088212) (lf 2072701) (lf 2072701))) (node (node (lf 1794187) (lf 1008923973335646294) (lf 1794187) (lf 1794187)) (node (lf 1548469) (lf 13690830902) (lf 1548469) (lf 1548469)) (node (lf 9371954918371161194654) (lf 855787289937690684) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3211553) (lf 6789122477532624715798) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1335435) (lf 3539291) (lf 7674692299359418548256) (lf 1335435)) (node (lf 30239724216359) (lf 125351037091868) (lf 30239724216359) (lf 30239724216359)) (node (lf 8486466154191170060422) (lf 1144037459110920276) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500738601) (lf 6789140486433576091660) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 81000833945388945089052676) (lf 123154362794012) (lf 7969930279830390702118) (lf 81000833945388945089052676)) (node (lf 8707709976289488486564) (lf 10604183582) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12322920480632667160590) (lf 1022435872064864268) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 2007219) (lf 8560009904213916385294) (lf 2007219) (lf 2007219))) (node (node (lf 83418980732527781374738436) (lf 98964972961844) (lf 999913479639531588) (lf 83418980732527781374738436)) (node (lf 103916265447589) (lf 9298167915131978907694) (lf 103916265447589) (lf 103916265447589)) (node (lf 66526426882133) (lf 1044959918857977888) (lf 66526426882133) (lf 66526426882133)) (node (lf 14093884496544902529086) (lf 8560009907512451268628) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1288063580436160526) (lf 1035951068658057312) (lf 1288063580436160526) (lf 1288063580436160526)) (node (lf 1564847) (lf 1035953265466703926) (lf 1564847) (lf 1564847)) (node (lf 123710025113761) (lf 972881979761164350) (lf 123710025113761) (lf 123710025113761)) (node (lf 3522861) (lf 7674593214670058078230) (lf 3522861) (lf 3522861)))) (node (node (node (lf 188423) (lf 3228009) (lf 7969930276531855818784) (lf 188423)) (node (lf 2751782949) (lf 15033171996) (lf 2751782949) (lf 2751782949)) (node (lf 14564270279) (lf 1026938370838528086) (lf 14564270279) (lf 14564270279)) (node (lf 811083) (lf 7674674273965792755724) (lf 811083) (lf 811083))) (node (node (lf 81605370723237347941498886) (lf 86865042718727) (lf 8560226095687728234544) (lf 81605370723237347941498886)) (node (lf 105015240155303) (lf 94566053691436) (lf 105015240155303) (lf 105015240155303)) (node (lf 1008921229187940496) (lf 1022435872199081998) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 7852564565) (lf 7674674275065304383502) (lf 7852564565) (lf 7852564565))) (node (node (lf 118208171532435) (lf 138547525812278) (lf 118208171532435) (lf 118208171532435)) (node (lf 30239992635415) (lf 12080234548) (lf 30239992635415) (lf 30239992635415)) (node (lf 123159866572952) (lf 846767996055027750) (lf 123159866572952) (lf 123159866572952)) (node (lf 3178761) (lf 999895884231999508) (lf 3178761) (lf 3178761))) (node (node (lf 122606218043535) (lf 1144040758115811430) (lf 122606218043535) (lf 122606218043535)) (node (lf 1564833) (lf 13690896460) (lf 1564833) (lf 1564833)) (node (lf 811075) (lf 124809469624400) (lf 811075) (lf 811075)) (node (lf 3309881) (lf 990896381692985366) (lf 3309881) (lf 3309881)))) (node (node (node (lf 598041) (lf 3408249) (lf 7674674287159932289060) (lf 598041)) (node (lf 15637749925) (lf 783713201815928862) (lf 15637749925) (lf 15637749925)) (node (lf 14698504387) (lf 125359358771296) (lf 14698504387) (lf 14698504387)) (node (lf 7315693645) (lf 7969885229540465754124) (lf 7315693645) (lf 7315693645))) (node (node (lf 3288604689) (lf 918828890909671468) (lf 990906279579484216) (lf 3288604689)) (node (lf 11215841098488869093392) (lf 138550008840236) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12544308436063486623764) (lf 1022431474555158548) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 7986798647) (lf 990900779202691086) (lf 7986798647) (lf 7986798647))) (node (node (lf 5973155865) (lf 1089614) (lf 5973155865) (lf 5973155865)) (node (lf 12416622745) (lf 8412724202890844700724) (lf 12416622745) (lf 12416622745)) (node (lf 123160135155916) (lf 936845487771353136) (lf 123160135155916) (lf 123160135155916)) (node (lf 3195157) (lf 999903580813508628) (lf 3195157) (lf 3195157))) (node (node (lf 1008894837821472912) (lf 86865042718748) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 14161600707) (lf 123151745450062) (lf 14161600707) (lf 14161600707)) (node (lf 128108474179749) (lf 7674485122781442850828) (lf 128108474179749) (lf 128108474179749)) (node (lf 3227975) (lf 6789140497428692369440) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 548883) (lf 3473751) (lf 8560081971703559094304) (lf 548883)) (node (lf 125905692565667) (lf 98964099989532) (lf 125905692565667) (lf 125905692565667)) (node (lf 56630687899719) (lf 139646433427534) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407143297191) (lf 990874390789013516) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 9597722763) (lf 86870344319004) (lf 6936804525309719674918) (lf 9597722763)) (node (lf 90673421238057828838834188) (lf 1134993975838146590) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130306960629901) (lf 1022405085738827788) (lf 130306960629901) (lf 130306960629901)) (node (lf 17114718383) (lf 7305586271203111387150) (lf 17114718383) (lf 17114718383))) (node (node (lf 1220755) (lf 98961281417221) (lf 999907981678657598) (lf 1220755)) (node (lf 33538930286629) (lf 981880382318821422) (lf 33538930286629) (lf 33538930286629)) (node (lf 135804653068487) (lf 1022408385615937568) (lf 135804653068487) (lf 135804653068487)) (node (lf 1711436586065756220) (lf 6051252713483388846100) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 33537319477261) (lf 14362402902) (lf 33537319477261) (lf 33537319477261)) (node (lf 16980091061) (lf 139646433083446) (lf 16980091061) (lf 16980091061)) (node (lf 1843297) (lf 936852083230507068) (lf 1843297) (lf 1843297)) (node (lf 3178789) (lf 7305631311597431685142) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1597603) (lf 3440993) (lf 8560136014899087638560) (lf 1597603)) (node (lf 88859811120682653817520134) (lf 123151745450012) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4899528773) (lf 16912449620) (lf 4899528773) (lf 4899528773)) (node (lf 128108608659657) (lf 7010510422517748121612) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 112711552868493) (lf 229381) (lf 7231952435987167510576) (lf 112711552868493)) (node (lf 8707709976289488437388) (lf 6641611587432091074604) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 53331750412361) (lf 1022398488803180558) (lf 53331750412361) (lf 53331750412361)) (node (lf 1859795) (lf 6936723447322287325198) (lf 1859795) (lf 1859795))) (node (node (lf 83572884127876) (lf 1144013269854748679) (lf 990906280519008326) (lf 83572884127876)) (node (lf 9002857885867424759972) (lf 11677925422) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 66526426865737) (lf 846766896543399972) (lf 66526426865737) (lf 66526426865737)) (node (lf 1148553160883421374) (lf 7674584206371291693076) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 12819112095) (lf 1135030260326170720) (lf 12819112095) (lf 12819112095)) (node (lf 17114325167) (lf 126451891093558) (lf 17114325167) (lf 17114325167)) (node (lf 123709890961569) (lf 1022431477776384068) (lf 123709890961569) (lf 123709890961569)) (node (lf 3244337) (lf 8560036930209727168534) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1237127) (lf 3359083) (lf 990910676015448096) (lf 1237127)) (node (lf 3288670245) (lf 125352379449372) (lf 3288670245) (lf 3288670245)) (node (lf 15638012101) (lf 138552827412566) (lf 15638012101) (lf 15638012101)) (node (lf 1941731) (lf 7010609501709550452748) (lf 1941731) (lf 1941731))) (node (node (lf 711647915559436422) (lf 86870478979102) (lf 7231970454783723536440) (lf 711647915559436422)) (node (lf 131403519221903) (lf 117659287601196) (lf 131403519221903) (lf 131403519221903)) (node (lf 5704933395) (lf 1022399588717477908) (lf 5704933395) (lf 5704933395)) (node (lf 16980549813) (lf 7674692289463813898254) (lf 16980549813) (lf 16980549813))) (node (node (lf 963857191877664902) (lf 1026932874152804428) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 93696104703966975552176150) (lf 1008905279020630068) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 190223699632202) (lf 1022431475763118118) (lf 190223699632202) (lf 190223699632202)) (node (lf 3293449) (lf 7969822183543728963604) (lf 3293449) (lf 3293449))) (node (node (lf 18144022470681) (lf 16912523388) (lf 18144022470681) (lf 18144022470681)) (node (lf 1548449) (lf 117661435084876) (lf 1548449) (lf 1548449)) (node (lf 1859779) (lf 124809469689944) (lf 1859779) (lf 1859779)) (node (lf 3162431) (lf 999906879482658838) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1253511) (lf 3187075) (lf 7674692301558441803812) (lf 1253511)) (node (lf 1400875) (lf 9297942726354516951070) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 139653010145376) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315497005) (lf 990910674673270796) (lf 7315497005) (lf 7315497005))) (node (node (lf 10805715087) (lf 1026915281966759980) (lf 122060556140600) (lf 10805715087)) (node (lf 11879702697) (lf 7527082325669036064814) (lf 11879702697) (lf 11879702697)) (node (lf 1761367) (lf 124809469132820) (lf 1761367) (lf 1761367)) (node (lf 16577781975) (lf 999913476015652878) (lf 16577781975) (lf 16577781975))) (node (node (lf 14563877015) (lf 138547525812302) (lf 14563877015) (lf 14563877015)) (node (lf 1548459) (lf 9298167918430513791028) (lf 1548459) (lf 1548459)) (node (lf 138553499295948) (lf 846777891659677752) (lf 138553499295948) (lf 138553499295948)) (node (lf 3326229) (lf 8560172037099036901396) (lf 3326229) (lf 3326229))) (node (node (lf 3422871587) (lf 1144001175226662940) (lf 3422871587) (lf 3422871587)) (node (lf 55531042054213) (lf 981902372551442510) (lf 55531042054213) (lf 55531042054213)) (node (lf 9003074085041039229092) (lf 5534689831825006821388) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3457357) (lf 999889287967440928) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1204357) (lf 3277145) (lf 7305739403486046912544) (lf 1204357)) (node (lf 125906229469349) (lf 8053506076) (lf 125906229469349) (lf 125906229469349)) (node (lf 98531217785703672605851654) (lf 1035945568885194836) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076843046387410583718) (lf 6789122472035066576908) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1171595) (lf 98959536390151) (lf 8560118003799113007142) (lf 1171595)) (node (lf 103915728511141) (lf 9371909846634584522782) (lf 103915728511141) (lf 103915728511141)) (node (lf 8707854109071898132620) (lf 828739303894351884) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 958547) (lf 6493974567954688507918) (lf 958547) (lf 958547))) (node (node (lf 12013723795) (lf 98965106884660) (lf 990910678028714046) (lf 12013723795)) (node (lf 64325524299797) (lf 981880382318870574) (lf 64325524299797) (lf 64325524299797)) (node (lf 9076798002144061571270) (lf 1022420480244023328) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980484317) (lf 6936696429023057936404) (lf 16980484317) (lf 16980484317))) (node (node (lf 1279055281468375052) (lf 1008926172358901850) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 16980091053) (lf 139646433132598) (lf 16980091053) (lf 16980091053)) (node (lf 193520556703776) (lf 120958896332860) (lf 193520556703776) (lf 193520556703776)) (node (lf 3309861) (lf 999887088273063958) (lf 3309861) (lf 3309861)))) (node (node (node (lf 303109) (lf 3424613) (lf 8560145022098342395936) (lf 303109)) (node (lf 127005338443943) (lf 1008923970718318620) (lf 127005338443943) (lf 127005338443943)) (node (lf 5436416069) (lf 119861129461846) (lf 5436416069) (lf 5436416069)) (node (lf 1049465172316979368) (lf 6789194529629104635916) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 918828891447050372) (lf 8926461980) (lf 990895283926171696) (lf 918828891447050372)) (node (lf 26941189316623) (lf 7896017206044386557996) (lf 26941189316623) (lf 26941189316623)) (node (lf 12396644407632368042000) (lf 1022408384407977998) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2007157) (lf 990883187016384526) (lf 2007157) (lf 2007157))) (node (node (lf 1237015) (lf 8926167094) (lf 990910679236673616) (lf 1237015)) (node (lf 9002857885867424645268) (lf 9372080992216517935150) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103972048137830297449857048) (lf 936838889090973732) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 17047716064) (lf 6494001592850987663380) (lf 17047716064) (lf 17047716064))) (node (node (lf 122606352326807) (lf 15301927012) (lf 122606352326807) (lf 122606352326807)) (node (lf 17114325151) (lf 17046683702) (lf 17114325151) (lf 17114325151)) (node (lf 15101272273) (lf 1044959921273897028) (lf 15101272273) (lf 15101272273)) (node (lf 3424565) (lf 7674674279463350894614) (lf 3424565) (lf 3424565)))) (node (node (node (lf 139271) (lf 3285391) (lf 1044956070567280672) (lf 139271)) (node (lf 7046832169) (lf 17046683676) (lf 7046832169) (lf 7046832169)) (node (lf 1663051) (lf 9298167939321234718810) (lf 1663051) (lf 1663051)) (node (lf 1958091) (lf 999902480764993548) (lf 1958091) (lf 1958091))) (node (node (lf 1187857) (lf 86870479274014) (lf 7674701319752812838968) (lf 1187857)) (node (lf 7010555477762724118670) (lf 119858310889516) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14430134419) (lf 1022413882368851988) (lf 14430134419) (lf 14430134419)) (node (lf 8523817079) (lf 7969849201842958352398) (lf 8523817079) (lf 8523817079))) (node (node (lf 2214797335) (lf 1135019265209892940) (lf 2214797335) (lf 2214797335)) (node (lf 66524279136309) (lf 1135006070466052148) (lf 66524279136309) (lf 66524279136309)) (node (lf 14832853195) (lf 1044959919260631078) (lf 14832853195) (lf 14832853195)) (node (lf 3244301) (lf 7010609506107596963860) (lf 3244301) (lf 3244301))) (node (node (lf 53328528777241) (lf 17046683655) (lf 53328528777241) (lf 53328528777241)) (node (lf 1450145) (lf 9298167931624653324364) (lf 1450145) (lf 1450145)) (node (lf 64328208785445) (lf 127558584336488) (lf 64328208785445) (lf 64328208785445)) (node (lf 3547567) (lf 990906277297782806) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1253509) (lf 3416479) (lf 999903581887250468) (lf 1253509)) (node (lf 1417387) (lf 9371756724247253647390) (lf 1417387) (lf 1417387)) (node (lf 114912724082829) (lf 139653278580836) (lf 114912724082829) (lf 114912724082829)) (node (lf 16980484301) (lf 6124985643284297842702) (lf 16980484301) (lf 16980484301))) (node (node (lf 11879456909) (lf 94566926450732) (lf 990896384243122236) (lf 11879456909)) (node (lf 797232803100295312) (lf 9297969756748374245422) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 103367511405016791359471638) (lf 1022408384944848918) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 13872496543863466164312) (lf 122060555796494) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12416458905) (lf 125353251864660) (lf 12416458905) (lf 12416458905)) (node (lf 104466222563498) (lf 9371972909123995729972) (lf 104466222563498) (lf 104466222563498)) (node (lf 140202833862871) (lf 1022424879901212728) (lf 140202833862871) (lf 140202833862871)) (node (lf 3277079) (lf 8560226080294565445652) (lf 3277079) (lf 3277079))) (node (node (lf 11476983971) (lf 981879282806915100) (lf 11476983971) (lf 11476983971)) (node (lf 97926681115941660810297348) (lf 14362001486) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892455) (lf 6789068428839538032652) (lf 1892455) (lf 1892455)) (node (lf 3490127) (lf 7010510433512864399392) (lf 3490127) (lf 3490127)))))))
set_option maxRecDepth 524288 in
private def p30563 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x64c73c4e7d9e4e39f42528f24a4bf01e40148226a4bb3b8c88e84a5222d496e0128027032145ee8bd82e0a43b173434586ef24b521f690e887ca4b708c430252598d9219b438ac7090e291eb643087aca07f11948ac4f718836371a38bc7090e2d39a626c85548ffb21843fe48419ee239a40c9903e8f830c8c42088610f8149261278d5e918b01cc92480b2908f04ac46247fb908e21cc3fd525790c2210292ac6870c051d4e435875300e548be9178072a46701cc9198208a4a720fc4398880a4a305d404842cf859e0912927c5070a1a074a91ec1e5247a14f23bcc8770ef1219643f88650d4d4936252924b89f2259291dd23b0ef91dbe43c876ea4931d743a8481d903a21ac923c79103cd49160868144a48705dc0a85241911e1f0e43987c290cf21cc43386a68f7b21fc3de523f90d620723b2c8770ec948f640e923b90d61e423aec8790eb948e60c08103012148de082809093470fcc27549a1934626840485235901213ba919c7990ea114fe29f875580e61d5440f523180e612fc917c75310d6200a916c05505d11e6e435879aa457060c048522982c205bc27e4713a2b21b2c3248712a2ab095c104459f83b6167a40ac30f061a11b23c3c81510e61e1a412d1551049485e3789216a44f21cc40a5225820e0242911c2f505c921264308848a44320d42ce521fa3ae19a290ec87f1069470e2e691c2a4371b9c3438726a43303e406b521782820d6a90ac41b0c05476641c91d8a42702ac1fc847a8aa713642a952118f262d763aa80728f9721ac3e547cf90621f3a42dc4d909f91c6e38d87268ca7216c329488989c200e23a6c6cb16b91d1e3a3887c8e371c34444888d0e9a1d1c43d88270e35483e1418668a41b0a0c1de869706fe482e35a8736a413222c41251d98e1a155c2aa864d23b11cb6385872ca40f022404681eea40b0f3c89152038d1a1cb2900c0c91dc547fe375872a90731c24444888d0e9a1d1c43d882723fd1d2e3a58838a35f01cc8d7836aa3ff155c2aa86490d3e1c4a8fec11d02b147ee11890aaa3f31c9439f51f18a5a13f22a4c67523e21c9a2a2c545011a1522293c3bf0e6d148629386b30a411ca6347870b0dd60e9c39451f78e161c4c8da91f58e161b9c3438728a3e709cc31f46078b9a181a8f8d1b50e3147be13482630bed47b62ea85d90489216642c872690af1d3442b8652a3d7194c43d888b10ad20b63a5882ca3d319cc8f3c70b23ca1c4c8b8c87b0e9a20944449170a3cb1194346870b0d361a7c39384cb0aa5478e43f8826a3c3029c0c6846f007111b623684690071477e39384cb8996209a8eec0350321476e1cc8681055d471e8e3888ea3b31a8439351d78bae176401c51d58dd21c9a3fbc8610fed41ae130825b20d5474e3419196a3a31c2c39451cf8ba61b5433c85f68403080412551cd85060b928e5c5d30cfa465a8dad1b5111147261c8919ca38f21cc42351c58cc20e4c1bf51c38836181a8e0c84910c2205a8dfc6531056218442d51bd89a613ea8ddc7090e2546e632e865523711c9e3858726a3731b542fb51b7904a46d6445887a8f6321843d851b384861a5412351b180b2090c34a917ca35f1f343aac85f0ea946b61f3842c85a7016430682d304890cfe023826303f2089a19ac3350d5e0cfa8d5c05904ca0b3c12140b980860a9405c411b8ede21e43c741198236046435e51a9860e0dfa8d3c6b50d76147a8d1d0eb04a642b2281c5030a121af2824d1a3209210e482751a5a34a40241309016a34b097412f9028a0b7469482d8447209d4696224844520a9468e21d8445208d4686022817b0121185e2ea86170cd1467e0fc8224a33b099413182aea337112c2268498a333097c12d900905423fba8cbc27f0cd146560c1845d00b2099c0484ff79fee156c7fa519384ba0d928c8c19106f6158c3344135822e05ec09a451784f61a0c23586688a23145c28886bca31f1134266518d80b61144048518b8baa1bcc35e5189855245fa8c3c117066204d28c2d17f0176460e34182aea303116c320517f808602e23ccc8790f3145ee02c917aa2fb098c02c81f9048d45ee12380210121457e0098007000201cc20e874f0fd721dc3f544c18982024238dc5550aae1a7c324871a8e93081c1c1874890bb1c2c37583a90e5d1fd622d80908f57045409d474987f21b3c05585cb0bca20fc3a487ab0fea0a5c328847a8ff31fe4329874b10b932066408c6322be062c5565155911620ca265c7471119131626280890995454e259859e990332143858c810dbe45543859152852f19dc14b51798d020e7c1595177860e0cf28bac52d0b3517d62e985f4a2e71df44358768a2e31c2c34684650e4e1a842a9516f8706081c0958f32a2db455c419515fa2be32028b5c4070071459e3668675070a1c5214bc0ab052d457e6429167190a1b7c385915ea2d312cc2cd515f8e5622243a6883314b2076c8af859ca2cf0ea45da516588ae19028b1c2af078a0cda8b0c70b104a209c3a6874710f6223438986450e4d45564468747104e45528aec70b0e5622343a3882708c619dc8ae86a30aa5457e29a8c32a2bb1c2c34782790e522166329888d10fe21628adc30d048d456638684d50aa5455e4458888a2ab155426a8c32a2a71c9c3468c0ea2a31d2c449514f8156067231dc3ed086518e631c808f0c75) (ReplayFast.packedGroup 6 0x167296dc38f23514b661f58408a5af0ebc94e52d5a2c21564324864d09694b4e3698866a5931b2c94891610ab2223496452d1a2c24762967c5330b394b3641a88330e8e455c8dd86450e4d4b2e8ab85592593193439352298c46104c30c4631905a155225ac727111a1d1c8dd4419976219b48dd40c78bb61b042ff8945129214bc26986ff0e0613ec21e922904c21064318884d0fc61f5c3a880c725922e3c23084b509554b262ed847307fa13aa962c6190c3e195434a91ef258a090a963d1b50e29203e4078884a58b07e42fb52af87ce10aa951c6c10dc64a8c2979159082620a49578618a5871a4c37986210c3209a432152c18cda479a95fc26904854af61c3812b1ecd4aee1c38714a5731b2c94152b787f61f7403952b58a5e13ea0fbc41b0dda25144a4852f09a607dc27d8ba5244e15ec4479277177d4ace37f92b1908a21b2957c83f0c461bfa956c35d066d1a9e41686a6a51719e494552ab8e8e21ba954c11d254f05d40a852a58306153a910c6c30c4a1c02435c2750c8114c69489220894f1b0429a929110de1c0a0fbc41b0d12119426c870d0dda17343659159105620a43fe8849244e219c25784a710d6181c27d80c9018e111c12a81f70a621d443d48232a54713642979159254313ec94fd22710514a76141837ea537027c06e52998ea21eec17852978c4a46163379184a52b088419b52938cea1c52942c1db25094a468f187470e254a3e3a18766a51b051c3bc8744a5171b542fa52758ace49d48dd5289813e4862943c09f01ad0be617c82f70121453e0ed914ea50b1554412c8250b394a0e33991baa50346dc38b52798ce649e493fd1b7237549f629a859aa4f704140f7527989b249ce2318558a4cf159c2b2525588ca1562922c2fd05f6024290ac80d105147fe08e8150a3931b1429a86fea3331d443dd82f2a32315e426d8564a30f49cc2ce518587f217828aac5330dfd39a61398640918b03e406d488b8a5e1bfa43fc46322b121e60e6919090ef00ec46245498e121522439c5d324cd1c4e384871290e3010c8c2486b8dda4852434c26123311ffe2e687fe90c7013c92248618b9a4952167c059059d217e3858e688aa71c342a94855807e4552429c27f2391214638591fe909f05ec8c345e18b961782096c03d0259180e2e68602841700fc105420d807e0832104c03f04110ff602083fc87f701041fd43ff80820ffa058c03b016102b601d80ac815f00ec05740b3807602ca0a3c04f028d051602781448293013c0a44143809e050a098c03d0261032e02680ca819f013406740cd809a0332068c04d01a108d60288234846f014411b423380a208ca099c03d026510060208400841f00fc107423980a208e2097c03d025d107e029841e8843014c210441d80a61072211c05308451cae385872a8c0b1734302480b90fe202a3abc88b0ead211644588449023222c408478591161e123d3c85f0f4d1e7642f879c8ec3217c3b0483b90be21423dcc85f0f71201642f8804803721ac00d47ef90d6213a3f2c86b0fc91e9643587a48efb21ac3be477190d61dc23efc86b0fdd1f1e3ef87c68f5f1f7c3d7478b8fbe1e2a407c83b101d1e2641d87888f0720ec3c1465390c2194a41fc87310e11efe43987be901b21cc40647e990e620fa3eec7dd0fd120c63ee885490471f7441148078fba201a3f9c7dd0fe51f8e41888528fab20c43ea47bb90621eea3d4c8310f511e7e418879e8e8721e43a147d790f21f8a3a0c8770e811e8643b87d68eb321dc3d046a790d21a9a3abc8630d4d01ce3ac80728ea31d5c039474f8ea201ca3a2c74f00e5006e3a2801a8e871d0c00d4827911a21fc4138558a4071c2c90147198e121c622abc70d0aad155638685548ab31c342ac45e38b96178a2f2c5cb0bc91d2633b8748a4db016c93652618bae4982921c0572485486602a92188403016410042d384ca0b4a8d8c263236146ce02c91b2817303fc05c51ef8ba647ba8d6c05b2359476e13f91daa3fb015c8fe52778d1a47528cfc263233d04d60228134a30309d48c0424380b2090a122c0590489091e02c824684970164125442f80b610ba219c05b086510b602d842c8857016c215443180b610c231dc05b0c75092602c8248844b011c112515b80b2456a05fc043017d02ee02180ba8407176410143f18bae0fc209dc045027504de022813681b3015406c40dd80aa0372310c5d50c411eae02287aa82a7015c0a9415580ae05520acc05702b1055e02b815681b7015406d40d580aa035206bc05501ad02f602180bc8183010c0604139808a04e20a8c05702a104f6022813c8bef174c2fb45fb8ba617ea30fc5d50c3d18762ea861c8c37175430d46198baa1862111c047044508ae023822a844f011c1134229808e08a2205c049081510260248408881f0124207440d80921032208c0490821459e38491668bf3174c2fc45fd8ba617f2636c70918d9497e023925ea3db01648f652758ce62e3a3a0c741003549ce0ed8a1ca4e3028c334526f885e175c1f786bca2a3199414482870d7a137e26e84df00711ffe34386048e5f1c2c34684ab0e5e45443ff526d87da10b2935c05500b20b8a636c70d0e1631b2934c05b0a41499e2ec8665044e0ac2932c461096612aa7fad0450bba3fd2931ce651eda064c81d5261889e11541f84f259f0e)) (q (ReplayFast.packedGroup 6 0x12262f48489081550a6305842ca84f064c09747818fe61e02a12c4e907c60feaa11c053009e3f6a3ddc6930e6d0bbe3a887bb05dd500ea018796a843022c2a6541f820e133aa0ec48d099d506e08084cca833050c00a8232a82f114421854158ef2218aa09c08f010e1332a08c11d2485503e21e8752a81b196433382ae86db0db41f0540b8d02502636b8722891f11fc2478668a80f05a408684f9028d501624384c6a8071d6411a5401821a04ba9ffc1fd044d4ff62f68226a7f7098c12147758bde190a037c06f00d601c4104879f0eea1d8c9fcc12d001e02b29ccc06f00d6004400a9398a7ef16fc2a753f5822e04da9f9c6130c814e660569399025d4fc607d84c8a7df146421553ed813202ea9f5c0a503214fa61a581f3046d4f9e2df84cca7cb025406753e3810a15329f0c09701ea035a9efc26b044d4f761368224a7b717bc20853d98dc614cc27d53d781ca038c80753d581e2039c74f53d3888a37429e8c79f0ea1434680990d10b3243329e7d3cf17161b4c61d53cf8d8a1b1c5b051c789be148a430c6e723ea471c43053cd83e608229e5c2a104494f2667c831d1a914f1e2068498a707156c9c14719871219d438c53c5a36a4cb29e1c17d02794e1643d915727094f061188c70a77f14b409593bd89a613ba9ddc0fd01814ee60b98156a76f03dc06d53ad825a1dbc3bd53838b464eb49c153b587e200e29d9c09903214ec604f8190a75f1a3c8e853ad8e724d129d5c7bf06494ea618193a782560c929a2c55b26894e3e296938f23e14e963608716a7470e249cf53a189a64d0a9cfc6cb25254e76296859ca73719bc9b353998ec21dca9cbc6df0e554e5641b859ca7274e44610853518a94e46299852d18694e3e2ce881110650d561818354a71b224c442872d0e56191434d91baa71708141f985fca713155c416889327094e1e055812b033d4e169bd80c6a70706842c8538188ba190a9bfc12b14bd4df610386d10bc54dee1d48850a6f30c0c433537787561caa0fbc4d503ed4dd61c89302a6e71b2c38b537184f60b929b7c27b0cd14db6203849c959719cc565536b8cda19d4572536989aa15529b3c3f90bc94d96110833ca6c72d1c2598b4ea2a30c1c8a891a8a6c3119434884aea6bf0dd435e5201a53648029aec7b70f960daa9adc67326b14a5636c9294a6b346ec8da872aa6af0ad424985fca6ab1bdc35e53538db217d29a8c64f0ab14d3e1d29200a60b1a5c982534d8cea46ea9a5c68f16694cbe1d7932ea5771b048dd51638d9a4aea335c71723764cb41c083890cd619b45b68adf18c20c1c13f86d90442458c1bf53498dd61b9464453478d1a21729a2c5a30ae14d0e0a093418a5e13f299fc52f09d54cf633092daa6771b34968533982e2054299bc2210bed2b2e33a8acaa66b17343778866a66720e4395533188ca155a997c28325b54cb61c3932b8d9a1c5a7e6c1411f994ca641f8702a64f191c8dd53258fa21dc409653238d821b2c61a53218eae21ea908d21103c14c7e3a98768a63b023c98dc08b0a9d4c6637284a6a62f173437786a6a62b03243489264a3e3134c8f853138cce0aca988c17702ad4c3e1338248a61b021c04581eea5f7155c2328c10a5cb188c2fb521fa43e0e1c1c18aeea43f2e1c1c48ac2a30f08c48504a83831e06341bd921e818f031c39e80c715062e6c5d48739230e2eea6edd1b70aad12d634684b4971f02142674419860e0ce2063cbbd018e2e6c3658ddb0d5a10649729267171e19cc97d91baa6170f541705275879a1cda6edcb9b177a106493a92e5018e1cec5df930b0d961c240638ddb1742134c3748a83177614bc8a485c320ba4c343959123111e0f241e1880d25ee219c2778b430602049c19c530d834a47f47f3530b8d96252c4a384db24ce15945ca8b8f0cc61a3433991bb10f6455c39386dd0d7a0c348f053099fca068c77e530782e60542982c3b70e6d49d620c8bbd17361b2c972927525f721ec8ab873b17764bec5df52b589a64ad2972d2e50e7d4bf6110867d0bf94b965cd8ba9177614d45de86cb150628740ed92e525f94bbe3a5859ca5d302142a752e587120e1c5638b4324ef0ecc971441997362ef45d2927708322ef426a86cb25c94b9e3659283236e21fa972ca831752031c50e81db20ba155441683cf110a4b9c964c649237549de2b88bbd17362e9420cc4d50e762eec5df81f78dbe4b22063d2e50e7a2ef497492e517761b042bc8ba10af62efc5ca9277111a1d1c447883f244e203444887fd0dd21a345418b9b03ee2ed40638418a30f14d48c38bbea5cb2e6c9728bbf17522a0c5dd8535230f4bbc8c352f989a613aa977c6df1066455c97c52e5a5de1c3c54192e925ca1cfa2a4c3890a914c0e13f837ea6030c1c35e52e58e6a16145d08ba9173628740ed92e525ff1b2c29692fd8e2e21f643e859ca5f71b7c97cc7270d1a2e5297bc80d107e219c27783130e054bd62238261245f48bc25d52f38dbe1b0496a52e9974a4ba439d8bbf17761b7c5ca92ed8d1a119439392ed11194ba69748590a5e319b436491baa5d34ba4977c73917794bb68f18556a5d32eec3608ba50e6a4ba45ca52eb81420372974c465143a4b9e2ab882d110a1c5c972c38707122d0c56392e384fe4b6a970c09b22fd4b7e26a92c8a4cf11ac933419d910a1e0c0ce52dda59a) (ReplayFast.packedGroup 6 0x1c8c4da94bf2a4e199435c85d30bb254ac15a951d04d654b619c8226aa3b174c2eb951f081a115c1ef951d1a521bf4697552b873e1a043558723297e54a62e985d729ed549e33285d30bae53dc15954bfa97e0f3c35c8665073e0dfaa92c5d50ba618e418c8da91b261bf42748c34aa4736146ce831919e154860bc93f4a97f17542e9839f0c7226d42ec8d1b1a52348c69786fd29c230d4a5f8cd92a2e547c123951caa3f05c408a8136aa3b345c68d8cfb06962eeaa8dc6fd17092d061a58b40aa335464672831719b5546618c831b1a71538668f8d1b0d72174c3558d15066e0c5ca7055178116086c09e55158b725072a89cd990b3236724dac9b52a2317542e98638aa1f123405d54d58ba61754a6a8a16aa1b096c12a8d30a7a34f44107550b808200fc69e5233888e110c6db4b7583e648ca5b7c5d30baa2dd45b7862516e126d61ee89b4aa1303a40788cacaa0f1d4c3a7875f27f31dbc9fc4a278ba6175468f8d2f192e33646938d23033211dc5158a25944e189451249b58d020e7c33289b507b60abaa7bc493081d307660e8c22936b1a04355839f0e4626d42dc94f7091a1312a7fc03d008233a2a7bc66507b60aca4dac3db13692946a66854529fa28dc51f8a510a5e3762a7accdf194a064c6724cdf832a53fa4dad4ad06620c4413689b5073e17542ec828b0e7a091c2ea870f03be34bc6928d170c021ce4a2141df9a961754a7c94f700a253d46758cf919be180421c94cd138a31c40ef94d0a9eb0144078803d02ca53d4a668447032a46646b254f582ca00f40788dc929ea10e43ea8750983f009403a80ba936b1a04355839f0e46199460f89b507b60abca81c33129593dc66e885991bb1307e02d86650baa175c2dc844d085e507415a82b3008e09b40838f71183e02424dac5d50bb2175c216808f048e1a04332839f07b60acc3558723051602644da54f79aa2357ca7b8cdc936b17542eb842d0112199432e95032a0a1adc22784330106016c35880bb23ae15b42b58739079226d408e8522936b352c2ea85d7085a113c21a84330b2214640d0950729f253f44d880f1136a00f40b29494aa0f352c66c8d271a2e348467d8cbb1a3200f402882bd02ba039c1775505812e0362a81c3c905c154068ce8246a9ff065c64954fda9de53e42cc8d9d29ee3762a7dd05b29f2111c2228dd89a97352c6ba82511abd352e12f82551a9553d6a7a8da8936303c467894fb02da26d43db89b10ea553ee07882f319bd53e66cc8dd119de53de0ca94cca9eb06541c654f39a5a53c66e785991bad53be678859919dd53b6227854e99af33ac27c8cd6a9d705e409e4bcb97a22f343128bcaa9d3045c09d54cda99a296aa73cb7b29cb18945c054e3827a01dca5354e18bba2df2a6fc78d0ef2050aa56c5d30bb252b2a6ecd890dfa3752a6dcc7129b3189463754d7805a02eaa6aca130c4a2842a69c5dd1a453426029804f1a1153460779198983f05d4a674c1d8ba6175460f86251839533e35886b70baa175c2168524a99b174c2ea94cb94b2189452a54c98baa176412354c79a5653166e685991ba9530e2e985d904de089aa60d21509dd52fe69184e91a5152f626c8554a977174c2eb840c90e701f40438101020e21ca450c2bf05dd227644e88a1012152e62438453081552de1a58cfaa94f0114a5354b59a9233e418d8d8ca967114c080848b099d52c6658819319e95076080941ca92b1d4ca4a4f71830602441388f70a95f0cfc1704f7184da0ac24d7c6b10d6e175402b805b135e14a44c78f7112d152b61368226a957346c68a831b19b152a66e38dd709f23442a53c1170132475aa52c45b2947041c26654a18daa1c8a99bc6d9266d1d563aa8538a93f195432d82e4a93b0cfca47949b8cfa17d2a4cc1770a1a113c2a549c38dfa17744e1451d87ce103228ac5150a3a1af2a4bc78f0ede04b2a4ac79103c9524e1338246a92304540b88154a91f07e4111548d81fe45fa846c2c921194f6626c93d8a9170c34143837ea91305e409c54878c424afc30c54858bfa09bc2fa548383160542a40c67b080e17f2a3fc683056951f629a94478dbe511c2ce547b9d5a3e7c0d4903c9113199c14388890ac94ca6994888ea893512443654798dee4542a3bc1cd0b214ab63368625255914c629a8530a8eb21b438152d58dd2136496a5473a58e1c9aa38c4d928df46ec8db9254a8db161439b546b82823e7aa34c17502ad2116422887aa8cf136c28f5465842a512a923c753248d518e33e82b2a8c315e4933545f8ebe02b2958c0eb05da02b43ae87b48c071bfc958860289cb1efc41f8867064a1394381545da5b210241f3851ea8b709bc115545986061d5aa2bd1b70aa9515641b859aa8a71b7c3935451855e0ad417e80baa55b22444479257107e178c38082052559513e2bc851ea8970c1ca25544d88d6063c2508499020245faa25d177066e05ec09b5449a2ae1c9aa23d16d0e4d4cde33e9336a88b1b2c8dd5443990231c2a20c033005a052c8e3543f859208ca090c121023e1af2a1ec69505c150ee99780d4a87317a43a2543789d250d608681308947195432f849c8937128c32c849aa867125c2428668802f005c1fe543182f204daa12c44106365094104942f8f3e1f9aa16c601046950ae0ba826706e117a63bc8759028608cc0d082b901a9))) (q (q (ReplayFast.packedGroup 6 0x574a00556f96ba55b640f853c96cf1bf418d8b66aad30254ab4556b8116021c0da81eeaad3038405755678cf617daab2c1f30465123e24780baaac7010421f8b5caac3113c04854d9a9b2510aaafc5c303dd55760299246aab7200c25f47f38fe601caaacc48b0175543e080950e8b6f03ec06b42b78b6e06042a742ad855a196c15b43f5812a064c035875d0ede02bc1fa9426aaaf02141b855558ef2051aaa9c1470f031e0421041258246049435e55518c1a1902aa7c1b527c155360c9954b83ce4fe43c75497a92e079aaa4c02d22fd551e0c18370aa8b184c12355438ab615c2aa0c457081954fe111949b044d54f607e953b892602ea2a5c18308ba152aa6fd4df03c154e607e80ba823704b408d81e0aa6f03f48bf553587ce112c204552f84ea0242a96c1b302ad549608e8154aa47025c07a80baa31b09bc8c6551988b217042a6550d813221c2957c117255d503e029940ea9ff00740128090a9fb071ca7d53f98eba4fe2199c3e908150ca61948226865709d431f409d82720cac19986bc8137026c04e8668a9f7142c98854f988b205dc2858546a9c317bc20554d58592032aa47c263291d52fe043808f017a00c420454ab8392036a058c09508ee02c2a4ac0f522fd50be3eb87eca8171b8c26986c50e0621b440884fe87430e84a055415838e055a9f9c4f902894f4614780b0a79b022c04693f28fa7094c3e9477588ae1dd299ac5a503dd1f3e3a887cf06c94c963d48236a63700dc11352af82fa04da924c24f03e60832919c27504da17da8d7c0ef2929467622592ae8feb041c3fa4ce588a6121c2044cdf8dae1b541134c8d8cca174c2ec89b50176021c07f8227055d2dee27c8d1296df199449385d3136a497c05a91d696d7027c8eb49b58cca26d25acd5191a6a35e418e8ce094a3038c6664a27a2ae1caa4dac2b52a660aca4d8ccd902d234a24d7c15d021a050a3e9c34706c91d862ea8761186a0fe45f247618c4a2f8c1fc8c328e1f174c5bd46fba46636fc21f8dd08adb54349248d4887cb0c749e6438d82da059467841df81ea025c06a4129873e1994340838d02520ad413582b282531a04332839f071a4674126808b010e01e42eb85d30d561c8c3e9840d2a2204a40ea89b5124e1ac435b85d505161c3c04c93ed294e475c2b6848d023a153c1f2826b29f253eca7e89b1085a14940ef8a512a460654a928d7887cb022c03c8665124e4914157438d8d021aac1cf87230fa604a40ea89b50cca1ae41c6807500ee1bec9f6856d0ad612342a7925b06fe07341f246fb80ee009c34086ab073e199435c85d30bb20ad4a98822687cb53cc4d7438d8ba61a04355839f136a199435c85d907ca0e3404280ff0ec10e36340839f136a0f942eb85d30d561c8c3e9840d2a2204a40ea8665124e0a2c387809102b60e34150809927da529c8eb856d091a042c08e81850a8a13dc37d8b6b144e48cc6c68b5919f11bee9f6848d0542542c35c86ab066e529c37d8d792a322dba37dd3ed091a529c0ca86fb19f2111c6774b6f9b5233946c98d051b3209842218b6f009e03c43a281db28290e360ad8681073e26d42eb85d30d561f4c20695110252199449386b90baa176414582b5044e0c4419c811702e205f48eb8093013e0e345bc88691b52364c6528d9d198e34142248261008203a437e804d03461d145ae87650f9a032c1b382b9069609146a84869832e32d46548caf19221124130886896f335e40cb8ca0871b0e34a668da8924f011c02182b48fa7544409489b50d021aac1cf87230cca1ae42e985d90e1e01ec0418089011a023c21a83e5124e2dac3b0c2b5044e4fd419c438d8e1e0e343e98761299a32d407480ac96d71ae4355828b05420264a53833723ae042c51386fb16b2363469a831d29a92d660b29519264a0e32513c6b90d560cdc6d48d792a325352493c3e50516249c6d48d7904c205ac51382a101324fb4a538d3923ae124c24694ff2a3204746c98d991a0a1774078804f27a1289e9fa94f4924f0f940ca86fb27ea337a434c0410dfa013407191ae8df71ae42e986ab05160a849f694a7066e336c249848d29fe33e46708cef19d2096418b85dd02d603c449393d087cb199435c85d30bb21aac15982af294e54b2107cb5d0dfa1f341b541298ba61754513931b23e626d434086ab073e52fc39185b52636199435c8a272a560ce4a9982b501fe0f7c68d8cd902ce52ac68a85d70ba654746918c8d0baa0a2c697886929c254bc22186fb0bba11cc2b594d5041e2de45ac8b6b285e15142a787970252139c1f284f702ee1de42ac8cfb028e20a41a29334aa67174c2ec93dea637174c34086ab073e1c8ca5f85b5144e54ac35c89b5067219942ec82af2636089aa95c17d0a9d289e2eb85d30d021aac1cf94bf2a3a26d433286b90bb20224046808f2a56289c15982af0176089c0169531826e0ce2513c45908ba023c04680890ba617641ef952f27964fd4513552f8cca4fb415a552ba97e1164227845d086a023c2eb85d30d021aac1cf951d136a198c33286b90bb211cc24e952b0672089c15783df1a463494a558d1507c634bca17c28b10d21774107942f07f954ae04693f4aa4f03cc0728cccaa3b115420654bf8bae174c34086ab073e1c8ca5f840d011e26d4a9385d50bb2091ca8e83df1a355476340839f0d56) (ReplayFast.packedGroup 6 0x1ab4294563f8a46148426e842ca41f1a5c90745178d2e145a9bcc5650d661cda5d5cb7726f22eaa93fc4e511012dc693f903e96c70ddc3344b4d96c62d345b884d30a5e1b8cb1f45278dea16242934a8f987a40fc0d08a8e9f9b14bc7e6503b9dc23f3c0d1903a97b746ec978867317b5593e26a91e30e8e21fc2ac92c917bd4b9610286d525c94eb6086815d275959361cc9302904b20949b4564b877a4a72a2cc6e528b159263498618a6df1a04094936e8ff31fe423c56418dea1a5c2c49640ac8f4e0c55245fd8092011c2fe56458dea147ab21c6972c830f0439b49a38d8a203441f87070e06188c35089a30be9571626995c4ac7f106c27d534189a64d02b1ec46b093d58ee2979639911658deb1784eaac6b1124ab7560f8d961c24269960eac670fe423c5631825624d2b17c62307e617d2b16c4610ca558ae3488652ac53016402d8620ac4f08cc3d3877eac4b023c12256238dca0c0c272562183f20912b0fd61f0b7a16e4829561fa28a171482e4d878606361a9d6d3ad0285587640187e507f9586e33d85f8ac1f1734b074119823204ea6c3cd8709c9586626d86bcac2f00dc20395d291171b1444555ed8d8a57b299fc4d3267d5856016813691171b8c4455613811a022c3215451a9d23d6299bc221266e00c4a2855e184f6578caf091b1055d573e30d95cf0c4158462978c56ac1f1bb4433427d861209f2b06c6930de6186aae2c52f09dd139636284e484fb09f4ae2560b808e010c15653418dc64d0299bd2fd266e115c20453658db24d929bcc6e526f158260648ed2817b03fc05e56079eca39740c99032ac0b19dc3295603833240cab00cfc92bff068c76d5589a04e56247e155fd82f64fd28b5c6d922d557ee643849598fa18946414483890612543344e0d832a065c70655f9a8a2026415a55f787d2103aafaced92066068c7e3516b8cf617d48b585f6abe7574caeb8408a3bb00c48ee55f187765732af7c073100e12e2af6c6e30a5e1c0aaf5c623040a17da8b2c6f722c957a602d84290071579e0809570abcb4a1c16f50e7a1e63d6427490e6abc70acca9182deabc30acca919370abbf015c02a81d2abbb54d42fa937f88a25212238d37f171111be2e9866908d611c423792190812523c2fe521985c2486417451b98daa19e4aeb8e6926a646e2aedc09f05bd576632085f6a90b521432085f4aaa3523caa891b8abaf574c0478457044617daaeac70d09aa21928b5c21922d5574e2fe9485044557464248606aa63475426c8826a7bb0c1ca98811722ee4f7419c5531860e512c112808b04da54c2ae7c4510c851ec63d887c4ab9b0a0c8d44153822a054aa34d46902ae05c419c55cb8dbe1bac5ce45e38cda1b242f155c989c211bc2b255c788d6474a6edc4631bb64bc21f7c03707de521aae2c2150405130626184c0ab8709fc15755c184ea190aadfc625243956f6228842aaaeb1a3c064957523a1518626d9460ab771a0ca3f93df056556e60178033032156de017827d28a12d1604c80be910f2d542318b448f5f1ebc44352c7a58e4742adac35f0dca1c02a12c25928494d5e33d9356ab671abc9ba43f582ca0fd204ec17b013922261448888a6871bc49a1526f80b649baad4c6d92b5156c604293f4ab3f1124acf52f98d964be28a0c6df2281502e297940a96df1a0c5b74c8d8cae3232a20c07f28814ce608a9338a7431bc49d054878d26521aacdc1672b3548de02b9236a7a303ac9e8555184d255429f9c16327e502c607380b0a66b06e499a43e5849e0f92a13c165284d50de0b19436a85b0954a1652218dc24882ab3c6f32acd568613795a08913116c2445583872e560a9fec26f27f954660c09518865309b419454f98b4e53e23bac26f0ee9538622b94e0aa8b09a4aa248738cae21ca4dac657136950a62289428a7df11349f753e581c24f929e5c26b27954f5e07393d6a7ab03cc9ea47ff8dce1ffa431c15d10c50b3e13282ce909f01144275495812e525228ec44b0a39541607a9504ab5f1154a5d47bb8de61eea97ec6d925f956b6226926ca36307e48d851ad889646b28cfc047233d521e3799486ab13068c769430b86165622ad5c1931ea156a611092fd092651faad3c4cb23a1559e2c487baa45709c4915535384d6088a938c4092ace1032060c101018110c622684308fbf1bdc30f475b84464d4c112441d894a039c3af875b0fbe1d9420e8013019d0a1614282dd24e1569607d95a383964a1a9edc45727b556862f78226ab3f09840b7875287f701043f28753001a0feaacec0ff2ae14e669cc806eab370c6c0995599820212349f6559781324fb48e9917eab2b195433082aeab2703ec06c47f584e61fd2ac8c0a7014a19a2ac7c4872a695636083827305fd562e08284ceaab30404aac5589861200e29fdc1f927f5131e07d84c6ab0f063401c523782e648da23cc46108f156162eb85d50d6e1ac428f93e3889a10b2173c08927c50b7e173866105bd2a3eac28a8f0b122fe2ac2c5830afe2a32a50c6792941560e8d486d70cb61c8aac0c27b05ea527c159557f8d2e0edc14183df05c93bf677e84f91de155f61eb8338aaf70324743449b89361262abad575035d55e607b9286aaef136c2c28564aaeb1e24449557381fa55c604c917ea2831b04a39513b9dfa4504252913a89371a0c8bf849aa803)) (q (ReplayFast.packedGroup 6 0x26e63628bdb10f648249b48c5c936f149c971948b016a1ce40c594e915ba26e44db8a5316ee2a9c60591e102562a8c94d8e4b165d2b7605a852726ea1ad40c592e315ba4c1494d8b73149e2cb46048aa5070e0e947e64add816a149c9ba86b90d6a16142b186c50e66571c8e58bdb1106220492b9297159713ec6234aa38316063c971827f0d2e0bd490c91cb26e20cfc9f082ac947f0e24b034a0fa2ce4e8c50749f1857a428a3f4c9f1274228fa293c527016a1ce43f494e90ae22a8c5718b7714a62ae609583831ec92a8e29391b70fd3149c05a87390fd215dc5a2968515722b8c5ef8b7714a602ac1c18e5c8fd302d439c818b0fd22a8c6248ab98a4e1b14b3d8881107e4fac1af8b72954706340c7852729d2522c05a946d0cc21a4c1bf86af2d4e384a3f4c46b031e149ca7480b50506592c34b86b9241e486433d948f194d149ea4580b50e721b1499791a9230e1fa48b7846f27ba149c10f8ab908320d749f5886f2c9e2b7462f47e9a352198499780b50e72062ca368c49060e46a433080b50e72461c2bb866726f21584a36932f29161b1456591bb11022a8c379918b290e13ec36c953515aa28fc5e983890fd1461e8d4932f291602d439c86c5230e45bc23793dd043e2ae420c835d0a4e4fac4378c7515bb1d1c964934d15b94faeaf68c468a4f199433085270dea04949f55187a352198499780b50e72062ca369187189331245975187816a51343dd8aa3a9164cbc12580b523521984a36818b149e2b845968c7107124e8c5519186a89b02d48d4866128da062c8fe865b265e522c2ad944d233a521c1258ae1149e0e2487f90a306a23f1aa25c1c723f94ed613891a09547220462383a52c1e2a8a624c0b50e722a9c1d28c48a2df02d439c86d90d8a31d462e96732205392e1d2957a816b02d463b4ab9822e5484427813707c2021417f446f860e0cf408b944a816b2ae439f839329161b94237868104fe4dd4ad983010d760c3c3918e4b016a45bc2b795f90316157c10296a52cc6474444787bf0d8a2dcc527835f02560c9a05ac6810e46249c094969d05ea4d5c8bc821d016a50cc24984852a7e1a54a42807b08a24ed2725c681072656cc3919375060209fca458e4b22de15bcafc818b0652089c13593c1a61a0f828b7c6e50d8a597c5968c5d2d3e4f044464e4ba6ea0c3c13f839329165a7417a965f2b76476c05a833f0652064416f81b507c111be39f8ab9072653a4725846f22dd4f068f184d50ab2193caea516f96e62b845278b2d070604ac1d38f5e88df1b541c9948b0cf2575ca50828325ae0c3c8b7856f031611bc8dcc69523725544aec80872bc945be33c86d52ba6575c2e984810cd21a548dc95512bb65a9a725c39329d2522c709c229194f2dcc5708a4f22de31ba55cc73f07264cbcac186d715725ab426a86e52d1a2cb255cd2e3060e46a4332932f0ade2d140c6855d0ab6062ca2586bd2d4a4fec65384d317ba2ae47258c471c6e1bdc9e04ab99572399a653d32f25c62d140c6818b2d4a512c9fd8e130e161b943628bdd165a5a7c44788671c96329a709cbdd1c26392e57080ab149d2ae655c80ab1411384e71b834f0686384c725817529055ab62b58c5ca643172c99092f0ad570d7c1818387274d5a36b46969ead535a7c59656a78cf617f4aec961700f200e2b52c3a9074e29ca7e6c0c91da93126553854523fa3f3462453aba7562202b51c37107c15a862a78524ad3f0e9c9d756398a5e1b14b1c568f98e2311cb478b72a58b17d4a9a92c4ad1f04ac2e6968ead3b1a0498b535589b64d52af0c46b0ad6597c3568564a3eb47d44489257252f31bc5ee929718e147d68fa8c70a62f0bd4af04c4582565a3a61ec4d509a630f254dc14d03d2595a547ca9b188a4c5c54755d1aba2205ab4dd45928e95a669f095a5093d3ae611880c91d714d468be82e0a53f220443d886724124d4242dc14110b64a7c2aa560588c2581294bc6c5252d583e41f960f068257b28eac85f09964752b2ec70d0e4e223cb2e888cac77134cb1d5697813254e2b33c5fd2a6a57742fa95e90c16599ab17c83f101a1b1427a962f0dfd58e63ab880910da58e2b4ac74916e5597e33f965ead27081c1c18f32ad231b8cb4744f18a5e134c362880d107e13c4b17888aad1f1b14269852f0eae48d2b46c4cb0aa95a2e40287ccad13219cb43c8290ab1485627792150ab1101620283f0ad0b51b432f9576a37f46fc81f48578d22118442b562b88ca58aab41c66105655a060958881101a13bab3fd5e92cfb101c1f8567ba3761c5c33a8ac1070e2802b3cc68d0e4d1ffe31287fe8c0f1a1c3035677a9d23d92964d1e30e8e4b248ac567589f620a28dbcc5d16e63024570903f236e459a914d3831db113ee371852f09a6489c41f84fb2452222ab39d1b726d1576611195d72bb14dae13282fea2074dac8dd4c43911e21423f4c5452212440c29783f9188519be33787e8ace3012402290e6acdf547c292566d808e011419e566b8d2e51b637a946c8fd30d741fc86c50fd220349b39185040a1bf419a812709e9054e0b8815290ff477c43f56698d022b82b33c2810cd15996416887eacc71a1434386690baa510ab30c2310c0d597e2b58722acbb219c8f19350acb7132c92a565989964da2b2bc1d3013e0362b2ac4550a9d594e2a7963eaca3) (q (ReplayFast.packedGroup 6 0x49f649180c6949b1144137864284374fec10d95ce90fb20ac3fe9360802f1b6443e8c61149a005ca2094190db21b5c0c5873f17621ca4446874725722aa45f0892328c23132881c03d008213d2526c017149921f600b86d918fe07dca0c4017802e384a3e8c59d0b3605ac07887ce802f005c29a94190f2b1b6435f83b325c621f48814017802e1b64630818b14aa076c55444678766077696d86610e6d005e26a853528320c4435f92e7252220d493e80f10f2a4a140ee846725ce13549b9934d0e260e2c41487d1101a1dc43f284ef09d604b421f801688cf1354440887b101a4824275925522b210fc25d84672c391e56b3984d526e64d343898829101a13bc0ca816503c20e2c3ea8794a5574aac95c54418db24cbc5985439acea40faa0cc6d70db231f2a04d5a710bd30ce6188c350c4a30ca0d5c13f03554b7636585350dbe4b72968c3b72cd5200636092d08f8f1f1c400540388b654ba9f5c57d24cd4ec6232868d2a614ea681f812b09aa53029cdc3030da62192166c26503fe0b34121537d8ffa12ba5bac24f16e91df63be87a528314de604a80ca854b0a94ace536788aa012402a80f924554d5643791e326d11f061c187c0915f459c1c28207115e220297bc4d924a94ba62f1925325e12b761278adc8d9f1b3c9b352e58326580a964c67b2c2d107621c841ca55b01dca204acb8dd22b2a94bc6cf2735181e3738606a30b1b3c8c2432988ba21aa0fec1fd0651488e0289438a3eb1b24956486982d621a28f0c6c725ed46de04386428f8319c49be82070f81466e3128c7ea317595c07c81d28e0b1efc41f832325ca1c12792cf2520b9461e3799648a2df15ec9334c5d811a3172140c39b05013f360ff824a9f4f1ce462b4e4b8ad631be33f8c6e987b14d43628865187913fe029804f09fd311662292f08bfb19e42fe4e138e7602d26c3c3f918bd31163128c44994f02249744c6f873a50223fcc4610ff1317e259847898bb02142644c49a07e3052622d2ab2391211697888452b7d310e1dc9566987b1d5c4378809181758dc8e44bdf87ce102a5edc5970e7d2f4e0ca8f109757026401c4ba98ce658b25bbd23306e1294e32f84a086171b1cada4281ab520884529828129020f6c1854b4d8d1a301a597c68d28f92b8eb2d8aca95c30ed41704add83e6500c1064ad58d1a304a565c68d23a12b06043955685330a64151866886170c2c94a49238752248a551c4df08da59fc01c49b98cf611b44dc8038953709fca314a4f8dee148a526c6d918fd28060428a9a9373101c24c40b5816a2ea242dc6c52c750d561af8354817f1354372852f10b502d605f80b4933f049c19a47e98ac62a0a05ac0b507661cfa279c6c52d5502fe39c80bf18ed13c63cc8208817f02fc05a83af0dca3174596868f0fd102fe8fc8393016a0ebc05f86790cfe293c2788bdd2cd25a5463744f18dae11bc102867f0cf21b14526889124ae26e45ee40bfa3f20e4c05a83b1075e267c36a94a12cbe0f241e683cf149a223c3df883f017e13c45278b730d8a0d7c09595b52bd60c9a278ca4d111e1b941838419024e547c278962f0a56311c54795dd2c8e148205fca4d111e20fc4068303031e2dcc18086a50dca1b1419b8419252a4fec093951f017e13cc1f985f50c461c041a183451f4e3e2c7d58e0f0522065c500499f9546267c5b991f9149e04ac1af80b5075e1b14526888f0f7e0c9c192820507062b841e691da933f47e41c980b5075e1c9436b8307133d2a8e1818b73060247e41c980b5075e1c9436b899facbe0f245268419111e049c4068405188e267c547c5d526a9294e11092fd09260ab2526c6e52d51283e37b92c493734e6c63749b7911a1d1c978411f823e05624cfc0b5074647d463b4923a742489c62148af8f7e0c8a3f4d6590e4d149eb3993a2816b02d45d444058d8a571205ac0b50e7231d405a85270f761c242028391071e0e04362967b11022dcc3df86c506be0c0cb1183250b9a04ac52645278d8a10141c78391016a1ce4293967b110215c43848405071e0e041e98b730dca0d7c6c34527880a0e441c78381016a161c2c285270fd2220438486e50d8a1c5450786471582280456a830318891fa636287bf244e2d343f4835f2751149e2028391071e02d436286930de659ec5658880880b02d439c86c50a4e4b8c4db840518be2ddc38684d529d215c4529812b19e62eac414903f181510164db80b50a4e4dd435a830f0d761ae418086af25c609fca4587390dca15c445787bb260a1cdc32a865f124e248c0c489b9133e57e454782fb05fa0f7c9ff8a9b2bbe599c922840500712a3e15980bb010e02140f596a2933f1954493865f0d76267c17e83df1536577c92280390806466c1f8499f8cbe1954aca82b3016e267a4dcc7092d1e293a4cfc6bb0d6a2a6c4cf821d06e20f840d985292336594a4cfc6b50652089c1f0808f0366594a491c19125362a8c04c82b2915f02d439989b7016a2b8c2c48c3d0a8a149c0c481a104fe4dd41878aa5154e1ce42b8870906021abc971948b0dca1b1456e8659124e22bc01c846d07da26e4a438a8f0a5e374cb1c48af8e12267c4578923253e4cb2571c9b7016a149c9ba830f0322029c3998add936e149c9ba86b92396474c4dc4aa78d2e488a552c1cb27612a8e1ed8b73165a2a94604835f2c11) (ReplayFast.packedGroup 6 0x2efa2f1cc5928c23124635427d802e075c13e836317d113ae3708c4489af4bbc43a44ad91c202d433694451106220492b880d107e178c8e48707040a1a841ae899f09dd0cd62358567093109f643f918483af06ac00b836309ae075c5f48c3925ce31ac33692b911061fdc60a8d87066a02d20ebc1d7002e135c1b18c3918d647e443d92091891076623291be83af06ac00b83630c4a32140d5862306c61b5c35686a904fa186434a8c15167630e40eb873f24ce4faca30856715664a6c62c80c90a5e3aac2d58efa83af0d8c0eb8c7714be076c0c58ab283af0d8c0d580170d52188c13e861913be276c61c86951676305432a846b08e618bc31686ad24ce4faca3085672d322acc62c80c90a5e297c2cb81d703b23bec3a985a7100612fc77a427d88e606ac00b862f0c5a0d8c2098c3913b6277c52f827d03162acc0ed81d703b202d43a984eb10064cbc60a8817097e2cec34880c90ffa12b213ec1ab06c630e45df84d70826297c4ee846b119e0e240c78af1265e062c341827f25c62cec559818d0c2e0e8c60a827d019257a462c84d326861e1c0d748cf8356005c1b18c3909ae19b435f871511022214913874b09d631dc470859c89d7518462c86e32569135e36b8363191511ee0da9578866b165c230801707f211cc33681ab06221afc97888cf1106220492b87f7101a461494b847b2c66081407688e3066a14ac2da85c309d613d47fa84d703260594a4b433588c20d8c62c8579002e0fe423d80a914be484c1b186ad0d523164578852307360ab4a8f83db0669238e1b186d90d5a1474afb840f082249844718c5895ab59cc9784a218c46104c8c3496783b64b3a3ffc8831102212441f87ff068e4882467c52f07f24ae440792f88c071894301487fa4a64ae2322d1570e5112ee446872886c706ac36f8a21002e0d8c25d86bf0cda4d641d391610c8a062c99791d9163d12ee510801725e221ec8ab81ab0dbe1c9c34788cf06c706ac51080170cda21fc23986df06221afc1b189670e4e1a3456a80b511c2511496e8881259a166c41f80f10e061bfc0b5862d0c5e0d94b4584ba95ab06ac36f8a2112ce1c9c346836325be21fc32286ad27d62e4a4b3c017136e28821b1c1ab14421b7c96f86bf002e19b443f84730c8a2b5405a88e1288a4b74440887b259a166c406883f22ae03c488191c90e061c9c316862f06c61a34917818b12cd2b56356864510fe4fac0d58a210dbe4b7c35f80170cda4bc49ac887b074e455c393868d265e2c5a510c6d7186e288432286d7152f062c6344a2194422a0253bd2092595288634681ab0dbe477c81f44cba07e132cb3c48e18a6a02d243fc8e110fe28845e78c2523d22fc2510c1ab002e1b7c96f92f110f6455c5a6872690ff06ac36f86d718d230dc5f38ad510fd23860c58645944206ac36f86d714ee23843228a21111a478c81f8a818dae304a322ca81265e1912540c6d70356288436f8a778e562ac41d58a71a65e2ce2322ca210dae2ce41c7868f111e20fc44887fd144206ac32288e1016a1b7c00b86d70d7e29c43378ab118d2304caf6870308c2032462b852b095e104c4714a719562031c6348be71246518462b4a218356005c33686df0d7e28849ac4a6fa65e2c9a510c017136e28824f7c3ab074e27ba510c1ab0dbe1c9c346868f14de0ea49978b0491c71ab4354944e91c3238436b8c3691c306ac36f801711c24bc443d91570e4e1a3c53848cd8d1e2c82322d32f0356191446688e10dbe1b5c59183ab1442238caba4a218dae233432288e117e9238e0ed8a3c91c306ac36f80170d7e19b49ac83ab0752233e9978b06919b19140d586df002e1afc466866d25ba4d640ed83ab265e2822466c1ab0c8a233436b932f14422c3c0ed868f28f9233632286d7035614d400b937b111a1d1c8fc88930e9616740ed8a5c8c8b06ac36f88e30c8a005c36b888f111a224c3a3874b11c247e4467464591c606ac36f86d70e4e19143478a8114ee2334a2248e383561b7c47187270e521a345374a71a65e29c2537d32f14dd29de9978a7691c7005c36b888d0e8e23848fc8ab091c34bc454b48cf907e06ac00b86d706221afc54b88e111c614d48e487030c5a18bc3e848cd83560c4435f88850e96220441f86df15022334467853523924a1438151f98cda51128b7c52d27792dc685f8ed9057e428a3c2d3ed04fe0aca280c0ff27d913c6416938c83eb161cb2141ddaba214020d5cc3518221e145b8887b22ae077463386d7190e06ac00b83110d5a07d42788aae96e31b5ca0c8c8689e306ac23cd347177507d6346866d0e16172c9f58be514b60fe423092b9110621ec92b87f71752455c94b918508f211ec90d81f504b6111c31a80ab09e221323c2c1ab0dae47e20eec1ab002e513433691e7182106ae60881dd155e005ca26866d0d7e30d40d58b7118cd06aea208c890d5a45bc9978c7314b62cdc0ed80c9186a513464494410d5a45bc63980170d524bc443d88850f0a1d2c9ce859d18aa14ac2c281ab0a45513636b8c86a8831b5c6438c35002e19b4a0c88830fee322439d8c7317ca005c6c38c10a8334bc400b41dd8dae321c0ee8c35002e319c33686bf09aa51bc608411b82ca046a0eecc890d520ee42c381dc802f005c36c8c7aa6c31bac96f40178db2005c618528584c214d42cd84470fa1))))) (q (q (q (ReplayFast.packedGroup 6 0x296a3f4c3b708e62d1230cc43107622abc52d8431033e076c30ac3cf1c5510c61db8aed08e61524633819f0c2a10c40c58aaf168a296c05581db0fd2321c1c48e5f0c320e3c5c247e98a92319c0c58aaf14b60e4c39c8e5f19120e0c1d58b852b9a2cda218c54918ce10c452d819f27061ec60ed83b715da296c055819f08e6165c60884c5096639d49dd90508c2b296c1db8473168a0edc57680ab033e11cc2cb8c11098a12cc73143b788e61524633819f0c2a4b8c5dd8a5b03160e449ba8aaf031e063435781db076e1ec49c1903d220254e4a448e6703323dba3d8ca5b25c62e1487f8387190e1c6e3408722876f4dd435a854918ce062c55783a9074a322459b8739076e4c12367d0ff1cca06647b646158c2a15246338bbb033e062c39c83af155e32249a48b3726ee22443fe9315182118565dd83a304fe11cc643867307220ecc644934926b21b243668c7b170a19f499b45e582563e0a165d2170f620b2a1dbc54918ce158c2ad873504f62a9c1db86832d3115f65dd819f155e1524633857d25a231522bec59709ee05049c891fd0a8a3f922a4c5490e7215241d98c8725f620b44428a5b0fee4cb41c48b8525c62bb22a4cbbb2692152444691e325f515262a48c88866b322440b91b50fed08662ec824b1ab9067e639821917760cd439e8c870dd6067c6338a5b0e3630422a4d67918210cd610c833514b62cdc5dd83a70dd6067c63385490d3e2b8c6084549966e11e45dd44ff8cea0e2438a44798e5222343a392f1265a4d3463d8b8509d62bb20cfc19f0863062c557419f833e086639d8c88833f08642b393830ad2321c61a8be514b6067c576839108622e14a7492bc8863086452d8569190e159c5f28c351776067c57683910ce6005c2378205044231ec367883d22ae4d1c608419f87124e8c0558883110a1eb43c1819f024e04ac5c28017071e4cbc8bb8b37040a09e414b421984320cd639e8c8684334c8c39d8c8904323044346857918aa1ba42be8aaf13aa274c27f846b133e005c52d854915da1a0c1ca84eb25c611e43f48561031e06342378c7b1122197410282150cda495c98085e500720fcc1f883350c2a10c24cfcb850e76322410c857d18222abc52d93c508f113fe39d8c89043215e460893230d1a31543748be50ce613fc5c28a5b070e51ca27fc67326461cec644821918221a342bc8c550dd2296c27f8aed071251ca27fc017186a0e54971846f074608141108acb18f613fc44842198e76062c5578a5b0e7a32246438219170a238c9e2881691c70ea45dd421984320eac9978b368433005cae489d513a6205c4468747031e0634444838f060e00e496d83c9066e085410c8aed18f60e2492c47f7a6461c5a254c3d524190ede643809f01ae03ec07b808525362abc60880c317ca118433983b707461cec63984b311c613dcb358c670aae4b9c6ed882b0fee1ff462f9265095210dc1f183ff0d1250bc21048e391c6414c0ab81a51fc1238e2c694150ab63f7c0d29050876f03ec1db873b18e50ede5f28aaf09660edc88e93832235233e8f193308e371a349978b85070e1c6a43ec1931cad205e4288bba8ff721ec90492728fa3113421746078dda181a3cac4d525a51b662e5866d23d6496236bc5d50ba618fa322c64510f51afe00b93fb0486099c19b462f844a0cda30cc19d22cd181e34491c28c0719cc8b144ffa4ae4a5a275c395060e4d94afe9294892b181c3fd84ae86db027c0e941d7802e011c022833a8357005c183966d28f101863108a4d0c35005e00b80610d7e06ac30c831106da13fc40b80b480c306ac30c81d71c261afc00b81ab0c320db4297849503ae1b5c3548ab109d61a4c27d883714ba076c9ce401b8ee2006c030812c892b062c0eb86a90356186439d80b506da005c36c86d706221afc27f849510de478c609903f18d112564458495182631a4349943889ff134c371852f0e1219b48fc9321110622044429257101a489c41f874b0bc2440c27f84fd111657b431783450fa113ae641860318250db60eb86a906da21fc1b681d70d5213ac2c2846689d7238c0d580170c32205c05a879523f2220441f86bf11c2233c37286ff0c4613ac1b6887d0572075c3548c071542318c1d280c908ce0ecc8c3850725363b7a471c0170c322b543ca48cf818e005c0d58619102e1e541b681d7016a13ac6218bb48f2b1b5c5de836d03ae1aa43ca887f8b12119a3caca8110fa0ae40eb86d70d52119c1d98ab127064a6c1d280c91dc112b613f839523050db60eb83b310fe21f415c861903ae06ac00b86bf0d520e3c23392db29161ccc39d80b511c212b4275862318a21e5430d81d5059a0db4121487f8dae315a43eca6f10fa075c2c286a908cd21f643e932f002e18648fc887b24122ca481f8b1890fb1b5c538487580a22dd22f0c3f70c5a17823c3c7870ab1205e39d81d68c071b8c20d86890c05186636b8c3703ae1aa423381d724ee18640eb8587265e0e3c51c8b2115a62fc454a929b01920e249144787905e1e2c0d846198dae005c0eb83b3265e4b6c13b85cb186e309459087090cda4bc4441962b17e1178e10292e886c71b8c8aa41d786c6075c61c427d819221f481f41d786c61b5c645801725e206ac0eb86e50c31075e0d58881107e1afc0eb86ff11c209f4445887b24120d8c2f1461986c6) (ReplayFast.packedGroup 6 0xed41d189130cba19941168351068e0ba40e18d008bc724541da83a30cba19942f182e0922b29fc2ec8b330ba629b41148bbf076a244c1a38d351272175448a81d7177e08c44e78e3894ff17542ec824b1666174c536822903ae2efc1da89131a9a34c41a48cff00ae1eac71c8cdd063624d2536c3b507461ae49ba45e387aa35420ebcb33177e0ed41d189130cca1ae42e985d906fe0e441148a6d074a178c0eb8b7f22aa2b222f1c5d91666174c1148bbf076a0e8c489862314fe178c49ccabd1601075e1da8bbf14da0e9433286b907460dfc1c88b33122619742e985d515ce0d245c181d712722c0459b8ac51a26282c5f382e497072efc1da8347069229b41d286650d720e8c2ec8b330ba60dfc1c8822906be27a44f58b3d15e6081c67e8d3117ce282c8ec4ae78bb22ccc2e982291226175469a8d8d166e081c5734a7f8cba19948c6930a94db176459985d30d720ed41d1866506fe0e441148bbf122629fc5558a6d040e34d41af8ab496d7015402c82e896670ed41d1866525b52b266c694b506924582562cd8d068e357a2f1cd351a920d1c8c68d30876b174c1da85d5178618e42ea83b51772174c5d9862515922f146d983c30bc62b12564c3b512261ae42e986570baa176435581290e7a2b248aa8639175a36cc1e183cd079e2b1439191631b5235d4697822506720a44047952b196a54547b843b59af20f541da4a0b8baa17641328246877738e402c83ba926f393c68d43bb8cba19941dd922d1c71075e0eb8934876b0ed45998d791416244c5b58c671af6359c8cd8d3b20d600fc1eb8d2102d603bc99785d30baa2e0c5bf89372309319e1d78b3296d7197433285d522fa46fa1dac6650cba2ccc93589130baa2dac1da82e105ca45f48ef8c6696d7199432e8b3324d635e45b591c323bf01142ec85d7013e045c01c4b6b966635e45b591d98cba19948e1c3c305c92dae332865d166649ac6bc8913238647640238b6aa3b30dcc63351c38cba19942ea85d9005a035c0438247237f0dcc17051b58cda31fa8cdc65d0cca0b848c68db2966735e41c88b331af2282c2e9919b16022af41e18d3aa3370e3c6bc4b338ba635e42ec838f04512af65998207157946362ea85d904d2091a8c3c1c5267146163139298a3071ae496b8abd14120e0c5804ac592262b128b1c9130ba617542ec8129045218e48aa8ac59b660f345624d79941635e459d4ae18cba19945704e4fa96e345a6bcc6b925ad2de66bc8d1b032a2de4a538ce09623529c03a9570941717542ec82b90496174c8aa86391abe08c46424913a2aa0f4c33283c90cba0f6c76f82e107ba54442ea8d5f1b5235d46978db3122a0af4588891306a2344c08e91d70132393c50551618f56344a7fbcff71b813fd67fa8d24a2ab174c2ea819f233632128a8d1510892111c6e55151a7a63762881c5d30bae52e27fbcdd10c02355a7facd170c0234ba7b6c443089236e276fc5d50bb2524a732c5d50bae10b272bcd4309d2336a4e8cca9195e13a4649491592a6274411889149c9f065c65a4c49989234ba71cc1870312475a709d4ff22fd376e22e8aeb84e61b5a573c5d30baa2bac5734c118ba617646084d879a320a3468f4d5d994a364c23b8d989a8b325c68c828f1a29339e112832f056532261348244990f117436b4ac58cae19941578ac51ae931ee6b88d45051e32c263bc25904ba34ca633cd3b1af60c6c6734ac58d561ae419b8d8d1a9236a418b828d1589317e245840a98ab17542eb850d085d2bae579862515d53126a698d14988b544c68f4c358636350a1cdc39b044930be6e08db508ee32aa14fc5d30bb20a7c608c26b04492f9e08e8b6a8c0b4acc3024be586320c6c83d4bbb994e2e4e22c84cc960b2c146394b75ac622322238c47118712d3622d86d6966f2e2c5bf862517052c8e00b966d22a12c7e074816503260782582c0b5185d07662e6868903b1233e467888c95db02d4639489d870a0e2444e4817803e007401080231306067c40b89a5117224a447093a895c71b7c36288e114ee51d256ac8e10e052b2e9d58714955f13649794a81a28a3bfc252913c94e301ec03b854c94df1a34a294a5b8d261bccb144a4d8346412c252905093b7129474c49d5808e46324e9ce391c9e099c121499f8cfa085cadb48e380ae016c294481792e625bc01c47f7a65e29d230cd28f019915f617a82b089c3475c00b86bd09c2519401c4517875655d223cc34b046d10c602d9560876f0544b50433595820f820cfc54918ce062c52d819f155e076c55783350862145c5dd83af166e32242a48c67076e2f941b98a5b2bc2321c99184788a2f32241db8be50a92319c0cf85970a2e2cdc1d591230ad61cfa28bc54918ce0edc5f2819f0b2e0a0c3f4873e88630cd42be8335076630445578b372536032428b8ee2866b2abc9c18335076630442188b37253603247708517874a2eea218c54918ce0cd41d989d313aa063c0c691d7076e2f942358697265e0a0c907851724322e1433d8aed233e31ec1038ff72af255fa19acaaf1912238c55786190a92319c52d83b717ca10c459b932f05062e143f48c87070e0cd23f4c3932cbe1ec6357837e88632abc2188c888c3332241d183af166e10c65dd93492aea30421dbc19f08620edc1d88aaf27061ec452d43b7876e2bb43f486190156)) (q (ReplayFast.packedGroup 6 0x4fe4028874f1426189c50840c580321ae409386ab071e0ce2037c0eb07be35a2002c00501c624e2002c0191afe03340b385d30bb203140f089cf1b5601bc188831b063234f46c98047044e497c114833f0552021c1458d53195204440568093012a475c664811d2956341c15c8004822304443af40cd8ba6175412682611b7e116c31e406f803235fc0b380c503c2273c6d581a103ce03343af87b702660f3400c81270d721aac19d8d3d1afe059c6b4832b00de579c654406f807a0a3c05693f911d60044037874e8657199432b82d5056104ce00c81270ba617641b48d69026608a419f828b10e6354c17682b9057e2d32099c019024e1ae435583730671033600c8d7f02ce1f2c3b8836b025a04cc29a810d1b72504468340c5803235fc64785c90f22031469e811106220332088c0191afe049c1b48d6904ba059c01e85d30baa17642eb94c3044e36fc047940f15cd033600c8d7f024e172464780c51a7a0da46b4825d0f221f2c3c7876f02ce00f4096813306d60d94004810d0222043c37286c50ea6341c43285370c5621bc37f40c58f221f2c3c787990ede059c01e82590636566c096836b06ca002400a8111021e1b943628753041208343ab8671107a178200cc5d5018a00646b483dd1a4605941958a7f0f2203348c08dbe94ff03bc0f083c91b56273e0d389399b7a569466440cd803235a412f83dd1a4603bc0b280cd007a2b143a9401980322ccc195c0c5032632a416ad5991b75006600c876f0ba6176416a8ca9008602649e582a51a7a364c18e83d91a460594096810b021a475c02b8d0685ab00643ae832b05aa332404a80ad0516304469e829314fd0b5616a80190ede015404f83d91a460594096810b021a475c68383d180fe070c0a8432b81d22cca16ac311295a34f418e8a7e83930b54a5540cd80a23b7c6a940c5819a35a476f8d53007a014400c8799047209441ee8d2302ca03141958dab07a20afc66482b903924a6a1e8c0c525310cae1288051057a4a62066cb33065633241e88ca9012a00643cc8edf1aa608e402880c51b6e1d7401e8165139e064c69e9569049e1d4c3c88769019a069c55e40cd819a12cc0f143d187a217642e993cb1a7a3b7c6a980190f32364c1f2c3e505165672195c0190f323b7c6a982390ede015449c8d3d07b2348c0b2832b0086025c8eb810b0172364c18e819502590cae76f8d5300321e6411c89391a7a32a41958a7f87a2364a49cc05504e200642e985d9008e52b411293cb065e0c441458ca91b2606649fc815d17ce341a195c29307c908e66db85d30bb203cc07380ed1ad2332465480b9279608e46c98d3d05160f92062c43514fd006676f803d1aa601441958d0702ba24e4562874f00322cdc6db40198032354c1958d0702ba24e401e8051158a1d3c0868ac90572037c3bd8459089a36e46da93f3034203145a6c0db199100666a9832b1a0e057449c803d00a22b143a78b37003236da59bc0f301e235a4599c3d91a4500661958ac51a0e354c3d187ed15921164226845b1b7236d46df84f9285a180400c84209593354c1958d0702ba24e401e80510ef62b143a786b10d7217543558b331b72533c9378db51592501a599cd530656341c0ae8939007a01443bd8ac50e9e060c59984f71b7a169c2a64b33821a05740a38ac986a236ac1e28ac91ad12b162ea85d7086a29fc5628dbf087a2b9e2168db4958b09d45a64a7f8ba61754562432b94fe36ac19583c51ad10cae53f8dab06562b260778ac88657354c1288a7f1b56354c028803d0ba61754573874f086a18ac1958dbe95cf0594564c3c71a452b1619586fa957b0f146d54a7f9aa629fc15e83db1ad129fe6a987b507b635a41288a7f1b6e03cc1784a7f9aa60f6c6b4825100a200f42ea91811b7e18ac53f874f01de29b253fc16514db0f74691493984aa54446df490580a209543a74233837e055a116cce91416354c35c85d50d560d741168369046234f419d831b142508b6116816b122908b61168d07000a2452116c0570466011408a91d714da24e499c81c5045a241466480e3122b0f7c6914905812e06ec65480e91a4508b699c81a100ae011408a91d70126094c8ef8dab045a014432e866519920ba448a8905263d29b6119834b068e341c8c38daa9273174c2ea843523e610d46df86fb1eda041c9f3423386ba0da41198347079a36aa316c6251b7d18ae21a8f6d087a105e62a8db486d31ae4355829f067254ca119cce902ce094c69e81f3063608cc3ac87c906c908e604b948c800b00141a5825300a20d941b48a6d1a7a542c0f983170466364c3ac87a90f6608e407180e901de33246548d690173025c05c42398ba617543a88435047236fc315862d175d08e657582f11ad100161a5825300a21ac435c85d50d561f243e687790eb224e411c8005002a051c0a184f7034636f466495a51b6e03c45ae8435082d29b61a5825300a2174c2ec836506d20c44a998229298635a41458dbf01de0bb43db87a5127208e4002862b0ea5273e14f8c111b260a2c0cb80ac882f105c9378db49273094c1a58232922b17542ec80cb29aa0ae41258d52922736346a483171b51178e07180ef19810eee3438ae8876b18940cf41d78baa17640eb8915076a244c2f1824701020eea489c915057229b4599838123050ed648a81d7177e) (ReplayFast.packedGroup 6 0x22845ac86d90e1e33e2450c5d30bb255ac113470f9b5235d43328657055e3524a4a828d196a06644fc46d98baa1c3ca728b84828f17840998147000a5484ad78ccf196e335435c86ab07ae0f74663833919860c64a8d45e18bc20012099c005028e32ec2eb85d32a821b641168d2f1a4e111c66c88a1192e03b448a813302ce05a468d93671a5104ce0998d1505aa345c0f98d2f04b600fc02482d51a2e03e402a85d90bae027c5f3803919f6042c91189cf86a2072469049159a4e228464b80ed19b234bc22381331a2a096c01f80550092199432b8d191a8a0ac447d8be719f605748cc42a58cca1ae4152837e91432284a9141339a5e04cc68d95af120b34a437e819e826734bc36c8d270ba6176413694ad2a060894188832f19b256bc69481691a5604cc2499522826700f468f828b088e199432b8c97056603b40cc93f9120a04cc68b487384ea468215dc2bb18e5051e0a38873000a52ec22985d5235a175c2e99541122924e61288291057e4ac248ad4cd11d737442528dc88a6f32cc2d785369143124c695489f8ba6175c2078dcd08e6124cab48cac90e7051c518483d9baa13e468747d18ba6175c20747cd8e6a16423b8c08d29751db62e985d708a6317a0a3c1470ee21db23e4c3cf0e6d1dc66ee80050baa440c8d687710f3b373c2528dc68ee30014ad785d5235a1adc358851f0ee252a45ff477182e654b23b6c1471a590dae02b811d06d51b668818d2a828f00140a3867188a652ea31ec1050c4f06040f74147800a189c0a3462d88963992315c3cf07ae0dfa313c1b90b62481ca5d454981fa07ba0a3c0052b5e349c6948549000a1ac435b85d30baa46b469284a5028e0dac08e852519f613e45fd8bfd0bc234bc3128c008bc3174c2eb9540828f172466c8c970332347c695855b0b46051a2e4c00508eb045c23a45499a4e34a402b805b06ce33ec9268d248a6f05e40dc927a88eb52ec0468136882f091c6ad40c5836607ba002cdbb018a00121b3c6b10d6e015c02d8524865712342bb40cd88b21532002cdbd000a156c6dd4005833e174c2ea8639019a36fc0028db90dfa35fc1b394cd1b761ce41ee83d30ae6348c6c9848d06550d9e6df80051b7236dc37e8d7f0576166453642bb8ba61754a6d40cd819a1cfc2ea85d30c7236fca668dbb000a0aec6dc8d230dfa0f746bf43658ba6175451240cd8a920332002c005255e33a2195c19719510b8e3d387cc819b36ec2b88dbb000a33a4094832b13fe1c846c980cd05c50cae0948dbb000a33a42e985d90576348c0168ca90656021c08182251ad234f41478ade865700146748179266a36f215dc129000a33a415d82e3962232a2160c48d01810aee0cb82ba805b03f48bf802d28610aee3908d9284731aac1eb8722845b01548ef42098baa175c3e8411188b254aa066c293052234f46088d68803314e4470853c800b36f408880cd000a00646918dbb032a364c0dbc55b028f1c842b841119b7603162d18dbc803300642de8dba8033031465480fd041204446b480191afe059c32e8665079e36ac0a3930d03de53240b981811aa60b846838db9057a0d1c3e9810d160e2c2c3e4852d2aa9051e0888147022235a400c8d7f079e36ac0628ca90412049c35c86ab1aa62b8415e83472afa2bd2062c0cd000a064c69181990189051e32e86650baa1764a64930d036e06d4172824a8223033400281111952064c48a411187be03340028d23032a0a946c940cd803235fc093825d04b235a41b48d3c800b00146db80191afe059c0668d07021a051c6548209025a1dcc088879d0471082600c8d7f0ba61764188831b063234f46c982a90451051e0668d07021a013c0028db7003235fc0b38127007a323c2e985d901da0444096831106360c6469e8369067e530c1148d691aa61bec1458129069621dc5d882ef177a11d416082bb0db10446086804f1b6e00646bf8167007a17542eb876d0ee61de45ae84350df610e46da842f09ee051c1a5918d1aa503360028db7003235fc0b38127007a1ae42ea86ab00ae033408887cd0ee60cac1b28cc9009a1d3c3cc82e31a7a0cec18d812d02160054104820d06d632a41478d69142608b41b395110c590dae2ec85d700862eaa171c0051b6e0cac01e80cd003235fc0b38365199201343a7875d02221dcc02b81270cba19942e985d90bae011c1b48d6906d60c44096810b001e00e404c8ca9015a0a2c8cf8d5305c60f4615f8a0886d7006409383691ad201346bf8167007a174c2ec833f0452354c14588a086cb015c1b28d3d008e2f9a1b2c1110ee60d946b480051b6e0cac0668057003235fc0b3803d063604b4004801517ce1d3c021879919520a3c104436580ae00646bf8167024e0da469e831b025a042c1e88be6865703cc07889151ad104460028db70f3a044411cc0f301ce08e46b48cc91aa60b56132813385a247b2088c03d000a36dc06680191afe059c5ae80511aa600646bf85d302220cfc69e831b113d044609386b90baa1aac8be833a819b10d42228439082e36e2037c2b905e1001600c8d7f000a348c0378319018b0f5c6c9406f8032049c35c86ab00de0cec16a8d7f018a08b450640c59a7a32a433286571ad20ac414789f880df001469182d5195201bc00c8d7f019a059c01e85d30baa176406294c304520cfc6df828b1aa6))) (q (q (ReplayFast.packedGroup 6 0x325c23a83c483e705e40f740cd83e602e464b8cb3019a32440e083e5195a03cc64e82d519360cec24f85a519610cee6498c95000a0fcc35c86ab02fe06041b48ca113a2326419d831b1681127e05c8c9701be07ba1f2ccb3019a569464840cd996607cc64a80b9192e039c0728cad193a033424f83e51961127e1978cb519261ae4355808d02fe0604a67836919420cec6578b6719310f9605c8c9701be4cd2066c0e7195a32cc05c8c970b5e13dc27c8caf030203321e2ccad01e60f7c64e41f383e632b40798c9d01720f7c64b41f3817214dc64b40b981d2038c05c95091922569465941478f02218a05cc14701e2127c38780b900aa0b546cc8d5703e617642e993cb1a82529c1f28cee83e703c424f85d9028e174c9e58d410e1e0b546ab81f300aa010c04b91d70216019c03480df0f2e0dac68585e90ada0d2c6d683c51b0515b6033806901be0d442f4449f828e282c071849f0ada11d46658005028e0cbc66a85d90ba64f2c65e85dd197e18041ed8ccf19aa174c2ea8cc30dfa31e22b6c0e3093e11d46658005028e0cbc66a85d90ba64f2c65e85dd0086037c2ea84590ada32e45058cbf0c0226ec9158cc306962eba2b6c0e3093e53e4669453b83e601ac03487a90f3e1f8c11b924906be18ca24fc147012e037c06c82f52b3911d62ea85d727c50cbe22d8aea853f589c0a1414781de03c42f18a511ada025ca878d708267093412f826104b611d46b040b388722d72036c43d16b9001600295af000a174c2eb9541053e02cc0368dd904aa3b7c6ac406d81660a7c29d80b3065e095424f829f000a051c88181330ada355c2cc806c8adb3b7c14f44758cca174c32b85d91a66339ca56406d80da01a412685d30bb23b7c66e8c9b0ada52b4112831105165532197c49f016601b4034824d053e00140a391030266174c2ec8f7119f211d4a56822506220cbc1458da9032a1724aa58cb48bc303e40e445c9853e02cc29dc4750ba617649e58edf1a95127e059829f2a0611d676f856c81670a7cafe853b093e370c0598133000a051c8818dcb01e237642e985d7071a33c401e940f0f22103c249862d195d02ce00285d30a3a0014a5d8005028e440c8a8853b08ea32bc14f835d0bc2172433884730266372c07885d30bb2023404793f5071a53bc3a781930eba02cc14582251a860a4c1e995128ce31f44002453b800a051c88181330a7604cc3b5829f000a051c8819151093e17240b685d30bae19c401e874f0eba103c00281472206127c099859929e2165c02486b10d6e11cc2498cad032655a42ad8ccd00aa2f9c0e585250b1919c6099876b0b320a7c0028147220653bc0bd86708ed700142e985d70eda11cc20744bd8ed6201c25e476d800a051c88181330a76051c002910322a20a7c24f85c9026605b41ae876d10ee17840398807220623040bd84bf0ce1230625f8cee913f03e4ad14877aa5200123b6c147000a440c8a8829f093e1724099816d0ba6175c01e80730ea6201c3c8862d29ee001488184bf195918b6099819303cd178601e803f0076178464945c99dbe283229dc0df0e1e542404b953a88eb0014a948146853f00140a385d30bae0a7c23a853b29ee32d229dc005028e0a7c23a8133122a440c8a885d30bae103c28e8473092632ac6578cad1942014c37e859901e214eca8f8c93007a48c229dccab00a632bc35886b70a4a325427c89992add0a7e33285d30cae17542ec824d0a76097c130825b04aa358469a8d4d044a0a7ca80453b849a17542ec8d8d04a6091c6af44758a7604cc48a8005028e440c8a885c908ea04cc074803b000a174c28e955d1b9111d60998005032611d467c45c9826600142e4862d032611d4670462d800a051c88185c90a7604cc074803b122a4544316955d1b01172629d8133122a00140a3910322a2172409980e9007600142e9851d2206174c2eb94bb081e023423986712462014c684951f19d519c69fa8cee8b9314ec09980e9007624540028147220645440c9862d0b921bf446092468b9319c46e1453b826624540028147220645442e98f710b9253bc29d8d850ce214746e1467184c204cc0c980e900760014029940f0ebe00ec3a7876f0ba617642eb94bb081e023c23980af10ee003c145812d044a30d229dc133000a051c8818f710b9253bc0c994f10b2e03a401d86b1122a454402486b70baa16646c186fd04c2156c24f8dc100a6503c3a780730ebe1dbc411853b0a5a227ca5d8ccd00f6023c5f394c90a4a3fdc629453ba80214ec68584f7038e16320a3c0050ce2051a314c25f04ae09746a495031b19127e3168004828f00142e985d70cae051c331849f081d178664c95031941051e09980050eda051c0788dcc828f17846ef81470ba6001435b85c90a3a04cc1c6876d0bc24544a6286b11baa33d46e2803d00a60dac292883d0ba6175452186291481051e2e485e10266051c6ef46298c521894ab7414799ea06546d083d3028d294607780e9193928960b6815f1a19283602980511aa927fe41e8dc4922b05b43b8c16b1b091c3e0788a508c5f37645bd8dc8828f53740cf4133800a04cc0a3862f0ee203dc0da81ef0b8a198c32b93e1093e1f42317c133028e178400283d70b7a0f741ef86ab0cca1ae42e986570bb2175c38794f7297653ac159808f0c5d1c3e35c86ab0672) (ReplayFast.packedGroup 6 0x11ac2b584a085bb035c16e804b1382255c025897f265e249400f807f00fa0204041894306be0a0c1d787e913421cf426a8ae285bb0b74191d32f12510b761c98045008e0b74b49812b13050b7645483930e7a081c18882dd00fe02041b8807f008a011c041854f11c23ce483c831920e10b76997892f040e0e4c997892f05ba0e0c45f42dd930e011402382dd1e65035e06b89830676006c19188ff265e24bc3a488be8647006c4c183f900fe0114023804901020c8c476932f07260dc4474835f1ea641b418e90d68647251c997898307f201fc04083711252011c024835f06450cee06b8983009601fc04089c112864cbc00d8371124a23dc1af88b1008a010c055812b1bfd0c8e103906c85d3010c023804920da393414790b685bb04ac45f42d987f2081c84040d793122794362801f0dbe11cc385807f008a010c0248081129a4cbc498837101ae0b7416c8e4d1bfe327c27384e92d350b7603f80830a9e15dcb3842d993124cbc06b808100fe0dc4498804500920b7416c80450092439c23b85bf21dd0b764c4932f01ae020403f837112620b7423b8045108e16e47aa42dd808a012416cc8471ea50b561af830306450a96027928c850b45a48b68a6e84831a34a3941f586060d7c457405d87220172069cfef063a4062051cff320aa177482040a182d63d5a031c41b2379007e00f806280370e6400d401f803e1a5c1de828300fe01f404080830f7612a48bd401f810201fc99783710e721a5c1de8283008a012404180a12afe0b94553873b07aa153c00f85710146439c06b86cb102d007e03f80830a9e0084040869701420ba412386f3003e0dc4022804903ea156c05190e701a6035e4a6893106be2792069c8f900fe01f402280430102020c51f889d2bea225a051c045008626244798a3f1151028603e801d0396035a00fc07f003e0074a0a81c72cd60642031c95113d2262c997893506be0c0c040807f06e21b1402288c916ea3d6c0508063008a010c6ff807f00fa3d4499a80a280c70e041c9839100c627b2051c1971e3902860228b751eb1018e48186751595017e955888a80bb0bd4b05404b8daa17f200dc27b0d02249a005c051009a3ed474d800b0096017c70c805d00c619ec8cf8fa50142006c7dd40a181f24daa031c05d00be386447d895b015622ea02ec05f1c32002ca11868300c601744ad4063801619f4341804d1d36508c5ef8fd700c64fc47f0406380161a0c02f8e1908ee256a02fc04b009a541474d405d889a112c7f084771fad012e0268e9b00a23ed4168800b0cb6012c8be805d00be0ab407a809710e1017e1c8805d80a23ed4025917d1f4a013474d82d11f7623ec14794951c31012ea1180511f6a184c7f5804d1d360b6c3dd85ff1fa20b447dd82b900be0194031804d00a2014c4a489df07521bac17888db0f6e4cbc0c587ef12e224ac4d386350d1a0c0c232835f095e1f1c1ab400b809a3a6c0288fb528463444005808900960b6416d82dd01a63f44334926d0f76031c4ef83a911b5012e0268e9b001603d470c80f91f76021c0288fb504864fec0ff8fa50562006e14788fa8017013474d80511f6a508c02580a080130174006800b0012001c02f831d0332006ca2f40a181b200c401780a10146185cb12842c8097013474d80511f6a344416c82dd050a19a406b942307da117c025889512e20a9416a863b0482061c01c42d5809a014402984272c8227244ef868909290a9644a83ed24da10ac12081872bd108e68d993710485082691d81e083932bb451b41c185364b82066c35f2631030689784a52251019e32b8238802b019c06685c5002a03340e080c1091a52540e482a48383019c06f8209030207bc0668459078a1ac435b854707be0a9423a81c10a5108261e282d5019a019c00a86b90ba61764355833b04120f646ea8dc5107a0f949e5832f066e377ca75849f18390f9603383c507b20b5400a80df054a195c33282af0d721aac1f2833911410f960bc951703de5324570950487b30f5c03343c5802a566406642d587ba019a152cd7101ca3342066c0cd03930f7c03340cd80ce0054aa795271982039c6b64067802a02e406f80671a4e039c0798cbb1a3207241524067802a02e4acc8d2a802b033400a80eb01c2330405c8d1901be06d49434015819a038405c80df0a6e005450583d919f632ec4e78d16802b14dc06680e10172005416a83d91975005629b83e5065e0f1419d82090172019c0358069000a15b41ec8d291a2e3fd469283e309f21084aa987f1002a4c922b6c53701720f6467d453787ca0cbc1e2833b041202e4505853707be346c2ea8d291a5e3fd437e8bb68a6f282c1ef893686771ac435b833b0a49127e00285d31cae13a44708cf919ae177462743e587ca03321e2c0cd078a0f9607680b91a4e03ac1ef8d6c878b11641e280df09990f1606680b9078a0f942e085b31a550f9607680b90b86349a1e2c0cd01da02e435886b7078a149429184750b62349a1e2c0cd01720f141f285370ada127c67d85bb1a1d15b669485bb1ba914de00283f30cc6195c2dc84a0893f165c07580e10172019c03580050ba617542e28cbb1a32349419782d507c613e47fa842117aa312c3f583f9103214e21f2c0cd01da02e46938dcd0b4a373a1e2c5d50bae10ca19dc44d299d03360668cab0172)) (q (ReplayFast.packedGroup 6 0x293402d805500ae118425283231fb1118602d805500ae3f7c191c1a9079e0c8a1d5c53700ee01d402d80550a8e0eac4aa88d303de22940ed84612096129475543ab860e00a42e984e500ae19cc1d588d50ada164c4b28fe7028224f22b6c0172c3224f436e83a926b21b044ba446180ee01d402a80571fbe3bd40d181ef20a10eae29b854700ee01d402d805500ae12cc7ef8ef503de307c1c78a4d20a239d48828197113100a62e9853709ca01540148017072e25dc47283070a8e25842598461265e24441d580c91dee1cbc2c986dd2c31151e2728075004a19ecb1e84eb22fd00a601488df0052151ca5089e68a8f0e4c03b8075004e00941c883d7078645fc4638139129e0ea49314029805223544bb891b2942151c47089628a8f0e0449e86c70cf21b7c9bd835f06061c1444740298052232c3638a6f111e20fc36f85470e060d7c468454791c2235a014c53714de223c41f87c30dbe139403b805b00ae01e401489330a8e136c2b685250dee253c1b889cd07520d7c185830306a61804874456d8d8e14ac381835f129d151e03b805b00aa01ec2c9899d0a9a14cc89d40298a6e1394537888f107e1b7c01486232392151c48f4029a94219e436a8029005601e403d928b24e2102411182a92c79151e8e4830b128114de576897c872f0e5ca5044f582da05ac38144e58b221392276cfdb094a3f82272c4e500aa015c46a8eff1fce068c0d4920520b9139e02d805520a63ab4252904c89cb016c02a8a80850f006c1439586895f12bc739843b1cd912be21c84451cdd12a600d9402893f11dc9e84495807603b43a8445f807603843a244278132156c0c843e588364f621ecc089010e19021e2c6df0dce31921cfc6c10d96309a192c6c10d9a1d32191d1151dc2129488d432188b2507a174c43f088e44aa163c03d007637e2122c2c3057e42a2103cec91d7e0af477041f585ea4dc416f91b12b29020e30486388103058c0a2407f9716005c1cb846e80fb13d434f84ec80bb0f249ba404b9d423fec15f90088093408475084a5203d011e00d805724a1011607384a501a1010e1a489ae8047010423b843f256d008632a86610569006e02e801a803b379c0c98e8080370074025892903ea01f4021804901061cec26689d712b2067c366801b004226f433d8983093a238422f846b134a13548ac9291105220b4437880d110a1c1c27783190e2d008600e895903ea275c49492e9040e0c8c47c401b809600744ac819f003600840408623064a26f4174807e803b25bc00d890d058e012c00e84b30e7626ca00ec07d0036020401182ff010611cc264801d01b224a40218045073e0a3c1228dee808b19dc13c807d0036020401182ff0d22020c23984c9125207d402280471ade3d2c8328d6b06420c74b0288830e2a275a163c02311f1091600d8045008600840238e071c66390c18d82bf13a5008e025892903ea275c36682c7096626cc1e283a3048a008c2bf857b132a49e44d2402380fa020c23984c90096007400d80d90086008c02487bb085a030423b8df4848b0e8c025801b0042008c04080830192129416488d90b061eec122842d21590f1616384b31366012c0218049078a032446c8583077e399c23b9112878b012c00e807d003603641d9804300923b7423b8dea858f24a403e808308e6132400e801b01b201141cf82c71d120c7418d8ed707a63b3a163c39f03ea275c33989290d9a1c2403e808308e6132406488d9078a0b0c16383d910ae21ec8dd43d9925201146768d6b063a0f546cb43c583ea275c03e808308e613240258929077e22e41c3839121f90e7e0fa89d712521b34384869100fa020c23984c90096007400d80d9008e34fc75980c911b24a0c4418ba9058e0efc83e433b8cce1272174c2432c1907d639c804b80962772060c0c11dcd01fe31289c68097067c02e81f50096251c1cf8393137a0ba4040807f06e2010c023892911f2081c1af9069052238ba174c07d0036020417f833b0e52223c41f807f06e21b7c49488f906be0ba21cfc1f50d020e7c13f892683eb07d44eb43bd863a0c6c7244357802e45da174c6c3008e0ba483185dd0e010cee00d890c864b011c024961a8647010c023827f072251fa16ec12b080907d64c18947003624340cf8729111e01743df892909e622e202ec045008e005c1c79176803f3cb47be85991f05006e00d819f0d82017416e801f127e4cbc0fa891c803f251c997801b033e007c36f82dd0b961c2c02e892922ce0e141af830324fd0b7602e801f0036067c36086df0e1601fc024808105ba220441f932f06e20c8c4bf8943124a0d7c1c283250e050c8e997804700920c8c2fc867b130624a416e88850f06220441f805d003e006c0cf86c10dbe0e1419d870306be24ec9c388a28677006c02e8385010201fc997837105ba220400f819f0d821b7c3858049128e0c963df835f0606139419284e91af90c8e16e8881107e006c0cf86c1003e1b7c311870106460d7c4a342dd8036017433a80d7a576067a02ec0d700ba23ca06bc01b033e4cbc02e88e911364cb444087bf09e623b200dc2dd06ae035c00d88fe81af0d5c16e80d7003623bc19d932f11d10cee00d88f3067623d426a801f11da1cf41af8ae286af0b7406b8043008e257c480827b0d0615f216ec2dd13ad0cee33f80430092) (q (ReplayFast.packedGroup 6 0x4b8c35f91c50e3e199c144818717d217a4237821f0a8e278459d8c39190a20f436288e10d1608c431186048a8f075c2a3805b135a263430e86c511c2188c9aa86fe8a8f00e443a883d080e18dc2a3958d108602440f4836f07c1210e04281eb01f6210a2a3c49d292a151cab88085108705542c581d2904b1144320480b8d1659823d9c6c515a9135e39c8ab309ae1ce4582807d10162e2c61d8a63265e4da40ed8b3d105e0e943d9480b8e72297c39c8b0503b630e447088248f671e2c0d780c9182d1b4613f91788c2b38d40cb8ffa80fb01f40cf45699e42065c701440b86be1b9438140a98c164dfa03ec40b0e7a01fc33c86d50e7202a46148a4b174e2384095807c8153102c39e8739160a0c449e786d50cf230e447080a909aa1c34181835f0dca30f44d1864f2d0d102e39c8c7f033e1ce45df86d10b960c4439c84d70e1a30e423884d508162024277873d11c1135e03f873918d502a651193a9172d01fe39e83930152528403f83110e722c1426b827f0d02062ca7487230d5e4b5c9ba805d079e0f348ed9179067e077c52f856902563a347958f4d1e8a076c15f8a788ad330ec5cf8a99164a0d7c0ed804a89af1ce461c8739072602a403f8af1062253a455c8a5e81531ce40548c3880fb1b4c181835f0dca01f2054c0a9033d0c9e1d79316833747bc12140a9833602a439c83270daa2ecc39c83270daa062c5558569016a238403f86d306be1b940ed84d70e050c9e2b488e100fe04ac369873907420c0c1af86e518fe19e403ec70310de202c3de807d27160c9a1d0c739177d02a6054819b8e72297a054c56b0e722fa403f812b0ad21ce41fc818b160a2acc0ed819f11c201f4406939480ff1cf439c8b050f6611cc5c4818b265e297c5598b3b00fe031c1d081db15e22d141d2938301561854733407f8e7201fc2758b8880ff0e8439c8ab318fe1ce461c873d0e722c140ed827f0f660e4c03f88e117124e0c2ce8307235220dc02e83cf0cde409a03fc27f0e720e4c5c5807f060e46a4102805d079a4a5c20c91791086049c054878303350e8639c885515e20e845c448558e7a1ce458287b31566076c239828b015621545a28e2890ab0e4ca50873d08e61ce49dd9207079e1044ac18e6b16c20fe45bf47b38e722fa439c8e4b17111e6e0468b8e8d0f1a1c9a543eb88ae0fac20641d183a24ce2008c0e50f6e1ecc3cd876510aa0044065448f84e209b415644098916102204dc101053a026c24748a981ee568a453c0f10e061bfc27a92f49147193432596888c6318c4451474facca228a34dc69b0d421d3a3bec38f0e1d0a7e128877d0ed2032c0078011053d054e28581bf02a522960d283490291156637588a3105a1c2c26a85590c9a193c8e8939b1119228e449872b11261cb434686eb1729228622684c6913b141c2c5489b9cce0a4c83f4899824e0d7419c48978a6a302a44ac2632c41222e308917c911311a41f8487f807600fc020803d1e7637ec2498f3490f30234a4248778492092c04780370859006e00d8e3889c3006c2704431803610c243ac01b1545215e00d89b88503006c1404847803657a241ec01b22d5130600d84c0902f006c91b48158036561a3ffc01b24551fd600d88888fa3006c3fa47c78036471a26fc01b09bd0be600d82f88f83006c5414797803649123cac01b24711e0600d881488db006c236476d8036465201cc01b0071024600d80908e0b1a3c382476b84a2097484d476184a2097475a475184a2097484c466d8cda1b0c97887ff23ed1d3e94085548e9b006c22c9224828705840a1421d811e122ca5f821d08211d262cb8ae28e5f1bd443f40b380a602ca38ac70d0f291c3e1838b228e0f00fc43a47058dd25022364c6cd115d172636887c0850f1b242e440a5814a0a1a062c173018908662ea82188dcf1b1499f402382ba008a004c29300111b6e12795648cef03849bc4419802e1062338c01726010cde00b8336867b005c19e4339802e0ce2322c0170db5002e027800a8c7706d49db4635802e4ff2316c01723e917f613d95e28bd3005c9ee45e3ab2221e22e4c709264115f6386929e8adb005ca34454781fa565a237c01708dd139636993a688171b1ca2c43fb8ec20012096c01b08ba09cc91c40af84ba46ba011c10d0259004e23b83fb0ebe02bc003801300450eae150959c816703c405943238c8a4a0a0cec6d3277d00a6014897911ce01dc02a807b13d626342a788e1081615f41918efa805323740ce85470b9215f401480550ad900a60ce8547005213941d5857d034a480c446874713b24bc44df45c980ee01d40f7458380b6015402b8e91094a3e5a272c19d0a8e13942bec05b00aa015c29bc9db1fb113962728537033a01dc03a805503de22940ed856d86463aaa2a3c40b0339139629b819d0966102a230c6a90d5a1492205c05500ae151a0cec0290a6e00ac03d88d512d606744bb83ab0816255446a807700ea07bc4538c1f03b638a4828847720890eae272802b00f611ac33f93c6833b26dc230402980520eac0ce88d512361184446874712c6229c1c3937288c34dec49e419d91ba118429b83ab0052067427245479fbe0c8c77a419d925a257433d963d015222f41c381db033a4cb2230c537075600a402a805709663f7c77a832311961b34941887b22ae29bc46f432380b6) (ReplayFast.packedGroup 6 0x25c46693e0926f013c49b493d808203c449e491b81de246a4acc3471f15240e481891a92af1bd43dd8956923b059448e4957a35a14a24a8c25704ba3fba481c0f31205253e04f85b69283097c12b825d128641d2494c941125125364a1893e928f176435e4943849a52742ac4941887e111c863493f84b20984833493d887e491a49dc45f0eca4f9249bc051009a3a4a49ad07304b643e2499c25904c24222498c05904ca0242069c0d306320c6c7f8492f925e3d7412d8f30925f09641308f3c85ef0bdc292492d84c2083a050c8db014124ae0b3816502ba3e3a464c055119124a686784432189249649280e901e2390a492ce1d01da403a48ac9151d3e038470e491f923e2494493c0ed01ce378a492ce2701c23a9a48fc0e901e2038c6f7406da19e01b4864491d82d6057c784491ba7ae4f54763491581d2038c6f34911837a14a242dc16510b524369ae82ec9207039475349018916538247fc16503c123ee0268e9690870a3c42148f381ca03ac6f148cdac86036244dc1a31fd5225e0d18f12910f068c70c485b82d205747cd485182be05b4787406d80a601b2107c449041d1d263ae800701591c0e15e82c31cfd07160e291fc8dab14640ac46318cae198c24e456b837a4ce2196c017065a1af205ec2a1017915a6028804d1d3915662ac856904be094484f45698ab2422c12a90ba8ab3094c130825d2129118e0fc91aa86a7409c129900485ef071c28f40a9872652841a9856b11ee1b5439e867900fa174c0cf88c705ee0ec40c384630ab211b4473937503121aec01c967d080e02a49454559830e4b242aac1890071118e4a5892d135226141af830b89aa1d2217bc353072652842b588f70cf21b5423195d3090e01f40cf86df0e7a231c17b80c70da615649c1937b111e20fc1858623239e088c919930d0aaa23543638703204e16648784555907e20345ad889716d9118e03e8393033e1b7c39e88c729420d4c2b582f7018e1b4ca74855927064dec447883f0616188c94584930da20f7c1ed83cd21c6135c1e2c8d514290d4e17b839329421b5439e86790e7201f41a98569033e031c36988c70dbe2144447883f0616188c2318a0f258a0f1435a805c88c7031c428888f107e1f0c0cf86df118e1a1c2aa84628ab329ec54a8559154115a60c5856e86a70e4ca5086d50e7a19e403e856907460ec41e48353078b15140cf80c70dbe2144447880d107e231c1e2885b0f6623545b243c5833e226c5ad8c2111aa14cc87a430b861647245ad43538ad20e8c17b86d50e7a19e403e8353141e188c1e28aed033e1b7c8e48a2710d90f1636a95cb074623348e8888d23c60de45478ad311e62c848ae8c2486a715a41d883a305ee0e4ca50873d0cf21ce403e85d306f20dec1e286872b96474444691e3111e1f0c1a9855f0aaf1a643344463818e510c5ad88fb16410f1623186870daa174c1e296190dba4744447819f107e2bb42aac7b311aa51f450a81db14f50f161e28bd888c7135431843c58d0e1d3c1e291d1111e20fc0cf87b311aa2db21a9cc25110e155c2aa84630d4a2f445898b8d06a62f32463caed185915a61c994a10e7a15a42b747c58dee14922b4c39329422d14a4582f70e7a01f42ad818b29d219e436a95d30f8a15a48e7822324664f022b4c8c70ad11f169a985698da615a217bc3930cf20ebc141948b05ee24040c5931711fd0bde1c992d7061e0ebca45828329421b5433c85d30f8a4b24ae995d7090219a434a955105ee57623e2c39325ae0c3c35d83af2916528436a867905ea07d43688055013e124c242803925161f14476967c92030e4ca50873d0add23fe36a86790ba6574caeb95f307d246e433442f780f2021c17b80390312579247dc30306a70d7c118835291f31b7c97648f7a9160ec4adc48f5acf228c214fc2bf053d23ce5e38bcf207e2f62415c25104ba3ea2009c43f00251a7e26a88a32cb90b2e118841b0595194e33a82790e12119434888f30ca620ac44192550d3e4d32479c6a30d3a51ba477c14d030923b631c8451235a5212267c453099d23a626c92a125ed18163028a6e91cf11b48e944a982fe041425448e584f6174c33e86688f8b1a549b74651822e4eca165c0c90d22485c16587c50ca24df214ec6fd2add07ee14e81fb0445237e130803d02ce503a46dc16902da05bc78e48d9807a541a199c49327d90b4e2f781fd07d61af214cc1f905a6016422b85ef233e0a642368332912f1354362889691af166c453859c91ab031c469c35f033d23462e686ed0a5a134c465c41b10ca204c8de418583d20612464c0f90121231e2f7945a918320cc2ce48bf86061bacb2e48b980b209a404840af82d602ba44dd383152921d60cc81971e5915a67b791011cce06647b7910120fe226c43a44d789ae388c81581991e41135e26b81950ad1221e443855716a922c62598a30915f397c7b38193206921f6027810d06924a3243ac31d13f1215614988438bba2b9238ac089011e0bfa369c0c7074e29d406383a900f918de32d865516d50d4e37583528c0b224c3a591528a8f1b4c9d444d790fa3d7a1d0c7151051087e06e80db005e021c121407f84ba491a03ec3a10e7a01f439c8b8909ae087c23983b100fe15bcac1421f833e087c39c807d1711087e372839309ae0ec4a45807f0e724cbc18395832352)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c1251acb8b148240ea4fec3db066d123e1f0848f06e127de208840f011e4c6a04dcbc50e7e026c51d8e7913fa2e7c886913520ba45240cb89f7146927f673c8b9f221a52842298411081a27dc637867f006e47744db872307621abc8a4930313fa08a4149908694772f145cf910d013652cc5e6872d226a452451acf8709d228ec2998a3493fb281429989fc97a32f4488f4bb197623bea5e8cfe306a242ca5e6c6512bce0ec497194e897930f6c87b4bc58136162a5d8cef50b323aaa5d7cbaf20ad1cb682e81951f0d026e04d8bb1173d026e0c5809b031e0634a4580390b26572204dc73f0316026caf383af031601f41d189f7136e2824347872d111e489c0cf80c713e628e49d08a4481371c6c34086ad079a026a4fbd3f529d231bc3cd49ef941227bc4fb4a1b8dd21bac50d446b88d613125e1c10127d92ee604491b6976f394470a834b1c752ece7f38351216924b60b7892c94470ed4a2149f793ee0e945114bb18316164a04dc59301352ebe0ca8f80975b114c22683f09757415c7f181a31df51c0636f94490e01026e2b28b9f0cbe026ca0649b5991a02644da42858a6a0a125d4c28f1fe12e9e88490330b3244125cfd05d228a16648a4409b813619625cbd1e525a924462c489110e6d27364e68f4e939327247ce49a7934e3aaa5c7ce3d1e8a064c8014b8d916228a22e4c35f0b912af655e82bd0586379255ecabd1bd51c0e3818f43057e3a1a55ccab9088610dc7794b8b971606940d18ee097173f3c0d38e98970b3f840d2911c92d725ac7894b839706404c0758e28970703bc0748e44926724cca47855896ff3c6415e8f20933b0ba44ce4b7b88b2131a5bac6df0d8e4dec1af932896bf1b1c3628b5e96d7135490a4b6786e6074a5b0d1e522e21c5a5aaca771065139618184e485af0b5c4624b4da0ba3f9c0d18efe968345cc33b41478872051a59ecc73016a2f2259bc3e3086e1082599c7eb08412c9612d82610ab20cfc8314b238f1e2c7a589c61f0d312a4e08e93b2946f389c51b900e81db31cc05a8a92802703b40094a83ac0240d2184d30f0611298e0c38a628143059405048a582be229222fc04d08bd093e12793e882bb0574a1a49a181fa2a0a49fc4471341249e12e893e90a30594428446981e2249a204c45308110c86234967c844316fc190421b8442086a316c6e10c59076638681d895971b345654281802e0a02588cfef051e387a585c1d32bbe047401c4b0580a601347774ae78d525942571d4ed0a512b5630988769287113c216494192862502284c5090a1e074a46fc2c3019503463c687910eca03447688e8d1e02237c7774ac986ea006c35e4ac586920d1c7d94abd857e38da55ccee9087a3b924a8c9511fda096480442698c8618e40438269287a03624e3c9c71ef10aa61549189010e0892555c6550cb60b82097c165025d2a9e0b5815f1f81004600882ec86134fec1258309066d2a8e01781ff10e12a0ea6b943094ff04142e08b9288bb117473449eb93d6417a44dc89b20c129e60c98e2e922b064c71f48f391e62452536c005248e24f421b8dc087df0fbc2714a638312294e186803885970e941654a51810e543251fca3f207123ce07788f294971a0c159491b8caa294a481c91b1205277686689dd01ca3bd2507c2532149277650790cc848b09749084207848a081c4ee90c0948741447bd81931ce929067ce81a91d5528fe73181931ed5277e4ef9012941b28fc5068dfd032e3d2251fd00b1c3a066478d4a37851e3fca513d5c923b9283e7ef90ef21623bd414fc161053d28360c981951c810cee32d833a93db0b94a4f833a93d73e240c98e7a93d327a480949d1939e551a495c9d11255269e4d38e8c93d339140c98f4c93cf195c33184988943195c33184a093cb414488281971ce9277e0cb8e4493bb0b2484845738ab615ca14fc34b053d276e1e1873691f7013c47d49d79c86064c7a5499d9342451a4a6c095133925064a6894120c6096c85d48eb91d633524e9cb93093927467068e6103263da24e7c08f284127360c98e468cfb19f4a4248c984e623224e4ce1703263c42122c245040d271e0c98e70856b195c33282b493830a6c1538668937f417c73d8197221d26f624d80ba9377417c88781951f11196632c931293731954b4149b7937226dc79549b9ac0e065c0ca8e08936f4b9471449b3877e074a495d0371e5e0664716491d923a24aa4d6c7bb0d2e4d424d3c1931be52696a9281d293473ef486a8351212d2686221843d2249267606582bf0586429a4c6c053009a3b12069c0d31e2e3c7418b8f1e931326344c48f61063641da4cac1772a49262e4c58f26931b262418c83171e6d262e810831b1fe526268378f55063a43624c3c05300a2013475e4975807a010401d8e04928f54fc9ff8946924b24944ba48fb80a623ea4c1c25d04ae3cc2495c92b1e0a058478e489b91363c0a4bfc24d049215624bed01d203240a47f788551c3d25364a0894c92ef01440278f8a924b03bc4924975924a03cc0758e2692df00f401f803b1bf525ae0d28f6e92c757fc6824961800a0ab464e8d651aea2154699493584da0dc2174c43905d124ce499893492bf257c86f8fcb0696429a4afc95f1f7e0d1c7d7495f86920d4484d495d86920d4484e495b86920d447fd48cd84ba09447fd40f581ea) (ReplayFast.packedGroup 6 0x17264db87fb134e0f544bd431596422ca418a8b1884030674388873b07722b2c39c85710386162437a88c11886590431c85c907224dd44dd82012bf60e1c62f8ad102562c82422cb45066a4fb22e4c19f15b22b6c42295fb177a31f457783030b912116996887b24124cc45d28c63108a318256dcb95181e304c4228c0c95b32ce45868b3115760c0c6324ad1a14643fc1648ed8959f3a8c81582c91ff92b3681381931ca91ec63d887229597559cb2086f50b12595c0448ca72c7d2afe029804d1d9924668118f57032639423aac4450ea9245e2518574918304f409d93c32559228ea45824a90734d8c5b94711879e06cc38848339ec60c6c83c471187ae06742c4964114021cec37a87370cc20dfc35d8ae30a451c3613f868113721964334458ba11a3b0a2a3d4e7033d070607f81c1286513665d684cc88174144390902e87cb323c81f40638dda018a1b1ca7711810c564708546833b0c541b1818b07ca1ce40ce8c011882308c62d871109950f961b18739031606741f28b65272630842a38c3e87cb2d2c5f58c29180a2fdc363812b09aa20e218ac3630e7a231a0cec19f06c61ce4371819d062a062c5c48b5b09962db20cec19f06c601f443c8533062a29bc447880d033a29bc447883f13562e6a18fd13709f23f7a18ac3630e7221e42cb83e50aa2162c26c83630a8a102c8a4856f08e60c545a9891712322d445a486e90d8a20ca18ac4d90e1a01f41c986e9221653a47c1812b063e0c540ca8bf31146511a54bcf8120ae064c73b440b8a5a305a1f2cb4f29d221e42cb85450316162c5f6852d0bc90d8e1b18b6506c62e1c1b18abf0482102c54b8acb25ee20a4913819f07ca2e02565c18b16d92a5e1dc86930de61eec2c38b6d08ca067c9518b5a9443441c2cc903488172d3c1b1c3630816315a1d0c3a1207d102e1b1824117424cb4440883f033e1b349c9840a86c72afc5658acd04822a5c97b8829244e20fc1b18c8307ca067a1b1c19f0d8e4f645108362959b2b2c120932d10f6482497b8881107e062c366819f0a66102c5d24acb98261b34120932d110220fc56547cf84c21f3a419ca7710652b2e0cf853308162e5255fcbdb048115f626c857c93571b1c20548d78e161a3c13c8858906720cc43688d690731b7c53b92348d371a6c99d44f189e220e24bdc2c313d124867ac90250326394a45fc6af2c9921e6463873d0481217e72495ab20311fee1b992628e231ba45d146958ff6180a120c8c70e760902278c38707122afa192c4f126610a1e3398aca8483231c143818b0482217c19283890d2a21e43888af125aa2b5a43cd1e710f22b6a34ac3890d2a2b3c5578ad090bf217c192c32518ad217e0cf93a510f6482442f8b6125ee316242fcbff10be3052120c24118d20e2456f4241848230fa43cd4710d822bca41ccb6907062b6234acc0307122b3230fc69505c909060cf8adf18d231ac60386e30d8219d4120432598264ec46454287876207b413f92e307224dd40c3948b0d5e1ae419a828717160bd40fa93ed07c2543402a868304da07f453188e706e2101c34a8878850f07b41d892e307220cd430f85a30b5a31e40c58287187e315c62c819f17fe20e4537428787624dd41808189030e062c63692e3050e298c192890f13c225cc34891d4864b26ac4bd892102563232143d2e307224dd435c8301291631b401588e710ae1a140cf8c6709b20a1c5de8c8b170e2d7c45f428789b2067c3718325050e4b5463f4c6796da30946338c6098f3062405d8643a9d226da19ac2fd0669187e1d893750d721abc1c8948b030e062c971827f03da577c531861f0c86239c2368c9129d231e2648d505016e26940e9808d0116011c1f082a12902315c62c8c3f17fe4b0462646438316315c62c8c3f17ae47a45ff461f87624dd40f695df14c61ae435a83010d5e0e44a45818703164b8c13f94e91922239c236869918f21a14a8280b7134a074c0cf808d011604fc02386e323660f8415094810c86187c2098c9309b24754645828718fd324e5b68c25174a0d7ca054c798d0656ec4dc8c7926d932462ba89b72a464fb404289a4991f20b44498a6e991b14bcb488cf32786374a5d1c6df0dd62e8a63cc3d50b7226da37fc6c10dfd31be91f853c901f203c2024c678b9604acb484b5795da2d5a632c35f0d91317e1c8967698ab0ec497149c7938e412a629d54707c1312e26c9456847f08fca1e490d84ba24321ccc3990e3522be792872110eb22bc43a8e2b032a382a55ed0e318963f42381c70303262af210ccd8b19a635cc688829f0431312e1a590aa853f039414f4c3d85860b24849423b84760b7a592c927164a41d412b90ba986b536463948e98dda106c4744c2997d614d46004939812a24e2613c85110b63ca260ec451279a22e2592c25f164918c600283f30c61305e5f9853317d5302e136822293131ae4608833c91cb034c2cc8988877b38041de8e3084f7239413d94ae8ed7095c12e876b291e41ba5f3c45325b12f7e029804d1de124ee49d80cf22be38925ecc457117102f615e825105dd00be05e82a1005e4d4a5eac053009a3a920a1c3490285225e44b8e8e8137026c4634bcd816a30b2443ce2b110e37d25e2cee31fa2068c81e4b8b875e0bd496b83e1055a19644dc88e503f929060cb8e169477062c2c54705874e)) (q (ReplayFast.packedGroup 6 0x3c144f68f9485c302844b7892503ca1e343c887930ef2201423682e111be136449742e1924a0b82236c833147e0eb445288631ea90eb611d84491fb90b8691f8753009e12fc7ee8f0d13da3f4a11dce1b03263c520cdcc1d0c260f62003c521014225bc49284f704061f1c01c88470d5215d423984a329020b8431c897f000e25dc15b88db2461001e050896f124a07943c6878f0f221de43d0875d000e24a426c8753009e3c1a003c0a112de001c8d78833147e257c1d68149057a3eba003c051009e001c7d08e0f1f5e127c7d6401d814206740a681c30212007411d819b17b2416c2ba8473092212042364617a0123a7c808889d009a55ba236c95112de24942cb83e917aa01cc40384bf20a50fa61f3844b0c2e10b20cdc20303362c2c1f48669092215d211dc19d047611b42ba449d908e092a236c1c30b2e13dc239897b08da07c424e851515aa586c322449d91b62544050892517aa1d5451b89c1204108ee101806f88da15d200ec19d093a15d40e18109029a165c24884810cd2066c5ec801d124e24bc46f8914803b070c084814d17b2028449281a103ca1e444b7806f003a01343a9891713ad01be0e18109029a2f642398925034225bcaef84f700de1ee421a8091047608f434c437d86fa1dbcacf8ef8922f111c222914a8f7302840f28793100a12fc48b406f814206840f287930f72577c58584df07ce0bdc37b806f0495066eaef82df04062c2c26f83e703360bda24ec19d093a15d2178c1e50f261ee4178498385be080c585884707da155a24ec5970342070c0a695df09ee11cc4bd846d040612744e688df84ae260c12e8a78893b028449281e50f2204244b7849d11be24a43a9804d0039237e60e88b9086a26343a9449d814207943c7875d0f1a1d944b7849d159628fc48b8435012208f443b8ab9095e025446f4917814246bc026837d1d9e245c91e4acb83ca1e4c4028833097d127660e88b9086a46bc029804d000e3b947758eb1093e37b2236c1c32bbe2c2c26f846d1112127428a8ac38cf61912511c2bd068e0eb24f6c4e90a711d563aa803d00823c8a3aac82b2bde1d5473e84e90181262e3a983fd00a2013475d48db91b6413c220904091b7111421f90428147028c4c588db16f920ce22288329383413c82390411fe65094793491786fa1bf477c48dba09e1bf482a489da0221bf480b476f9bd23a0c0c98ea08143028446d889c86771bdc3ef86210eea245a15bc98b0edd07aea748874836b07ac10085bd0e7e0f5c1e780d3033a15bc24288f7030e06d40d980992ae604a49ba91d303ea1ad435d8699108e14a20f5c5bd03d6034c0ce81b3056e08042de873f015206cc38f83d7079e07a4069819d0ade0cecb2a851d0a410cee19d849d06fe1e0435a86bb11c50ade4dd8459056d26ee8c7852092f7128c4f64959a34e0fc4333837e8c2b098412a861510bd2276811816702d63ca21becdf106fa3aa2419c43f088e44ca415c82b00a60134776482ba27657ba368c43b08824492281d3fb2362473223ec47d09b23d1c1298f3e89b3218c70881931f1911f612e882b04a2218c7a0441d88821124898440b807a01047ba440392f640c21bec1931d1505a61be8f1f02d240c21dec051009a3ada1bec16d02ca3d8a18bc3e115821074ab842ef92b23e3a069c20101a62b0c5a141cb81f6463a069c19d0b02034c2b7419b8dee1a62069c19d0b02080417781b9039a06742c082010e7e1c740cd889d263a0c5c06984852b3a04a417a82a10536270434c935711ee4e0412187de81a706742c081cd0372072c100873f0e3a066c5dd831707b64c7465394e9038e13dc0d084d70c62140c05488f706fa089ca3f80d305fe0ae41de4317a63a314a0cdc19d0b02080439f871d0e3e073420181c1033611f424394a300f6113447b8187031200e426f83f083830264ace812905ea070434c86f7024a23dc9ba88470d760bda0cdc3db033a1604100873f29d2071c0e581b9039a02a447b819b27be034e0698195032e37fc18b8dfa83370f6c42f819b18e62bb41af8b988337135c1ed840b10be2b2c4198f911e3e09ac9a98227069204acac0819b159e2c1a201c19d0b02080439f94e90e3e071c0e581b9039a0f8405488f7030e06245608ad109be11b401c841d2ae21364201441d93764dd2201c73f01520f8423984f709ae2834368849d18160f9c20187c52b8224ac61a841d0706288c572441d883a102a568c07900ee0dc220ecacb1c423a8c7f8902d012a4f44161841c959716644bd42ef8e421cfa05ec2ef017a1c461618eb688173d84388840a8edf3c9c7cc904110c6413c3b7877a95872e245a78b6d15862d6a3b7c76f286d2b0e37584ca954707e455149bb83fa570a1dec85f01a60ef40c98f0b1d0a2d04452470d82521c32472c26f044520ce472883292f73d8c0c98e5a90af182c34c471183263962100c7110e761ce4100818b033a162437a88c12c8215c442b872d8e5a443242bcafd169e2e1c5b6865307222b0a100c18b033a1c4439d83b91596162437a88c10e7259042b881c30402215c18ac315033d215e2e48335968a4fb41c8833484030674388873b07722b2c39c85710386053c2c486f511821cdc32f95df188659040cf820103120c542e4885729160f541c882072ae2021c124485789be00e442b8bad2835) (ReplayFast.packedGroup 6 0x5142069c19d0b02171c92793c30b2e06843ef8503015f2f7c869905d00df44f443f914521ee10e40574003836a000c2dc82010e7e01bc06994e9115d01be246856e800706d4001872101a607ac001871d0e4206d40698201033a01bc1e695df01fe23dc0c380992b3a4fb4199803909be0bd4444918b2932070205ec099194e45fa037c1b500061c8438f8006801b216c61381631e09001e05483b1062d000e0da80d30402067439f85b50762577c0018065029e053400383d501fe23dcab8809926ea1e5c01c8425234d001e39f85b500ca165c006800680cb0ec4aef81d306da52541c8937511ee012e35a87c6801b0ec4aef801b09ee05343d5800d07224dd415583e10d5e2ddc0fe400d8342523ca4a89032ae22d140438ac108e6124c242849703f608ac05086690bb6012c036800d007a01047a98f731e4601947bb400d80da1564481800d03ca15a43a9880300de4154827902101471bf4b1a406f920612fa036c833083a450c221912c801b1e3c3eb87910ea600344c5404b8bb6028448183d90c16102c025806f00da07941a9406f8ed6423c12990b880db1e4c402878f0fae01c425c80c107fa0f8c8d1404b930e0284481804b209207943c687930f4201b436890cb223242bc51190ec80db558c0598445224d012e4c389030ea61e440f2875520a5001e1d8873f0b6a01241f08391292a074c3d5800680930f4c560957104fe5432003c3b12bbe006c2cb84f703420f840508391292a240c04c837506ee2d14ab884730926121424b887f2866001c02285f90c8a2c9428a8049017a1d4c3c881e50eaa028c810404980a6013455f8eed1d623b944e18ef2808b18341ec4007829e577c1018b0b09be260c1f84003836a034c1d895df0036080439f85b5033a001c00183d504d623dc111937504fe0bd41518a63234e0fb42148556800753a4003804904021cfc2da81b501a60114001404987a609b447b82271536088a001c3b1033a165c49284f703420f8405081850722523c024855900060b1c4bb905b00e61d1440387790f42012c036806f08e615d2037c925097d01b651f900f14464082001c0a103ca1e343bc800300da08ec4af8149075901b60f2879100da1d4a001c03d0076000c0a28df680db01440278fa91f6e3ec4032c6fd24790126a4780a1033a1484492859709ee06843ba89d511ca516c1ec81f10bb615d42ff8473009201c423e877b0ef21f5c3c681e5119a3c6c806901109d21002024c97501422494024897711b62d743a2877f0eb2012c11a806509b23c6a032c04b16fe0af44318f9280973e2c4318f18809307943c687930ef21d64024804b12be052411b8fae80970194ab1844521ca3f54452911080931e3c3eb87910ea60144027800d07fa3eb2022c007076206740da814d008a0f8447b848f181501161d8819d000e06d4100873f0b2e16d40e185030312249406995df003613dc0d083d306ee0e441ba80a100de261c022855900da0b1c82d86170ea62d743b487d9103e416406c853d0dfa3a840258049127501b62ac8987014224940f2878d0f221e4c3b281090ea6245c257806d129a0df2084c03d0076382a05ec2e90da224fc8a14045833a0cec050892509ee06843ba826f0c8210d42ba8473017a0d4c0f2878d0eca273438187510ec201143b540bd92ea261c05089250ea61e443ec81e50eaa28fc807902114464002037c0a105be04240ce814d029e2494aef84f70342275428a8559003a02f44ba806f0ad2416c03987450c2e201c41187a120b214f42ba847301b212fc37e902081b321048038a23205101be05e8975021227542ac80a100dd02f62f9864480df24940d081e5021201bc04882130c8901be3c787d70f22023c21a822b0ea6176c006857508e6262a00ec0390452211c1f685f10aad001e1d880d3033a001c1ea8187003a230409c86b50116021494e930305fd00761d8800707aa061c47b83db036a034caef82010e7e16d40ce8189007200742908185084a0be48c5401d833a034c100873f0b6a0ec400383d511ee061c0da818900de577c01c84df07b600741268615125602f44ac916505ed02f601c8847084a39a2037c265059a091c1bf8847234d00760da800707aa070c48f819d01a60ec4aef88f70312137c1ed82010e7e16d4050896f0b2e13dc0d0806f234e0bdc4c3929d26061bdc38a8e691256007490f905b08060a7442f406f836a001c1ea81c3123e06740a683b1030e23dc06995df031200e41ed82010e7e16d4050896f0036165c0d0884707ce10943cb8e69125600742b4905b00e6201c037905b0d5e17ec2ba897d08e612fc051401d814225bc0f28791243e100c42f83bd2b3d001ea748189036a034c1d895df033a080439f85b5000e0f4c56088f7003a074c3e386b5253a036200ec1b501a60ec4100873f0b6a001c1e9819d09ae2834156896f124a05340e1942b06e2093413a801d0ad2416c90f81691c422ea405e401d8402034c0da873f0b6a001ca1583d3141a070c1d88703033a05341b8824d055a24942cb81a105e2487c0b440078312061c1d895df003606740d083e106ee0dd400e8521000e0f9c01c8203056e15d211dc447088a210411d88a512310ade248848107d1001e29080a112de24942cb84f7000e066c2ba847305c2469415b88db2ab648fc3a9804f1f36))) (q (q (ReplayFast.packedGroup 6 0x1ccc8cb40498006012c39c806d00960e4c0da8049168a02a4ab8808500ea022433f80bd2bce1ce4001872301361aa435680b7081a147401a83b6816f08fc24c404980961ce4001804900db156c2c8404980961a0413f8739072602a4001871b0d521abc9ba805d25ae0f3415793fb118e012408e86d523fe178cb098b1280931a0413f82af24be53a438d86ad0d520a2c0da809900064f8448e89370092240c03680b703e2026c292851d137a08fe2b1859083e3026498e8cdf006e00cca8e80a7137901b6a7493ed13ee2ee4653806d0ab22e9c8688baf033e46644708980809304042c98b930091012e0da800327c21cfc1d98733047e2d14ace95712bce47340448087010a2b048ff83e106ee50cc0f88ca7009507c61218249006e00ccadc80a72aee2d8c21581f0847f0e4498188450246029c8e9423d832a3dfc2cc8f84847726e415686592396089a115c22b0dca1bac55a422b950a1b7c54341c1a9ea325c68f819919b1029e05385630321012e51a804a836b07040da86b90cca0dfc1c9954307ae53a4101d4b11a5507060e08373079e190a0e0c55b040506d600181c10ab606d4aa181c084070ecca3b41c18382080c1ef847b079e000c986822b05064a7416f861f22b508ae001822b00fa53ac1e786d30d9d08ae23d8003261a0f3ca4594eb0e7e1ccc115822307ba55fc367921f21b642fc7b28e5d1db241ec5f2828f05862ada115d375055a19648e593fe84270e1c1c48a668407190c0e0c3d729d20e4caa181c084034e0c53d8aa914d22ac406381e906061b220e0c00304020dcc1c9873f24c60f541e987331242084c0e08aa5023a27241a480c68383249452189e9124209741b9926300060ddc4d382e5009a0b0c10180a1152e11140e0421393d20dcc93183772b4a269c17282c3062a2bf2101c52b14ea498c4d38a35034e53f482b42018726156c2b0856307a61cfc398873326be2d8ca7480031242080452186450cf6235441c4201958613120fdd01b06963ffa0f8c67b258507ae0cf9393179907a646a8a7a83a7329c313404b840e012c53941c3820607ca0e0c90b253106d639c8590803b00742c5419d9ede064c81e416982d243720c2c1cd06fd05a681381951eb5053e13f92e08293122ca9a40d3888a034a084c10913463f141a590a081a70584069414584c2283a084c9a306920d1c7d540d18c263222037c13d02760214aa4404b93ba012c03740c192ba2b147e040659f0e066473c404ba1a22ec42cc8fe321660a7c8794045959a3d6a00ec2bd0e21006e85090bd057e3b52006ca212215001e428800c8007062c00381b90036080439f800707ae000c0ce8045003a07a42a7844f15ce1c8c32d807b079e23dc0c4837f09be1ad4294401d800e06e400e4049898a463c33f84610e45007600d82010e7e001c1eb8003033a011400e87230cb6148402d83cf11ee0624025837e808b06cc003401d8d521ab4291401b83da001ea74801b000e000c100819d136e579c080804900ca00740e6918f28362e4c17b807b09ba011200ec19d0402000c00d8007136e01240808b93003901165319374803b2f0c23f95e7003a0ec402240658d521c6c39f404583a60dac0224049978611fcaf385810b7e56141d88045abbe026447b818700ca4dd48e980390386469c21481f50d31006e100801b0181007607d81c31375006ea748391033a000c00385bf003a01241ea89e907a6248412e88ef01420f0c2c095df0e7a0ddc1ba81890036034429081c311e6042422d81450b92011456486f707b21322022c003134e001c22d926313d206742c095df0402068426884df03e205245c788b9008a47340a788d315ee2bec57f8b0123d22be20a7cb0f16122bd434a8b02829309741a3943f14461e9c3ed414588b606241ba8377030e130c26088b904de080c01c84df25922b2437b8638821306742c085210386165c27b81a113d62a5c58286fd0892028c91e82c681a327a412e819d0b02577c2cb84f7089a14540e980fb2b260244264823f235a10b44ba92c904d227ac5c18a971392013c051401d87221cf40c4837707aa06741008007009216fc00183d3124223bc05083c30d5a06742c086a90a46070c47982f7089a27a412e95df0b2e191406889eb0212130400e823f05ca46b448d410989ee51744ba8a97134e013405140d18d5a1aa429181c3029e0bdc35786ab0bda066c2f38982803b1ab42c086a90a46070c0a782f70d5e1aacaef84c10cf600744c1849d047a21da00ec6ab04260072024c3912bcd001e06880030c86001cace82a705360f340688049000608043d8873e800f000c00380d10c85036622284392271034e1a482a4800f0124100873f01a2034c340800681a70124100873f01a22d1433f800681a3012410080c187261cfa024c049033a160400185c727863c92024c19d000601242c085c70a82150cace83cd2bbe1e5a024c73d07620122057cbd31f8d01be75590031f3a409414f9012809301bc0ce85810006171c2a183e1126a0122037c00307a60f0c0ce85812bbe171c2a093c30b2e068400d8391292a2d14ab88b671206493c28480870a0a4d7c32280af0c82434c82e8bdf00de03640f28791160a24cca4785f3040e2674068875300820302057c19d0b02171c322924f2786165c0d080d30bda02ba06cc16b02ca) (ReplayFast.packedGroup 6 0x53cc318845118e602d46158b3d0a3e30bc60d841b17dd0796004959d0016028c004812902671ac432e92750e7d04461ea8009800a010433285d30cae54440e88111056607040758269055e258418a835315ca002422181330bba326466d82f302ca1ed43a494d080130d4c0028d4919f232d49e482570012059446c83f72731044635586b10d6e54442e9800507e61ae40e881e5067208944a3808f04d204a4051800b0baa175c088873f07c20ee4216931d05550896a8881e50d72074419c8b5901461b646f041e583a25444051800b0d6219740f2826902521cfc1e4873683cb074435c833d013209ba0e8c00b01461c840dbc6b10cba276c39f411180160a9a051c1d107be028c112800b036e199435c837f07660442051c225036e54440e8800b000a0fcc35c86fb01460aa40948c1105be0db419b82a300de0adc5058371051e0794a668f7085bf0f6c0e840a3836e074400586b900920aa409480a285530b7c112429b9a920a4e1498cb4844b002c0e881b7044a1ae41ed833906d22d6450a41d7820e075a112c6b90ba6176402481c127960cf20ebc4590ffd074614d81290016544439081d10ba617641ee81d7009208a450a94cd1225075e154829b02521c840e883dd02f21ae42e985d9066e0894043933483a30a6c00582a92a220c5c09482c10e421ce40eb82e107c2044623a81110d621adc2ad81cd0b1e074429242e1800a174c2ea835d2a060abc4b0831506a62b941dd82e11a9232d42ef81970e02281218bc00b05520a6ca888721255e00141f9831706560bdc0248b79294e08b418888690c6235746228bdc865734bc4828d1a862f199435c82f987920dfa17bc005299a35d46e88dd91ee218a40b688ad12790b862e985d515ca0ed457442df8016529c16f42af8cca195c157800507e6174c18b42df8c6215ca154c29b001606dc09485d30baa18e415482698d72174c2ec826904510aa633286b90cae0cf41578049299a35d46d48d4927920a344fc429b8016550a0dbc1b7001716e42da800a851f00142e980511abe353469889c31ab109a617c833883cb0014020832a80171cf42de800b2a3e0aa2051cc1113f9004e0028dd1002632d2005c6b10d6e17542eb85a30a460aa411684332952002c14d8a2c8017168c154800b03ca028ca8885d70baa1adc35885230866001413494a91a12176400a80410ba657f45bc828f04520c444968de0851f1ae414f833709e1028e35b86b10a460a3c00a82e10b2e001402086650ba6195c2ea85d90bae0ad431c95032a0209d41b887530f2210cca548d2d03ce378413480a316f10aa62d181e5001654440e094cd1bc10a7e318800507e6174c6ae837d17c10796a53836b05be002c1708597000a010433285d30cae17542ec801503ca18e49e585012b3a11cc14583db16b2540413a837100e6201c25f8d570e0e35020f2c6b70d62002c2d185230132005416f82e10b2e001402083f30d72174c2ea85d90d56544414f833912820aa4113833f011e09d493787531a5a33dc536879103ca000c0ca93e112c50aa600283f30d720ce43558941002a010435886650baa21c45ac80890db249bc6d48d2f19f234240ca8a6c853f002ca8880990d7209bc19e805d05f109be33294ad04dd0a762e985d5186509be56088708017002c318829c8017529c1ea836b07a60a7423985d30bb20264154829f05ee168c2cb873b03ae002c1c8949480171adc358852305be0b842e985d50bae10cc00594a9053609bc6018bfb17fa19b45c8429d853a15d21c6cda5070700142e98de1196621546a342b18cca174c32b82b118f62b921bec0051a7217746d4437186e2098412a8d4c86e336341298d5e86db05f435c85d30bb24f0c19b93cb04d630443a681290c6215da1a9c28d0522326219dc00507e61ac435b85d30bb21aac1cd8946865702e492343179a2a31246c38ae4856f0ad400285d3056d0c5600285d3194a34e44218da881d702e468c80eb192d0bfe28c815685f300141f986570bb209b43ad42f78172349c0798d18853f0a7c63b82571a690a3e512828e85e300141f986632c2a26f2151c2a30ee234a2174c053009a332a170c005087e11046e542df871a26c2166c45928390ade68a8d1f192e2154697426984d234a20c2c18524b50aae35b86b106d6148ca7994a927c20a6c5fc413189d204c2153c32b02520b02151c16f02da346a14fcc771ac10a762ec85d7031e205214dc79d19a50a3e694816319f509d6028804f19fd09be002804104de20ac6e5426f800a010429f84e919ed09a665781971b3908fea6d8c72829f009c0a7423da00e0b2475742018c02264a0f8d5fd07c106d603d80790dad053e03b8136817b146c2898670816f0e3c024409b833e14cc54e401181c60b0c0084049836a01242ec85d50ba61ae4332809b06fe538c05b82292ae655c4af38089010e18fc1e480bd16b22d5c36c8c45047a34ba05bc0490cca1ae404d837f0cae000c4da8735079a570c5b7818d0b21026e1c98049000a0fcc2e981b500060e445a295e70402279a036c38314f9012e046808b0c8101260da80990006012498680fd2d2e55cc0a78391009602a404d855b084e50ccadc830f00da471204dc3910e360f3c45f406d844e0f2c438404b836a0124ab983912d2e1a0c001854900ee1cfc1d993030f02)) (q (ReplayFast.packedGroup 6 0xc8c3fb412995162ad454f8a99101e4ae208fd58911361bf4075d30920b1017604f943a805b00b42ba873b14be28a452e9323250621ec8ab8a1d03164dec4f9402d8096017439d819f000600b42d180c70172031419a8875016a0f4c1d4804511aa2e22062c003018e4d241d183c9078605a446a8b47170e4d6c5c440b98006031c5588a95151229ec0f480b880bb0e3c1838357067209b41e4805d25b6522c32d875a81730c0c0958387050d012e2ba804b0b4602e4a8f84db0a46148437b84510c82022c9fa40b98e76012c2ba94e9000a005c1c7830708de04a42ae93f50abe1af4b0986f90bd618243e0405fac22067a025c57503161cec02f85750af203ac08f84db0096104c2af8623018a0e8c1bc83af0266215c3e085e7151e02e208fc05f01d60f0c1ea80050aea15e426d855f06ea04cc02584130336047c3058a8f0bce2d8a08fc62307b257944f780b98172297a025c51f0a421bdc02591fe81d71cec2ba805f01d6047c1c780c481d715d402f857901d603141e98391168a02d402288d503d2031c1d48b8881d715d426d83c3075e03aa062c4db031e0634a45855f018904ce3228a8f0c71031601c83f108a2211c4358e6907c1017e31180c500bd04a62ae855f0309017e0cf8a2914ba28e402f8a44818b168c39d80c5025204cc43a4185800a063c0c68671291600e437c860f07e104ce9f68b4525fa2ee2094c38f0189047e1e483c308310316062811f018a0ebc2ba855d01d7157c43a93ed01d62d1208fc84510e903ae0c78bb9133e472c40a885707e103161e191fd018a031c075847102230ea45e293e1016903ae4b58f2c818b188c0cf8a9d15622a5402f8a888173218452c40b5833a399a051c11f0ad9022608384ce80cf0e445c5402d8d822d7a00ac30709c1004e37681dc80172aac2fe400987220c9a002c02d000a002c0c080090d62197435b8ca7263a15140e9843100ce244439f4005801237540058005008254446ef801329d6547c18880151a1e013c49683dd1b1100b60058009000a0fcca888ddf014602244f385af0059022600480b519620224a90800a811300246ea800b000a33d4274808908ee17146e640b5ad2e002a037cb330e89002e037807700f6002c2a780c480df002469580b9016a002c00283f30a8a329c98e84f701d604a4048845913ce002c2ea85d300124c746438ddf047e3734002811100de0d941fc84b3145d04a60028009190e377c22180410baa17640ad817d030605dc67a8d891a1e043413082a50696105a088c06f000a174c0948a2a80df002c653806e81d7002405a800b263a321c14e8dde80df4abc03740b5800a0fcc00480b5094203ac6ea829d09d2529c67a40b581d6044405a412987f2295a088c009001617542e980eb047e531c6ea8475000a1ac435b81110a5a13a447083f919ea59bc6274111853a03aea8880091bbd03161b381b500b6016402b80090baa377c6ad8dc513fe0802005c73d001502d62ea85d317c20ed45f1400b8016028e00485a91bb902262e985d5179501be00493ed0405002e00585ad005b00246ee400b801234ac6ea80b9002600b400485d50ba618e46ef800507e6279c1fd85c72a3e01bc2cb85d7299a02242c0800b0859022600486b10d721754355824124de002e0058089011a023c1ea82f106760ac2037c0090ba61ac435b852513fe3132016c0090baa174c31c8ddf000a010433185d7232208b4afe94e908660ba46c483111259004e2ea85d30c7200240028dd51bbe33d4274829c801700246d08d2b032e19446584009801201dc03d800b0a9e0024005806f005a004a037c1b500b6015c35886b70ba617544718a712952266c4c889930c4a3782016c00b0012199435c80b70ab60612009c367036a016c02b85d30baa22ac46188b3116a1894317400b8b72002402a805b0b461adc35888e3036a015c2e985d50b6a52a44cd89911326259431288ea801300b41ef81d12a2200b405180c50252304400482c10719002601680c5025230440e8951103820024051800b0d7253cc07582a3066e01bc15b8a0b06e231cc05a829f057632d40cb801281d70f6c01640c5805a028c0058132805b0444094800901d6195ca8880a3001600141f985d30bb20f74016875b233e021c9868ae1034208b40628218805b06dc0758111014604a40049511005a0e32075c1110e4204a411282c101d60704a888009014600141f985d30cae176413495030eb608a48cf82a3049a0c44a8f8275041d09a62e9826e844b0704a8880090146002ca7982bb1a5e06dc6d482f7032e529c65a41c18012028c00586b10d6e1514a95844f2a3e14a20dbc721022307042ec8657022219940db82b30ba60894114420f800a01046f08d8b041e375a112c5d30bb217a20e0c1110cca195c0db82b32a22028c1c641b78016028c0db4111a94e002600483df0012028c2e98111038204a4112951104d209be4b0838306290896094957283cb0f3c1bf41c18012028c00586b10cba1f2439f411187ae0026051800b001207941128111038209bc0948c1113120f6c5ac85d30baa28445098a1713f20df4312829a84df079408881c10016028c00482250d72174c2ea826f06d20ce45ac82b51422284c50b89f914320df4312829325d109be1ed8008844b00141f986b10d6e17546ed832f15d6) (q (ReplayFast.packedGroup 6 0x26f460f8733030900a60d08079017600a409bc0090342156c92d40bb80f202ae03a807b099901e600485a905be002403b8075004e00942d18079017604dc1794079801216b401285a300ea068401382df01560b04053849b07e60bdc374807700f201ec0a782f31c2604a43428727111e20340cf86e713090b0617b800909ee0ba40d0859481570ba400485ad0b460bdc16f805b00aa015c4bc82c105a602ac170853685830ba400489790b5a0bdc16f831505810bde0d0800924b615e44cb42f3917a015402b89b706e628d2174c0090af60c9a15dc997057625ca16fc5b1001102ae02d8057063e44fa004c07500f600242668077117a06840f7805b00ae0c5c29082f703b6263c1968968801301dc03a8027004a0b7c05d82f305be01ec03a84c906560cb44aa8025117a02ec18b805900aa015c1e782e9065e3a6c7da8e19059202ac48488f10c6e0022197c31700b601540d48efc865b0c5c02d805500ae44ec14d84f902823bc406481a905d20ebc483432b80b6015c18b8521132d0b7e0d08025004e064402d8057062e148402a85670656075416f8965150212c4b0f42df8ace0c5c16f432b80ae01545a64317862e01dc03d854e864f068492d43178b6a068402b8055169a01d403b955e862b05044a942f780b6015c8268f9f20b2139c92542f3826e22f402a8057110e017443a819306e651ea178cb550b350ba602d8057222e3f4427c912085c3016c02a84f903463bba16fc05b00ae0b6e7f3913d09f24522169c05500ae2eaa160c0570b063e6215dc41b139509be03b807b0a9e09ba15bc6ef10150ad60918a528567000c50e42b1a24642d415e90d283a320348b74155889a506a06bd30727721bd406b41158bde0fac0e8409d822a02740aa42af8662523a155c2db03f24afa104c209135d0aa60018a08854f000c52f42a583f25512151c19502350a7e188800284f70ab44dc865904f50276287850501390a7622d88b8836704740d99306844b089487a429b89da3a6a14cc59921e90a561b995f485274e4463a428f82820802136c6cb04d90a1e22c93f6850316d4b2a402d8b4a168401642758cea4a4c3d7829484df015c934426d88ca2daa134c3970bd1038e07180f1095509060ee85c6847f13541b1422d96620ed459a422589f243aa10cc08701b5084e36596810c05083e8e08062840713ac5b242018dca0d520eec73d0059074e04f9592817b31748ff402d8b7200b2002c00501790746002832c8383001447341b7800a0a620c4c00505a5061600284828233001408c4129800a571a092c0050ce104860028124813b001404e40d7800a0482062c0050a2102e60028668808b001435e402d805a011405c8567149102e639d80450172299451e8a610dbe132c51940b9808a28e452f80b925bd011639d8044817f031c05f819e808b00b42b3804501ae31a2022c04501ae031401681291561011602280d7030a20b4449937b178229bc6094185a6624da45fa40d7818a00b42b380d7030a04a45504185805a031402280d7030a04a600183b1002e0e3c0d591a925c6061ca4581890251066e53a8729018d06160c2888d25222a520c2c19f14de2a4206bc045005a159c06b839f01ae06849c2866a82a313ac5694045808a322a099c3e308410116016856718d601140164129836a137c2f4865b064223b441e4045808a04a443d9209030904a627f91bb265a2bc48da828117110316062802c822321b445340c58b2e09042b380c5022231a42cb824118ae066c32691d48223035c550819f184a49f461f40d7833a067a062c24118d62acc0cf8c3918b202fc5df40458d821b2c61d402d8e7600b4a9a8575008a0444094857928ce1b7452e80eb018a035a094c575031604440228a1b005a0fcc2d18129148e298451e89f50a5e1b9c82c880922ae204439581a5268104a6022811101d6035c43d9157143623d2088c04514bd03ae3398a28818b21ec8ab88f481731b7c3758a1e808b1cec2ba818b008a2ac42ba818b0aea157407585a3005a54d42ba8521008a03140c692a7038202e2075c02d008a168c06281b701710316a9a81272a3e1484099812880db02d40368a6a816b000c109408d8b2e1604120405f907655b2022c02d011a168ca9a85750342063405a805f0a424a9c0a881c1010a4fb40cf8b87008a031a02fc5750aba06dc61b8b8700be179205ac575031e54d40d0951f29d257f49fa8311071e4cbc042846f01aa4fb49ed80eb2b12247c47d889b125a1bf44f1404586be0112046c1a1005a0fcc2ba95350b461574046819f26460744088852123fe02140ba80c727da07041d480c501690446991818d036e06840ac80c7018a04420e8cc3917d24ae4440880d0f7e1b9c62c852123fe05d406381c109e62e220e0c38f083106de0029535071e0c1c99786710df20cf419c93db27f60f2499e861c811b54d40d0951f29d257f49fa8311071e0c1c997808d010a0cdc06d841127da4f6c541891f01d623ecac4889b09d60e2437e88fd1259004e3528012836b522c2aa419d8dbe20020cdd389156106169988c1482d305048fe8f9e823f032460c405d912e3cb2025c73b14bd00b6016804b0aea047c0c5819f0b461ceca8f805d1565047e2ba85a30316067ca8f813300bb53a49fa95fd010a017408f413395622a2499194e9018e) (ReplayFast.packedGroup 6 0x17e01e803b19c6328c0b88101005500060008da70892011c6b1825f0366347409b8078800306cc68e80471ac602240008d4f00be365405c813704ba095c6bb8d3703f218d444581888173173401e803f138a02e46718d370c2200dc08a95a0826f014c0d080ef013a173c2e68b5d0e8a1e4c3f5842109ee524467180d580b223fa05cc03f007634dc4808ca280bf0f9ca14848900bd0006128800080bf551430981ff2b5a02e2026c0471ac606cc68e808701160934026805f1b4e0a746a78001011310ec03ccd9507ce4fbc6d1405f83420934077809d0ba2172c22480011a9e099c1318d771a6e05bc42687ef0f321e44106829f03c100060d080ef013a00040e78cc4800301442e885cd057e08d43ac87a50e8a1da400080ca809b022c8ff40478ba217340268453020e011c6bb805f1a3a05cc40b8079126209341358da71a9e34dc0448d9b02de212c42687590f3208dc11f834719c615ac6c7408981aa546202fc05f011226546cd4089809a07546cf852b090e0734044405f809a011c6bb845301aa366c02f85971b3e121c04440d5820e05dc09b8079126209341358da71a9e035469b404784e2011a02fc04d09ee075402f80190892369c03c814d0296051200cc52b013a00640adc1cd1b3d051621d8d950daa368a02fc52b009a114c02f816109ee02744108819247e1e7c3f187eb0f2205bc6d3814500d6079a0a2cce302c2075402685cf0b9a0514210806901d2365411f8ca307ce240469b405f89ee041c04e8171030a01e401589311aee369c126826b1a9e34dc06a8d9b0dfa112402f816e80b3064c65195991b3d013602c8d1d012e013427b815b02c3547c67181931946367c07f833282b734746cb8d9b0b32111407881459b36347404e8d9f039a207400c404d823a0514662804d2922338c01e80591a3a365c04b8d9b0b32111407883db1aee02740ac81a102b61e440f184190005056e04e959f0ea6369c12c82531a6e06dc6a74145823a073c0ac412da33a365204bc9950a16368a02cc3db1aee17342e580971b361154096805902d6369c0a2826b1a9e34dc06a9311292206f40dd8ce31b1e331418d82c915b9035601f85cd0b96056c0b0853b0fe1025e081817307b635dc6cb809d0ba217342228233126200ac6a7824d04e609ac0288da71a6e05bc01f884b10621f8c0398759092a039c11a8ca3198a0ae404b81bb01a908ce22281730b9e173422b844b1b4e36540b7884b0fd6108427b82331b45073e0e78da2808f114c083804684ab11040b6423f8ba2172c18d820c82df17342e586fd04c21124319416d8b9e172c27483fe82d7099402c41618a1a3654029809d02b610f43f9415b8b9e173427b850d1b2a10f4210415384a209546b1812d1b4d02760a98d1d02be340c0b28ce302d635dc0b68d9b02b602720a9c3dd1aee05bc0b381611b36338c68181531b4508a6997804880270b2c0a0841b002506d60c381b4839316ec0e641278cf2049cb1740658726019403e873d118e067c0e488f7045209a41d88187036a000c01892e30bd2029c311823f0dbe4724437886d23c6455c5379369180d09a654a8aa107ca2a42114c1db045208fe61288f917e108a636f8535165e08fc60341c980ca1cf4239807d022307240cf8a39149222ec45b86df0a6a132c36284d5022208fa032c73d05760e4c47b807d0ade231c0cf826900ca000c51c8a4905820ad450e4065872615bca5082bb11ee09a41148b4529d24774207826f0092019488642c1947229243a78a2885770e4c47b868104fe1cf42b783990d5e57e4b268cdf079a021c3c2411194ee044417842b58d8a1bac385869f06820c2a14dc18f012103ae26985cd0dda232a013c027204d012e025873d14ba0a6ca30819f147203ac36f86c5096a28c214dca490e7a297451c81f7033d0a6608e803884df295450a8a0314720b64514413782ee04da120c3af265e0bd40fa93e104f507ee2d185b90b7a16d40eb41ef8a8a2e7a004c00905690776004877c83af0024120402d801200b20e6c00903b906d600481b4838300240eb41ab801212a20c2c0092769053e00481c0814b0024052413780121d32096c009025902ee0048872802b002400a40ab801206aa053c009107902460048814811b00243ff407b80121fd203cc0090fa101de004870e80eb002426f405b80121e5a02cc0090f29015e004878080ab00248d04039801200e2015c009012100a6014895b03f500a61778f92804f0a648784025a242166488e400980121ce403b400980ea002446e899713b225cc01289e1172e062c4d4402580aa016c014802512e6015c14d800911ba01d402c8a5b0576272c4a590ad06a208c492e83c1121d0096012802700f201d451d4027917a009400187310b0e01d4015802709c6049203cc8bd004a000c04681cd0b46560a03ac00911ba01d40f680750b020ec4aef407580ee01d402a8057004a16244d94077801223740cf89e112e629bc44691e303164cc44d4407580ee01d40f781b904dd00a6055873d0156002445e88dd011a002446e80ab00521714aef40298762009646e800980ea01ec03c84cd005201dc03a81a100f207bc0048027004a029c8bf925b0ac204dc17981390e620492053c02900121cd413f802900ee01d40d0807903de0024013802525c6029c09b813905e6))))) (q (q (q (ReplayFast.packedGroup 6 0x144211801909ee546468e403d801e364402680228077003c6c88023081200c4011800f2ab23642017c02f02fa0a1c011402f8046003c6c88d9f090e339401a9431039a15bc2ad8da28057003c6c88023007a338c01f8d370076328c0158d9b0202122c2e689c508a600046818149043a2f9c9ed8d9500aa1f146d384f91aee1bf44cc402b8202114c0be821d0055008e6d180231b3600bc2d08d9e805f00bc0118d9b255e338c2a280231b36365c0008d0309ee141c0238d94805f0004681802f1a3a368c6cf855b0046366c2d081a51b1e06843e640478b9e17340a3402f801e36440118d9b030211546d185ab0a9d008e0118d1d005e00046818047004611ec68e4047998a06a41e78d8e805f008c68e8053001e36440008d03005e011a028c5d10b9e1862023cda30002340c086803d001e364402785d10b9e218c3bd87430126367ca9e8ca3012a22a46624043801e36440008d03005f13dc27c812c8047365c011852b03aa056a011c599008630b2007c5cf0b96003c0118d9b088209541fe83ff19c611cc6cf802f1b2e11dc65189a11a3a07342cc804391c231ca017c00f0046366c12a8ce3005e05e42e585cf0882367c1fe8473039a1e6a017c0231b36003c12a93f519c5008e00785cf0b96008c6cb8459005e34742e0804307fa11ccac540438046365c22c802f1a3a0604082802b049a4abc6718443086e011c6d38d950f4606ac4ea87991aee08fc69b402f8046365c00c802f008316cc6cf401980020064681402f8046365c22c802f254a35da017cd9f0b9e172c0078043194600bc23983fd086e36540118d97255e338c0008d03021a2c7c3c783f503963312017c0e90046365c0008d03255e338c0868041005e10dc6ca88a1198a0fd4591404380460b346cb402f80b20004681804f013a09141108d628047173c2e5800f087e0ff423b8ca31b3e11cc9f685b5194d00660d18cc52b4a368a007c0410002340c3f387e10fae1ea43b2878f00323474007843500e201ac220843f088610dc6cd8d971b4e36540118d630086338c01780fb0202331465181a30cee0ae415f8ad51a9d010e0008d03009e17442e7810d01aa1d040d081a3012616dc662402f8002340c2e885cd02fa02ec45c8d7708f2353a011c00f0886369c21f8d970882366c6cf85b32949003e0078d9b00464abc671402380821f7400c8d1d00a2003c6cd87e10ef21fac0008d03009e02742e885cf0b9a04343a0886309ee008c039806f00be33146b18095194603fc0178d77038202346cb844f1b2a129420f402f8002340c12c8253008634dc6a784631b1d008e00c8d1d0fba1ddc3f3879f0002340c03480ef01d203c46b18ca31b2e01640e080231aee0c446cf823f091a00bc69b406f8002340c028886309ee013c04e807300be358c03785e11b1d01be07c80011a0626bc086814306a235dc6a782d10eda4fec6d3825b1a6d017e12e825f1aee152c6d340518002340c027809d034606946628d8f0bc2358c077807304a2097c12b8d4f1b4e0aac69b400f803234743ee87770002340c04e852b001e338c086813109d204bca13831100b2328c0018d971b3e4f842cc81cd198a068c076400f8b9a000468187e10fd6017c6ca80410fba006468e87790eca1f9c3f1879f009e02749fa808502f635dc0b78da700a201cc12c825304ba34dc6a78d6303f2184c06882cf05720b446c78cc5034a050c00780ca80bf13e459b40518ba2172c03480ef01d2358c651957107560a2c1058d3680331f9c3d48047003201446cd84e900a7548467140518fce1ea402387e50ebe1f743f080410002340c027809d0ba2173c53f8d9700a2037c08180f701fa01cc6b18cc51946054c12e8257016202546a78d771a6e0a2c3a082af021a338a028ca7f1b2e06043f387a9008e1f843f580410b9a01446ca8b371b4613dc2d5854480a31f743f380011a06013c04e85cd0b96113c218824d00e6039c0798cc51ac62324498808d04d6369c6a78d770a7634da023c0011a061734220843f088610dc6cd8d971b4e36540c08105053a06ac4ea8d4f1aee093c69b40198fc201040008d03009e17442e7804719c604343a080191946025423d8cc48033011c3ee87770002340c67194010082013c0ae831100060274aa79573198a00640bf8d77063634dc1508d6304ba0394039401980321522023c117008205e43ee81391b4606e42d880011a06013c04e81f30386037c6b1807304ba095c6bb83311a6d00066d1804702e600046c885cd037e0bfc99c93b929f6365467184f71b3610ec099942f02d9011e02f8d1d008e014499c8ce30002364404e844109d205b43eb881b0a7213dc8fe4051a672338c0008d910b9a01446cb805900a6366c22084e902da368c3f087dd0fd61ddc097810b23fa1b5427b81331b29014e0288d970b2e05dc22c854e80a31664023c0531b3500662de8d9e8003017c99c8ce3007a011c6b180011b2e03cc04e81b3255250448fe8d1d1aee366c27b859904ba111400c8821103e1e7c3f180b316ba08fc0b78d9500a234dc6d382a51a9d017e0e38da280a753ec6d140018002025c6cd404dab1e367a000c453008e358c04e81b31a3a013402f80012672338c02c91ff02ea35dc03c825d01de014c21d806f16ba01fc27b87730a5a0564085812e80df173c2e6843b00dd) (ReplayFast.packedGroup 6 0x1814449874b0b3a14d45f8402b80fa067c997802b118e00ec06386d3272e224c3a5806903b601342ce868f0a6a2c82034c06500560e7499780172cbe01f40cf86d3272e01bc4478a95005620fc0cf807d073a005c36f88e10f660d743378419024e2aa2026c03b00ca00ac463839d265e005cb2f807d033e4e5c449878900de1d2c4488849060e1c940ed859f12ce51f42ce852b00d24e0c6108a8f190206b409f8521009a2c82034c8c700fa01a4ac1406f8076231c0cf807d0dbe2c5454481db0a2e2f1a01dc07d00de01cc01d8a151c961cf4088403b80fa00ec504868f033e1b7c39e8727111e20fc03c835f143901e636f87b3147100ee01d807380de28a201dc283075e00ea038c8e116e901be39e819f00fa28c44638285147101b625986890ff101ae37886a7297901a625983af16321a3c45881db033e51f45f84061971a231a02fc19500b9016661e8ec1057a3b2a02bc38913e501560018a1480a7047c59f405196e201440ca8eab20060afc80940519e9a3d1415f8e8c8017002c07e827f2d2e5434029808b042201542a483b103164c0c01d857100a101560059697013209fc0f6805523ba00240f2405580d6499a029c00b01fa09fca86969701320f3ca4592e326064ffc35786bb061e015c8e58039080e0c84a9f860b10490146183830d061e03f413f83792d2e553ca868549029e07d48d882070551002e02a80530832014413f800b0d6a0dfc1d89339265e292c3868a9b033e031c02c929b079e1cfc0fd8b4c80b329d4554805915110156a74805480b32acc55886c30645015613f800b0d6a0dfc1d892d707461acc028870d0cb22a6c1568055079e159402c804111ee1bdc4f98227038a021c06d8b4c8017017ca74800a80bf017c00580510e1a26e454d82ad25c60854092806b265e0ec499c821b0c72005c0908191013e1cfc0fd83cf137e226c4f9405f93722a6c156805f00c20cfc99793fa80bf2a6c02f8547024a005c090800b00a21c3439f82ad042a01ac18392e300a21c3454d932f076201a4116406b831e02442ae95c880d3064404f9187074657ec034822b15664ebc0cf8aad0c5a2aa2034c1fb079e2d3202fc00b062253a2005c2ad153626e413f805308320cfc03080590c720144525870d00be002c116863b079e0154103405f80aa4532005c3af0015016654d863900a61064028870d07c201541d183b1008201641e290fa80b3532c0cf405583f61cfa029c27f15360ab40fe82f880a326e41d98025a4164c0a00ac02520790046008806d03160044944948b031600449f08e171f8e01ac00a8f11033201a40288307142a302c18e8fa280a3062c1bf929d25d50056a9081f08023004400a805900aa014498192e31f3a1abc35a8119015d00560c6801103163f1c00a95211f3a28d44f981971c2e5674971813a802b00440c583df1f3a28d405789f280230f34008801500a9004600a8fb900be004200ac071002a3ee40378f1106f23a647e380af142a0c740298fa280e300540c6813a802b00547dc8e9908320d5c1d783c727f63e747d980af07a100567dc83cf1f3a063c0c6801509d60c441458e9901ca0ebc0388073025212b48d8884f1f663f0455382bf010624347f486fd255e3f8a039d5b127d901c67e38fb91c2e0ab40cb893927f63eca037c3cf1f3901b60c5818f075e0372035d2e3291609ec10c823a80b33f1c7dc818b13e6063c74c8a3500a2017c02c40699f823f1c78884190632285202fc18b13e63f1c14682911f46385cab99495146a3a641bc8053a5ae28249fd805280ab3ee47e380110522385cab880852ae63e749fa80ae80233f1c74c8fb9031e01647ce818b00aa0d7402f80af109e04d47d1831107923f3c51a801080bf3e7474c89f3146a069c1d783b313f6282450382bf058a1bac1ac924110b9016607295212a6e3c4470b8199012a24e40568fb30ec61f541c58311063a523c7d14055831e3f1c7e080552a4254dc78884191c2e0c640cc8a1480ab062c7dc8e991f3a01544f98a35034e0ebc1d9837913f62824503937b057e1bac4478fb30f864fec1ad83370606285202acfc7015e065c70b95b12ae1014e15f8fb280a33f1c1458fb91d320394a908f111f9e0b0c02880fd2d2e1a0c1ee8fc102ce0c6412e82ed0f6e1f2c8c980231546214c11c40519d323ee47e782c31f8e385c4dc819926e22822027c5610249013620982b6808f1884ade861a808742ac86182bf1dc501063fd89b6802b0e5400a403f800601b201ec6c705a900ee3f48064805f060c140401184ae0042015c18b00c9008e06090a901823f3c1a590e080330d1c3e982e30db5003e0c1854c8003367c011802b0002006468e8105001e36442299404805700ec01181c91b3d00060008d03005e338c086803b1b36010c040877b0b9e17440008d03005e338c086802b009e1d0c0078d910046114ca598ca3012a367c6628487098d00ee01d8041004500ee011803b198a003c6c88b7b090e367a01dc5cf0ba20004681802f19c60434015804f0076328c04a87430ef61d9c3a0803d1b2a008c04e803f008e218c4d7867709ee105415c845f045e353c9fd8d3700be09646b181c11aed011e0118da30b4e068400c863d1a3900fe2e785d10002340c0178ce3021a00ac027803b194602543a187ed01c200f46ca80230b9a)) (q (ReplayFast.packedGroup 6 0x463a02eca832b120c6402e409b81520222047d397033d0216049838f000501c65938b35163203ac590406d8b2e002443c406988aa274a021c69d264d00f620288992bd900de35186a110b100d62cb804c80570e3c2374029802e4c12007c9f30e76003c37a873700370774024400f8e7627cc00780490e62013c2c6400f8e76003c39b40138116031c0468083010e004c03e40178e76003e4638017001e006c299852d1739005e007801b0de6031c5da818b174a23a45ca400f801e0ecc00d86f30dea1acc00b873123fa289c014829b0aca522c23583d700e100a6adc802929262ecc89140298046091c04789cf085e0b6a00bc73100560e3c1d9800f00361bd41bb83d707a600a434b83d505ca253c00b82e7250d005e8fe801703d2009a014c00f00561bd48fe83d7071e0ecc00d86f307aa00d4014803d006e010c53a40378136077c06d808505ce04f401b8f82807b02b40538abc806f27cc04d8193176d00d68fe82490496023c4e78037085e01a4a09801703d100ae1d9800f0d6a00f4036801b0de61bd496b837f23fa3f3401a80a507be0f7498695730c76042404f802b13e502960528141015a3f44053c3a5141102964f9809b016a04244e88ac1026a4b842014017802a51ac0568016806b1ad41d9803506fe029401740358d6a0ecc1bf82890dea522c01e86f30d6601ec01a85e9014e505c190400f831600bc1d986b50dba1bcc00d806d03161cc4058800325b6199c1c781b5265e0c2437a86b301660f74007836f173e074c4d240b38dea1064a488022816300bc89180b125ae0dfc5048fcd216a0ac41a38bc881630e041c78a1506061b3438b857d1491003e930800e80db1cc40368092815f0efc971800280db006c379806d031601f404e808711d201fa036c6b50766006c37a806d2c960f5c04680ad83b605a2036c08d0282076c03680a9874a020a036c6a91fa2035c81e403d87664dd200dc01b0dea1cec623401b8dea1ad41d9937515ae1bcc37a8c51015e02a40cf86c1015a1c64442878311021efc44188490f5a0e2433a83b30e121bcc37a86b30d522e845938279056e56fc90e8413189a188c0368205112a00f414b827516ca2f5c175838f0642006c0da929a80db17dc2fd865b0cf60fcc96d8bd700da000c8a78a8c815f067c05686b507664dd42cb86f50d2e0a0cb25932f016e000c1eb83d507a60b944d6949517422a745b281db06be2c4480a40ad8dea2912054c6f51f4d004e118868b0025027ea458243013e44048618abd1cce0a44563409f813e02a47e48fbb1f6a3f0c1488347158d02a60d48ecb1da63b6c1488349158d027e70c81a91be900fe9788c4c805700ac01f409d80560a4a04bc02b243d02560158c74812700ac52e409180562e1a046c02b1561022e0158c56811300ac5de40878056304a041c02b167102060158c8a80ff00ac634407d8056320a03dc02b0aed019e0158c3680a700ac32240519ff2420c2cc908480834f8416b89b8805b117419483e0803b00ac9a24017918e005c01589f3034a2e149a28fde802f00ac4f981a50b323f949a28fe2800f13ac55440058056005c2c08579000a0ae42d685b10b5200b42cb80070a322a4c08e933914860644552846901b2024c03c84bd019d001e01585810af200142d685b10b5200b400383af1469001e27b93e12b462a9444f80df022e27a40038041148626dc4e48a9707a6069422289211e560b1c12e887c802f00ac2bc8581005a16c42d680172b7200142d484f7265e0ebc51a93e12b462a9444f8067010e037c560810b022e27a41118921152e25bc0208a431392097406940178a322a4c08e9339138e290c55284a500a1001601585790b0200b42d8929b00f200742d6857f002e146499c8a93000a271c52189b7094a0e0458b8b1b163a1a6c57c4017805615e42c0802d0b624a6c03c801d0afe28d414a83a306e6005c03d807d00a60e1c580832515f5014e01580531656233c901407d80562c6c1c38af880f70f2420c4017805616042bc85b1005a4a6c51a837906e60a5403c801d0b5a16a42bf84f70b2e194408b891f13ca0644049807b20ae3e74222816329d2005c0628a4d162e2c6c58e80cf033a31bc3b4407b8346290200ec02b0b6200b42c085792536007403cceab00a228d414a8195032e3a343288df280a34ce403c401d80561604016929b0b6215e400e9339146a56e4a74865106e60de414a83cd0d7e277c15f900303463eca00ec02b005a160494d85b10af256e403d8a3507460dcc1bd80410132064400e805104864fec528407b9526172203cca93134d00ae39e802a80db173403640738dc21eca038d68503dd01be107860680b301240ed903480970ebc1c881f480170f7c005403382ae056404580350066090c02340098096062c2bc946103f6572400481d7017a0162004c18f0af207ecae48009031a01ec315404b8af2518402581fb0b864abc7928b4507221cb202cc57909b6293c29093e303ad0076091811d07be0f541e6929d118a28d200dc01d0035010e02c804280d308947e140658566031a026c02b0e7d00ee0b28208805f15c4015c02b033e01f41c980a900ca00ec02488c72bc253a400180c7005e2d1c5448071179d00be0248003018e013453d81e915522a5409583f911c23e1c7ad8f83005e3dd2026c1db26f6) (ReplayFast.packedGroup 6 0x292200fc6e3033d003e000852d09a6002c0d080130d96007c010916f0046204c41a84fd0b3a003c9d640238e121d1c021886480431c24404880d0eae2204021401f800214b4269800b0342004c3658301003e0084011916f10122034408883709fa45d40af811301e2537a011c52d275a043c8f8811b244e03c4a2a40218a5a16749c78837275a074200fc00b00260004001801f001e4e7497f8837070220fc01e819e803f002c0098809101a4824440871303162e92007c00b000214b400683b900261b2c8b7819526e6220443d922724124da45d28b950b0e018c3dd8bb4801b00d4000400b8002165c026819f0002165c470800f002e031c0058545001a4e0c2c6804f23fa01247f181411489003600b83b300261b2c38493050f76119c89083a500e20c0c57e400b818e005c1d9800f003e4c1494d800b14124d3c518400b801e00042cb80c7003e0ecc00b81dd002623840ed859d106a1d1c9d28381012e002c006401f8766005c0ee80010b2e1614024801b8002004c52480cd1429003e0cf80c70002165c00988e10766003c33092db14f607a44d589f310de0e1c3de84e4800b1b8c29684d30d961c2438b92ff110622043fe880d244e478416e84ef23e2193c32580e300750006002801b0002068400f80c71246067a002c01b0002068400f9385000a291400986cb09fe2b5c01f932d0405007e000801f18d6001462c81a1017d007e0028c5900020684576801f071e031c051814103f6004200fca5f1712001462c84d315da004c1c3812b033e14bc16e8213101a2fa4440856729d24e7c7b2839115e100160008aed0012001452481a1018e006c63586eb00261b2c6039347111a1d1c27f8adf00322ca406480090342145c0ea929b03f601e2002c01315da00040d080c70036135400f903f08ca20bc416878b11264d1c52f80050a4e2bc41c8801916760e94064827d0f0e06bc209813f03aa148494d92af00be2a0a00fc0010342031c00d801326c2305200dc73b15d90006576800113e61cec52f818b1492067c0fb8012800f1cec559400180022bb439d80130d96067c0038a7b070e4cac44087bf09e6031a003cab300264cbc0cd888d0e8e13fc978800714d1000657680130d961cec001887900da31541c783b1060e57c4a45837f00ee02ac237824b04ee1b74102801b000231ac6428af10cea076460a4001802600041c48adf15764a4425d400180261b2c3849373000221ec0fd915721fe428c394834d165213543ab401b80262efc5638b0d0d0e19d41c48275258e07ec4f8401987220902009c0930042008c04080890026021c012808d00321bd400f83a50106006c0144019803201fc00f9331105e1e2c04a81db00261bd40d780c9010608a4982402580261bd40ee80028047007c392804c80430ec40498089003e025404681db075e0ecc04180810dd6145c043401f8e76020400f8021011a0ea40444021803e0e8c049873b0102021400180892b9a0e9c041401f8e760204047888d23c6006403f936900cd006600f808100260064043818b011a031c3758579012a024c0ed85170106024c00c80130af208a200cc0190106007c04080870d1a062c04680c710ba224c3c48013001202541d4809303b606bc061932f00960ebc04b910107ae40f200cc0130012025400f80810316031c3758087011a006428b401f8316023400986f50b0a4c1404180c7074a0ecc900808680270224009808d004600840408013011a1cec0c5807f010e005c045801f024a061c04e83ef11d201f2010c08b004201fc012870501050096009808d00474cbc00f40218026062c046401f8006024a009c01f01021cec00980210051004e0d0801301060e9400f8081011605043498083002e068404380330192008c74d80dd043e00c4023402383421cd494d8e94803f0ea4045819f003e024414787c3111e023a00fd32f0116020c378937711261e241d48141003e06c2010d32f0092024a00fc0c9010d00660ed8092802b031c00a83a52536006200ac73b165a005458c40198e761eec45180c70032005458c91fb181d00666048b2d1d7231c200ac0250cc21a5c02091a9002a440477180c901062bf41c38a08802b19848d480650d2e1cec1d2809b15fa28241c3800b00b1003601080990dea1cdc34b865f0cc21eec39d800d263a0054a4591a90496551c1f080a9140205dc01180c6802b1cec010802f001a329c19992af263a1eec01686f501ea1cdc330818b23520dfc0c692432a8e1abca4d8015014a07a486e4015913601742a3400d8e76008437a80f5118e029c04c87370d2e198432a87bb0a4659140aa800d002a2e7ca8f802f003e522c0c591a925520dfc12583e10142009c35783ab00720c6447680a5142a151c0ed8051047a00648034021814e1eec37a87371372008401882fd0cbe195439d8045128614a40bb805b00d21ceca8f807b136e0182022c73b118e1bd439b87bb2c8a027c8c791ad094601ea010c0750dea1cdc4dc802105f6014c053804524ee4ffa053c6bb260501d63dd86f50e6e26e4010865f0caa085c03a8039005a02a40bb8957014e17d2054c07505f60bf402d843124c20a64294403980ea1bd43dd85232c8a04748d68039084a19f4053c6af260502964f9808d070e4b8c53d40618e7601842629144813f0f7c5cf851f020e))) (q (q (ReplayFast.packedGroup 4 0x4612800b03162a52005c00100123084616819f0002003451c88850e96259a004c00900150036000801314724cb4978871916b605446184009800a002402685850dea4c14000818b07664a6c5908a95269e2fc2005c001184900165cd80018002165c005819f11c2004c0d086cb001e4a4429892e7106a21bc2cd80f1000a1b9406684a70dfe13d41b08447001a25c44b6922e801b4a4441a859b01e213543658709207e09b4a378829105a191c4338885060a0a8c38b4005800a2e84000800d0016067c009800f0a62165c4709291106a166c078886f1886006c1888b95129225145da826d096e1b8403981650f9e1bfa00dc00b001a310c000819f0026003c948886f0b2e23845ca8bb5168609b42e686e100e60c4c1d0400f8036003c5d2401b8016062c002800d0016067c61f872f0006006a002c00d00160ee40cf80130002165c365870909ee007c2a28005001e0084603802318c6005c34984fb11024d3456f8c55015e006a011c52d11a201bc20d8343069e502a010c52d09a61b2c3849291094e204c27e8349068a36bc035400f8316002a002c00b003e003c0c580210016067c009800103421b2c4408c4b101a20fc603916f2bda0c64002402180160c44001801f000214b4269819f00261b2c38480432376478432488290aa6) (ReplayFast.packedGroup 3 0x2c00980050012067c0068a9d001e2abc559400f8e760022006c5970e7621e452f819f04f21a440098675000a11943848a6f006e209a005c001152a00242c080130cea001423280010e7630e40068b9b11ae0ec41d38db080130024005804d0002004c0028bf12c822c843298ad3000202bc51c400d833e1b7c9a48bbe80130024005c0011529002602683b9000a1544000801700124cbc2338125005600740c3854503d62e6ca2583ef22fa2f42004c0010007000c51c40058002309400580091842004c0cf86c1000a062c39d8a95187205041d4937b111e22343e1874704024a0c5ad8bcf071e159c05180108017)) (q (ReplayFast.packedGroup 2 0x1e00181a1018e1bac1d480052666004a001c00300022fc2001c00700022a540008ad30002315400140078016004c33a8009001a001c346800f2282067a007c057002500360098675001a1a34007819f22820e24504400f8d1a004c33a819f22820e149978054801b1cec59d932f054d001e00380088017) (q (ReplayFast.packedGroup 1 0x21ec904800500024cc45f840038006000451c400380260e241c3838100022b4c0038003034200640048b890e760ecc02480148013001c00092771871) (ReplayFast.packedGroup 0 0xc009819f274a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30563 : (runProg 6 (evenMask 217) (s30563,get4 s30563 0) p30563).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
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
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2604 := (m.upC 49 1 [53, 57, 17] (by decide))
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
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 38] [2] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4523 := (m.poolC true [38, 44] [2] 0 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5993 := (m.poolC false [5, 30] [48] 0 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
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
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h46 h47 h56 h64 h77 h78 h91 h93 h96 h103 h106 h120 h124 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u29 := (R u93 Z1447 93)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u93 Z3149 93) 117) 121)
  have good : Claims4 f s30563 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3688,Z7417,(R u1 Z4 1)⟩,⟨(R u65 Z851 65),(R Z4761 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1738,(R (R Z5722 u103 103) u124 124),Z1738,Z1738⟩,⟨Z2623,Z6738,Z2623,Z2623⟩⟩,⟨⟨(R u68 Z166 68),Z3876,(R Z7542 u46 46),(R u68 Z166 68)⟩,⟨(R u117 Z1059 117),(R (R Z4956 u91 91) u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1955,(R (R (R Z5863 u56 56) u120 120) u124 124),Z1955,Z1955⟩,⟨(R u117 Z2788 117),Z6889,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z373 68),Z4182,(R Z7738 u47 47),(R u68 Z373 68)⟩,⟨Z1235,Z5207,Z1235,Z1235⟩,⟨(R Z2215 u47 47),Z6190,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R Z3074 u64 64),(R Z7032 u46 46),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u68 Z590 68),(R (R (R Z4573 u56 56) u106 106) u120 120),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1500,(R (R Z5408 u56 56) u120 120),Z1500,Z1500⟩,⟨Z2434,Z6506,Z2434,Z2434⟩,⟨Z3430,(R Z7163 u46 46),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3730,Z7438,(R u65 Z22 65)⟩,⟨Z908,(R (R Z4811 u78 78) u91 91),Z908,Z908⟩,⟨Z1789,(R (R (R Z5757 u56 56) u106 106) u120 120),Z1789,Z1789⟩,⟨Z2665,Z6783,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z213 65),(R Z3988 u78 78),Z7588,(R u65 Z213 65)⟩,⟨Z1114,(R (R Z5032 u56 56) u120 120),Z1114,Z1114⟩,⟨Z1975,Z5986,Z1975,Z1975⟩,⟨(R u57 Z2921 57),Z6935,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4284,(R Z7788 u47 47),(R u65 Z428 65)⟩,⟨Z1308,(R (R (R Z5273 u56 56) u106 106) u120 120),Z1308,Z1308⟩,⟨Z2237,Z6314,Z2237,Z2237⟩,⟨(R u128 Z3200 128),Z7073,(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨Z705,Z4626,Z705,Z705⟩,⟨Z1544,(R (R (R Z5477 u56 56) u91 91) u120 120),Z1544,Z1544⟩,⟨Z2481,(R Z6554 u46 46),Z2481,Z2481⟩,⟨Z3498,Z7202,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3780,Z7462,(R u4 (R u1 Z39 1) 4)⟩,⟨Z956,(R Z4870 u78 78),Z956,Z956⟩,⟨(R u4 Z1833 4),(R Z5793 u124 124),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R (R Z2717 u120 120) u124 124),Z6819,(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩⟩,⟨⟨(R Z280 u78 78),(R (R Z4039 u78 78) u124 124),(R Z7656 u46 46),(R Z280 u78 78)⟩,⟨Z1136,Z5081,Z1136,Z1136⟩,⟨Z2067,Z6054,Z2067,Z2067⟩,⟨(R u57 Z2947 57),(R Z6968 u47 47),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z512,(R (R Z4332 u91 91) u106 106),(R Z7834 u47 47),Z512⟩,⟨Z1342,(R (R Z5317 u91 91) u106 106),Z1342,Z1342⟩,⟨Z2273,Z6378,Z2273,Z2273⟩,⟨Z3317,Z7096,Z3317,Z3317⟩⟩,⟨⟨Z740,(R Z4682 u124 124),Z740,Z740⟩,⟨Z1599,(R (R Z5506 u91 91) u124 124),Z1599,Z1599⟩,⟨Z2498,Z6630,Z2498,Z2498⟩,⟨Z3568,(R Z7244 u46 46),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3830,(R Z7486 u47 47),(R u4 Z145 4)⟩,⟨(R u4 Z990 4),(R (R Z4901 u78 78) u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u53 Z1874 53),(R (R Z5824 u56 56) u120 120),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2745 117),Z6846,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z335 4),Z4113,(R Z7701 u46 46),(R u4 Z335 4)⟩,⟨Z1177,(R (R Z5174 u56 56) u120 120),Z1177,Z1177⟩,⟨(R u121 Z2126 121),Z6126,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3001 57),(R Z7005 u46 46),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4508,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1403,(R Z5381 u106 106),Z1403,Z1403⟩,⟨(R u77 Z2334 77),Z6450,(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨Z3376,Z7131,Z3376,Z3376⟩⟩,⟨⟨(R Z779 u32 32),(R (R Z4720 u56 56) u120 120),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u96 Z1653 96),(R (R Z5694 u56 56) u120 120),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2581,(R Z6702 u47 47),Z2581,Z2581⟩,⟨Z3632,(R Z7280 u47 47),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3707,Z7423,(R u1 Z9 1)⟩,⟨Z885,(R (R (R Z4780 u56 56) u78 78) u120 120),Z885,Z885⟩,⟨(R Z1760 u106 106),(R (R (R Z5734 u56 56) u103 103) u120 120),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2644,(R Z6744 u46 46),Z2644,Z2644⟩⟩,⟨⟨(R u68 Z170 68),Z3880,(R Z7562 u46 46),(R u68 Z170 68)⟩,⟨(R u117 (R u93 Z1069 93) 117),(R (R Z4998 u56 56) u120 120),(R u117 (R u93 Z1069 93) 117),(R u117 (R u93 Z1069 93) 117)⟩,⟨Z1962,(R (R (R Z5870 u56 56) u120 120) u124 124),Z1962,Z1962⟩,⟨(R u53 Z2818 53),Z6895,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z384,(R Z4212 u103 103),(R Z7759 u46 46),Z384⟩,⟨(R u121 Z1270 121),(R Z5214 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2221,Z6206,Z2221,Z2221⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7042,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u93 (R u77 Z639 77) 93),(R Z4582 u106 106),(R u93 (R u77 Z639 77) 93),(R u93 (R u77 Z639 77) 93)⟩,⟨Z1520,(R (R Z5414 u56 56) u120 120),Z1520,Z1520⟩,⟨Z2446,(R Z6518 u46 46),Z2446,Z2446⟩,⟨Z3465,(R Z7168 u46 46),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3737,Z7442,(R u65 Z26 65)⟩,⟨Z915,(R (R (R Z4845 u56 56) u78 78) u120 120),Z915,Z915⟩,⟨Z1805,(R Z5767 u106 106),Z1805,Z1805⟩,⟨Z2670,(R Z6789 u46 46),Z2670,Z2670⟩⟩,⟨⟨Z228,(R (R Z4010 u78 78) u106 106),(R Z7601 u46 46),Z228⟩,⟨Z1119,(R (R Z5043 u56 56) u120 120),Z1119,Z1119⟩,⟨(R Z1999 u47 47),Z5998,(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R u121 Z2930 121),Z6941,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z447,(R (R Z4298 u56 56) u120 120),(R Z7800 u47 47),Z447⟩,⟨Z1316,(R (R Z5288 u56 56) u120 120),Z1316,Z1316⟩,⟨Z2241,Z6330,Z2241,Z2241⟩,⟨(R Z3233 u64 64),Z7077,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z722,(R (R Z4636 u56 56) u120 120),Z722,Z722⟩,⟨Z1572,(R (R (R Z5490 u56 56) u91 91) u120 120),Z1572,Z1572⟩,⟨(R u128 Z2486 128),Z6562,(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3505,Z7216,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3789,Z7469,(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z968 u91 91),(R (R (R Z4879 u56 56) u78 78) u120 120),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u4 Z1838 4),Z5800,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2724 53),Z6829,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z301,(R Z4046 u78 78),Z7667,Z301⟩,⟨Z1146,(R Z5101 u91 91),Z1146,Z1146⟩,⟨(R (R Z2079 u103 103) u120 120),Z6070,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u57 Z2951 57),(R Z6978 u46 46),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z518,(R (R (R Z4355 u56 56) u91 91) u120 120),(R (R Z7843 u46 46) u47 47),Z518⟩,⟨Z1347,(R (R Z5363 u103 103) u106 106),Z1347,Z1347⟩,⟨(R (R Z2291 u106 106) u124 124),Z6394,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3333,Z7108,Z3333,Z3333⟩⟩,⟨⟨(R u77 Z745 77),(R (R Z4695 u56 56) u120 120),(R u77 Z745 77),(R u77 Z745 77)⟩,⟨(R u128 (R u96 Z1639 96) 128),(R Z5665 u106 106),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2507,Z6646,Z2507,Z2507⟩,⟨Z3581,(R Z7254 u47 47),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3840,Z7512,(R u4 Z153 4)⟩,⟨(R u68 Z1006 68),(R (R Z4917 u56 56) u120 120),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1903 117),(R (R Z5833 u56 56) u120 120),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R u117 Z2752 117) u125 125),Z6854,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R u4 Z345 4),Z4126,(R Z7714 u46 46),(R u4 Z345 4)⟩,⟨Z1181,(R (R Z5183 u56 56) u120 120),Z1181,Z1181⟩,⟨Z2151,Z6138,Z2151,Z2151⟩,⟨(R u57 Z3011 57),Z7014,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4528 u103 103),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1419 u32 32),Z5388,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2377,Z6462,Z2377,Z2377⟩,⟨Z3385,Z7135,Z3385,Z3385⟩⟩,⟨⟨(R u96 Z790 96),(R Z4726 u124 124),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u65 Z1692 65),(R (R Z5704 u56 56) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2598,Z6720,Z2598,Z2598⟩,⟨Z3641,(R Z7288 u46 46),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3716,Z7429,(R u1 Z13 1)⟩,⟨Z891,(R Z4793 u78 78),Z891,Z891⟩,⟨(R Z1764 u106 106),(R (R (R (R Z5747 u56 56) u103 103) u120 120) u124 124),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2648,Z6752,Z2648,Z2648⟩⟩,⟨⟨(R u68 Z174 68),Z3884,(R Z7574 u46 46),(R u68 Z174 68)⟩,⟨Z1090,(R (R (R Z5008 u56 56) u103 103) u120 120),Z1090,Z1090⟩,⟨Z1967,Z5954,Z1967,Z1967⟩,⟨(R u53 Z2822 53),Z6902,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u1 Z396 1),Z4248,Z7771,(R u1 Z396 1)⟩,⟨Z1288,(R Z5221 u91 91),Z1288,Z1288⟩,⟨Z2226,(R Z6222 u47 47),Z2226,Z2226⟩,⟨Z3176,(R Z7049 u46 46),Z3176,Z3176⟩⟩,⟨⟨(R (R u77 Z647 77) u78 78),Z4600,(R (R u77 Z647 77) u78 78),(R (R u77 Z647 77) u78 78)⟩,⟨(R u96 (R u93 Z1528 93) 96),(R (R Z5455 u91 91) u103 103),(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,⟨(R Z2451 u103 103),Z6537,(R Z2451 u103 103),(R Z2451 u103 103)⟩,⟨Z3471,Z7192,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3756,Z7448,(R u65 Z30 65)⟩,⟨Z935,(R (R (R (R Z4855 u56 56) u78 78) u103 103) u120 120),Z935,Z935⟩,⟨(R Z1816 u103 103),(R (R (R Z5775 u56 56) u106 106) u120 120),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R Z2689 u56 56),Z6796,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨Z251,(R Z4026 u78 78),(R Z7619 u46 46),Z251⟩,⟨Z1125,(R (R Z5052 u56 56) u120 120),Z1125,Z1125⟩,⟨Z2030,(R Z6014 u46 46),Z2030,Z2030⟩,⟨(R u121 Z2936 121),Z6952,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z464,Z4306,Z7806,Z464⟩,⟨Z1328,(R (R Z5299 u56 56) u120 120),Z1328,Z1328⟩,⟨Z2246,Z6350,Z2246,Z2246⟩,⟨(R u128 Z3243 128),Z7084,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨(R (R Z731 u13 13) u47 47),(R (R Z4657 u56 56) u120 120),(R (R Z731 u13 13) u47 47),(R (R Z731 u13 13) u47 47)⟩,⟨(R u96 (R u93 Z1582 93) 96),(R (R (R Z5495 u56 56) u91 91) u120 120),(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,⟨(R u128 Z2490 128),(R Z6589 u47 47),(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3540,Z7222,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3797,(R Z7475 u46 46),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z976 4),(R (R Z4886 u78 78) u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1854 68),(R (R Z5807 u56 56) u120 120),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2735 53),Z6834,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z306,(R Z4064 u91 91),(R Z7678 u46 46),Z306⟩,⟨Z1161,(R Z5147 u103 103),Z1161,Z1161⟩,⟨Z2083,(R Z6086 u46 46),Z2083,Z2083⟩,⟨(R u57 Z2955 57),(R Z6988 u46 46),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4366 u91 91),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1358,(R (R Z5370 u103 103) u124 124),Z1358,Z1358⟩,⟨Z2295,Z6410,Z2295,Z2295⟩,⟨Z3352,Z7118,Z3352,Z3352⟩⟩,⟨⟨Z750,Z4708,Z750,Z750⟩,⟨(R u96 Z1643 96),(R (R Z5669 u106 106) u124 124),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6666,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3601,(R Z7262 u47 47),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3860,Z7517,(R u4 Z157 4)⟩,⟨(R u68 Z1013 68),(R Z4927 u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1917 117),(R (R Z5843 u56 56) u120 120),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2760 53),(R Z6865 u46 46),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4148 u103 103),(R Z7720 u47 47),(R u4 Z352 4)⟩,⟨(R (R Z1207 u32 32) u56 56),(R (R Z5189 u56 56) u120 120),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2160,Z6150,Z2160,Z2160⟩,⟨(R u57 Z3015 57),(R Z7019 u47 47),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z574 68),(R (R (R Z4539 u56 56) u103 103) u120 120),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R Z1444 u91 91) u124 124),Z5398,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R (R Z2397 u78 78) u106 106),(R Z6478 u46 46),(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨Z3415,Z7143,Z3415,Z3415⟩⟩,⟨⟨Z811,(R Z4744 u78 78),Z811,Z811⟩,⟨Z1706,(R (R (R (R Z5713 u56 56) u103 103) u106 106) u120 120),Z1706,Z1706⟩,⟨Z2604,Z6726,Z2604,Z2604⟩,⟨Z3649,Z7401,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3725,Z7434,(R u1 Z17 1)⟩,⟨Z899,(R Z4797 u78 78),Z899,Z899⟩,⟨Z1776,(R Z5752 u103 103),Z1776,Z1776⟩,⟨Z2660,(R Z6761 u47 47),Z2660,Z2660⟩⟩,⟨⟨(R u77 (R u65 Z206 65) 77),(R Z3976 u78 78),Z7581,(R u77 (R u65 Z206 65) 77)⟩,⟨Z1103,(R Z5020 u106 106),Z1103,Z1103⟩,⟨Z1971,Z5974,Z1971,Z1971⟩,⟨(R (R Z2857 u103 103) u120 120),(R Z6913 u46 46),(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4271 u103 103),Z7782,(R u65 Z421 65)⟩,⟨Z1300,(R (R (R Z5264 u56 56) u103 103) u120 120),Z1300,Z1300⟩,⟨Z2233,Z6302,Z2233,Z2233⟩,⟨(R (R Z3182 u46 46) u64 64),Z7069,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z669,(R Z4609 u124 124),Z669,Z669⟩,⟨(R u93 Z1535 93),(R (R Z5466 u91 91) u106 106),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2472,Z6546,Z2472,Z2472⟩,⟨Z3489,Z7196,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3762,Z7455,(R u65 Z34 65)⟩,⟨Z942,(R (R (R (R Z4864 u56 56) u78 78) u106 106) u120 120),Z942,Z942⟩,⟨(R u4 Z1825 4),(R (R (R Z5785 u56 56) u106 106) u120 120),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R (R Z2713 u120 120) u124 124),Z6812,(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩⟩,⟨⟨(R Z275 u78 78),(R (R (R Z4034 u56 56) u78 78) u120 120),Z7637,(R Z275 u78 78)⟩,⟨Z1129,Z5066,Z1129,Z1129⟩,⟨Z2052,Z6034,Z2052,Z2052⟩,⟨(R u121 Z2943 121),Z6962,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z490 u106 106),Z4312,(R Z7823 u46 46),(R Z490 u106 106)⟩,⟨Z1337,(R (R Z5308 u56 56) u120 120),Z1337,Z1337⟩,⟨Z2264,Z6362,Z2264,Z2264⟩,⟨(R u128 (R u96 Z3294 96) 128),Z7090,(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩,⟨⟨(R u77 Z735 77),Z4668,(R u77 Z735 77),(R u77 Z735 77)⟩,⟨(R u96 Z1589 96),(R Z5502 u91 91),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R u128 Z2494 128),Z6610,(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3548,(R Z7234 u46 46),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3803,(R Z7480 u47 47),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z984 4),(R (R (R Z4894 u56 56) u78 78) u120 120),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1862 68),(R (R Z5813 u56 56) u120 120),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2740 117),Z6842,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z330 u103 103),(R (R Z4106 u56 56) u120 120),Z7691,(R Z330 u103 103)⟩,⟨Z1167,Z5163,Z1167,Z1167⟩,⟨(R u57 Z2095 57),Z6110,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2981 121),(R Z6997 u46 46),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z545 u91 91),(R (R Z4498 u56 56) u120 120),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1366,(R Z5376 u106 106),Z1366,Z1366⟩,⟨(R (R Z2320 u13 13) u46 46),Z6430,(R (R Z2320 u13 13) u46 46),(R (R Z2320 u13 13) u46 46)⟩,⟨Z3359,(R Z7124 u46 46),Z3359,Z3359⟩⟩,⟨⟨Z760,(R (R Z4716 u56 56) u120 120),Z760,Z760⟩,⟨(R u96 Z1649 96),(R (R Z5683 u56 56) u120 120),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6682,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3609,(R Z7274 u46 46),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3868,Z7526,(R u68 Z162 68)⟩,⟨(R u53 Z1027 53),Z4936,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1945 u46 46),(R Z5854 u124 124),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2784 117),(R (R Z6878 u46 46) u47 47),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4174 u56 56) u120 120),(R Z7728 u46 46),(R u68 Z366 68)⟩,⟨(R u96 Z1216 96),(R Z5197 u103 103),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2198,Z6162,Z2198,Z2198⟩,⟨(R (R Z3050 u91 91) u124 124),Z7025,(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4552 u103 103),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u93 (R u77 Z1485 77) 93),Z5403,(R u93 (R u77 Z1485 77) 93),(R u93 (R u77 Z1485 77) 93)⟩,⟨Z2428,Z6494,Z2428,Z2428⟩,⟨Z3422,(R Z7154 u46 46),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z840 65),(R Z4752 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1729,(R Z5718 u103 103),Z1729,Z1729⟩,⟨Z2609,Z6733,Z2609,Z2609⟩,⟨Z3677,Z7409,Z3677,Z3677⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3691,(R Z7419 u46 46),(R u1 Z5 1)⟩,⟨Z859,(R (R (R Z4764 u56 56) u78 78) u120 120),Z859,Z859⟩,⟨Z1739,(R Z5723 u103 103),Z1739,Z1739⟩,⟨Z2634,Z6739,Z2634,Z2634⟩⟩,⟨⟨(R u68 Z167 68),Z3877,Z7555,(R u68 Z167 68)⟩,⟨(R u117 (R u93 Z1064 93) 117),(R (R (R Z4962 u56 56) u91 91) u120 120),(R u117 (R u93 Z1064 93) 117),(R u117 (R u93 Z1064 93) 117)⟩,⟨Z1957,(R (R Z5864 u56 56) u120 120),Z1957,Z1957⟩,⟨(R u117 Z2789 117),Z6890,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z377 68),Z4186,(R Z7744 u46 46),(R u68 Z377 68)⟩,⟨(R u57 Z1239 57),(R Z5210 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2216,Z6193,Z2216,Z2216⟩,⟨(R Z3075 u64 64),(R Z7034 u47 47),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u68 Z592 68),(R (R (R Z4574 u56 56) u106 106) u120 120),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1517,Z5411,Z1517,Z1517⟩,⟨Z2437,Z6510,Z2437,Z2437⟩,⟨Z3456,(R Z7164 u47 47),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3732,Z7439,(R u65 Z23 65)⟩,⟨Z911,(R (R Z4812 u78 78) u91 91),Z911,Z911⟩,⟨Z1791,(R (R Z5758 u106 106) u124 124),Z1791,Z1791⟩,⟨Z2666,Z6784,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z3990 u78 78) u91 91),(R Z7593 u46 46),(R u65 Z214 65)⟩,⟨Z1115,Z5037,Z1115,Z1115⟩,⟨Z1976,Z5989,Z1976,Z1976⟩,⟨(R u57 Z2926 57),Z6936,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),Z4288,(R (R Z7791 u46 46) u47 47),(R u77 (R u65 Z430 65) 77)⟩,⟨Z1310,(R Z5275 u106 106),Z1310,Z1310⟩,⟨Z2238,Z6318,Z2238,Z2238⟩,⟨(R Z3209 u125 125),Z7074,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨Z710,Z4628,Z710,Z710⟩,⟨Z1553,(R (R Z5478 u91 91) u124 124),Z1553,Z1553⟩,⟨(R u128 Z2483 128),(R Z6557 u47 47),(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨Z3500,(R Z7211 u46 46),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3782,Z7463,(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z964 u91 91),(R Z4871 u78 78),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1834 4),Z5796,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R (R Z2718 u120 120) u124 124),Z6823,(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩⟩,⟨⟨Z281,(R (R Z4040 u78 78) u124 124),(R Z7657 u47 47),Z281⟩,⟨Z1137,(R (R Z5084 u56 56) u120 120),Z1137,Z1137⟩,⟨Z2071,Z6058,Z2071,Z2071⟩,⟨(R u57 Z2948 57),Z6972,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z514,(R Z4346 u91 91),Z7835,Z514⟩,⟨Z1343,(R (R (R Z5323 u56 56) u91 91) u120 120),Z1343,Z1343⟩,⟨Z2275,Z6382,Z2275,Z2275⟩,⟨Z3319,Z7098,Z3319,Z3319⟩⟩,⟨⟨(R u77 Z742 77),(R Z4683 u124 124),(R u77 Z742 77),(R u77 Z742 77)⟩,⟨(R u128 (R u96 Z1636 96) 128),(R (R Z5507 u91 91) u124 124),(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨(R u128 Z2499 128),Z6634,(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3575,(R Z7245 u47 47),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3833,Z7501,(R u4 Z146 4)⟩,⟨(R u68 Z999 68),(R (R Z4902 u78 78) u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 Z1879 53),(R (R Z5828 u56 56) u120 120),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2747 117),Z6850,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z339 4),Z4115,(R Z7702 u47 47),(R u4 Z339 4)⟩,⟨Z1178,Z5176,Z1178,Z1178⟩,⟨(R Z2131 u106 106),Z6129,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z3002 57),(R Z7006 u47 47),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4516 u103 103) u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1404,Z5383,Z1404,Z1404⟩,⟨(R u77 Z2336 77),Z6453,(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨Z3378,Z7132,Z3378,Z3378⟩⟩,⟨⟨Z780,(R Z4721 u124 124),Z780,Z780⟩,⟨(R u1 Z1663 1),(R (R Z5698 u56 56) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2582,Z6716,Z2582,Z2582⟩,⟨Z3633,(R Z7283 u46 46),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3708,Z7424,(R u1 Z10 1)⟩,⟨Z887,(R Z4783 u78 78),Z887,Z887⟩,⟨Z1761,(R Z5736 u103 103),Z1761,Z1761⟩,⟨Z2645,(R Z6745 u47 47),Z2645,Z2645⟩⟩,⟨⟨(R u68 Z171 68),Z3881,Z7567,(R u68 Z171 68)⟩,⟨Z1076,Z5001,Z1076,Z1076⟩,⟨Z1963,(R (R Z5871 u56 56) u120 120),Z1963,Z1963⟩,⟨(R u53 Z2819 53),Z6896,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z387,(R (R Z4237 u56 56) u120 120),(R Z7760 u47 47),Z387⟩,⟨(R u121 Z1271 121),(R Z5215 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2222,Z6210,Z2222,Z2222⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7043,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u93 (R u77 Z641 77) 93),(R Z4586 u106 106),(R u93 (R u77 Z641 77) 93),(R u93 (R u77 Z641 77) 93)⟩,⟨(R (R Z1521 u29 29) u32 32),(R Z5416 u124 124),(R (R Z1521 u29 29) u32 32),(R (R Z1521 u29 29) u32 32)⟩,⟨(R Z2448 u103 103),(R Z6522 u47 47),(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3467,Z7189,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3738,Z7444,(R u65 Z27 65)⟩,⟨Z916,(R (R Z4846 u78 78) u124 124),Z916,Z916⟩,⟨(R Z1813 u103 103),(R Z5769 u106 106),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2674,(R Z6790 u47 47),Z2674,Z2674⟩⟩,⟨⟨Z248,(R Z4016 u78 78),(R Z7602 u47 47),Z248⟩,⟨Z1121,Z5046,Z1121,Z1121⟩,⟨(R Z2001 u47 47),Z6002,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u121 Z2932 121),(R Z6942 u46 46),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z459,(R (R Z4299 u56 56) u120 120),Z7801,Z459⟩,⟨Z1317,Z5290,Z1317,Z1317⟩,⟨Z2242,(R Z6334 u46 46),Z2242,Z2242⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7078 u46 46),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R (R Z727 u13 13) u47 47),(R Z4640 u124 124),(R (R Z727 u13 13) u47 47),(R (R Z727 u13 13) u47 47)⟩,⟨Z1573,(R Z5492 u91 91),Z1573,Z1573⟩,⟨Z2487,Z6570,Z2487,Z2487⟩,⟨Z3530,Z7217,Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z88,Z3793,(R Z7470 u46 46),Z88⟩,⟨(R Z969 u91 91),(R Z4882 u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1848 68),Z5802,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2726 53),Z6830,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z302,Z4060,Z7673,Z302⟩,⟨Z1155,(R (R Z5134 u56 56) u120 120),Z1155,Z1155⟩,⟨(R (R Z2080 u103 103) u120 120),Z6074,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u57 Z2952 57),(R Z6979 u47 47),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z523,(R (R (R Z4356 u56 56) u91 91) u120 120),(R Z7846 u47 47),Z523⟩,⟨Z1349,(R Z5364 u103 103),Z1349,Z1349⟩,⟨(R (R Z2292 u106 106) u124 124),Z6402,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3337,Z7112,Z3337,Z3337⟩⟩,⟨⟨(R u77 Z746 77),(R (R Z4696 u56 56) u120 120),(R u77 Z746 77),(R u77 Z746 77)⟩,⟨(R u96 Z1640 96),(R Z5666 u106 106),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6654,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3583,Z7259,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3854,Z7513,(R u4 Z154 4)⟩,⟨(R u68 Z1008 68),Z4919,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1905 117),(R (R Z5834 u56 56) u120 120),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2753,(R Z6859 u46 46),Z2753,Z2753⟩⟩,⟨⟨(R u4 Z346 4),Z4127,(R Z7715 u47 47),(R u4 Z346 4)⟩,⟨Z1182,Z5186,Z1182,Z1182⟩,⟨(R Z2157 u46 46),Z6142,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z3012 57),Z7016,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4532 u103 103),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1420 u32 32),Z5391,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2382,Z6469,Z2382,Z2382⟩,⟨Z3390,Z7139,Z3390,Z3390⟩⟩,⟨⟨(R u96 Z792 96),(R Z4728 u124 124),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨(R u65 Z1694 65),(R (R Z5708 u103 103) u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2599,Z6722,Z2599,Z2599⟩,⟨Z3642,(R Z7290 u47 47),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3718,(R Z7430 u46 46),(R u1 Z14 1)⟩,⟨Z894,(R Z4794 u78 78),Z894,Z894⟩,⟨Z1765,(R (R (R Z5748 u56 56) u103 103) u120 120),Z1765,Z1765⟩,⟨Z2649,Z6755,Z2649,Z2649⟩⟩,⟨⟨Z175,Z3885,(R Z7575 u47 47),Z175⟩,⟨Z1093,(R Z5014 u106 106),Z1093,Z1093⟩,⟨Z1968,Z5958,Z1968,Z1968⟩,⟨(R u117 Z2843 117),Z6904,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u1 Z401 1),Z4250,(R Z7773 u47 47),(R u1 Z401 1)⟩,⟨Z1291,(R Z5248 u106 106),Z1291,Z1291⟩,⟨Z2228,Z6226,Z2228,Z2228⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7050 u47 47),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z663,Z4604,Z663,Z663⟩,⟨(R u96 (R u93 Z1530 93) 96),(R (R Z5456 u91 91) u103 103),(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,⟨(R Z2452 u103 103),Z6538,(R Z2452 u103 103),(R Z2452 u103 103)⟩,⟨Z3472,Z7193,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3758,(R Z7449 u46 46),(R u65 Z31 65)⟩,⟨Z938,(R (R Z4857 u78 78) u103 103),Z938,Z938⟩,⟨(R Z1817 u103 103),(R (R (R Z5779 u56 56) u106 106) u120 120),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2690,Z6800,Z2690,Z2690⟩⟩,⟨⟨Z254,(R Z4028 u78 78),(R Z7623 u46 46),Z254⟩,⟨Z1126,(R (R Z5053 u56 56) u120 120),Z1126,Z1126⟩,⟨Z2032,(R Z6018 u47 47),Z2032,Z2032⟩,⟨(R u121 Z2937 121),Z6953,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z466,Z4308,Z7810,Z466⟩,⟨Z1330,Z5302,Z1330,Z1330⟩,⟨Z2248,Z6354,Z2248,Z2248⟩,⟨(R u128 Z3245 128),Z7085,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R u77 Z732 77),(R (R Z4658 u56 56) u120 120),(R u77 Z732 77),(R u77 Z732 77)⟩,⟨(R u96 (R u93 Z1583 93) 96),(R Z5498 u91 91),(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,⟨Z2491,Z6594,Z2491,Z2491⟩,⟨Z3545,(R Z7223 u46 46),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3799,(R Z7476 u47 47),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z978 4),(R Z4887 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1857 68),(R Z5808 u124 124),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2736 53),(R Z6835 u46 46),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z315,Z4076,(R (R Z7682 u46 46) u47 47),Z315⟩,⟨Z1162,(R (R (R Z5153 u56 56) u106 106) u120 120),Z1162,Z1162⟩,⟨(R u57 Z2086 57),(R Z6090 u47 47),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2956 57),(R Z6989 u47 47),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z541,(R Z4368 u91 91),Z541,Z541⟩,⟨Z1363,(R Z5372 u103 103),Z1363,Z1363⟩,⟨(R (R Z2316 u46 46) u47 47),Z6418,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3353,Z7120,Z3353,Z3353⟩⟩,⟨⟨Z756,(R (R (R Z4710 u56 56) u120 120) u124 124),Z756,Z756⟩,⟨(R u128 (R u96 Z1645 96) 128),Z5673,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6673 u46 46),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3602,Z7266,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3861,(R Z7518 u46 46),(R u4 Z158 4)⟩,⟨(R u68 Z1015 68),Z4930,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1924,(R (R (R Z5847 u56 56) u120 120) u124 124),Z1924,Z1924⟩,⟨(R u53 Z2761 53),Z6869,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4150 u106 106),(R Z7723 u46 46),(R u4 Z353 4)⟩,⟨(R (R Z1208 u32 32) u56 56),(R Z5191 u124 124),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨(R Z2161 u46 46),(R Z6153 u46 46),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z3036 121),Z7020,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z577 68),(R (R (R Z4540 u56 56) u103 103) u120 120),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u93 (R u77 Z1476 77) 93),(R (R Z5399 u56 56) u120 120),(R u93 (R u77 Z1476 77) 93),(R u93 (R u77 Z1476 77) 93)⟩,⟨(R Z2398 u78 78),(R Z6482 u47 47),(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨Z3417,Z7147,Z3417,Z3417⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4747 u56 56) u78 78) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1712,(R (R (R Z5714 u103 103) u106 106) u124 124),Z1712,Z1712⟩,⟨Z2606,(R Z6727 u46 46),Z2606,Z2606⟩,⟨Z3651,Z7405,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3726,Z7435,(R u1 Z18 1)⟩,⟨Z901,(R (R Z4804 u78 78) u91 91),Z901,Z901⟩,⟨Z1782,(R Z5754 u106 106),Z1782,Z1782⟩,⟨Z2661,Z6762,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z207 65),(R Z3978 u78 78),Z7582,(R u65 Z207 65)⟩,⟨Z1105,Z5022,Z1105,Z1105⟩,⟨Z1972,Z5978,Z1972,Z1972⟩,⟨(R u57 Z2914 57),(R Z6914 u47 47),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4272 u103 103),(R Z7783 u46 46),(R u65 Z422 65)⟩,⟨Z1302,(R Z5266 u103 103),Z1302,Z1302⟩,⟨Z2234,Z6306,Z2234,Z2234⟩,⟨(R Z3183 u46 46),Z7070,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R (R Z674 u13 13) u46 46),(R Z4612 u124 124),(R (R Z674 u13 13) u46 46),(R (R Z674 u13 13) u46 46)⟩,⟨(R u96 Z1537 96),(R (R (R (R Z5469 u56 56) u91 91) u106 106) u120 120),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6549,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3491,Z7197,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3763,(R Z7457 u46 46),(R u4 (R u1 Z36 1) 4)⟩,⟨Z944,(R (R (R Z4865 u78 78) u106 106) u124 124),Z944,Z944⟩,⟨(R u4 Z1827 4),(R (R Z5787 u106 106) u124 124),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R (R Z2714 u120 120) u124 124),Z6813,(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩⟩,⟨⟨(R Z276 u78 78),(R (R (R Z4035 u56 56) u78 78) u120 120),Z7641,(R Z276 u78 78)⟩,⟨Z1130,(R (R Z5069 u56 56) u120 120),Z1130,Z1130⟩,⟨(R Z2053 u56 56),Z6042,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2944 121),Z6963,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4322 u91 91),(R Z7824 u47 47),(R (R Z491 u78 78) u106 106)⟩,⟨Z1338,(R (R Z5309 u56 56) u120 120),Z1338,Z1338⟩,⟨Z2266,Z6366,Z2266,Z2266⟩,⟨(R u128 (R u96 Z3300 96) 128),(R Z7091 u46 46),(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩,⟨⟨Z736,Z4676,Z736,Z736⟩,⟨(R u93 Z1593 93),(R (R (R (R Z5503 u56 56) u91 91) u120 120) u124 124),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2495,(R Z6614 u46 46),Z2495,Z2495⟩,⟨Z3550,(R Z7235 u47 47),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3806,Z7481,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z986 4),(R (R (R (R Z4898 u56 56) u78 78) u120 120) u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1863 68),(R Z5815 u124 124),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2741 117),Z6843,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z332 u103 103),(R (R Z4107 u56 56) u120 120),(R Z7693 u46 46),(R Z332 u103 103)⟩,⟨Z1172,Z5164,Z1172,Z1172⟩,⟨(R u121 Z2121 121),Z6114,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z6998 u47 47),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨Z546,(R (R Z4499 u56 56) u120 120),Z546,Z546⟩,⟨Z1367,(R (R (R Z5378 u56 56) u106 106) u120 120),Z1367,Z1367⟩,⟨(R u77 Z2325 77),(R Z6434 u46 46),(R u77 Z2325 77),(R u77 Z2325 77)⟩,⟨Z3372,(R Z7125 u47 47),Z3372,Z3372⟩⟩,⟨⟨Z762,(R (R Z4717 u56 56) u120 120),Z762,Z762⟩,⟨(R u128 (R u96 Z1650 96) 128),Z5687,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2560,(R (R Z6689 u46 46) u47 47),Z2560,Z2560⟩,⟨Z3610,(R Z7275 u47 47),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3873,(R Z7527 u46 46),(R u68 Z163 68)⟩,⟨(R u117 Z1053 117),(R (R Z4948 u56 56) u120 120),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1949 u46 46),(R (R (R Z5857 u56 56) u120 120) u124 124),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2785 117),(R Z6879 u46 46),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4175 u56 56) u120 120),(R Z7730 u47 47),(R u68 Z367 68)⟩,⟨(R u96 Z1219 96),Z5200,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R Z2210 u47 47),Z6174,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3067,(R Z7027 u46 46),Z3067,Z3067⟩⟩,⟨⟨(R u68 Z586 68),(R Z4560 u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u93 (R u77 Z1487 77) 93),(R (R Z5404 u56 56) u120 120),(R u93 (R u77 Z1487 77) 93),(R u93 (R u77 Z1487 77) 93)⟩,⟨Z2430,Z6498,Z2430,Z2430⟩,⟨Z3424,(R Z7159 u46 46),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4753 u78 78) u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1734,(R Z5719 u103 103),Z1734,Z1734⟩,⟨Z2610,Z6734,Z2610,Z2610⟩,⟨Z3683,Z7412,Z3683,Z3683⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3692,(R Z7420 u47 47),(R u1 Z6 1)⟩,⟨Z864,(R (R Z4765 u78 78) u124 124),Z864,Z864⟩,⟨Z1741,(R Z5724 u103 103),Z1741,Z1741⟩,⟨Z2635,Z6740,Z2635,Z2635⟩⟩,⟨⟨(R u68 Z168 68),Z3878,Z7559,(R u68 Z168 68)⟩,⟨(R u117 Z1065 117),(R (R Z4963 u91 91) u124 124),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1959,(R (R Z5865 u56 56) u120 120),Z1959,Z1959⟩,⟨Z2806,Z6891,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z378 68),(R Z4193 u91 91),(R Z7755 u46 46),(R u68 Z378 68)⟩,⟨(R u57 Z1251 57),(R (R Z5211 u91 91) u103 103),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2219,Z6194,Z2219,Z2219⟩,⟨Z3076,Z7038,Z3076,Z3076⟩⟩,⟨⟨Z595,(R (R (R Z4576 u56 56) u106 106) u120 120),Z595,Z595⟩,⟨Z1518,(R (R (R Z5412 u56 56) u120 120) u124 124),Z1518,Z1518⟩,⟨Z2439,Z6514,Z2439,Z2439⟩,⟨Z3460,Z7165,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3733,(R Z7440 u46 46),(R u65 Z24 65)⟩,⟨Z913,(R Z4843 u78 78),Z913,Z913⟩,⟨Z1793,(R (R (R Z5764 u56 56) u106 106) u120 120),Z1793,Z1793⟩,⟨Z2668,Z6786,Z2668,Z2668⟩⟩,⟨⟨(R u77 (R u65 Z218 65) 77),(R Z4004 u78 78),Z7595,(R u77 (R u65 Z218 65) 77)⟩,⟨Z1116,(R (R Z5038 u56 56) u120 120),Z1116,Z1116⟩,⟨Z1984,Z5990,Z1984,Z1984⟩,⟨(R u57 Z2928 57),Z6939,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),Z4290,Z7797,(R u77 (R u65 Z431 65) 77)⟩,⟨Z1311,(R Z5276 u106 106),Z1311,Z1311⟩,⟨Z2239,Z6322,Z2239,Z2239⟩,⟨Z3211,Z7075,Z3211,Z3211⟩⟩,⟨⟨Z711,(R (R Z4634 u56 56) u120 120),Z711,Z711⟩,⟨Z1570,(R (R (R Z5484 u56 56) u91 91) u120 120),Z1570,Z1570⟩,⟨Z2484,(R Z6558 u47 47),Z2484,Z2484⟩,⟨Z3501,(R Z7212 u47 47),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3784,(R Z7464 u46 46),(R u68 (R u65 Z63 65) 68)⟩,⟨Z966,(R (R (R Z4872 u56 56) u78 78) u120 120),Z966,Z966⟩,⟨(R u4 Z1836 4),Z5797,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2721 53),(R Z6825 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z289,(R Z4042 u78 78),Z7661,Z289⟩,⟨Z1139,Z5087,Z1139,Z1139⟩,⟨(R (R Z2077 u103 103) u120 120),Z6061,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u57 Z2949 57),Z6975,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z515,(R (R (R Z4353 u56 56) u91 91) u120 120),(R (R Z7837 u46 46) u47 47),Z515⟩,⟨Z1344,(R Z5353 u106 106),Z1344,Z1344⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z6386 u46 46),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3321,(R Z7103 u46 46),Z3321,Z3321⟩⟩,⟨⟨(R u77 Z743 77),(R (R Z4693 u56 56) u120 120),(R u77 Z743 77),(R u77 Z743 77)⟩,⟨(R u96 Z1637 96),(R Z5508 u91 91),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u128 Z2500 128),(R Z6638 u46 46),(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3577,Z7248,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3835,Z7506,(R u4 Z147 4)⟩,⟨(R u68 Z1002 68),(R Z4903 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u53 Z1885 53),(R Z5829 u124 124),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2748 117),(R Z6852 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4116,Z7707,(R u4 Z340 4)⟩,⟨Z1179,(R (R Z5179 u56 56) u120 120),Z1179,Z1179⟩,⟨Z2140,Z6130,Z2140,Z2140⟩,⟨(R u57 Z3003 57),Z7009,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4520 u103 103),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1415 u32 32),(R (R Z5386 u56 56) u120 120),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2342 u125 125),Z6454,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3382,(R Z7133 u46 46),Z3382,Z3382⟩⟩,⟨⟨(R Z783 u32 32),(R Z4722 u124 124),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u1 Z1666 1),(R (R (R Z5702 u56 56) u120 120) u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2585,Z6718,Z2585,Z2585⟩,⟨Z3635,(R Z7284 u47 47),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3710,Z7426,(R u1 Z11 1)⟩,⟨Z888,(R (R Z4784 u78 78) u91 91),Z888,Z888⟩,⟨(R Z1762 u106 106),(R (R (R Z5739 u56 56) u103 103) u120 120),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2646,Z6746,Z2646,Z2646⟩⟩,⟨⟨(R u68 Z172 68),Z3882,Z7568,(R u68 Z172 68)⟩,⟨Z1087,(R Z5003 u103 103),Z1087,Z1087⟩,⟨Z1965,Z5895,Z1965,Z1965⟩,⟨(R u53 Z2820 53),(R Z6897 u46 46),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4238 u56 56) u120 120),(R (R Z7763 u46 46) u47 47),(R u1 Z389 1)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R (R Z5218 u56 56) u91 91) u120 120),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2224,Z6214,Z2224,Z2224⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7047,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u93 (R u77 Z644 77) 93),(R Z4588 u106 106),(R u93 (R u77 Z644 77) 93),(R u93 (R u77 Z644 77) 93)⟩,⟨(R Z1526 u32 32),(R (R Z5444 u91 91) u106 106),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R Z2449 u103 103),Z6526,(R Z2449 u103 103),(R Z2449 u103 103)⟩,⟨Z3469,Z7190,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3739,Z7446,(R u65 Z28 65)⟩,⟨Z917,(R (R Z4850 u78 78) u103 103),Z917,Z917⟩,⟨(R Z1814 u103 103),(R (R (R Z5770 u56 56) u106 106) u120 120),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2680,Z6791,Z2680,Z2680⟩⟩,⟨⟨Z249,(R Z4023 u78 78),(R Z7615 u47 47),Z249⟩,⟨Z1123,(R (R Z5047 u56 56) u120 120),Z1123,Z1123⟩,⟨(R Z2002 u47 47),Z6006,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u121 Z2933 121),(R Z6943 u47 47),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z461,(R (R Z4300 u56 56) u120 120),Z7803,Z461⟩,⟨Z1322,(R (R Z5294 u56 56) u120 120),Z1322,Z1322⟩,⟨Z2243,(R Z6338 u47 47),Z2243,Z2243⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7079 u47 47),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R (R Z728 u13 13) u47 47),Z4648,(R (R Z728 u13 13) u47 47),(R (R Z728 u13 13) u47 47)⟩,⟨(R (R Z1574 u29 29) u32 32),(R Z5493 u91 91),(R (R Z1574 u29 29) u32 32),(R (R Z1574 u29 29) u32 32)⟩,⟨(R u128 Z2488 128),Z6578,(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3531,Z7219,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3794,(R Z7471 u47 47),(R u4 (R u1 Z89 1) 4)⟩,⟨Z970,(R Z4884 u78 78),Z970,Z970⟩,⟨(R u68 Z1851 68),(R (R Z5803 u56 56) u120 120),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2728 53),Z6831,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z303,(R Z4061 u91 91),(R Z7674 u46 46),Z303⟩,⟨Z1156,(R Z5139 u103 103),Z1156,Z1156⟩,⟨(R (R Z2081 u103 103) u120 120),Z6078,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u57 Z2953 57),Z6985,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z526,(R Z4362 u91 91),(R (R Z7849 u46 46) u47 47),Z526⟩,⟨Z1352,(R Z5366 u103 103),Z1352,Z1352⟩,⟨(R Z2293 u124 124),Z6406,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3341,(R Z7114 u46 46),Z3341,Z3341⟩⟩,⟨⟨(R u77 Z747 77),Z4704,(R u77 Z747 77),(R u77 Z747 77)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z5667 u106 106),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6658 u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3585,Z7260,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3858,Z7514,(R u4 Z155 4)⟩,⟨(R u68 Z1010 68),Z4920,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1907 117),Z5837,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2758 53),Z6863,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4130 u91 91),Z7718,(R u4 Z347 4)⟩,⟨(R Z1203 u32 32),(R (R (R Z5187 u56 56) u120 120) u124 124),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2158 u46 46),Z6145,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u57 Z3013 57),Z7017,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z564 4),(R (R (R Z4537 u56 56) u103 103) u120 120),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 Z1431 96),(R (R Z5393 u56 56) u120 120),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2388,Z6470,Z2388,Z2388⟩,⟨Z3412,(R Z7141 u46 46),Z3412,Z3412⟩⟩,⟨⟨(R u96 Z794 96),Z4730,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R u65 Z1698 65),(R (R Z5709 u103 103) u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2601,Z6724,Z2601,Z2601⟩,⟨Z3644,Z7399,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3719,(R Z7431 u47 47),(R u1 Z15 1)⟩,⟨Z895,(R (R (R Z4795 u56 56) u78 78) u120 120),Z895,Z895⟩,⟨Z1770,(R (R (R Z5749 u56 56) u103 103) u120 120),Z1770,Z1770⟩,⟨Z2656,Z6759,Z2656,Z2656⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z3959 u56 56) u120 120),Z7576,(R u1 Z176 1)⟩,⟨Z1098,(R (R (R Z5017 u56 56) u106 106) u120 120),Z1098,Z1098⟩,⟨Z1969,Z5962,Z1969,Z1969⟩,⟨(R u117 Z2845 117),Z6908,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4252,(R Z7778 u46 46),(R u65 Z415 65)⟩,⟨Z1294,(R (R Z5254 u56 56) u120 120),Z1294,Z1294⟩,⟨Z2230,Z6294,Z2230,Z2230⟩,⟨(R Z3180 u64 64),Z7051,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z664,(R (R Z4606 u56 56) u120 120),Z664,Z664⟩,⟨(R u93 Z1531 93),(R (R (R (R Z5460 u56 56) u91 91) u103 103) u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2453 u103 103),Z6541,(R Z2453 u103 103),(R Z2453 u103 103)⟩,⟨Z3473,Z7194,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3759,(R Z7450 u47 47),(R u65 Z32 65)⟩,⟨Z940,(R (R Z4859 u78 78) u106 106),Z940,Z940⟩,⟨Z1818,(R (R (R (R Z5783 u56 56) u106 106) u120 120) u124 124),Z1818,Z1818⟩,⟨(R Z2691 u56 56),Z6807,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨Z264,(R Z4032 u78 78),(R (R Z7627 u46 46) u47 47),Z264⟩,⟨Z1127,(R Z5055 u124 124),Z1127,Z1127⟩,⟨Z2034,Z6022,Z2034,Z2034⟩,⟨(R u121 Z2938 121),Z6960,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z487 u78 78),Z4310,(R (R Z7812 u46 46) u47 47),(R Z487 u78 78)⟩,⟨Z1335,(R (R Z5303 u56 56) u120 120),Z1335,Z1335⟩,⟨Z2254,Z6358,Z2254,Z2254⟩,⟨(R u128 Z3247 128),Z7087,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨(R u77 Z733 77),(R (R Z4659 u56 56) u120 120),(R u77 Z733 77),(R u77 Z733 77)⟩,⟨(R u96 Z1587 96),(R (R (R Z5499 u56 56) u91 91) u120 120),(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨(R u128 Z2492 128),Z6602,(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨Z3546,(R Z7224 u47 47),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3800,Z7477,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z980 4),(R (R (R Z4890 u56 56) u78 78) u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1859 68),(R (R (R Z5811 u56 56) u120 120) u124 124),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2737 117),(R Z6836 u47 47),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z328,(R Z4080 u103 103),Z7688,Z328⟩,⟨Z1163,Z5158,Z1163,Z1163⟩,⟨(R u57 Z2089 57),Z6094,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2977 121),Z6992,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4472 u103 103),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1364,(R Z5374 u106 106),Z1364,Z1364⟩,⟨(R (R (R Z2318 u13 13) u46 46) u47 47),Z6422,(R (R (R Z2318 u13 13) u46 46) u47 47),(R (R (R Z2318 u13 13) u46 46) u47 47)⟩,⟨Z3355,Z7122,Z3355,Z3355⟩⟩,⟨⟨Z758,(R (R (R Z4712 u56 56) u120 120) u124 124),Z758,Z758⟩,⟨(R u128 (R u96 Z1647 96) 128),Z5675,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6674 u46 46),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3603,Z7267,Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3863,Z7520,(R u68 Z160 68)⟩,⟨(R u68 Z1016 68),(R (R Z4933 u56 56) u120 120),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1928,(R (R Z5848 u56 56) u120 120),Z1928,Z1928⟩,⟨(R u53 Z2762 53),(R Z6870 u46 46),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z361 68),Z4158,(R Z7724 u47 47),(R u68 Z361 68)⟩,⟨(R u96 Z1210 96),(R Z5193 u91 91),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R Z2162 u46 46),(R Z6154 u46 46),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z3037 121),(R Z7023 u46 46),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4544 u103 103) u124 124),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u93 (R u77 Z1479 77) 93),(R Z5400 u124 124),(R u93 (R u77 Z1479 77) 93),(R u93 (R u77 Z1479 77) 93)⟩,⟨(R (R Z2399 u78 78) u106 106),Z6486,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨Z3418,(R Z7149 u47 47),Z3418,Z3418⟩⟩,⟨⟨(R u1 Z817 1),(R Z4749 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1723,(R (R Z5715 u103 103) u106 106),Z1723,Z1723⟩,⟨Z2607,(R Z6728 u47 47),Z2607,Z2607⟩,⟨Z3674,(R Z7407 u46 46),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3727,Z7436,(R u65 Z20 65)⟩,⟨Z903,(R (R (R (R Z4809 u56 56) u78 78) u91 91) u120 120),Z903,Z903⟩,⟨Z1787,(R Z5755 u106 106),Z1787,Z1787⟩,⟨Z2662,Z6781,Z2662,Z2662⟩⟩,⟨⟨(R u65 Z208 65),(R Z3986 u78 78),(R Z7584 u46 46),(R u65 Z208 65)⟩,⟨Z1108,(R (R Z5025 u56 56) u120 120),Z1108,Z1108⟩,⟨Z1973,Z5982,Z1973,Z1973⟩,⟨(R u57 Z2916 57),Z6933,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),(R Z4274 u106 106),(R Z7784 u47 47),(R u77 (R u65 Z424 65) 77)⟩,⟨Z1305,(R Z5267 u103 103),Z1305,Z1305⟩,⟨Z2235,Z6309,Z2235,Z2235⟩,⟨(R u128 Z3196 128),Z7071,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨(R (R Z676 u13 13) u46 46),Z4616,(R (R Z676 u13 13) u46 46),(R (R Z676 u13 13) u46 46)⟩,⟨(R u96 Z1539 96),(R (R (R Z5470 u91 91) u106 106) u124 124),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6550,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3493,(R Z7198 u46 46),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3775,(R Z7458 u47 47),(R u4 (R u1 Z37 1) 4)⟩,⟨Z947,(R (R Z4866 u78 78) u106 106),Z947,Z947⟩,⟨(R u4 Z1828 4),Z5789,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2715 u120 120),(R Z6814 u46 46),(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨Z277,(R (R (R Z4036 u56 56) u78 78) u120 120),Z7643,Z277⟩,⟨Z1134,Z5072,Z1134,Z1134⟩,⟨(R Z2055 u56 56),Z6046,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R u121 Z2945 121) u125 125),Z6964,(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z4328 u91 91) u103 103),(R (R Z7827 u46 46) u47 47),(R (R Z492 u78 78) u106 106)⟩,⟨Z1339,(R Z5311 u124 124),Z1339,Z1339⟩,⟨Z2267,Z6370,Z2267,Z2267⟩,⟨(R u128 (R u96 Z3306 96) 128),Z7093,(R u128 (R u96 Z3306 96) 128),(R u128 (R u96 Z3306 96) 128)⟩⟩,⟨⟨Z737,(R (R Z4678 u56 56) u120 120),Z737,Z737⟩,⟨(R u93 Z1594 93),(R (R (R Z5504 u56 56) u91 91) u120 120),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u128 Z2496 128),(R Z6618 u47 47),(R u128 Z2496 128),(R u128 Z2496 128)⟩,⟨Z3564,Z7238,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3808,(R (R Z7483 u46 46) u47 47),(R u4 Z143 4)⟩,⟨(R u4 Z987 4),(R (R (R Z4899 u56 56) u78 78) u120 120),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1864 68),(R (R Z5819 u56 56) u120 120),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2742 117),(R Z6844 u46 46),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z333 u103 103),(R (R Z4108 u56 56) u120 120),(R Z7694 u47 47),(R Z333 u103 103)⟩,⟨Z1174,Z5165,Z1174,Z1174⟩,⟨(R u121 Z2123 121),Z6118,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2999,Z7001,Z2999,Z2999⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4500 u56 56) u120 120),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1394,(R (R Z5379 u106 106) u124 124),Z1394,Z1394⟩,⟨(R u77 Z2328 77),(R Z6438 u47 47),(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨Z3373,Z7126,Z3373,Z3373⟩⟩,⟨⟨Z765,(R (R Z4718 u56 56) u120 120),Z765,Z765⟩,⟨(R u128 (R u96 Z1651 96) 128),(R (R Z5689 u56 56) u120 120),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2576,(R (R Z6690 u46 46) u47 47),Z2576,Z2576⟩,⟨Z3613,Z7278,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3874,Z7533,(R u68 Z164 68)⟩,⟨(R u117 Z1056 117),Z4950,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1952,(R (R Z5858 u56 56) u120 120),Z1952,Z1952⟩,⟨(R u117 Z2786 117),Z6886,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4177 u124 124),Z7735,(R u68 Z371 68)⟩,⟨(R u96 Z1222 96),(R (R Z5204 u56 56) u120 120),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R Z2212 u47 47),Z6178,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3072,(R Z7028 u47 47),Z3072,Z3072⟩⟩,⟨⟨(R u68 Z587 68),(R Z4564 u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u93 (R u77 Z1490 77) 93),(R Z5405 u124 124),(R u93 (R u77 Z1490 77) 93),(R u93 (R u77 Z1490 77) 93)⟩,⟨Z2431,Z6501,Z2431,Z2431⟩,⟨Z3425,(R Z7160 u47 47),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z845 65),(R Z4759 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1735,(R Z5720 u103 103),Z1735,Z1735⟩,⟨Z2611,Z6736,Z2611,Z2611⟩,⟨Z3684,Z7413,Z3684,Z3684⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3696,Z7421,(R u1 Z8 1)⟩,⟨Z882,(R Z4767 u78 78),Z882,Z882⟩,⟨Z1744,(R (R (R Z5728 u56 56) u103 103) u120 120),Z1744,Z1744⟩,⟨Z2639,Z6742,Z2639,Z2639⟩⟩,⟨⟨(R u68 Z169 68),Z3879,(R (R Z7561 u46 46) u47 47),(R u68 Z169 68)⟩,⟨(R u117 (R u93 Z1067 93) 117),(R Z4965 u91 91),(R u117 (R u93 Z1067 93) 117),(R u117 (R u93 Z1067 93) 117)⟩,⟨Z1961,(R (R (R Z5869 u56 56) u120 120) u124 124),Z1961,Z1961⟩,⟨(R u53 Z2817 53),Z6892,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4196 u91 91),(R Z7756 u47 47),(R u68 Z379 68)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R (R Z5212 u91 91) u106 106),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2220,Z6202,Z2220,Z2220⟩,⟨(R Z3078 u64 64),Z7041,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u93 (R u77 Z637 77) 93),(R (R Z4578 u106 106) u124 124),(R u93 (R u77 Z637 77) 93),(R u93 (R u77 Z637 77) 93)⟩,⟨Z1519,(R (R Z5413 u56 56) u120 120),Z1519,Z1519⟩,⟨Z2443,(R Z6517 u46 46),Z2443,Z2443⟩,⟨Z3463,(R (R Z7167 u46 46) u47 47),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3735,(R Z7441 u47 47),(R u65 Z25 65)⟩,⟨Z914,(R Z4844 u78 78),Z914,Z914⟩,⟨Z1799,(R (R Z5765 u106 106) u124 124),Z1799,Z1799⟩,⟨Z2669,Z6787,Z2669,Z2669⟩⟩,⟨⟨(R u77 (R u65 Z219 65) 77),(R (R Z4008 u78 78) u103 103),Z7599,(R u77 (R u65 Z219 65) 77)⟩,⟨Z1118,Z5040,Z1118,Z1118⟩,⟨(R Z1998 u47 47),Z5993,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u57 Z2929 57),Z6940,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z440,Z4291,Z7798,Z440⟩,⟨Z1312,(R (R Z5281 u56 56) u120 120),Z1312,Z1312⟩,⟨Z2240,Z6326,Z2240,Z2240⟩,⟨(R (R Z3232 u47 47) u64 64),Z7076,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z713,(R (R Z4635 u56 56) u120 120),Z713,Z713⟩,⟨Z1571,(R Z5487 u91 91),Z1571,Z1571⟩,⟨Z2485,Z6561,Z2485,Z2485⟩,⟨Z3503,Z7215,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3787,Z7468,(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z967 u91 91),(R Z4874 u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1837 4),(R (R Z5798 u56 56) u120 120),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2722 53),(R Z6826 u47 47),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z290,(R Z4044 u78 78),Z7665,Z290⟩,⟨Z1143,(R (R (R Z5098 u56 56) u91 91) u120 120),Z1143,Z1143⟩,⟨(R Z2078 u103 103),Z6062,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u57 Z2950 57),Z6976,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z517,(R (R (R Z4354 u56 56) u91 91) u120 120),(R Z7838 u46 46),Z517⟩,⟨Z1346,(R (R Z5359 u56 56) u120 120),Z1346,Z1346⟩,⟨(R Z2290 u106 106),(R Z6390 u47 47),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3331,Z7107,Z3331,Z3331⟩⟩,⟨⟨(R u77 Z744 77),(R (R Z4694 u56 56) u120 120),(R u77 Z744 77),(R u77 Z744 77)⟩,⟨(R u96 Z1638 96),(R (R (R Z5659 u56 56) u103 103) u120 120),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2502,(R Z6642 u47 47),Z2502,Z2502⟩,⟨Z3579,(R Z7253 u46 46),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3837,Z7510,(R u4 Z152 4)⟩,⟨(R u68 Z1004 68),Z4905,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u53 Z1888 53),(R (R (R Z5832 u56 56) u120 120) u124 124),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2751 117),(R Z6853 u47 47),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4120,(R Z7708 u46 46),(R u4 Z341 4)⟩,⟨Z1180,Z5182,Z1180,Z1180⟩,⟨Z2145,Z6134,Z2145,Z2145⟩,⟨(R u57 Z3010 57),(R Z7013 u47 47),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4523 u103 103),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1418,(R Z5387 u124 124),Z1418,Z1418⟩,⟨Z2376,Z6458,Z2376,Z2376⟩,⟨Z3384,(R Z7134 u47 47),Z3384,Z3384⟩⟩,⟨⟨(R Z784 u32 32),(R Z4724 u124 124),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u65 Z1689 65),(R (R Z5703 u56 56) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2597,Z6719,Z2597,Z2597⟩,⟨Z3639,(R (R Z7287 u46 46) u47 47),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3713,Z7428,(R u1 Z12 1)⟩,⟨Z890,(R Z4792 u78 78),Z890,Z890⟩,⟨(R Z1763 u106 106),(R (R (R Z5743 u56 56) u103 103) u120 120),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2647,Z6751,Z2647,Z2647⟩⟩,⟨⟨(R u68 Z173 68),Z3883,Z7572,(R u68 Z173 68)⟩,⟨Z1088,(R Z5005 u103 103),Z1088,Z1088⟩,⟨Z1966,Z5923,Z1966,Z1966⟩,⟨(R u53 Z2821 53),(R Z6898 u47 47),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4240 u56 56) u120 120),(R Z7764 u46 46),(R u1 Z395 1)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5220 u91 91),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2225,(R Z6218 u46 46),Z2225,Z2225⟩,⟨Z3158,Z7048,Z3158,Z3158⟩⟩,⟨⟨(R u93 (R u77 Z645 77) 93),Z4596,(R u93 (R u77 Z645 77) 93),(R u93 (R u77 Z645 77) 93)⟩,⟨(R u96 (R u93 Z1527 93) 96),(R (R (R Z5450 u56 56) u91 91) u120 120),(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨Z2450,Z6533,Z2450,Z2450⟩,⟨Z3470,Z7191,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3741,Z7447,(R u65 Z29 65)⟩,⟨Z922,(R (R Z4853 u78 78) u103 103),Z922,Z922⟩,⟨Z1815,(R Z5773 u106 106),Z1815,Z1815⟩,⟨Z2681,Z6795,Z2681,Z2681⟩⟩,⟨⟨Z250,(R Z4024 u78 78),Z7618,Z250⟩,⟨Z1124,(R (R (R Z5051 u56 56) u120 120) u124 124),Z1124,Z1124⟩,⟨(R Z2003 u47 47),Z6010,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u121 Z2934 121),Z6944,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z462,(R Z4302 u124 124),(R Z7805 u47 47),Z462⟩,⟨Z1325,Z5296,Z1325,Z1325⟩,⟨Z2245,Z6342,Z2245,Z2245⟩,⟨(R Z3237 u47 47),Z7080,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R (R Z729 u13 13) u47 47),Z4656,(R (R Z729 u13 13) u47 47),(R (R Z729 u13 13) u47 47)⟩,⟨(R u96 (R u93 Z1581 93) 96),(R Z5494 u91 91),(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨Z2489,Z6581,Z2489,Z2489⟩,⟨Z3534,Z7221,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3795,Z7474,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z973 4),(R (R (R Z4885 u56 56) u78 78) u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1853 68),(R Z5804 u124 124),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2731 53),Z6833,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z304,(R Z4063 u91 91),Z7676,Z304⟩,⟨Z1160,(R (R Z5145 u103 103) u124 124),Z1160,Z1160⟩,⟨(R Z2082 u120 120),Z6082,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z2954 57),Z6986,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z532,(R Z4364 u91 91),Z532,Z532⟩,⟨Z1355,(R (R (R Z5369 u56 56) u103 103) u120 120),Z1355,Z1355⟩,⟨(R (R Z2294 u106 106) u124 124),Z6409,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3351,(R Z7115 u47 47),Z3351,Z3351⟩⟩,⟨⟨Z749,Z4706,Z749,Z749⟩,⟨(R u128 (R u96 Z1642 96) 128),(R (R (R Z5668 u56 56) u106 106) u120 120),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6662 u47 47),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3586,(R Z7261 u46 46),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3859,Z7516,(R u4 Z156 4)⟩,⟨(R u68 Z1012 68),(R Z4926 u103 103),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1914 117),(R (R Z5839 u56 56) u120 120),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2759 53),Z6864,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z351 4),Z4142,(R Z7719 u46 46),(R u4 Z351 4)⟩,⟨(R Z1205 u56 56),(R (R Z5188 u56 56) u120 120),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2159 u46 46),Z6146,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z3014 57),(R Z7018 u46 46),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z566 4),(R (R (R Z4538 u56 56) u103 103) u120 120),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 Z1432 96),Z5397,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R (R Z2396 u78 78) u106 106),Z6471,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3413,(R Z7142 u47 47),Z3413,Z3413⟩⟩,⟨⟨(R Z806 u78 78),(R (R Z4736 u78 78) u91 91),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u65 Z1700 65),(R (R Z5710 u103 103) u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2602,Z6725,Z2602,Z2602⟩,⟨Z3645,Z7400,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3721,Z7432,(R u1 Z16 1)⟩,⟨Z897,(R (R Z4796 u78 78) u124 124),Z897,Z897⟩,⟨Z1773,(R (R Z5751 u103 103) u124 124),Z1773,Z1773⟩,⟨Z2658,(R Z6760 u46 46),Z2658,Z2658⟩⟩,⟨⟨(R u65 Z202 65),(R Z3974 u78 78),Z7578,(R u65 Z202 65)⟩,⟨Z1101,(R Z5019 u106 106),Z1101,Z1101⟩,⟨Z1970,Z5970,Z1970,Z1970⟩,⟨(R u117 Z2847 117),Z6910,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),(R Z4269 u103 103),(R Z7779 u47 47),(R u77 (R u65 Z418 65) 77)⟩,⟨Z1299,(R Z5260 u103 103),Z1299,Z1299⟩,⟨Z2232,Z6298,Z2232,Z2232⟩,⟨(R (R Z3181 u46 46) u64 64),Z7068,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z666,(R (R Z4608 u56 56) u120 120),Z666,Z666⟩,⟨(R u93 Z1533 93),(R (R Z5463 u91 91) u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2454,Z6545,Z2454,Z2454⟩,⟨Z3488,Z7195,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3760,Z7451,(R u65 Z33 65)⟩,⟨Z941,(R (R Z4861 u78 78) u106 106),Z941,Z941⟩,⟨(R u4 Z1822 4),(R (R (R Z5784 u56 56) u106 106) u120 120),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2695,Z6809,Z2695,Z2695⟩⟩,⟨⟨Z270,(R (R (R Z4033 u56 56) u78 78) u120 120),Z7635,Z270⟩,⟨Z1128,Z5057,Z1128,Z1128⟩,⟨Z2035,Z6030,Z2035,Z2035⟩,⟨(R u121 Z2942 121),Z6961,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4311,(R Z7819 u46 46),(R (R Z488 u78 78) u106 106)⟩,⟨Z1336,(R (R (R Z5307 u56 56) u120 120) u124 124),Z1336,Z1336⟩,⟨Z2256,Z6361,Z2256,Z2256⟩,⟨(R Z3263 u125 125),Z7089,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u77 Z734 77),Z4666,(R u77 Z734 77),(R u77 Z734 77)⟩,⟨(R u96 Z1588 96),(R (R Z5500 u91 91) u124 124),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2493,Z6606,Z2493,Z2493⟩,⟨Z3547,Z7225,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3801,(R Z7479 u46 46),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z982 4),(R (R Z4891 u78 78) u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1860 68),(R (R Z5812 u56 56) u120 120),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2738 117),Z6839,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z329 u103 103),(R Z4084 u106 106),Z7689,(R Z329 u103 103)⟩,⟨Z1165,(R (R Z5161 u56 56) u120 120),Z1165,Z1165⟩,⟨(R u57 Z2093 57),Z6102,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2979 121),Z6995,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z544 u91 91),Z4490,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1365,(R Z5375 u106 106),Z1365,Z1365⟩,⟨(R (R (R Z2319 u13 13) u46 46) u47 47),Z6426,(R (R (R Z2319 u13 13) u46 46) u47 47),(R (R (R Z2319 u13 13) u46 46) u47 47)⟩,⟨Z3357,Z7123,Z3357,Z3357⟩⟩,⟨⟨Z759,(R (R Z4714 u56 56) u120 120),Z759,Z759⟩,⟨(R u128 (R u96 Z1648 96) 128),(R (R Z5676 u56 56) u120 120),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6678 u47 47),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3606,(R Z7269 u47 47),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3866,Z7525,(R u68 Z161 68)⟩,⟨Z1023,Z4935,Z1023,Z1023⟩,⟨Z1937,(R (R Z5849 u56 56) u120 120),Z1937,Z1937⟩,⟨(R u53 Z2763 53),(R Z6874 u46 46),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z365 68),Z4166,(R (R Z7727 u46 46) u47 47),(R u68 Z365 68)⟩,⟨(R u96 Z1213 96),Z5196,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2189,(R Z6158 u47 47),Z2189,Z2189⟩,⟨(R u121 Z3039 121),(R Z7024 u47 47),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4548 u103 103),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u93 (R u77 Z1481 77) 93),Z5401,(R u93 (R u77 Z1481 77) 93),(R u93 (R u77 Z1481 77) 93)⟩,⟨(R (R Z2400 u78 78) u106 106),Z6493,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3420,Z7150,Z3420,Z3420⟩⟩,⟨⟨(R u1 Z825 1),(R Z4750 u78 78),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1726,(R Z5717 u103 103),Z1726,Z1726⟩,⟨Z2608,Z6731,Z2608,Z2608⟩,⟨Z3675,(R Z7408 u47 47),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3729,Z7437,(R u65 Z21 65)⟩,⟨Z905,(R (R (R Z4810 u78 78) u91 91) u124 124),Z905,Z905⟩,⟨Z1788,(R Z5756 u106 106),Z1788,Z1788⟩,⟨Z2663,Z6782,Z2663,Z2663⟩⟩,⟨⟨(R u77 (R u65 Z212 65) 77),(R Z3987 u78 78),Z7586,(R u77 (R u65 Z212 65) 77)⟩,⟨Z1113,Z5028,Z1113,Z1113⟩,⟨Z1974,Z5985,Z1974,Z1974⟩,⟨(R u57 Z2917 57),Z6934,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4276 u106 106),(R Z7787 u46 46),(R u65 Z427 65)⟩,⟨Z1307,(R Z5269 u106 106),Z1307,Z1307⟩,⟨Z2236,Z6310,Z2236,Z2236⟩,⟨(R u128 Z3198 128),Z7072,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R (R Z677 u13 13) u46 46),Z4624,(R (R Z677 u13 13) u46 46),(R (R Z677 u13 13) u46 46)⟩,⟨(R u96 Z1541 96),(R (R Z5472 u91 91) u106 106),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z6553 u46 46),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3495,(R Z7199 u47 47),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3778,Z7459,(R u4 (R u1 Z38 1) 4)⟩,⟨Z950,(R Z4869 u78 78),Z950,Z950⟩,⟨(R u4 Z1831 4),(R (R Z5792 u56 56) u120 120),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2716 u124 124),Z6818,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R Z279 u78 78),(R (R Z4038 u78 78) u124 124),(R Z7648 u46 46),(R Z279 u78 78)⟩,⟨Z1135,Z5079,Z1135,Z1135⟩,⟨(R Z2056 u56 56),Z6050,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z2946,(R Z6967 u46 46),Z2946,Z2946⟩⟩,⟨⟨Z493,(R (R Z4330 u91 91) u106 106),(R Z7833 u46 46),Z493⟩,⟨Z1340,Z5312,Z1340,Z1340⟩,⟨Z2268,Z6377,Z2268,Z2268⟩,⟨(R u128 (R (R Z3311 u120 120) u124 124) 128),Z7095,(R u128 (R (R Z3311 u120 120) u124 124) 128),(R u128 (R (R Z3311 u120 120) u124 124) 128)⟩⟩,⟨⟨Z738,(R (R Z4680 u56 56) u120 120),Z738,Z738⟩,⟨(R u93 Z1595 93),(R (R (R Z5505 u56 56) u91 91) u120 120),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u128 Z2497 128),Z6622,(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3566,Z7242,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3823,(R Z7484 u46 46),(R u4 Z144 4)⟩,⟨(R u4 Z989 4),(R (R (R Z4900 u56 56) u78 78) u120 120),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1871,Z5821,Z1871,Z1871⟩,⟨(R u117 Z2744 117),(R Z6845 u47 47),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z334,(R Z4112 u124 124),Z7699,Z334⟩,⟨Z1176,(R (R Z5168 u56 56) u120 120),Z1176,Z1176⟩,⟨(R u121 Z2125 121),Z6122,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3000 57),Z7004,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4506,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1398,(R Z5380 u106 106),Z1398,Z1398⟩,⟨(R u77 Z2330 77),Z6442,(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨Z3375,Z7128,Z3375,Z3375⟩⟩,⟨⟨Z771,(R (R Z4719 u56 56) u120 120),Z771,Z771⟩,⟨(R u128 (R u96 Z1652 96) 128),Z5691,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2580,(R Z6694 u46 46),Z2580,Z2580⟩,⟨Z3620,(R Z7279 u46 46),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3875,(R Z7536 u47 47),(R u68 Z165 68)⟩,⟨(R u117 (R u93 Z1058 93) 117),Z4951,(R u117 (R u93 Z1058 93) 117),(R u117 (R u93 Z1058 93) 117)⟩,⟨Z1954,(R (R Z5859 u56 56) u120 120),Z1954,Z1954⟩,⟨(R u117 Z2787 117),Z6888,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4178 u124 124),(R Z7737 u46 46),(R u68 Z372 68)⟩,⟨(R Z1231 u120 120),Z5206,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2213,Z6182,Z2213,Z2213⟩,⟨(R Z3073 u64 64),(R (R Z7031 u46 46) u47 47),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4566 u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R u93 Z1495 93) u125 125),Z5407,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨Z2433,Z6502,Z2433,Z2433⟩,⟨Z3427,Z7161,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z849 65),(R Z4760 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1736,(R (R (R Z5721 u56 56) u103 103) u120 120),Z1736,Z1736⟩,⟨Z2613,Z6737,Z2613,Z2613⟩,⟨Z3686,Z7414,Z3686,Z3686⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30563 ok30563)
