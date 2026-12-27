import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s31758 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490139) (lf 90117) (lf 90117)) (node (lf 88859811084653856798556166) (lf 98967589650476) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1646665) (lf 1022420479036063758) (lf 1646665) (lf 1646665)) (node (lf 2072813) (lf 1153012774138593302) (lf 2072813) (lf 2072813))) (node (node (lf 1253521) (lf 1294343) (lf 1253521) (lf 1253521)) (node (lf 6936768500368374268044) (lf 113261777895476) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 122609439694991) (lf 1022439171941974048) (lf 122609439694991) (lf 122609439694991)) (node (lf 8121131093) (lf 1153018272636338212) (lf 8121131093) (lf 8121131093))) (node (node (lf 14027071633) (lf 102263641767994) (lf 14027071633) (lf 14027071633)) (node (lf 93091568025198314593337364) (lf 12483231802) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804653068439) (lf 124807187071036) (lf 135804653068439) (lf 135804653068439)) (node (lf 17249067261) (lf 1153025970828460092) (lf 17249067261) (lf 17249067261))) (node (node (lf 1319061) (lf 1144031962157006934) (lf 1319061) (lf 1319061)) (node (lf 139100906021037) (lf 139654889193596) (lf 139100906021037) (lf 139100906021037)) (node (lf 1859747) (lf 1153025967607234572) (lf 1859747) (lf 1859747)) (lf 3408175))) (node (node (node (lf 1597573) (lf 3424615) (lf 1597573) (lf 1597573)) (node (lf 7046766629) (lf 125355869110316) (lf 7046766629) (lf 7046766629)) (node (lf 5167996939) (lf 1022424877485293588) (lf 5167996939) (lf 5167996939)) (node (lf 2089199) (lf 1153043560464629782) (lf 2089199) (lf 2089199))) (node (node (lf 11476787339) (lf 95666571755566) (lf 11476787339) (lf 11476787339)) (node (lf 91277957943849737030778894) (lf 8412697181293080428596) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14027448525) (lf 1022413883576811558) (lf 14027448525) (lf 14027448525)) (node (lf 8121147447) (lf 6789194543922755797030) (lf 8121147447) (lf 8121147447))) (node (node (lf 46732801122323) (lf 14630469637) (lf 46732801122323) (lf 46732801122323)) (node (lf 34638441930803) (lf 126457528238156) (lf 34638441930803) (lf 34638441930803)) (node (lf 12765696389844703002650) (lf 1022431477910601798) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3293449) (lf 140750239891518) (lf 3293449) (lf 3293449))) (node (node (lf 122606218043535) (lf 1144052852877934716) (lf 122606218043535) (lf 122606218043535)) (node (lf 105015844126878) (lf 1035941172046774350) (lf 105015844126878) (lf 105015844126878)) (node (lf 108203214782563297027211302) (lf 1153018271159943182) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3211577))) (node (node (node (lf 1155205) (lf 3391859) (lf 1155205) (lf 1155205)) (node (lf 11745468587) (lf 102266258800686) (lf 11745468587) (lf 11745468587)) (node (lf 59928820162629) (lf 124809066496022) (lf 59928820162629) (lf 59928820162629)) (node (lf 140753462198448) (lf 122052770775066) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 9961448974183116652550) (lf 1026919677798285319) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8781505959783715618958) (lf 983094) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14698602707) (lf 1022431476434206768) (lf 14698602707) (lf 14698602707)) (node (lf 1040507) (lf 1153043561538371622) (lf 1040507) (lf 1040507))) (node (node (lf 118208171548823) (lf 16912539772) (lf 118208171548823) (lf 118208171548823)) (node (lf 11511025036863824265240) (lf 15301640276) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 69825498701903) (lf 17181728872) (lf 69825498701903) (lf 69825498701903)) (node (lf 3277077) (lf 1153043564356943952) (lf 3277077) (lf 3277077))) (node (node (lf 88521290481808) (lf 927843788423544890) (lf 88521290481808) (lf 88521290481808)) (node (lf 46734412161093) (lf 9372081023002843512934) (lf 46734412161093) (lf 46734412161093)) (node (lf 893003) (lf 140747420680212) (lf 893003) (lf 893003)) (lf 3547567))) (node (node (node (lf 204805) (lf 3441021) (lf 204805) (lf 204805)) (node (lf 59927477723173) (lf 927837188803641390) (lf 59927477723173) (lf 59927477723173)) (node (lf 8707800064226900869260) (lf 15235481626) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056437) (lf 972881983854592032) (lf 2056437) (lf 2056437))) (node (node (lf 3288473615) (lf 117656804573238) (lf 3288473615) (lf 3288473615)) (node (lf 3691405347) (lf 119854821228598) (lf 3691405347) (lf 3691405347)) (node (lf 12618104422856248672326) (lf 118759604838456) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2089087) (lf 7674692312553558081592) (lf 2089087) (lf 2089087))) (node (node (lf 14563877015) (lf 1026933971449659399) (lf 14563877015) (lf 14563877015)) (node (lf 9224227824150620029098) (lf 138553095848026) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1144036915530088654) (lf 7674566187574735667212) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3277089)) (node (node (lf 99517413499043) (lf 1026933975342153806) (lf 99517413499043) (lf 99517413499043)) (node (lf 56630687948871) (lf 1022431474018287628) (lf 56630687948871) (lf 56630687948871)) (node (lf 2056431) (lf 1153024868632461332) (lf 2056431) (lf 2056431)) (lf 3178833)))) (node (node (node (node (lf 286727) (lf 3375457) (lf 286727) (lf 286727)) (node (lf 783718705347707014) (lf 8486313016404165951532) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 5436416069) (lf 1022431474152505358) (lf 5436416069) (lf 5436416069)) (node (lf 15906676941) (lf 7010609507207108591638) (lf 15906676941) (lf 15906676941))) (node (node (lf 1646745) (lf 117658348478550) (lf 1646745) (lf 1646745)) (node (lf 8707709974640019669132) (lf 12080382004) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8191291231262545068174) (lf 1022413883442593828) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8389566517) (lf 8191183121224739258404) (lf 8389566517) (lf 8389566517))) (node (node (lf 1812111379) (lf 1026922978548154426) (lf 1812111379) (lf 1812111379)) (node (lf 99517816152213) (lf 102261024522298) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798002144061571222) (lf 1022424880303865918) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3227907) (lf 1153035866433257532) (lf 3227907) (lf 3227907))) (node (node (lf 12684796045) (lf 1144034161180262490) (lf 12684796045) (lf 12684796045)) (node (lf 16980091061) (lf 1035940072535146572) (lf 16980091061) (lf 16980091061)) (node (lf 107598678076773038304280612) (lf 999917873928060940) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3211569))) (node (node (node (lf 1597575) (lf 3260777) (lf 1597575) (lf 1597575)) (node (lf 11342766245) (lf 139649520484396) (lf 11342766245) (lf 11342766245)) (node (lf 13758980291) (lf 1022439171136667668) (lf 13758980291) (lf 13758980291)) (node (lf 16040911055) (lf 140748494503962) (lf 16040911055) (lf 16040911055))) (node (node (lf 42332338626571) (lf 927837189810274350) (lf 42332338626571) (lf 42332338626571)) (node (lf 105015240155303) (lf 1026919679140855860) (lf 105015240155303) (lf 105015240155303)) (node (lf 14027432137) (lf 1022424878693253158) (lf 14027432137) (lf 14027432137)) (node (lf 7986798679) (lf 6936804525309719674918) (lf 7986798679) (lf 7986798679))) (node (node (lf 10182981059645083369476) (lf 1089632) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 31339772698647) (lf 13825114190) (lf 31339772698647) (lf 31339772698647)) (node (lf 14967070923) (lf 140752723689542) (lf 14967070923) (lf 14967070923)) (node (lf 3244301) (lf 999917877686157380) (lf 3244301) (lf 3244301))) (node (node (lf 999887088878010510) (lf 981879287370694700) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 139650795946142) (lf 1135024762163740756) (lf 139650795946142) (lf 139650795946142)) (node (lf 1071983720075411622) (lf 8191183109130111352846) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3326265))) (node (node (node (lf 1105927) (lf 3539315) (lf 1105927) (lf 1105927)) (node (lf 11745452195) (lf 837765196256067630) (lf 11745452195) (lf 11745452195)) (node (lf 12249124497688531386380) (lf 140754333909014) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 140753327751344) (lf 972868789714862112) (lf 140753327751344) (lf 140753327751344))) (node (node (lf 113810124972175) (lf 102263507337270) (lf 113810124972175) (lf 113810124972175)) (node (lf 26941189365777) (lf 112158239719478) (lf 26941189365777) (lf 26941189365777)) (node (lf 14698569875) (lf 140752723509296) (lf 14698569875) (lf 14698569875)) (node (lf 2089211) (lf 1153024870511509552) (lf 2089211) (lf 2089211))) (node (node (lf 963853893275631750) (lf 17046757502) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12416614568) (lf 17046683732) (lf 12416614568) (lf 12416614568)) (node (lf 69825364418639) (lf 6789041407241773760524) (lf 69825364418639) (lf 69825364418639)) (node (lf 3211543) (lf 17181638760) (lf 3211543) (lf 3211543))) (node (node (lf 11208532131) (lf 13825720398) (lf 11208532131) (lf 11208532131)) (node (lf 97926681079912863791333380) (lf 1022399588180606988) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 909387) (lf 972865490374623252) (lf 909387) (lf 909387)) (lf 3293509))) (node (node (node (lf 335897) (lf 3359103) (lf 335897) (lf 335897)) (node (lf 103915728511147) (lf 963865985822670894) (lf 103915728511147) (lf 103915728511147)) (node (lf 44535523106831) (lf 17180876826) (lf 44535523106831) (lf 44535523106831)) (node (lf 2023651) (lf 1153030366995988512) (lf 2023651) (lf 2023651))) (node (node (lf 5435957261) (lf 126452763508790) (lf 5435957261) (lf 5435957261)) (node (lf 12148170899) (lf 126451891093558) (lf 12148170899) (lf 12148170899)) (node (lf 119311441748167) (lf 855787289937690684) (lf 119311441748167) (lf 119311441748167)) (node (lf 14093884496544365527102) (lf 1153025970560024632) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12416458905) (lf 1144027564110495822) (lf 12416458905) (lf 12416458905)) (node (lf 1126004372998078634) (lf 983136) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 53332689952801) (lf 1153011673955860492) (lf 53332689952801) (lf 53332689952801)) (lf 3178789)) (node (node (lf 125906229502117) (lf 117658348159062) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217821735768226848774) (lf 124803965845516) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1859755) (lf 140751985082388) (lf 1859755) (lf 1859755)) (lf 3375445)))) (node (node (node (node (lf 548875) (lf 3490145) (lf 548875) (lf 548875)) (node (lf 1035923583015338118) (lf 981879282806997036) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14027399367) (lf 140752723230734) (lf 14027399367) (lf 14027399367)) (node (lf 1957999) (lf 1153029266813255702) (lf 1957999) (lf 1957999))) (node (node (lf 1006739467) (lf 138549069406332) (lf 1006739467) (lf 1006739467)) (node (lf 26941189316623) (lf 138550545711156) (lf 26941189316623) (lf 26941189316623)) (node (lf 8781650092016033906830) (lf 1022421580024102948) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980549861) (lf 1153024869706203172) (lf 16980549861) (lf 16980549861))) (node (node (lf 5570256915) (lf 13825531982) (lf 5570256915) (lf 5570256915)) (node (lf 134702591025301) (lf 8486529196882861523002) (lf 134702591025301) (lf 134702591025301)) (node (lf 14564376776) (lf 140750239850558) (lf 14564376776) (lf 14564376776)) (node (lf 3416479) (lf 140750105673788) (lf 3416479) (lf 3416479))) (node (node (lf 103364831641740) (lf 1035953267681312868) (lf 103364831641740) (lf 103364831641740)) (node (lf 34638576148527) (lf 963883576398102606) (lf 34638576148527) (lf 34638576148527)) (node (lf 1099008066820260004) (lf 1153003977508569102) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3424565))) (node (node (node (lf 1335443) (lf 3391851) (lf 1335443) (lf 1335443)) (node (lf 12416524453) (lf 963864884029325356) (lf 12416524453) (lf 12416524453)) (node (lf 14698537163) (lf 1022405086409916438) (lf 14698537163) (lf 14698537163)) (node (lf 16040714415) (lf 999900278654697498) (lf 16040714415) (lf 16040714415))) (node (node (lf 9887797121270329483268) (lf 98964972421172) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 131403519221903) (lf 13690830902) (lf 131403519221903) (lf 131403519221903)) (node (lf 5839167571) (lf 1022439172344627238) (lf 5839167571) (lf 5839167571)) (node (lf 17114783959) (lf 7010609516003201613862) (lf 17114783959) (lf 17114783959))) (node (node (lf 810731505810817156) (lf 15435874309) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93696104730989123407855638) (lf 125358150811726) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2072781) (lf 124808529248336) (lf 2072781) (lf 2072781)) (node (lf 3162383) (lf 999917877820375110) (lf 3162383) (lf 3162383))) (node (node (lf 1318945) (lf 112160789856310) (lf 1318945) (lf 1318945)) (node (lf 13624713411) (lf 139646433230932) (lf 13624713411) (lf 13624713411)) (node (lf 57731273498665) (lf 1153030365788028942) (lf 57731273498665) (lf 57731273498665)) (lf 3473723))) (node (node (node (lf 581639) (lf 3424633) (lf 581639) (lf 581639)) (node (lf 12550758539) (lf 117659421818926) (lf 12550758539) (lf 12550758539)) (node (lf 112713566560397) (lf 124806381305882) (lf 112713566560397) (lf 112713566560397)) (node (lf 974947) (lf 8191147090228696973344) (lf 974947) (lf 974947))) (node (node (lf 113811198828687) (lf 1105974) (lf 113811198828687) (lf 113811198828687)) (node (lf 11879702701) (lf 6443139126) (lf 11879702701) (lf 11879702701)) (node (lf 1531287650685304900) (lf 1022420481854636088) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 1711436586065756268) (lf 972891880533131312) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 2214797335) (lf 112159246516300) (lf 2214797335) (lf 2214797335)) (node (lf 1531963) (lf 126458199326806) (lf 1531963) (lf 1531963)) (node (lf 122610245099679) (lf 6789068428839538032652) (lf 122610245099679) (lf 122610245099679)) (lf 3326231)) (node (node (lf 12013887651) (lf 1294432) (lf 12013887651) (lf 12013887651)) (node (lf 918844288368394372) (lf 1022408384273760268) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 614443) (lf 972867689397911572) (lf 614443) (lf 614443)) (lf 3227975))) (node (node (node (lf 1187975) (lf 3473791) (lf 1187975) (lf 1187975)) (node (lf 103915728511141) (lf 918833285130797108) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912858300615) (lf 1022418281220735008) (lf 114912858300615) (lf 114912858300615)) (node (lf 2056371) (lf 1153043561135718432) (lf 2056371) (lf 2056371))) (node (node (lf 9731956877) (lf 139647037456438) (lf 9731956877) (lf 9731956877)) (node (lf 33538930286643) (lf 112162668904506) (lf 33538930286643) (lf 33538930286643)) (node (lf 122610110881943) (lf 1022425979681292348) (lf 122610110881943) (lf 122610110881943)) (node (lf 141304358953151) (lf 1153030368606601272) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 50031738707979) (lf 125353251864660) (lf 50031738707979) (lf 50031738707979)) (node (lf 68723570860077) (lf 15301804132) (lf 68723570860077) (lf 68723570860077)) (node (lf 193520556703776) (lf 972874285930905612) (lf 193520556703776) (lf 193520556703776)) (lf 3309861)) (node (node (lf 8412526040113556504708) (lf 1026940572411920474) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 118211393151171) (lf 1022399588314824718) (lf 118211393151171) (lf 118211393151171)) (node (lf 1941613) (lf 140747554897942) (lf 1941613) (lf 1941613)) (lf 3359063)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424613) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3825541159) (lf 11543412780) (lf 3825541159) (lf 3825541159)) (node (lf 14564335817) (lf 1022413882368851988) (lf 14564335817) (lf 14564335817)) (node (lf 8523735119) (lf 1153035863883120662) (lf 8523735119) (lf 8523735119))) (node (node (lf 5033385995) (lf 11543814188) (lf 5033385995) (lf 5033385995)) (node (lf 34637770711055) (lf 981883680853753908) (lf 34637770711055) (lf 34637770711055)) (node (lf 53331750412361) (lf 124809066610724) (lf 53331750412361) (lf 53331750412361)) (node (lf 2023543) (lf 972891879727824932) (lf 2023543) (lf 2023543))) (node (node (lf 12013723795) (lf 14362001413) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424759956) (lf 117661435084876) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311374549144) (lf 124809066872900) (lf 119311374549144) (lf 119311374549144)) (node (lf 3178761) (lf 1153035866567475262) (lf 3178761) (lf 3178761))) (node (node (lf 105014166282383) (lf 126452897874022) (lf 105014166282383) (lf 105014166282383)) (node (lf 105015911243935) (lf 981897974907617358) (lf 105015911243935) (lf 105015911243935)) (node (lf 1892455) (lf 1153009475066789902) (lf 1892455) (lf 1892455)) (lf 3424567))) (node (node (node (lf 106501) (lf 3539307) (lf 106501) (lf 106501)) (node (lf 3959791659) (lf 927837185984872494) (lf 3959791659) (lf 3959791659)) (node (lf 8043708269824413548682) (lf 846759199962005526) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 17248919761) (lf 118761215098906) (lf 17248919761) (lf 17248919761))) (node (node (lf 13758505101) (lf 927840488345157684) (lf 13758505101) (lf 13758505101)) (node (lf 7010555477762724118670) (lf 14630469686) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 6107619411) (lf 1022418282294476848) (lf 6107619411) (lf 6107619411)) (node (lf 13872496543863466164280) (lf 1153030367398641702) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10256777027746147745798) (lf 1106040) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 66524279136309) (lf 139651802185806) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332690034767) (lf 17181638755) (lf 53332690034767) (lf 53332690034767)) (node (lf 3326223) (lf 140750776762438) (lf 3326223) (lf 3326223))) (node (node (lf 158336117121040) (lf 10604183606) (lf 158336117121040) (lf 158336117121040)) (node (lf 14161633475) (lf 981902374564741206) (lf 14161633475) (lf 14161633475)) (node (lf 13282128667113555558440) (lf 1153043559927758862) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3244349))) (node (node (node (lf 1630343) (lf 3219847) (lf 1630343) (lf 1630343)) (node (lf 33538393350181) (lf 11677925422) (lf 33538393350181) (lf 33538393350181)) (node (lf 14027432077) (lf 124807723647002) (lf 14027432077) (lf 14027432077)) (node (lf 811059) (lf 8191183119025716002848) (lf 811059) (lf 811059))) (node (node (lf 7600842271574581174406) (lf 113258757996598) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1466419) (lf 1026938369496236086) (lf 1466419) (lf 1466419)) (node (lf 1531287650685190164) (lf 1022425979412856888) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 14020088513050675347516) (lf 1153043562209460272) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 3825475609) (lf 113258758045774) (lf 3825475609) (lf 3825475609)) (node (lf 94905178115550791936065562) (lf 14630518874) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 140202699579599) (lf 1153003977374351372) (lf 140202699579599) (lf 140202699579599)) (lf 3277083)) (node (node (lf 55528894341157) (lf 16912728188) (lf 55528894341157) (lf 55528894341157)) (node (lf 1026932878649892996) (lf 1022420478901846028) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 2056429) (lf 972878684514353172) (lf 2056429) (lf 2056429)) (lf 3375437))) (node (node (node (lf 1187973) (lf 125353386082309) (lf 1187973) (lf 1187973)) (node (lf 130304007577741) (lf 1035926877187260468) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912858267791) (lf 1022425977802244128) (lf 114912858267791) (lf 114912858267791)) (node (lf 9224480056518695862450) (lf 6789194542823244169252) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10805715085) (lf 12483354682) (lf 10805715085) (lf 10805715085)) (node (lf 33538930286613) (lf 119859250413626) (lf 33538930286613) (lf 33538930286613)) (node (lf 122609976631495) (lf 124809066807356) (lf 122609976631495) (lf 122609976631495)) (node (lf 9445881521099734106302) (lf 999917876880851000) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1270064576834265098) (lf 1026938369496236039) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 103916399665325) (lf 138553901154406) (lf 103916399665325) (lf 103916399665325)) (node (lf 811043) (lf 8191183108030599725068) (lf 811043) (lf 811043)) (lf 3309863)) (node (node (lf 30239724199971) (lf 139648580960352) (lf 30239724199971) (lf 30239724199971)) (node (lf 8486430125394151096454) (lf 1022408384407977998) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8389501005) (lf 972867689532129302) (lf 8389501005) (lf 8389501005)) (lf 3359067))))) (node (node (node (node (node (lf 286725) (lf 3539291) (lf 286725) (lf 286725)) (node (lf 88859811120682653817520134) (lf 7527082324569524437036) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4899528773) (lf 1022421578547707918) (lf 4899528773) (lf 4899528773)) (node (lf 1941709) (lf 1153018271696814102) (lf 1941709) (lf 1941709))) (node (node (lf 1384593) (lf 1294471) (lf 1384593) (lf 1384593)) (node (lf 8707709976289488486564) (lf 12080283700) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 122609439662223) (lf 124805308022816) (lf 122609439662223) (lf 122609439662223)) (node (lf 8121131061) (lf 6936804524210208047140) (lf 8121131061) (lf 8121131061))) (node (node (lf 14027202705) (lf 963872583899070522) (lf 14027202705) (lf 14027202705)) (node (lf 93091568025196665124454420) (lf 138550948364346) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 135804116066455) (lf 140750105632828) (lf 135804116066455) (lf 135804116066455)) (node (lf 17249059068) (lf 1153029269363392572) (lf 17249059068) (lf 17249059068))) (node (node (lf 12684894349) (lf 119855827910746) (lf 12684894349) (lf 12684894349)) (node (lf 16980091067) (lf 927853681478058060) (lf 16980091067) (lf 16980091067)) (node (lf 1876069) (lf 1153030365653811212) (lf 1876069) (lf 1876069)) (lf 3440943))) (node (node (node (lf 1138823) (lf 3457383) (lf 1138823) (lf 1138823)) (node (lf 3825606697) (lf 126455380754476) (lf 3825606697) (lf 3825606697)) (node (lf 6107553867) (lf 1022425976996937748) (lf 6107553867) (lf 6107553867)) (node (lf 1958095) (lf 140747555536918) (lf 1958095) (lf 1958095))) (node (node (lf 13624270987) (lf 837765197262700590) (lf 13624270987) (lf 13624270987)) (node (lf 97318524510375) (lf 981883682867068980) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912858316945) (lf 1022418281623388198) (lf 114912858316945) (lf 114912858316945)) (node (lf 8523800679) (lf 6936768496512700645414) (lf 8523800679) (lf 8523800679))) (node (node (lf 46732801155093) (lf 14630821978) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339772796951) (lf 13691191372) (lf 31339772796951) (lf 31339772796951)) (node (lf 12765696389844702937114) (lf 124809066889286) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3326217) (lf 891820485338775620) (lf 3326217) (lf 3326217))) (node (node (lf 122608365592727) (lf 11544018988) (lf 122608365592727) (lf 122608365592727)) (node (lf 139650796044462) (lf 9372081009808703979598) (lf 139650796044462) (lf 139650796044462)) (node (lf 131407143297191) (lf 6936804512115580141582) (lf 131407143297191) (lf 131407143297191)) (lf 3227961))) (node (node (node (lf 1220741) (lf 3424627) (lf 1220741) (lf 1220741)) (node (lf 11611234467) (lf 7600896323561772761134) (lf 11611234467) (lf 11611234467)) (node (lf 44535388872717) (lf 1022439171270885398) (lf 44535388872717) (lf 44535388872717)) (node (lf 130857723101360) (lf 140752387293210) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 9961593089371192508422) (lf 1035926877187244039) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 8781505959233624260750) (lf 16912449590) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430134467) (lf 124809066709040) (lf 14430134467) (lf 14430134467)) (node (lf 1007707) (lf 828759095439196208) (lf 1007707) (lf 1007707))) (node (node (lf 118208171532435) (lf 17046683653) (lf 118208171532435) (lf 118208171532435)) (node (lf 94300641405253634983526424) (lf 15435874388) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 52232909938767) (lf 17181925480) (lf 52232909938767) (lf 52232909938767)) (node (lf 3293461) (lf 140751447851088) (lf 3293461) (lf 3293461))) (node (node (lf 1335331) (lf 102265185370170) (lf 1335331) (lf 1335331)) (node (lf 55530505183301) (lf 138001326563388) (lf 55530505183301) (lf 55530505183301)) (node (lf 892971) (lf 6051252713483388846100) (lf 892971) (lf 892971)) (lf 3178821))) (node (node (node (lf 204817) (lf 3473789) (lf 204817) (lf 204817)) (node (lf 90673421238059478307651620) (lf 9298086850338686091310) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1695823) (lf 124809468690458) (lf 1695823) (lf 1695823)) (node (lf 2007267) (lf 1153025968949411872) (lf 2007267) (lf 2007267))) (node (node (lf 5435957263) (lf 119855693643830) (lf 5435957263) (lf 5435957263)) (node (lf 3959840787) (lf 1035953265466703926) (lf 3959840787) (lf 3959840787)) (node (lf 12618104422856248672278) (lf 124806918635576) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 14093884496544902529118) (lf 972880885953560632) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10805780629) (lf 1035941173053407310) (lf 10805780629) (lf 10805780629)) (node (lf 1126004373065261234) (lf 139652607492186) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1004422578034032798) (lf 1153009474932572172) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3293473)) (node (node (lf 125906229436579) (lf 1135020366399242318) (lf 125906229436579) (lf 125906229436579)) (node (lf 98530627489893313900199942) (lf 118756651851788) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1958091) (lf 1153025968144105492) (lf 1958091) (lf 1958091)) (lf 3244369)))) (node (node (node (node (lf 548871) (lf 3408225) (lf 548871) (lf 548871)) (node (lf 8486285992611741450374) (lf 810742498980167724) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047028805) (lf 124809066430478) (lf 7047028805) (lf 7047028805)) (node (lf 15906676909) (lf 1153024868766679062) (lf 15906676909) (lf 15906676909))) (node (node (lf 1646761) (lf 119857371734106) (lf 1646761) (lf 1646761)) (node (lf 8707709976289488437388) (lf 125356405981236) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8781587041621250719886) (lf 1022418281489170468) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7852564565) (lf 828752498369429540) (lf 7852564565) (lf 7852564565))) (node (node (lf 3422724115) (lf 1144016568994218042) (lf 3422724115) (lf 3422724115)) (node (lf 103916265447589) (lf 8043744288718243676218) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076770979996205891734) (lf 1022431477373730878) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3260675) (lf 999917877149286460) (lf 3260675) (lf 3260675))) (node (node (lf 1220749) (lf 126452897726560) (lf 1220749) (lf 1220749)) (node (lf 16980091053) (lf 113257751412814) (lf 16980091053) (lf 16980091053)) (node (lf 107598678076771388835266596) (lf 140751985016844) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3244337))) (node (node (node (lf 1204363) (lf 3309929) (lf 1204363) (lf 1204363)) (node (lf 11879653543) (lf 8043699245025388494892) (lf 11879653543) (lf 11879653543)) (node (lf 14698520779) (lf 124804502716436) (lf 14698520779) (lf 14698520779)) (node (lf 16040911023) (lf 140748628738074) (lf 16040911023) (lf 16040911023))) (node (node (lf 9887652990688889487364) (lf 963865986829303854) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 97318524477583) (lf 9372080995515052818484) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027432081) (lf 1022425978204897318) (lf 14027432081) (lf 14027432081)) (node (lf 7986798647) (lf 7231952430489609371686) (lf 7986798647) (lf 7986798647))) (node (node (lf 10182981059645284720644) (lf 1106016) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 34638307680279) (lf 117661569302606) (lf 34638307680279) (lf 34638307680279)) (node (lf 1126021967331868874) (lf 140754334302278) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3260685) (lf 140751985475652) (lf 3260685) (lf 3260685))) (node (node (lf 999903581619609750) (lf 11678236718) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 1597507) (lf 125351037239380) (lf 1597507) (lf 1597507)) (node (lf 1108012517094375590) (lf 1153022669206519822) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3359035))) (node (node (node (lf 122887) (lf 3252619) (lf 122887) (lf 122887)) (node (lf 12550791339) (lf 112161863598126) (lf 12550791339) (lf 12550791339)) (node (lf 12249124496039062568972) (lf 124805307432986) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 974965) (lf 1153012774809681952) (lf 974965) (lf 974965))) (node (node (lf 113811198713999) (lf 442373) (lf 113811198713999) (lf 113811198713999)) (node (lf 11215841098488869093392) (lf 981897974504865846) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 981902380672499858) (lf 140749300523056) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2056411) (lf 1153025970023153712) (lf 2056411) (lf 2056411))) (node (node (lf 963857191877664902) (lf 927853682484691020) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 12416614552) (lf 119861129461846) (lf 12416614552) (lf 12416614552)) (node (lf 12913288357382577635406) (lf 972855594232954892) (lf 12913288357382577635406) (lf 12913288357382577635406)) (lf 3227927)) (node (node (lf 11476967587) (lf 1294420) (lf 11476967587) (lf 11476967587)) (node (lf 97926681115941660810297348) (lf 124803965206540) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 909355) (lf 1153009475469443092) (lf 909355) (lf 909355)) (lf 3342661))) (node (node (node (lf 598041) (lf 3383707) (lf 598041) (lf 598041)) (node (lf 97318390292621) (lf 981880384332185646) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232238784527) (lf 1022407286104293408) (lf 52232238784527) (lf 52232238784527)) (node (lf 2023635) (lf 972891879459389472) (lf 2023635) (lf 2023635))) (node (node (lf 3288604689) (lf 126452897726518) (lf 3288604689) (lf 3288604689)) (node (lf 12550824099) (lf 1144040757645852726) (lf 12550824099) (lf 12550824099)) (node (lf 119311441748119) (lf 882808887701962812) (lf 119311441748119) (lf 119311441748119)) (node (lf 115457101795695841518534718) (lf 1153029269094957112) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 14563942553) (lf 117656804573268) (lf 14563942553) (lf 14563942553)) (node (lf 1548349) (lf 16912449632) (lf 1548349) (lf 1548349)) (node (lf 193520556818512) (lf 7010510422517748121612) (lf 193520556818512) (lf 193520556818512)) (lf 3195173)) (node (node (lf 6641602578041397330052) (lf 1026938373388664918) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 98531217821735768159698950) (lf 140752723214348) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2056395) (lf 1153043560330412052) (lf 2056395) (lf 2056395)) (lf 3424597)))) (node (node (node (node (lf 286739) (lf 3514795) (lf 286739) (lf 286739)) (node (lf 1384489) (lf 102266124582956) (lf 1384489) (lf 1384489)) (node (lf 14564270279) (lf 1022405086275698708) (lf 14564270279) (lf 14564270279)) (node (lf 8523735143) (lf 972886381230080022) (lf 8523735143) (lf 8523735143))) (node (node (lf 1812045835) (lf 139648581017726) (lf 1812045835) (lf 1812045835)) (node (lf 34637904994319) (lf 139650057355316) (lf 34637904994319) (lf 34637904994319)) (node (lf 1712209) (lf 1022424878559035428) (lf 1712209) (lf 1712209)) (node (lf 16980549813) (lf 1153025969217847332) (lf 16980549813) (lf 16980549813))) (node (node (lf 10134659219) (lf 688133) (lf 10134659219) (lf 10134659219)) (node (lf 103915996881045) (lf 9298185936127558189114) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311374549144) (lf 140752723623998) (lf 119311374549144) (lf 119311374549144)) (node (lf 3514795) (lf 1153029269497610302) (lf 3514795) (lf 3514795))) (node (node (lf 88521357582479) (lf 125353386246244) (lf 88521357582479) (lf 88521357582479)) (node (lf 69823216705591) (lf 8412679181188222074958) (lf 69823216705591) (lf 69823216705591)) (node (lf 1062975421309026468) (lf 140747018027022) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3473717))) (node (node (node (lf 1597587) (lf 3441003) (lf 1597587) (lf 1597587)) (node (lf 12416589993) (lf 98967723868206) (lf 12416589993) (lf 12416589993)) (node (lf 13893197963) (lf 1022408384944848918) (lf 13893197963) (lf 13893197963)) (node (lf 17248936145) (lf 140749836845082) (lf 17248936145) (lf 17248936145))) (node (node (lf 11610988683) (lf 12080685108) (lf 11610988683) (lf 11610988683)) (node (lf 105015105904807) (lf 13825065014) (lf 105015105904807) (lf 105015105904807)) (node (lf 6107603027) (lf 124805710676006) (lf 6107603027) (lf 6107603027)) (node (lf 16577781975) (lf 1153024869840420902) (lf 16577781975) (lf 16577781975))) (node (node (lf 1237015) (lf 15436128358) (lf 1237015) (lf 1237015)) (node (lf 93696104730988573316399126) (lf 126457662455886) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16913219788) (lf 122060287008862) (lf 16913219788) (lf 16913219788)) (node (lf 3211535) (lf 118760544206918) (lf 3211535) (lf 3211535))) (node (node (lf 158331889188880) (lf 113260301500470) (lf 158331889188880) (lf 158331889188880)) (node (lf 14161584323) (lf 125352379449428) (lf 14161584323) (lf 14161584323)) (node (lf 66527500755017) (lf 1153035863346249742) (lf 66527500755017) (lf 66527500755017)) (lf 3506491))) (node (node (node (lf 1171591) (lf 3449251) (lf 1171591) (lf 1171591)) (node (lf 6862972516324592599178) (lf 119858445107246) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13758980237) (lf 103360737280026) (lf 13758980237) (lf 13758980237)) (node (lf 974931) (lf 1153018272367902752) (lf 974931) (lf 974931))) (node (node (lf 6420178585566483398790) (lf 112159112134710) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11879686313) (lf 126450682986550) (lf 11879686313) (lf 11879686313)) (node (lf 1531270608053633044) (lf 855785090914435128) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 14020088513050675347516) (lf 1153035865627951152) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 3825410071) (lf 1035940073541779532) (lf 3825410071) (lf 3825410071)) (node (lf 34638710399003) (lf 14362280022) (lf 34638710399003) (lf 34638710399003)) (node (lf 140202699612367) (lf 1153002877862707212) (lf 140202699612367) (lf 140202699612367)) (lf 3162395)) (node (node (lf 1351717) (lf 15302115428) (lf 1351717) (lf 1351717)) (node (lf 8412634141899923931268) (lf 1022413881831981068) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 109412288176133264657432618) (lf 1153011674492731412) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3260743))) (node (node (node (lf 1253511) (lf 3506559) (lf 1253511) (lf 1253511)) (node (lf 97318390243469) (lf 963869282075590708) (lf 97318390243469) (lf 97318390243469)) (node (lf 122609573945547) (lf 846764697520144416) (lf 122609573945547) (lf 122609573945547)) (node (lf 1859795) (lf 6789149506826970382372) (lf 1859795) (lf 1859795))) (node (node (lf 10805715087) (lf 12482723845) (lf 10805715087) (lf 10805715087)) (node (lf 31339638579221) (lf 113262180548666) (lf 31339638579221) (lf 31339638579221)) (node (lf 135804250415303) (lf 936852083230507068) (lf 135804250415303) (lf 135804250415303)) (node (lf 141304358756543) (lf 972891881070002232) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1270046982567772170) (lf 126452897726548) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 68723570810925) (lf 138553766936676) (lf 68723570810925) (lf 68723570810925)) (node (lf 827491) (lf 1153018271025725452) (lf 827491) (lf 827491)) (lf 3162407)) (node (node (lf 8412526040113757855876) (lf 1135026963469008986) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 127008023044291) (lf 124804099424270) (lf 127008023044291) (lf 127008023044291)) (node (lf 8389501029) (lf 972865490508840982) (lf 8389501029) (lf 8389501029)) (lf 3408215)))) (node (node (node (node (lf 1138821) (lf 3457381) (lf 1138821) (lf 1138821)) (node (lf 7046766631) (lf 117659287601196) (lf 7046766631) (lf 7046766631)) (node (lf 1663051) (lf 1022418280415428628) (lf 1663051) (lf 1663051)) (node (lf 8523735087) (lf 999917874599149590) (lf 8523735087) (lf 8523735087))) (node (node (lf 9597722763) (lf 11543830572) (lf 9597722763) (lf 9597722763)) (node (lf 91276186993368266130636814) (lf 98962489638964) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 53331750395977) (lf 1022439172210409508) (lf 53331750395977) (lf 53331750395977)) (node (lf 8523817079) (lf 1153035864822644772) (lf 8523817079) (lf 8523817079))) (node (node (lf 14161207443) (lf 14362386518) (lf 14161207443) (lf 14161207443)) (node (lf 9002839869819446395028) (lf 119860458373196) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14564262040) (lf 1022439174357893188) (lf 14564262040) (lf 14564262040)) (node (lf 3211529) (lf 999917877283504190) (lf 3211529) (lf 3211529))) (node (node (lf 122606352326799) (lf 1135033558995271782) (lf 122606352326799) (lf 122606352326799)) (node (lf 140200551866543) (lf 981897976518230094) (lf 140200551866543) (lf 140200551866543)) (node (lf 57731273252903) (lf 6936723447322287325198) (lf 57731273252903) (lf 57731273252903)) (lf 3473719))) (node (node (node (lf 172037) (lf 3285391) (lf 172037) (lf 172037)) (node (lf 3020251147) (lf 981880382318624814) (lf 3020251147) (lf 3020251147)) (node (lf 1679437) (lf 1022424877619511318) (lf 1679437) (lf 1679437)) (node (lf 15906513073) (lf 999913472794427418) (lf 15906513073) (lf 15906513073))) (node (node (lf 13758734477) (lf 98965106884660) (lf 13758734477) (lf 13758734477)) (node (lf 8781505959783715651750) (lf 786486) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5839151171) (lf 846773493613166640) (lf 5839151171) (lf 5839151171)) (node (lf 1693419988264583224) (lf 1153035864956862502) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 10256777044238889312262) (lf 16912449541) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 66524279136297) (lf 14362001492) (lf 66524279136297) (lf 66524279136297)) (node (lf 69825498701915) (lf 17181728984) (lf 69825498701915) (lf 69825498701915)) (node (lf 3178773) (lf 999917878491463760) (lf 3178773) (lf 3178773))) (node (node (lf 1297089471455625232) (lf 139648580960310) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 8338874188302428700867) (lf 1144031961552781398) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108807751456828358694338600) (lf 972859992816402452) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3277117))) (node (node (node (lf 57349) (lf 3375485) (lf 57349) (lf 57349)) (node (lf 26941055082509) (lf 138550143057966) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323533) (lf 124807857881114) (lf 130306155323533) (lf 130306155323533)) (node (lf 679987) (lf 1153022670414479392) (lf 679987) (lf 679987))) (node (node (lf 1187857) (lf 5637586949) (lf 1187857) (lf 1187857)) (node (lf 3691421747) (lf 117655797940278) (lf 3691421747) (lf 3691421747)) (node (lf 1761367) (lf 1022431476971077688) (lf 1761367) (lf 1761367)) (node (lf 17249050869) (lf 140749300367408) (lf 17249050869) (lf 17249050869))) (node (node (lf 10268893333) (lf 963883578881130574) (lf 10268893333) (lf 10268893333)) (node (lf 94905178124557991190806554) (lf 125358956118106) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 122609976598687) (lf 999876089398640652) (lf 122609976598687) (lf 122609976598687)) (lf 3178785)) (node (node (lf 88253503491431971867082756) (lf 17046945918) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1630279) (lf 1022421578413490188) (lf 1630279) (lf 1630279)) (node (lf 1941707) (lf 8191183112428646236180) (lf 1941707) (lf 1941707)) (lf 3457357))) (node (node (node (lf 1253509) (lf 10604306486) (lf 1253509) (lf 1253509)) (node (lf 103915460010125) (lf 102266661453876) (lf 103915460010125) (lf 103915460010125)) (node (lf 122609573945487) (lf 1022431475360464928) (lf 122609573945487) (lf 122609573945487)) (node (lf 2007157) (lf 6936768495413189017636) (lf 2007157) (lf 2007157))) (node (node (lf 11879456909) (lf 918836587625283642) (lf 11879456909) (lf 11879456909)) (node (lf 31339638464533) (lf 12483035194) (lf 31339638464533) (lf 31339638464533)) (node (lf 118211661586583) (lf 999902478013808700) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445881521099733975230) (lf 140751985377336) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10404369013426299748362) (lf 1035945571099918422) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 12685107381) (lf 139653412798566) (lf 12685107381) (lf 12685107381)) (node (lf 1876195) (lf 1153022669072302092) (lf 1876195) (lf 1876195)) (lf 3326247)) (node (node (lf 56628540137507) (lf 1035953269224816740) (lf 56628540137507) (lf 56628540137507)) (node (lf 8486466154191170060422) (lf 1022413881966198798) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8389500973) (lf 1153011674626949142) (lf 8389500973) (lf 8389500973)) (lf 3391835))))) (node (node (node (node (node (lf 90119) (lf 3162463) (lf 90119) (lf 90119)) (node (lf 88859811120685952419553286) (lf 810742496564248620) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5436416071) (lf 1022424877082640398) (lf 5436416071) (lf 5436416071)) (node (lf 1941677) (lf 6936804516513626652694) (lf 1941677) (lf 1941677))) (node (node (lf 1646737) (lf 112160790339660) (lf 1646737) (lf 1646737)) (node (lf 8707655931444491223180) (lf 117659824472116) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 131405532684431) (lf 140752723378208) (lf 131405532684431) (lf 131405532684431)) (node (lf 8389566565) (lf 7231952429390097743908) (lf 8389566565) (lf 8389566565))) (node (node (lf 1204243) (lf 981886982408585274) (lf 1204243) (lf 1204243)) (node (lf 101716973740181) (lf 139650460008506) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076798002144061571270) (lf 140752723607612) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3162371) (lf 1153030368875036732) (lf 3162371) (lf 3162371))) (node (node (lf 1319053) (lf 1035947770123173978) (lf 1319053) (lf 1319053)) (node (lf 12685058221) (lf 112156629172300) (lf 12685058221) (lf 12685058221)) (node (lf 57731139018789) (lf 972891878117212172) (lf 57731139018789) (lf 57731139018789)) (lf 3457327))) (node (node (node (lf 1204359) (lf 3539303) (lf 1204359) (lf 1204359)) (node (lf 7046832169) (lf 11543707692) (lf 7046832169) (lf 7046832169)) (node (lf 6107521091) (lf 1022431474555158548) (lf 6107521091) (lf 6107521091)) (node (lf 1958063) (lf 118757993480218) (lf 1958063) (lf 1958063))) (node (node (lf 909820592747806859) (lf 11678031918) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 105015240155307) (lf 1026919677798645812) (lf 105015240155307) (lf 105015240155307)) (node (lf 14027448521) (lf 846767996055027750) (lf 14027448521) (lf 14027448521)) (node (lf 8523800663) (lf 792724800862027814) (lf 8523800663) (lf 8523800663))) (node (node (lf 10182836929063844724740) (lf 14630469639) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 34638441930791) (lf 138552156323916) (lf 34638441930791) (lf 34638441930791)) (node (lf 12765696388194831515674) (lf 1022439174492110918) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3178765) (lf 972891881875308612) (lf 3178765) (lf 3178765))) (node (node (lf 122608365592719) (lf 927836091842150444) (lf 122608365592719) (lf 122608365592719)) (node (lf 139650796044446) (lf 981902372551442516) (lf 139650796044446) (lf 139650796044446)) (node (lf 1108016365720846534) (lf 7305739393590442262542) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3277113))) (node (node (node (lf 1351813) (lf 3473779) (lf 1351813) (lf 1351813)) (node (lf 12550774955) (lf 7896044228741662457902) (lf 12550774955) (lf 12550774955)) (node (lf 59928820162573) (lf 124804636934166) (lf 59928820162573) (lf 59928820162573)) (node (lf 1153052362329948336) (lf 6789140497428692369440) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 81605370723237347941498886) (lf 98964099989511) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1450033) (lf 17046683702) (lf 1450033) (lf 1450033)) (node (lf 14430134419) (lf 124806381764656) (lf 14430134419) (lf 14430134419)) (node (lf 1007675) (lf 1153022671488221232) (lf 1007675) (lf 1007675))) (node (node (lf 711652314142883974) (lf 17046741118) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 11511308765289616048152) (lf 983124) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 69825364451415) (lf 5903597691702104670220) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326229) (lf 122060287049822) (lf 3326229) (lf 3326229))) (node (node (lf 2617548835) (lf 102265185566778) (lf 2617548835) (lf 2617548835)) (node (lf 55531042054213) (lf 1022395190134030348) (lf 55531042054213) (lf 55531042054213)) (node (lf 909411) (lf 6789122476433113088020) (lf 909411) (lf 909411)) (lf 3195205))) (node (node (node (lf 335889) (lf 3506557) (lf 335889) (lf 335889)) (node (lf 90673421238059478307651596) (lf 963865983540953134) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535523139599) (lf 15234564122) (lf 44535523139599) (lf 44535523139599)) (node (lf 2007251) (lf 972885282389524512) (lf 2007251) (lf 2007251))) (node (node (lf 2214731789) (lf 119855827861558) (lf 2214731789) (lf 2214731789)) (node (lf 12550840499) (lf 125352379449398) (lf 12550840499) (lf 12550840499)) (node (lf 12618104419007622332438) (lf 140749837197368) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 14093884496544902529086) (lf 8191201146618365050936) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12416393365) (lf 113258758340686) (lf 12416393365) (lf 12416393365)) (node (lf 1126004373065261226) (lf 15301640288) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 1144036915530088606) (lf 6789140486433576091660) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3326241)) (node (node (lf 99517413531813) (lf 1144027565653999694) (lf 99517413531813) (lf 99517413531813)) (node (lf 98531217785703672605851654) (lf 124809066414092) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1958059) (lf 972891878654083092) (lf 1958059) (lf 1958059)) (lf 3260753)))) (node (node (node (node (lf 155659) (lf 3440993) (lf 155659) (lf 155659)) (node (lf 1035920284480454790) (lf 11543167020) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7047094345) (lf 1022439170734014478) (lf 7047094345) (lf 7047094345)) (node (lf 16980484269) (lf 1153025968278323222) (lf 16980484269) (lf 16980484269))) (node (node (lf 7379454317793767374980) (lf 126454441500774) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1433647) (lf 126455917625396) (lf 1433647) (lf 1433647)) (node (lf 8781650092566125297806) (lf 846766896543399972) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7852564533) (lf 1153022670682914852) (lf 7852564533) (lf 7852564533))) (node (node (lf 5570207763) (lf 13691297868) (lf 5570207763) (lf 5570207763)) (node (lf 103916265447573) (lf 981886981401952314) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076798002144061472918) (lf 118760007295038) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3293443) (lf 140751985410108) (lf 3293443) (lf 3293443))) (node (node (lf 1548437) (lf 138547525812320) (lf 1548437) (lf 1548437)) (node (lf 1135011022429913260) (lf 1135020364117213262) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 134705543946405) (lf 1153043559793541132) (lf 134705543946405) (lf 134705543946405)) (lf 3260721))) (node (node (node (lf 1335435) (lf 3342697) (lf 1335435) (lf 1335435)) (node (lf 12416524455) (lf 8412634126500250615852) (lf 12416524455) (lf 12416524455)) (node (lf 13758980235) (lf 140752723279892) (lf 13758980235) (lf 13758980235)) (node (lf 17114718415) (lf 140749299908634) (lf 17114718415) (lf 17114718415))) (node (node (lf 9887797105876965343236) (lf 981880385338818606) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 105015240155279) (lf 12482723894) (lf 105015240155279) (lf 105015240155279)) (node (lf 941365585509941392) (lf 1022431475763118118) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 7986667575) (lf 828753597881057318) (lf 7986667575) (lf 7986667575))) (node (node (lf 12147925139) (lf 15301910628) (lf 12147925139) (lf 12147925139)) (node (lf 34638307581975) (lf 119860592590926) (lf 34638307581975) (lf 34638307581975)) (node (lf 1794253) (lf 124809066971216) (lf 1794253) (lf 1794253)) (node (lf 3293453) (lf 972891882009526342) (lf 3293453) (lf 3293453))) (node (node (lf 999903581619609742) (lf 12080889908) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 4765294659) (lf 126450683084884) (lf 4765294659) (lf 4765294659)) (node (lf 9076870067985174806694) (lf 1153024868229808142) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3391803))) (node (node (node (lf 188423) (lf 3375481) (lf 188423) (lf 188423)) (node (lf 11745452171) (lf 113261375242286) (lf 11745452171) (lf 11745452171)) (node (lf 14027432139) (lf 124805575901210) (lf 14027432139) (lf 14027432139)) (node (lf 958563) (lf 7674638256163890004000) (lf 958563) (lf 958563))) (node (node (lf 113810124955787) (lf 1089590) (lf 113810124955787) (lf 113810124955787)) (node (lf 1369121227842846736) (lf 1026933971449659446) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 46734814781461) (lf 140754334122032) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056379) (lf 1153029268558086192) (lf 2056379) (lf 2056379))) (node (node (lf 1253401) (lf 112159246417996) (lf 1253401) (lf 1253401)) (node (lf 12416516248) (lf 14362083414) (lf 12416516248) (lf 12416516248)) (node (lf 122610245099727) (lf 1152999579327774732) (lf 122610245099727) (lf 122610245099727)) (lf 3277079)) (node (node (lf 12013838499) (lf 14362591318) (lf 12013838499) (lf 12013838499)) (node (lf 125907840311491) (lf 1022405085738827788) (lf 125907840311491) (lf 125907840311491)) (node (lf 811083) (lf 6493992585651732906004) (lf 811083) (lf 811083)) (lf 3162439))) (node (node (node (lf 598057) (lf 3408255) (lf 598057) (lf 598057)) (node (lf 103915460059301) (lf 1035923579860729902) (lf 103915460059301) (lf 103915460059301)) (node (lf 52232104501263) (lf 1022408385615937568) (lf 52232104501263) (lf 52232104501263)) (node (lf 2023603) (lf 1153035864554209312) (lf 2023603) (lf 2023603))) (node (node (lf 5436088337) (lf 9060679734) (lf 5436088337) (lf 5436088337)) (node (lf 12550824083) (lf 138546787582006) (lf 12550824083) (lf 12550824083)) (node (lf 122610110881991) (lf 1022424880169648188) (lf 122610110881991) (lf 122610110881991)) (node (lf 141304358953199) (lf 7674737348549831868472) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 14564139161) (lf 119855827861588) (lf 14564139161) (lf 14564139161)) (node (lf 33539064504365) (lf 17046683744) (lf 33539064504365) (lf 33539064504365)) (node (lf 193520556818464) (lf 1153012773467504652) (lf 193520556818464) (lf 193520556818464)) (lf 3227941)) (node (node (lf 8412490009117514285188) (lf 1144031963700510806) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 118211393167559) (lf 140754333827084) (lf 118211393167559) (lf 118211393167559)) (node (lf 1663147) (lf 936831191234068502) (lf 1663147) (lf 1663147)) (lf 3473749)))) (node (node (node (node (lf 548883) (lf 3375461) (lf 548883) (lf 548883)) (node (lf 2751782949) (lf 112161729380396) (lf 2751782949) (lf 2751782949)) (node (lf 14027399365) (lf 1022407285298987028) (lf 14027399365) (lf 14027399365)) (node (lf 7449927759) (lf 1153030366324899862) (lf 7449927759) (lf 7449927759))) (node (node (lf 1812062219) (lf 139648581034110) (lf 1812062219) (lf 1812062219)) (node (lf 25841409253391) (lf 918833285667848244) (lf 25841409253391) (lf 25841409253391)) (node (lf 53331750412365) (lf 1022425978070679588) (lf 53331750412365) (lf 53331750412365)) (node (lf 16443547829) (lf 972885282657959972) (lf 16443547829) (lf 16443547829))) (node (node (lf 12013707411) (lf 1089620) (lf 12013707411) (lf 12013707411)) (node (lf 6936804533563976614036) (lf 113263388508236) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14564376728) (lf 1022425980218163268) (lf 14564376728) (lf 14564376728)) (node (lf 3547567) (lf 1153030369009254462) (lf 3547567) (lf 3547567))) (node (node (lf 105014166282391) (lf 1135032459483644004) (lf 105014166282391) (lf 105014166282391)) (node (lf 69823216705583) (lf 963883578008715342) (lf 69823216705583) (lf 69823216705583)) (node (lf 1099004218327990436) (lf 6493974567954688507918) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3359031))) (node (node (node (lf 1597603) (lf 3457387) (lf 1597603) (lf 1597603)) (node (lf 1400875) (lf 8412526041208705155118) (lf 1400875) (lf 1400875)) (node (lf 14698504387) (lf 1022413882503069718) (lf 14698504387) (lf 14698504387)) (node (lf 17248936113) (lf 140750105313306) (lf 17248936113) (lf 17248936113))) (node (node (lf 13758472331) (lf 12080021511) (lf 13758472331) (lf 13758472331)) (node (lf 96218744414351) (lf 688182) (lf 96218744414351) (lf 96218744414351)) (node (lf 5704933443) (lf 140752723427366) (lf 5704933443) (lf 5704933443)) (node (lf 139654554501334) (lf 8191210143922015158310) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 47832447000599) (lf 15436144742) (lf 47832447000599) (lf 47832447000599)) (node (lf 1515577) (lf 13825409102) (lf 1515577) (lf 1515577)) (node (lf 1826911) (lf 124809469689950) (lf 1826911) (lf 1826911)) (node (lf 3244303) (lf 140751985492038) (lf 3244303) (lf 3244303))) (node (node (lf 1297089471455625232) (lf 10603986998) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 13624729795) (lf 1135033558256894036) (lf 13624729795) (lf 13624729795)) (node (lf 66527500738633) (lf 999917874062278670) (lf 66527500738633) (lf 66527500738633)) (lf 3522875))) (node (node (node (lf 1237127) (lf 3506553) (lf 1237127) (lf 1237127)) (node (lf 1417261) (lf 11677728814) (lf 1417261) (lf 1417261)) (node (lf 14027432133) (lf 124807186710554) (lf 14027432133) (lf 14027432133)) (node (lf 974899) (lf 6936804522011184791584) (lf 974899) (lf 974899))) (node (node (lf 7600770206283894702214) (lf 112159246352438) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11879686289) (lf 8053751862) (lf 11879686289) (lf 11879686289)) (node (lf 1531287650685304852) (lf 1022421581366280248) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 1711436586065756220) (lf 999917876343980080) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 2214797333) (lf 112159112495180) (lf 2214797333) (lf 2214797333)) (node (lf 33539064422427) (lf 138552827412566) (lf 33539064422427) (lf 33539064422427)) (node (lf 122610245034143) (lf 7674521151578461880332) (lf 122610245034143) (lf 122610245034143)) (lf 3195163)) (node (node (lf 29140078338083) (lf 15436333158) (lf 29140078338083) (lf 29140078338083)) (node (lf 1026930679425286276) (lf 1022418279878557708) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1958125) (lf 1153012774004375572) (lf 1958125) (lf 1958125)) (lf 3293511))) (node (node (node (lf 1384583) (lf 3539327) (lf 1384583) (lf 1384583)) (node (lf 103915728511117) (lf 981883680853508148) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912858300559) (lf 1022420480244023328) (lf 114912858300559) (lf 114912858300559)) (node (lf 1859763) (lf 747687705076613156) (lf 1859763) (lf 1859763))) (node (node (lf 11879456911) (lf 12483338298) (lf 11879456911) (lf 11879456911)) (node (lf 33538661834773) (lf 12482936890) (lf 33538661834773) (lf 33538661834773)) (node (lf 119311441649815) (lf 1022431477239513148) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204310257855) (lf 8191291218610912624696) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1270064574753816586) (lf 139647037456468) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 1423171021246464044) (lf 139653278580836) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 843875) (lf 6936804511016068513804) (lf 843875) (lf 843875)) (lf 3211559)) (node (node (lf 1368103) (lf 1144034162723766362) (lf 1368103) (lf 1368103)) (node (lf 127008023109831) (lf 1022405085873045518) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315693645) (lf 1153009475603660822) (lf 7315693645) (lf 7315693645)) (lf 3424599)))) (node (node (node (node (lf 1204357) (lf 3506533) (lf 1204357) (lf 1204357)) (node (lf 3288670245) (lf 119858310889516) (lf 3288670245) (lf 3288670245)) (node (lf 5302231115) (lf 846758100450377748) (lf 5302231115) (lf 5302231115)) (node (lf 7449731119) (lf 118757322981398) (lf 7449731119) (lf 7449731119))) (node (node (lf 11476770955) (lf 94567060373548) (lf 11476770955) (lf 11476770955)) (node (lf 91277957943850287122169894) (lf 1026919677798547508) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12396576851988690042896) (lf 124805576458276) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8121147495) (lf 999917875538673700) (lf 8121147495) (lf 8121147495))) (node (node (lf 945853788350218387) (lf 14362001415) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 9002857884217955877012) (lf 13690994764) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1794139) (lf 124807723941956) (lf 1794139) (lf 1794139)) (node (lf 3227913) (lf 140751985426494) (lf 3227913) (lf 3227913))) (node (node (lf 122608365609119) (lf 1144052852273938437) (lf 122608365609119) (lf 122608365609119)) (node (lf 140200551866527) (lf 9298140911126400680014) (lf 140200551866527) (lf 140200551866527)) (node (lf 108203214782563847118798918) (lf 1153012773601722382) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3522871))) (node (node (node (lf 303109) (lf 3482023) (lf 303109) (lf 303109)) (node (lf 3154468899) (lf 1035923578652377134) (lf 3154468899) (lf 3154468899)) (node (lf 44535388921925) (lf 1022425977131155478) (lf 44535388921925) (lf 44535388921925)) (node (lf 17248690353) (lf 122060286967834) (lf 17248690353) (lf 17248690353))) (node (node (lf 7527046280383705464964) (lf 981883683873701940) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8781442908838841073806) (lf 15301640246) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 6107586627) (lf 1022420481317765168) (lf 6107586627) (lf 6107586627)) (node (lf 13872496543863466164280) (lf 999917875672891430) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10256777044238822162438) (lf 16912523388) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 66524279136281) (lf 14630469716) (lf 66524279136281) (lf 66524279136281)) (node (lf 53332690001999) (lf 124809468772446) (lf 53332690001999) (lf 53332690001999)) (node (lf 3195157) (lf 118761215295568) (lf 3195157) (lf 3195157))) (node (node (lf 10805829785) (lf 12483543098) (lf 10805829785) (lf 10805829785)) (node (lf 1613893) (lf 8486529214475047567450) (lf 1613893) (lf 1613893)) (node (lf 909421) (lf 1153003977911222292) (lf 909421) (lf 909421)) (lf 3309885))) (node (node (node (lf 139271) (lf 3391869) (lf 139271) (lf 139271)) (node (lf 33538393350157) (lf 139649654702126) (lf 33538393350157) (lf 33538393350157)) (node (lf 13758931085) (lf 124808529051674) (lf 13758931085) (lf 13758931085)) (node (lf 111830139851395718072385586) (lf 972880884342947872) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1140973581) (lf 9060384822) (lf 1140973581) (lf 1140973581)) (node (lf 3959857203) (lf 1026940568519524406) (lf 3959857203) (lf 3959857203)) (node (lf 52232641372183) (lf 118759604641848) (lf 52232641372183) (lf 52232641372183)) (node (lf 17249050813) (lf 7010609525898806263864) (lf 17249050813) (lf 17249050813))) (node (node (lf 10805780631) (lf 963883579015348302) (lf 10805780631) (lf 10805780631)) (node (lf 105016045559979) (lf 126458467762266) (lf 105016045559979) (lf 105016045559979)) (node (lf 140202699579551) (lf 140746883809292) (lf 140202699579551) (lf 140202699579551)) (lf 3211553)) (node (node (lf 88255274378863047984037892) (lf 112160790216780) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 47834058006599) (lf 1022424876948422668) (lf 47834058006599) (lf 47834058006599)) (node (lf 1941675) (lf 1153022669609173012) (lf 1941675) (lf 1941675)) (lf 3490125))) (node (node (node (lf 1384581) (lf 102265185689658) (lf 1384581) (lf 1384581)) (node (lf 130304812884133) (lf 8043618184630142189620) (lf 130304812884133) (lf 130304812884133)) (node (lf 131405666967695) (lf 118757994029088) (lf 131405666967695) (lf 131405666967695)) (node (lf 8389599349) (lf 972874287541518372) (lf 8389599349) (lf 8389599349))) (node (node (lf 14026940557) (lf 927843783054671879) (lf 14026940557) (lf 14026940557)) (node (lf 33538661720085) (lf 125356808634426) (lf 33538661720085) (lf 33538661720085)) (node (lf 135804653068487) (lf 1022439173821022268) (lf 135804653068487) (lf 135804653068487)) (node (lf 9445881521099197104318) (lf 1153043562746331192) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 10805747853) (lf 117656804851798) (lf 10805747853) (lf 10805747853)) (node (lf 139100906021045) (lf 16912449656) (lf 139100906021045) (lf 139100906021045)) (node (lf 1892579) (lf 972880883000770572) (lf 1892579) (lf 1892579)) (lf 3457325)) (node (node (lf 56628540203047) (lf 95669054717996) (lf 56628540203047) (lf 56628540203047)) (node (lf 8486466157489772093574) (lf 1022418280012775438) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 7315497005) (lf 6936723451720333836310) (lf 7315497005) (lf 7315497005)) (lf 3440987))))) (node (node (node (node (node (lf 155655) (lf 3318163) (lf 155655) (lf 155655)) (node (lf 127005338427555) (lf 8412526040109193527340) (lf 127005338427555) (lf 127005338427555)) (node (lf 7047028807) (lf 1022425976594284558) (lf 7047028807) (lf 7047028807)) (node (lf 16980484325) (lf 1153022669743390742) (lf 16980484325) (lf 16980484325))) (node (node (lf 1384601) (lf 113260301967438) (lf 1384601) (lf 1384601)) (node (lf 8707709976289488486540) (lf 119858847760436) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8781650092566125297862) (lf 1022408385884373028) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8389566549) (lf 972878685588095012) (lf 8389566549) (lf 8389566549))) (node (node (lf 1543675923) (lf 102263641866298) (lf 1543675923) (lf 1543675923)) (node (lf 103915996995749) (lf 8043708259921224646714) (lf 103915996995749) (lf 103915996995749)) (node (lf 8191327264458147414166) (lf 140754334220348) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3195139) (lf 972891881338437692) (lf 3195139) (lf 3195139))) (node (node (lf 1548449) (lf 119855828107354) (lf 1548449) (lf 1548449)) (node (lf 139100905971885) (lf 963882478497087564) (lf 139100905971885) (lf 139100905971885)) (node (lf 107598678076773038304280644) (lf 1153035863212032012) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3522863))) (node (node (node (lf 1335431) (lf 3211625) (lf 1335431) (lf 1335431)) (node (lf 7046897705) (lf 138550008840236) (lf 7046897705) (lf 7046897705)) (node (lf 13893214411) (lf 124809066479636) (lf 13893214411) (lf 13893214411)) (node (lf 17114718439) (lf 140748226035738) (lf 17114718439) (lf 17114718439))) (node (node (lf 1155085) (lf 11678048302) (lf 1155085) (lf 1155085)) (node (lf 97318524510351) (lf 8486529193584326639668) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027448465) (lf 1022420480646676518) (lf 14027448465) (lf 14027448465)) (node (lf 8523800631) (lf 1153018272770555942) (lf 8523800631) (lf 8523800631))) (node (node (lf 10182981044251920580612) (lf 14630838362) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 34638441930775) (lf 139651667968076) (lf 34638441930775) (lf 34638441930775)) (node (lf 14967070931) (lf 124807858159686) (lf 14967070931) (lf 14967070931)) (node (lf 3195149) (lf 1153035866970128452) (lf 3195149) (lf 3195149))) (node (node (lf 855771900802154638) (lf 963864888861179948) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1144019321196232862) (lf 117655797940308) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1108016365720846502) (lf 7674674275065304383502) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3309881))) (node (node (node (lf 1613957) (lf 3506547) (lf 1613957) (lf 1613957)) (node (lf 11611234443) (lf 8043618181331607306286) (lf 11611234443) (lf 11611234443)) (node (lf 12249124497688531386436) (lf 140752723296278) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 140753461969072) (lf 6936714450018637217824) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 9961593105863866925062) (lf 1144013270459334708) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 26941189365801) (lf 1035940071326974006) (lf 26941189365801) (lf 26941189365801)) (node (lf 14698569923) (lf 140749300326448) (lf 14698569923) (lf 14698569923)) (node (lf 2072827) (lf 972880885416689712) (lf 2072827) (lf 2072827))) (node (node (lf 7895918115861830975622) (lf 17046683655) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101716906541208) (lf 16912449620) (lf 101716906541208) (lf 101716906541208)) (node (lf 69825364451407) (lf 6493893502061884063756) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162391) (lf 140752388292702) (lf 3162391) (lf 3162391))) (node (node (lf 87650737709102135901454371) (lf 13691502668) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 55531042086981) (lf 1022398488668962828) (lf 55531042086981) (lf 55531042086981)) (node (lf 1007727) (lf 6936696429023057936404) (lf 1007727) (lf 1007727)) (lf 3227973))) (node (node (node (lf 598033) (lf 3539325) (lf 598033) (lf 598033)) (node (lf 97318390292645) (lf 1035923578652622894) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232238784583) (lf 17180680218) (lf 52232238784583) (lf 52232238784583)) (node (lf 2007219) (lf 972886381901168672) (lf 2007219) (lf 2007219))) (node (node (lf 3288473613) (lf 125353251864630) (lf 3288473613) (lf 3288473613)) (node (lf 12148170915) (lf 1144039658134208566) (lf 12148170915) (lf 12148170915)) (node (lf 122610110882003) (lf 140752723574840) (lf 122610110882003) (lf 122610110882003)) (node (lf 14093884496544902398014) (lf 1153024871048380472) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 14563877013) (lf 1135020364855738446) (lf 14563877013) (lf 14563877013)) (node (lf 1126003273486450858) (lf 15435874400) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1144036915530023070) (lf 972867688861040652) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3391779)) (node (node (lf 125906229469349) (lf 981902377114878038) (lf 125906229469349) (lf 125906229469349)) (node (lf 98531217821732469624815622) (lf 1022439170599796748) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1859787) (lf 999917874464931860) (lf 1859787) (lf 1859787)) (lf 3342673)))) (node (node (node (node (lf 286731) (lf 3473761) (lf 286731) (lf 286731)) (node (lf 1035923583082487942) (lf 918828887084285996) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 13490512069) (lf 124804100063246) (lf 13490512069) (lf 13490512069)) (node (lf 15906480301) (lf 972885281718435862) (lf 15906480301) (lf 15906480301))) (node (node (lf 1138699) (lf 10604306552) (lf 1138699) (lf 1138699)) (node (lf 34637904994343) (lf 12080578612) (lf 34637904994343) (lf 34637904994343)) (node (lf 8781650092566125265038) (lf 1022420480512458788) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7852433461) (lf 972880884611383332) (lf 7852433461) (lf 7852433461))) (node (node (lf 1812127763) (lf 13691314252) (lf 1812127763) (lf 1812127763)) (node (lf 101716973625493) (lf 9298140900131284402234) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798001593970114710) (lf 124809066823742) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3326211) (lf 1153043563014766652) (lf 3326211) (lf 3326211))) (node (node (lf 1548429) (lf 1035953267547095140) (lf 1548429) (lf 1548429)) (node (lf 1564735) (lf 8043744299713359953998) (lf 1564735) (lf 1564735)) (node (lf 1099008066820260036) (lf 1153002877996924942) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3309873))) (node (node (node (lf 1597579) (lf 3359083) (lf 1597579) (lf 1597579)) (node (lf 11879653541) (lf 918828890037256236) (lf 11879653541) (lf 11879653541)) (node (lf 13893198019) (lf 124804636295190) (lf 13893198019) (lf 13893198019)) (node (lf 17114718383) (lf 118759604289562) (lf 17114718383) (lf 17114718383))) (node (node (lf 81000834017446539126980612) (lf 95666572099630) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131404458762415) (lf 1026922976333217846) (lf 131404458762415) (lf 131404458762415)) (node (lf 1728595) (lf 124809066627110) (lf 1728595) (lf 1728595)) (node (lf 17114783975) (lf 1153022670817132582) (lf 17114783975) (lf 17114783975))) (node (node (lf 12147957909) (lf 15301927012) (lf 12147957909) (lf 12147957909)) (node (lf 93696104730989123407855654) (lf 13825212494) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2072795) (lf 1022439175163199568) (lf 2072795) (lf 2072795)) (node (lf 3326221) (lf 1153035867104346182) (lf 3326221) (lf 3326221))) (node (node (lf 999903581552427150) (lf 1294390) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 13356277955) (lf 138546787385428) (lf 13356277955) (lf 13356277955)) (node (lf 66527500755045) (lf 1153025967741452302) (lf 66527500755045) (lf 66527500755045)) (lf 3440955))) (node (node (node (lf 319495) (lf 3408249) (lf 319495) (lf 319495)) (node (lf 12550758563) (lf 11677630510) (lf 12550758563) (lf 12550758563)) (node (lf 114912724082829) (lf 124805710135322) (lf 114912724082829) (lf 114912724082829)) (node (lf 958547) (lf 972874287273082912) (lf 958547) (lf 958547))) (node (node (lf 113811198697611) (lf 442375) (lf 113811198697611) (lf 113811198697611)) (node (lf 1369121227708629008) (lf 113257751363638) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 64327135043605) (lf 846777891659677752) (lf 64327135043605) (lf 64327135043605)) (node (lf 2072701) (lf 1153030368069730352) (lf 2072701) (lf 2072701))) (node (node (lf 1677910037) (lf 981896878013235276) (lf 1677910037) (lf 1677910037)) (node (lf 101716906541208) (lf 125358687682646) (lf 101716906541208) (lf 101716906541208)) (node (lf 140202699612375) (lf 6051198665889813790732) (lf 140202699612375) (lf 140202699612375)) (lf 3293463)) (node (node (lf 11476983971) (lf 14631026778) (lf 11476983971) (lf 11476983971)) (node (lf 125907840344261) (lf 1022407284762116108) (lf 125907840344261) (lf 125907840344261)) (node (lf 811051) (lf 7231862348601457147924) (lf 811051) (lf 811051)) (lf 3211591))) (node (node (node (lf 79791760605869320014184452) (lf 3441023) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 95119232770189) (lf 12080037940) (lf 95119232770189) (lf 95119232770189)) (node (lf 100949364644900102929465358) (lf 1022413883174158368) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2056419) (lf 140751985180704) (lf 2056419) (lf 2056419))) (node (node (lf 5436219409) (lf 138547525812278) (lf 5436219409) (lf 5436219409)) (node (lf 1482805) (lf 139646433427510) (lf 1482805) (lf 1482805)) (node (lf 135804653084887) (lf 891816086956720188) (lf 135804653084887) (lf 135804653084887)) (node (lf 141304358953183) (lf 8191246182614638837816) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 50031738707987) (lf 8926265428) (lf 50031738707987) (lf 50031738707987)) (node (lf 68723570860085) (lf 126459138850916) (lf 68723570860085) (lf 68723570860085)) (node (lf 1585320401457250336) (lf 7674638245168773726220) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3260709)) (node (node (lf 8412526037914533249156) (lf 119857371414618) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127008023060679) (lf 1022398488803180558) (lf 127008023060679) (lf 127008023060679)) (node (lf 9224444023323630321834) (lf 999881586956779542) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3490133)))) (node (node (node (node (lf 548899) (lf 3391845) (lf 548899) (lf 548899)) (node (lf 3288670247) (lf 113261241024556) (lf 3288670247) (lf 3288670247)) (node (lf 14564270277) (lf 1022408384810631188) (lf 14564270277) (lf 14564270277)) (node (lf 7449927727) (lf 972891878788300822) (lf 7449927727) (lf 7449927727))) (node (node (lf 2885804043) (lf 810742499986800684) (lf 2885804043) (lf 2885804043)) (node (lf 34637770743823) (lf 8486430114392524308532) (lf 34637770743823) (lf 34637770743823)) (node (lf 44535523155985) (lf 1022431475628900388) (lf 44535523155985) (lf 44535523155985)) (node (lf 138554908639412) (lf 1153030367264423972) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 14161191059) (lf 1106004) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424759972) (lf 13690896460) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311374549144) (lf 1022431477776384068) (lf 119311374549144) (lf 119311374549144)) (node (lf 3383707) (lf 972891881472655422) (lf 3383707) (lf 3383707))) (node (node (lf 122606352326807) (lf 1144039658738401380) (lf 122606352326807) (lf 122606352326807)) (node (lf 69823216672815) (lf 9371909873022863589454) (lf 69823216672815) (lf 69823216672815)) (node (lf 9003074083391570215076) (lf 972865489971970062) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3408183))) (node (node (node (lf 7158066364012550996100) (lf 3506539) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3154485291) (lf 11677384750) (lf 3154485291) (lf 3154485291)) (node (lf 14698504331) (lf 1022418280549646358) (lf 14698504331) (lf 14698504331)) (node (lf 16040730801) (lf 140750239547418) (lf 16040730801) (lf 16040730801))) (node (node (lf 11611021453) (lf 12080701492) (lf 11611021453) (lf 11611021453)) (node (lf 105015105872015) (lf 14362001462) (lf 105015105872015) (lf 105015105872015)) (node (lf 5704933395) (lf 140754334040102) (lf 5704933395) (lf 5704933395)) (node (lf 1693419988264583272) (lf 1153025969352065062) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10256632912558071889926) (lf 1089656) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 31339772813353) (lf 138552290541646) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332690034775) (lf 15235481704) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260687) (lf 1153043563685855302) (lf 3260687) (lf 3260687))) (node (node (lf 158336117121048) (lf 126454441230390) (lf 158336117121048) (lf 158336117121048)) (node (lf 14161600707) (lf 981902372954128470) (lf 14161600707) (lf 14161600707)) (node (lf 66527500738601) (lf 140751985033230) (lf 66527500738601) (lf 66527500738601)) (lf 3195197))) (node (node (node (lf 1368199) (lf 3187075) (lf 1368199) (lf 1368199)) (node (lf 33538124898341) (lf 125356003328046) (lf 33538124898341) (lf 33538124898341)) (node (lf 114912724033677) (lf 124807320944666) (lf 114912724033677) (lf 114912724033677)) (node (lf 811091) (lf 972878685319659552) (lf 811091) (lf 811091))) (node (node (lf 7600842263877932630150) (lf 113258623778870) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 797232803100295312) (lf 981902372551442486) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12544308434414017740820) (lf 1022424879901212728) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1711436586065690684) (lf 140751985311792) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 3825410069) (lf 112159246712908) (lf 3825410069) (lf 3825410069)) (node (lf 94905178124558541550665770) (lf 139652339056726) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 140202699612319) (lf 972859992279531532) (lf 140202699612319) (lf 140202699612319)) (lf 3244315)) (node (node (lf 55528357437477) (lf 1294456) (lf 55528357437477) (lf 55528357437477)) (node (lf 1026932878448541828) (lf 846753702403866636) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1941731) (lf 1153018271562596372) (lf 1941731) (lf 1941731)) (lf 3342663))) (node (node (node (lf 1646727) (lf 1105925) (lf 1646727) (lf 1646727)) (node (lf 130304812916909) (lf 1026919677798301748) (lf 130304812916909) (lf 130304812916909)) (node (lf 122609573945543) (lf 1022424878290599968) (lf 122609573945543) (lf 122609573945543)) (node (lf 1728691) (lf 1153012775078117412) (lf 1728691) (lf 1728691))) (node (node (lf 14026940559) (lf 12482723847) (lf 14026940559) (lf 14026940559)) (node (lf 33538930286629) (lf 117660227125306) (lf 33538930286629) (lf 33538930286629)) (node (lf 135804250415255) (lf 118759873077308) (lf 135804250415255) (lf 135804250415255)) (node (lf 9445881521099734106334) (lf 1153035866164822072) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1270064576834265106) (lf 981902375571374166) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 1423205656064065580) (lf 15436021862) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 811075) (lf 972878683977482252) (lf 811075) (lf 811075)) (lf 3227943)) (node (node (lf 30239724216359) (lf 125354929586272) (lf 30239724216359) (lf 30239724216359)) (node (lf 7896134315035445444742) (lf 1022407284896333838) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7315693613) (lf 7674584207470803320854) (lf 7315693613) (lf 7315693613)) (lf 3490135)))) (node (node (node (node (lf 1335429) (lf 3359079) (lf 1335429) (lf 1335429)) (node (lf 3825541157) (lf 11543511084) (lf 3825541157) (lf 3825541157)) (node (lf 6107537483) (lf 1022420479438716948) (lf 6107537483) (lf 6107537483)) (node (lf 1958119) (lf 140751985098774) (lf 1958119) (lf 1958119))) (node (node (lf 13624254603) (lf 810743599498428462) (lf 13624254603) (lf 13624254603)) (node (lf 91277957943850287122137102) (lf 98964100251700) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12396644407632368042000) (lf 140752723410980) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 8121147479) (lf 140748495061028) (lf 8121147479) (lf 8121147479))) (node (node (lf 1220629) (lf 14362402902) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424645268) (lf 125358016593996) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12765696389844703002698) (lf 140752723673156) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3260681) (lf 1153043563148984382) (lf 3260681) (lf 3260681))) (node (node (lf 105014031999119) (lf 1144052852273938439) (lf 105014031999119) (lf 105014031999119)) (node (lf 140200551768223) (lf 1144027563506270286) (lf 140200551768223) (lf 140200551768223)) (node (lf 108203214782563847118798886) (lf 6936768483318561112078) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3178809))) (node (node (node (lf 565253) (lf 3359091) (lf 565253) (lf 565253)) (node (lf 3959808043) (lf 95665565122606) (lf 3959808043) (lf 3959808043)) (node (lf 44535388921869) (lf 1022431474689376278) (lf 44535388921869) (lf 44535388921869)) (node (lf 140753462198480) (lf 17181638682) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 1171471) (lf 1026919680013271092) (lf 1171471) (lf 1171471)) (node (lf 8781505959783715651726) (lf 15435874358) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 6107586579) (lf 1022424879364341808) (lf 6107586579) (lf 6107586579)) (node (lf 1024123) (lf 140751985229862) (lf 1024123) (lf 1024123))) (node (node (lf 118207768879251) (lf 16912449543) (lf 118207768879251) (lf 118207768879251)) (node (lf 66524279119913) (lf 786516) (lf 66524279119913) (lf 66524279119913)) (node (lf 69825498701911) (lf 140752723886174) (lf 69825498701911) (lf 69825498701911)) (node (lf 3227925) (lf 140751985573968) (lf 3227925) (lf 3227925))) (node (node (lf 10805829777) (lf 918836589168787514) (lf 10805829777) (lf 10805829777)) (node (lf 55531042021443) (lf 9372081021903331885156) (lf 55531042021443) (lf 55531042021443)) (node (lf 893027) (lf 999880487445151764) (lf 893027) (lf 893027)) (lf 3350935))) (node (node (node (lf 204807) (lf 3416479) (lf 204807) (lf 204807)) (node (lf 33538124849165) (lf 8486430111093989425198) (lf 33538124849165) (lf 33538124849165)) (node (lf 15906480269) (lf 14496325658) (lf 15906480269) (lf 15906480269)) (node (lf 2023669) (lf 1153024869437767712) (lf 2023669) (lf 2023669))) (node (node (lf 2214731791) (lf 117656670355510) (lf 2214731791) (lf 2214731791)) (node (lf 3959873587) (lf 1035947767908483126) (lf 3959873587) (lf 3959873587)) (node (lf 65426780905495) (lf 124809066774584) (lf 65426780905495) (lf 65426780905495)) (node (lf 9445872513900345131196) (lf 7231970454783723536440) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12416393367) (lf 981897977524863054) (lf 12416393367) (lf 12416393367)) (node (lf 103916399648939) (lf 14630715482) (lf 103916399648939) (lf 103916399648939)) (node (lf 140202699514015) (lf 6493974566855176880140) (lf 140202699514015) (lf 140202699514015)) (lf 3244321)) (node (node (lf 88255274414891845003001860) (lf 1144026466142371916) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 56630151028807) (lf 1022425976460066828) (lf 56630151028807) (lf 56630151028807)) (node (lf 1958115) (lf 972880883537641492) (lf 1958115) (lf 1958115)) (lf 3457359))) (node (node (node (lf 1646725) (lf 1294341) (lf 1646725) (lf 1646725)) (node (lf 130303739076749) (lf 112162266251316) (lf 130303739076749) (lf 130303739076749)) (node (lf 113813078204559) (lf 124809066577952) (lf 113813078204559) (lf 113813078204559)) (node (lf 8121131109) (lf 792723701350400036) (lf 8121131109) (lf 8121131109))) (node (node (lf 11879587985) (lf 927843786880041018) (lf 11879587985) (lf 11879587985)) (node (lf 93091568025198314593337380) (lf 126456320278586) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122609976533143) (lf 103361073143868) (lf 122609976533143) (lf 122609976533143)) (node (lf 9408965512754617893054) (lf 140749837238328) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 12684894357) (lf 1135024762902249558) (lf 12684894357) (lf 12684894357)) (node (lf 12685107373) (lf 17046683768) (lf 12685107373) (lf 12685107373)) (node (lf 1859779) (lf 1153024868095590412) (lf 1859779) (lf 1859779)) (lf 3522861)) (node (node (lf 88858040197222780681601030) (lf 783720898799976492) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8486466157489704943750) (lf 846754801915494414) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1941733) (lf 7305658333195195957270) (lf 1941733) (lf 1941733)) (lf 3473755))))))
set_option maxRecDepth 524288 in
private def p31758 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b6635f86d8a0ef3d3440a50138aea185c35590768cab08fc1ca865490bb404c42e507783fa167a32ac61b0d7e195283ac6850be61b4e35f86d28f271e4c3bec83d0ef941ce7488de105f63b9a838c4231e9d41be3a981728dab1afc36a4f5f847e3d7a134c2690bdd41b60fa82c505393e9630f86408cab1b4c7d286548fbf20f43ef47ab8a8a1b8a36cc6d90f5541ae2748678a0d31b1411f839106ad419e020804505a2090414250658f0a1ec27bfcf7f0cb9418e10a8cb297332e640374369854e0ab41b4506180de2e64058505f80f201f416b4eab8c421be2739c045008e39cc75685851d55417630f85a6a0b715747fe47f98ff221ac404856a903720f440d50598c26167238ec84b0e3a01ba3b2c7e7036a1efc3b25037a06e01ba81dc06f2076076a82bc81910a6218282ac75b1bbd414e0af808ca0a30aa4105474790ae1d1a823c8230ffd350e0b48d429083217c420865c97772eec509836f14012eee1b8837314f52ede4fe837114811c7e38f806e973f06d439ed0470e951c9e42c873c89fb1c9c27e82ce9733411438d4b97820e04e25c8cb910a6e14e429d8b9697232e445cf854317752e462a28547172115265cc8549176d2e3e29f8541171d413e2a28b4ca09b05840a2478b8f461e2a0bcc1790e4d34ae6958b808f33214c3cc504b8d1a210e42988430cb941263ad873190ae1cc2823c84b0ebd34ae6958b02a08b2164393504382d6350e07f808c9a570e4c5614cb79a8632dc2cd8d2aa08304040464b938a8a151c5c9503f8fd2135281ec06f03ba40ee3b5871aa0731eb43cb471f8e3e049c41d8740a06f1c7442587e28edb212c3b6503581ee0232819c16d011940c65b9902f8bf62882816c2d10c4a0afa815c15309c540a67a786870b821b42813c4c1076e0fda7abc37f1ead409617682eb1f913f5e364862f1fad1ed63da87c11005408e36486af0c4e1be2810c6c5072620427bacf750ff1407e07f81c09fff3ffc37c47f590a61fd280ec10301193ec63e087b4904720f44114fad8ba63ec43d848698d8a0e4c7d646e587ea169232ac8690f561b04372865506ad406e405856ca0333ddc42d5017897214dc28f50158d9a1b7c3338360a027217c4054fb38aea3eca808c6a30c261b8a807c0f501a94036119834ea01712842455009892618fa803c1730eb61d4e42b8752a00b1d847d0cfa100dd1e8e42587a28f4f201c3d350038972138a800c6030c7d3ffe3368360906b20d42e94ffd8c421bda7fdc6b10ded3f2e366867705d60bb47e5852a9ff31a1c54f47118e2221727fbc24b0bdd3fd62138ff381a212327f7c60f1fdd3fc6122837f1fdf02ec1434fed90d61fe2374c6c10dd13fae30086230c7d3fa630c86e89fb7188437e48118d4e1b9a389c713102114562fd8fdb0dc5144628880890a293f9e366839d0dfd14363668fc28a0f143433585069fcb186c36086a7072e1b927f1c6230bdd3f86219842f006d3f7e36086d10f0e3f7636086a30c261b922d0c5750b413f6e3c386d69fb31c0437c4fd787361be27eac2290b2120be2be858104151c5e38b882f0ba520c62e9829d1062217c3c04fd38ba6216c435882e9fa318147ca828305a2082a400c71310013f3e2a386c10c961b4442d87170ff221a4329464b8a8e108c30c86c10c96193c3718f730a3d1fee42f87fa9f9b10dc7e5c435006d3f262168429006d3f1e3718f739ee61fea410c82110dd3f162bf8581006d3f0e26085510a553f0635285490dc51f6e41e87da9f7f183c7c84fbd8d821b927ddc57b0d22181c2c84fb98d9a0da27dbc57b0c163e423c3cfa510d11c5638a87869043214c4104fb5847e0a721a5c34b0ba53ece1f085a09f6320f441a4faf81760a227d6c2df06ad3eae11f82df06b51b8e36086e29f5305b41a74fa78ff23e96435885a8f0b20f43c24fa3822604c27d0c83b0e3d3e7e1d783f8863f011411481c903dd0c5618a8667063d3e7602b822b055208227cdc73d02f321643ae417782f200340bb4ddf81ca06ca08ac117022a19e217ac2e506c10bc617882f305ea3b8a178cddf05e237627ccc04302ca02322d1c57d0b4617ba7cbc1c903d90ed602c83b5084e0fda7cac22b04520a0a7c9c1cf04a53e4636682450bdd3e3e02b822d01193e3611183409f1709043078f89885617ba27ec8590f1113e627e84f90cf11dae42c876a9f0b08a47c24f8782d207027c2c05703920832000c011000a000403783e30e321f3642b87cc8db31c5c42d86d89f071b1c30386910dbd3e067c086d910b61c5c3d5883f06ae173c32e4f818b7e170c32e83571eff210c42987ae9efb02042894f7b896213827bcc63109213dde43587aa9eeb21ac4044f738e2221b27b8c495083a11227a5cf4b0a553dbe1f880369ebb15cc34685f71eb93db6172831c8b1f15ec2c74f6b8e96212c39a4f6983a60b1413146538d82186421186e30ca6147a7b3cf4d10113d9636584c10a9a10c42954f638d1217ec1b986d29ec321b43d6c85f0f593d7e16e83569ebb07642c54f5b892a15aa7acc6c10ff21fec38b871110b621b436885bd0dc53d5e12283649eab1b04373886d0e221fec20f85fd1eaa195c28f4f558d82186c11b86e51ea7174c436834b90be20c21a4c34b010e0d227a8c67d0bf21b4a7a7c6c30966147a7a6c86b10d13d2e26384c9006d) (ReplayFast.packedGroup 6 0x189c37b4f599eb2147c2e085c90da21e1c37150f98d0e42cc7ac851f10da43e287fc80b10121c447a690fd8da216f437150fb9e9a147c87cc5c90dc543de1ed84e08fe30f1c34584b109a21fa43f890f589c20f6c2d250f390021482875c5a50b5617543158fd521d60822878c7870da543be0e681eaa1db1fbc43250eb83921642874c3af07ed439e85384952133426443247ed8bea1a2c25883c709a2111c3ed87ec9cdb1fdc41b4e699cda39a42348d98a1cb1f141e450e382ca0d1a870c7fb0a3d437e34390a6a1bb1adc86dc81310990f3e30483cf0b1d43664008836a1af0f1c82c50d582260512869c711109d43460af8144a19f05b428d50cd8cfe16bc35c50cb848a0d9a80dd0b32035432635d90c790321ff2862c37b06cd430e33e90b3109e1aea860c2bf0582092410650bf89c21fd43fe50bd84361c7285dc24b06c1148e85b85228f1f1c6c3c782cc9fff16bc2fa8ffea0b341646a150b990da1fec6a150b79f4e1b4a85ac5fb0da5212e1138219109542ce3fd871110b142c61e384b10d161342857c7070e6542b620f88389eeb3dd42b650ab89a242a63f7881ca14f17e436850a58cfa428e2fc908d21433e9c368509f81ee036284ec62d1ff54266389856aa11b12e4830c41f0a3d07ce11781f2a0b7108c28f505989a241463f587fca0531a0435b50178e361e3c1674fdf8bf23f7a7ffc3c70b0d3f662bd858f0b26198434a822f0bde099c0f54fd18c5a1bda7d7c7f509c13eae11b882c8913178c2444f819d7e166c79a4f5f875e0fea7a5c7050e1d350e20f8f4e972f00e483045158d7e1452435c6bf1f01217e029909890b31afc814485780ae3f42429c6cb1e9521463648ffe8ca7151c329484b8aea42321b4c6cd06d121263628f5e908f01345cb48458aea416241fc6c920b520f602b9050907708cc6a148398d86405a41ac60f1f5d20a63648fd8903f0e447d548118d8220422c3c5730b0d049601d81248b3b15d42ce41dd807a07720efc03d03bd076e01e81da879300fc1e443cb807e0f2a057c039015d02ae01c80aa815b00e405640b1807202c209cc04d027104f6026813c8277013409d4137809a04da060c04b0181031602580c48187012c06140c78096031a100c04f0401080e027820283ff013c0ff412b807604aa102c04f040904a601d8128824f00ec09343e580a20f921f3c05107cd0f8e02883e287d701441f543e980a20fa2373c6c10dcd167e2ba859e838f217c0e3481790be205a3b3c86b0ecd204e435881e8fe321ac3f8479590d61e52385c83b0e151dbe41d876e8e5720ec39547e5907620a23c6c83b0f191cde41d87368fa720ec3f247d190761f4a384c84b0e111f1e42587c68eef212c3bb474b90961d2a39fc84b0e7d1f0642587d08f3b1f043ce477f8f821dfa3fbc8130fed1fbe40987ee8fbb204c3ee482d907a20d240cc85310a11e4642987908fd7214c3f547cb90a620623dfc7bf0f9520ae3df882c8fcf1efc3f347d78f7e1f5a403c80710551ef640387bc8f1f201c3c74779900e1de23b8c8070ee11c1e42c87068f8b21643e247b790b21eda3aac8590ea91c1642b8704900b215c402477390ae1dca32ec8490cb920de423865c9067211432e4767907e19722e9c8390ba51c8e41b85d28e4320cc2e941c78ece071a037c72300dd1c6e390806e8e331c6c037470f8e3201ba00cc70f00311c2e38580188e1b1c3400c47098e120062383c70700313fa63608fe886af1b141ab435b8d8a0d6a1acc6c506b11b4635f86d08daf1afc36b4f518d7e3d42375c6c10dd5148e36185228a3f1b0c28f45218d861482292c6c30a4916262b985888b1715cc2c5508980a64222826c05520993aae3648eaaa01f014c807505d8afa417283dc4a120f53fc63078ff0a04f01648134f578d9a3d5a816c24120593f6e3648fda9ffb1b247fe4ffb8d923fea7eac57b1fa93e8e0218fa29f3f01647cf4fc18c323f027e1c6cb1f850bd636682f49f2f08a47cb420980ae0822105c0570415083602b820c8423015c10843fb80b20fea1ffc05907fd0fe602c83f887ef01641fb43fd80b20ff237dc6c90df51be636486f88dfb1b2437e46f78d921bda37fc6c90dfd083e02b820e83db01140f6452b8d9614aa1ddc57f0775035e02980d68b5b15f42d6414780aa051a0a4c0550291052e02a814a81b3014c06c40d380a6034a06ac05301a902f602080bc8263010c098414580aa05122c8c57b0b2116562bd85948b5715f42d545a98afa16a22d3c57d0b4d16962be85a483d701140f541f3808a07ca0f7c04503dd07c602281f087a7011c1e943d1808e0f421ebc04707ad0f5602383d487b3011c1ec43618d9a0d821b1c6cd06c50d96366836486cf1b341b34f638d7e3d8a2c9c57b0b25165e2bd85968dbf1b1c36f508b80a6422a587c6bf161d41e60229078a0cf1814833482f80ae20ba84dc25d04b235a2382c7050031426606980a1014617ba84bc06f024a1c9c38d509587f615fc1db8678a12719e408e908ea12317a4128824f0cf2131626184c5006d423e2f485e7014a3f12846c6130b3d422e07b84752113028c06a508780a6015c15e4b0f8d861b1458750858bee076413146e58afa1b92841c0590a0d420620e849508dd41fe6d782911d6d41f621980cd014941ee3118427091941e603a802703dd)) (q (ReplayFast.packedGroup 6 0x204e409885a9f9714ac21b8fcaa4a3130428247ab8d4a1eaa927c50d0bda3ee2926cfb110ea3ef2925c7010dbd492640b8588a1b708bc16b459d8d6e436c2ce524782060b5a922cfbd0b960d5a921c8190d75490635985a4a47f4024223523d8c3e18fa91dc6211ff520ce4168832a47346ec7de523790361ffa40ec7dd103948d616d8766a467200443286d6a46308e41ab522f8cda0c5a916c1e90c160a0a40bc817109d48ae0b5922982020702913cf4d1f794896174812d0631488e7a686e2a297182c8a5515f8d9a457a910c6870da1487e06f81b2a43b052490dc11b023219e2901c4270c62480a90cc3e30e731f5c39c52178baa178c230445f88be114c2f7476581da1d9290ac2eb049e0d9a909c12506821e9c3a152118b3608023bdc59b04020fa43eb877aa41f1d1c09b520d861e04c2905c6950b2d123e3eb87508913122424752098c4e1bfa7c0c0870a313d7e0458f5e9e933e047a4520784362e5a902c62f073e1bf2901c60f22dd48060b58518a3ff06046eb51fd8212474a8fdced90ad23b4a8fcc4070e3947de2ed85ed050543560ad90d4a3eb11e406b51b181e246c28f9c107024d07360e681eea3e308a4104406d80d6019c03681db0ee21d0c39691ef824a003405551e780d6019c007801323cd47b627a8148a3d7136c28951e98e5202aa8f3c0ab231a049a8f2c109024d478e23b84ff07ed478622a83d0a3bf003405651dd8ee21d0a8eac09123a9476e8228732a33304948cc8138a3b3020425640c5812203128eac0c323aa1cca8ebc10f02ea04e43a58756a3ab411405651d3812602ac0ba87530e49474604d80f101a9473e32886591ec33ef47b08356a37f10c42aa852a9edf13148df850502863dba8e6c22f03dd472e11881eca39303fc7c351c582a2120c08787350e9604e28dccbbb1522289c1b68b02a363026c05e43a78c46128430183a70c8546be1d180d1074946ae2608508a21b15148864a9f8d161a3433f8a9e9e0f1a7c29b84e09cbb3c2c78385691cb946962de8fbc9eff3dfc42443a78c46128421391a5091a121c1d38603046603d48d691a90bde090c8dc8f9d0de2169c8d851a98d8e1b2438151a58942188c3018643074e109c37987030d8e08cc1a680812371373e08781368907025406143ed807600fc01e8dce874f19a42be85810942180c21391ab0c46190c11983a707da014c8d681a5019a067c24391bf09f246ba1f6c6230942180c32183a70afa469425084270c46122c2be86692352103c200848d087647121d3c463084e15f48d283a707da120a8aec1650639120e119857b0b0210ec6968caf1a6e013c10d840d1816038c24e87e3090646d464c803d0e3a05341a644838af615fc230840f07a90fb6334866f0afa109c24180f5055a0fb406984f9013611821d3c233084e122c24382ad235a1bcc8ae83a6a38f348c657859b1a6d471623181a3033a47123b2c765093947166058d2d1a3232bc69b8c4118fe012c071803f0436054481b51c382be0d328e0d0d30da946fe262850890431a8c7ee8821108946f6040834ca36308cc21386c90de61bc424682ad235a0fb427c846104d6026c2f780d323523d7e044834c89f3103c7af43ed8466016421391ab07e20fb4046815f0a12199433b8673236213e41ea8460a377206443751b98bde0a941d18f9105ad46de0e281daa36b09cc0f651b398560bf464e44f989f217bc246826b235946c602c857b0b2213e42f786790396123405084c4a35f02ec23051ad855a03d416b51ab808e010423051a98afe19cc1fd855b091a067c2844379848a0de48d3c2e506cd4696154912ca2270d9c8898362a34317ec36b5189848a46848c451a3848a0d928d0c66706cd467e25884d4a33b05740a5519b824a46663938748a32f1a4c1be82e50dbe17741b351638496458a8cac2211f41464e33e86d4a3231a1c85a518f8bea459a8c6c72b0e81462e34d86e6a31318341c086dea30f17e436b518584963ee28c1c24506fe0d828c0c5e51f7145fe34d9156a2fb18a4372c6b30dc945ee0ec868d0b1145e616d8842a2ef0dbc42451758d0e1b52895c6930dbd214689588510dbd45ce34e8842a2e30904143516f848217ba8b6c0e5016145ae2598520a2d318bc1cd86fea2cf0f1c2c5516583d20c728b1c37b05e945861bd9142a2bf0b9484882f4a2bb0dfc122860f1f22456e33a8366a2b33f842f751578da21e1c3735155a1220d9a883c629220d454e34a858ea2a3173428f514f813600da8a6c5fb0da142de2fc90b6a29707a42c8514983fa0a728a3c6b30b4d45162ba86ab1085450e17283629f5718747d5514184a20d92864c339219144fe2df86d0a27b1ee439f8124a2771d9c42d5005a00a06ca89cc71d0e6944de04580870a3544d635090c2a26712c427151318cfa429a897c161029544b6116820e90a317542ee8850a257197c33386f90bca0d82894c5c50dc5449e0b4834ca24b200443290a68f171e2c167512385ca0c62865c37f219509f613e85eea2431c9c38c511f8102146a88ec687214e3e9c6a1511b8962134288cc24506c1445e1728678a22b21742b6511384960ea2888c7eb1032210c26a82f30d75443e2068227206f40dc24e510d8d3619f47ac510b8be61a143685109896643e2883c3f5090d441634386a5220743fc2b651018d5e) (ReplayFast.packedGroup 6 0x492460c5e925ea306494a88c10505306660981090e521cfc33a866305de0c740f28125029e470c6184b8997121cb43de87b90c1a0e2c2f48289050e2f343dd822f224d2e2639687bd0c1a0e2c2f480a705120a1c11792eb0f760c3c893819090af053c08381368f7718342f4838b050e0a2497582ef0cc619d43dc82550d9e0c640c0837786ee31d23dcc57b0c1a198c1c585310afe0f5c2f492f50dbe15f42c082550d9e306442b8289045e4bac5c4830f025a1ee46808c5519da2f64668803f081603949778159044e1ca438e804f0092329c84782ab04151ee6306838b0bd2215c1448c1925d61b3c29882ef0af615fc1eb82550f721eea632c32506811eee62c8bdd01ca024c1bb80ab0e561eea3dcc6cf04aa0e2c60c857b0c1a198c36f85e910ae0a2411792eb0a622e241878c6505de15fc1eb903d06ee1ee43dd87b70f461cac3ae857d0b02095431e82d10416481c7ca8159044e0d046ef832517a140f636782550716306430686630dbe17a442b828925d619d486582ef0e0218f416883770f761cac81e9207979631740728443016140f61d192ef17b53e565ea92b501ca024c0574c65a5e231925c4c2ef0af615fc1eb8f950afa160412a863d05a2230c1058b8917d2347469880e50886481a5c4d2cf25ae03b481e8b8919524b646104b8981da40f42218b88a07b2f1c5e8815520792e260768b89178e481e05892fd0e592e262be815517122f4481ec04f04364c025c4c0b10e521cfc3e38125000e00545cb83c90b6e16c45c44f958afa15ec2bf83d70b0209546808c1f19da2f64205815501ca18f41688cf50416110c9038ca6918b106428d48c18ce619d4119834f00e6057c08e8fc490af198c33a838b183209cc306818b063a15f436f85310bd2160412a86cf05a618f442b88c1029a05640aa834f183523062bd857f07ae230c83192cf118230546158c21182e3e5461248c18af615fc1eb88c320c640f43318675063a4bec979804f11820bf464348c3a5ba34742048d30918315ec2be804f118a230446185af1965418e970906319394bee2bd857f07ae03b464b8d1705fa4afa979d2cf0e363e843b8874125e60bf4092801303b54bce3318675063a313408492f319160d3c0b68c98a5f30bf48db503da59e34046478c1f19da329c67a92e125ba05547cac585009e0714076903c983315ec306838b0a6215fc1eb85e925ea09543678287050602cc0c58f95183144f60aa8c2698334be497d8ca1260a30646718c2b046244f2982c5df029a055461393038a364bfe20c864298334b3c97f8c1b1842305c60c92950816013c07582ef26031c743dc8376a5ff44f404580870462146c66f513d8af616040f782ef25fe44f40848107185d4bfe02a8fc5020a44f297ec7bd06ed3e562f4857d0b023e5410652fba59e15f42c08d01197a334462a8c1f19da08940758231252a0554084840b05de04943a08fa1009e083465352f98cea15ec2c08663066a0c640f790790116021c7e2851b020a33e40ac833525ce0ddc3dc873f024a309a97bc0f10136034a97ac04500820a22979c15525c644f689e8376a5e3340433a857b0b02198c177831706ee46d43dd8be90e564bbe07292ed812602aa975c57b0b024732974c1670a354b9e66f8cf905f2309a972c19b05854b8e9718c1f05ee3052971c2f905f6323a8aec34922ba0d32970c2210436321a96fc03f007a324a96ec40d0816345a81dc1c520754b5696a8718a5b703940768be0a40f013c90352d7a59e309468b8be1195a055420580e525ad4b660aa92d7809e086c8f7c71d0e321ca439391eea5ab1c9c09552d388ba0f5a968c73501854b3e01d803f18414b361879294a597026c06b4ca19942331410b8cb29943089410d8ca0a547104c95152c998fe4b1e69685691a694b160b684130a354b0e0418081069d4b06044808b069d4afe5418a8b078e29fa95ec0e5012602ac95dc17903694ae6907875aa56f101438c52958af6160494a52b599b6335c2218bd4a56711e41fc52b18b0a31da957c151027130f6028804d18794ab60759016a55719a4339857d0afe142c284847707f10326064848ca553174429252a788f64742290c53709721482952c57b0afe0f52951c57d0afe13b41fd52a188aa4a7e20a83d2a53b0ca4618529b863e0aea94cc0fd09594a5e3b9870ea52b08c40f745498dc22e442a4529385a21902948c7011ff9452e34a914aa50f01349438d90a51f0c7c93c928d8c16163a8f6c16123d94a2e0b084f525094a1e0288db1250e13d46db5289875e0f52943cdb700a236c40b092858826145a941c43109194a0627d85030cf149fe0dd875d0e4e049293ec22d041949ee089815b02913e8e0ad8fa2a4f307240f54ea385323a8a2d5c22b0b553c1e25c8f06a4ef0bac1278360a4eb05142868148879b18241e68596a4e7183c14452718c7618dc2f7526f80aa014c0d7526d9f9649a2935c8070e8549a69338fb89f9719dc7e552678bda093c1288852a1f312cc2a390f8a20f109c2509106a447488c42652658e0248ea923c22b248d498e42686ba9eb31a9425c8f58a16f42dc8465261a1e21b8a324c4b924b9191e32485d50c8d497e19c8efaa4bb1b447d3905aa4b718b42af8fe6a4b31fe482d52578d3e1b4486986b6a4ab00c410452538a9e1bfa0a5c15f0295))) (q (q (ReplayFast.packedGroup 6 0x4f06259852487730ee426553bf8576403c16153bd845216427eacfd504194eee04581eb0b214ee636184b310814ede1a6831aa76b03440d64ff38c623fca9d9c24b07323ee2870c7ab09721514870886ca7631814322479b865e0a743c2879aa0db187c321906d20b948be32f922e85eb092c17a41478226051a9d7c625275b0b447e6c6050c812b5634d86a715a916262f986850b110ba633b82e91f9a14aa7dfc42b1f7d4eae8ae8316a75301649ca43b7876e4e529d3c6011052197c36f53a58b5e404a939c2410c0a17ba8e6c60f24e647341434523883e148a80ac60d048a40523bfc77f10cd43c68788fbca4630b741b69230a7470ce435086b89edf156c7b751558d9a45527a9c6c11ea5049e0aa812686230594188521382ae484a3bdc4070ef542463669090a12b016484a524d8d4e49320f4c38503d14e86343911aa38b043c8e24b9f821e2e7a79dc69b1e754e7e0a881b4a73b056490f51cf8b8a473a9cdc537203541662599058a1af1a2c86b539785be4e5a9cac62727294e060b093808257055c095504180aa4102978c15725e14c060719300a60f038c98352fd88164bf2057c0e3015d4be610a92f8a3ab03748ea521184364842866c69d2199071e2bc81c6a70b05849c2509f88f6427a44ac15b112946de10a91b6a41b0594906523d8bfe48f28f1c41123c546261c09188818b037406251b5845e46d2425c6a31095211e0a78846908b1a8c422483f8d6220fa41ec22b107920a63108828903f1b1440f537f81e24dfa95ac0f525694a1e0259286a513103c94452cb81e24b2a9ccc417254948263579208a1d3103c8744f9f881e3e7a7cbc0451f2d49361c9924d10d14e5e11c839306ad4e5635785a49ea715d47a98fdca6d70ba49b55393a04a0d9a9c8c69f10854e3e3808f82a2e30b448b8512b9f62219c36a43cd837e06f404641e98d2a07a441a83cd048e090c01b82e9025a0c721c3c38722554e3699885a4a71716f42e18f60a06708cc819538987a600bc05e5387845e07aa9c2c4f702914e0e4208797065d4e062758148a68f0f449a383d4a6ff026c8e8863101a5427e0d0909ea6fb07ac8a981eca6f7022c042862505ad4de610d858526ef07140ee53758c62122a9b9c695079d479e302864282f305e46ef406da3ce01b2095c2fb02554dc61489206a6df1e343b0536d81ee035a9b5c2e7006d4da62768562a3e307248f85367875e47829b2c47b26c703dc25653618c46109c9afc6030bdd41060ae9040a0730b7c199903906ad4d763588eaaa22f1b3488b535b8c06109c83d82a701ea217a9acc41d088d49a62bf857d0ce619a42828f6b88220fe2160c483021e3daa15cc2c10bca0ae2293c6770a4e49a279dc67d24c136d66da8f3b08d23cc29abc61f0b494d560ba87530e754c4e20483ad08ce4c4a8f9c14f23e54d4e27f8146a6a34114995534f8bfe16429a6c5ff0b254d2e0438083038118a61fb862907f54d2604880dd01594d1e304859084df09bc2f75345875a4c9a9a1c1c503fd471604a80df02a247148eb8539173d4d06209808ca6030254980530d807203b40a8930ca67f10ec99552bba57602b2953c1a1254d4cf63eb806ea67710ec056533989da144a145c16b0a350a0614085dd0515049e0488067208a1c9c05683c1024d4a6622c9298a66f123c1f34f6b9ed604da99ac5ff0b1d4cce0b6834ca51b07ac94681eea5734ae40d95317a62e0492998c3af081e0f42997c45709594cb620b8512a657024c05653298d6215649795327880a0f8a5cfc151173e04e2992c16b01e60702991c16b03814c861168346a63f0374221846b23a94c7604880dd01854c6e2ff8640a633049c98bc727262b1d740d9531389ba0f8a44ac113033e051a449c89511260232988c62d0df94c3e20c8518a3f301448fc401d803a0094046530d809a4012985c419020212b2188c131060a0c4433c46298c52169a8f2c15523c9027604e809f0bdd4c2620c816109e2144a983c46b018549e614c80c0845308a493c53058ebe06ca980c46901851c7e01d871ea5fb0eb42cd83e4815f024422180aea5f711d423e85eea5e718b437f509d8cfa1b4a242c55921390ac623f84850bdd0a9e15382b10bdd4bc608482fb0249319610c8c64a5c71c6c3d38340a5c305440878b9f026d12062409088a5bb1b743814f7d810a3df296cc215038a077a96bc2310b214ad605082a701ad478620a91e0a40f0254060503d81be47127cac4b324b132064ed89bd072626ba5c4c39315751eee9718c8b19a20bf460d47b981be3022396c7cd07c90dde306866307161b7c2f4857b0afe095429883d70f720ddc3968c770f76062c5c447bb8f720e2c3968c7518261eec17782fd05f231ac94a8c7097130a1c5e68b890c7a31ea5c4c44301d202c23ddc7b90e5a320c396838b032202cc3dc860d0bd24bd4339867518fe1eec08e8fc5118301dc039851a8f7714442ef85e70cea15f42c0866302c24a2c278851b18f232040458419069a083463d8487063231b4233859b152d1cb63068663071617a433a818503020a24143822f25d6449c18c43778f7218341c585e904aa1b3c39687bd11822e241448287045e4bac1bb91270f750dde17783769713061462548c18e521cfc3dc860d07162e240c280b3031631d46098109118231c460cc2f902ae) (ReplayFast.packedGroup 6 0x2dac4e88d110d7e14b47b28fc31c6e2c74597841b0bf2429c30c90f110c60d54416512b8d7e2104421886d10c24692838cb6b15761a04a698b4d096244ac57d90710a6a4f5c90489d10cda2d9c2ba86bf2306515c50f8a891ec648d442d5071a2ca2d64a698b4d096214445b58abb0d421a0485987f3109e400c27089d120e21abc5b383e1165e157ca6a8f1aa0e32dac8958afb22ca274492d944f20e145968958afb125224ac4e8855724d942263f987110d024222895d4d3169a12c45b586bf15761a8434082df225614d49eb92090cda2d9c2ba9145207e218408f908722161b5450f8b6506d60dbc8b28a88a25744ac5ac8abb05be534c5a684b116d61afc34094c30d5e2d9c8a287fd10c22162a61cabb16d61afca698b4d13a244ac5ac82df27ae157c5978621283e530c3fe512b95760b7ca698b4d096214445b586bf0d02535c29a920916ce451489554d795760b7c25886a10d0227442ab8d331e3620dc3b387f7109a4fbca6ac3270d75534e35893d70aba27428afc69306fa457aa4ac6c30dc621bca4a886ca9a312c4a1b54238fd61a04a1184d8a99f1d9c3f494369ec30e5430d823f1ec140fe34084b10ece40faa66c7d30f49532e42187fd0a3d414626a90510a3d53262f682bea98f1a4c1c486dea98b14bc5ac54c389621a0487a93f916cd530630e841d0e2d506e211941aa76b15549da4faf9f5e21baa5fc0ed297b089c80254bb8c0a0a128d2d1a50da152de28887031e39500621b852aa6e315d4a0052c58b5e45ea850c54513d141c634093d716b22cbc50f85350bf6428483851918a124b1428750f58d3e12c43fa90f4a2572184844d0a70a5a2c72843c371232107961b7912a83c32184885413f81c24dc205bc6050a9e1ac42608385289209041689067050e421c14180b703ca07840c594ad1eca0ba484494b7057a047409f8f85003a0fbca3154b98bea528aa5bc5ed086a10dc97a8036a96b1a442c854b38d6219e2a58c5750c2a3f4a0f1c59703c50c1e1838678a95f105424353d78c421bfa286d3d70a1952b6260854f0a5552ae17290c5222617b428654a98c5e494aa53c55325e552967bb9230a4a71ac492954a3866a0f1c34087cb0fd6459c0e98315023e13620a3c15b028d52863098f52a17342e4373549f9f7219b437f549d8c3e4e32a4dc6b322a920c62ba861703fa20c27e3cfc71a854e369c6858ea47f17d41e3841f0c42180494885351a861ffc3ed923ea93320046a154978a8e41c2a4ac8430ff64542a49c6230942190a32ec6c10cb952462a29108a91f186c7de5227a44e216aa46c7110da93e2e36586251f1549167b9905aa39f1ebc922465da39e19744218fb1248b21bc922548b9fba4fdc43651cf8b9e473a895d12b10913fde3128ff6a4e718949395489882e146aa43c5090a0e130c1fc548584560b5aa41c6c90c5e3fdaa40c5531fa151fe2ae84caa7e74fcc430547d873a1bf2a3dc54f1ff54f562ab839d27a951e62ac9106a8ef1ac42ae8fe6a8e30e14a384ff58c42157c2508ff4a8eb0b941bd90baa8e712842138460a8e30b441208feea8df10541ec546d834e1bcc0d44f758a723dd4a26519b820e053c8cd546b873e51a62af92f2a8cf0fcc2d254658702446285dc39b217548d63509234a8c7189c2d2516f8c1a0ddc8b75461882e0f62a2fc49309115126358862f289151762ae86fea8b7157c90454498aba5122a2cc4950a721fe46a14597808e01142cb41e383c61642a20c3bd2881515e1ce9160a8ab06c40c8545385ca4552a28c6b10a09513e1ce8f56a89b14e4838544b8c5e51261cf86fea1af12cc86b5447a582433aa22c3e109c1510e25893eea8831fac268543fa0ae459aa1ec5750c2a108c416543b83ea41728b9c57522e550e62ff86431ed33da42c85437a8461342a1ac059098a4a0408e543382be4032a18d3310b1d50be174942d8bce19e2435c2df0d0e21aa174c2e705d150ae9b58678a85312c49fc54278b9e19641ab486b896221aa862c2e521895096206871ca8470ef42c7542184960e641b2541f8a8641c2a0ec41d1059506e30e882c90d71ab4435541980ae01642d654178116082aa0ad41310c21b52a09c6a127e549463589250a82341240da52bb8126039495d519ba33604daa07c109024949fe084815524fd135e01d803f09ad50361c79208a7f315d49fc50a988623fca2c5d0a90b15502e25984d6a813047c26a54078c3e479aa02c4d10fde20daa01c5750c2a20b2a00c6150e2d4ffe34093faa7fb1a049e353f78d024fda9fdc69f0d6d3d2e0728f4aa7f31aa442153f78aea1a749dc53f58c4e1abc2d353f38d02490a9f8c41707a102e605c80b501a54fbe34f84e2a2cb1a548b253ed8732458a9f5c20727c94fa62ed86429f13180c7c451798d4245e29f3d3310b254f96359905ca7c7021c04082d6a7c303ec05e53df8bfa20b29eec23305ad0ec61d88438a37b020c8de53db84960d929ecd2671f960d9a9ebc5ed06cd4f567dc85e50bda1bfc9e9c66b0a554f461cd9184a46f15d435581fd2705149634583c7246e12cc20f8524a46f48dc2c553cf87620f5a9e6c2330699078e0f18036a777163c9dd83d0a7970ec41e853c987320bd2304c5910b2a103c1d7860907a14f1e34f86baa78b074c2c843f380b20fcc01b53c38bc614aa798c3e11e61)) (q (ReplayFast.packedGroup 6 0x538629f86810962135c8e74ba98a7e2ea2838c61920e1537e35094dd86721aea8e7c6a10d6e473c35d54d78c3e163c22a8642a83b44ac25791570a6a14aa8e7c56d0ad603b420691cea74743fc2b551a5909e21343888f4d23494dbe9b781b2a48b206492251598c4645629cbc04f009a0cca9c5c5f9283907ee2b985f503f549461b893aca49b1a84340908883f71b1430d823f1059071e38281fb038d4916a5186baa39f0cf419d9004a1130b7c362853b096642228a8c0eb200943c682786810d420b7c36284db0a7e12c428894d720412ed69c58547248921d630f9150870f18341c3465da1160af2180c36b21e24eb432e830129ba2a4232ec36b29be4eb4878865d04724e5c9268fb10c22184c30c8875204214fc5da8b8c86030dac1c982df0d42473c40c87990f223d8432e83390d064e8c18082ff06620cbc10d92510e8647ca928c1c524a12ed65da86e51751537e1b590f1275a2daaa6ec385144d536e2f682bca75b1a8433e8868a48714ec83050f1a4861a0c87852518ef21dc410090cd03b9490e1b5839305be1a848e790f10672490a878c389150619761b5868121e24944350839305be19742598b6109622d54a6d8f6114b61b8431287032759536e1b58a270472493430c8f65166d49461c492509eb715047ad52518d020dac1c986a105be197492884b30a5e2a1a9c5c6190a8e1baa878c6a110d1298e30d8a6290d30b7c1c9938b0da621a487854d184820af2a61c5db0bc61902531c61914c516a630f85a8a80b15cc1e39404a903050c0d553d3825a050c08e504f86562aea293c68129a10cae195904f27a6520482783830a4e2d642598b6d0d825204494904f0d420cac3408f8316ca27442b9839914aa4fbc4379179232e2a22293c5272901522e12282d6a903522ca408b6ca9172dac82786a106561a04a458b1d214e216c7a693ef14aa0e644e8548b92521a84a45852d16b1522e87c8b2f2003188c25090009253413c4948383298524a6827832b27a6530c4948b5916da4f7e350832b209e27441cc8a5527de21c430d86c3071e14c458e90b9083e15142a38b4d165e188c3728b670aea522c16c8367219608d49ef8a1ea9871c0ca40d04f06564f4e1ce89d09253149c827892b12520cac38186f327b1078e34a81e2a09f413c1b593d315f60b7c195838f0d020e2c1c48a1f15120ce491887af0f220bfc0e981d91f762d92827d4c327a63e0c5b28573209e2bec16f86c50d421a042988b1d29022d6425988430ece1ff440a8d431ffe14d48808b66a9874f4c380904ea90314bc9e9cb6b15f60b7c195838f06aa287c82786c50d421a044e8839f14aa4f4c5ac84b3227607945b2914b15114f4e1cf8a55047e0e3c1aa8a1f0d8a14b458e81e50bf2429c544885b22962d942b9913b298212bc8df8b2ea09f2bec19583a327a6413ca6253d386562dac38193d2a1e34e2c87853e7896644aa9e9c2df071e0d549d78a1e90d3216c2e58f7710d120ce11f94d8903f187c92047d98f0e442a3e5c0252985174e2a9843127a6520224bc6b327ce4902225c23f05be1b142b983c70bea20cc39087170ba612dc3e587d91f62463c9ac844b103e125c1ab54d98db20d5a24bc49704be474a913c61f263544ae89585bf0b8a489c36854d790de34e442154d58c3e43d2a69c681233d530e0398130a96f08cc7cc54138d66504a89dc5732276442aa4ec3f1077551161768362a863015402981a6a77b197c9de54138c3e17fc2d293e7a7ce41728a8c5ff22a14f9e8f893e6a7ef1acca1d53ef872e523a954c681299d494619c839305be1a6ca0991cea2cb07f43d78799065d4546a1885a8a02b1804348949c8373218442d88431fda45420dbc1b700c606e27f5d0a70f0e3f02686c15f0291334e11f94c0906f153c92847dda5520d6a1aac23906e2421c80c835686570cac1aa85278a3a53121aaccd316da149c5ac84b30d860d541958abb0d421a041c1853122ca40547c18b1d143e2d9420f85fd0ae60f1c41b88010fba525c2238b2f09263faa669c52706aa0cac428c38310a1149e5ac84b30d862aec35086810a4e2db49fb8cd30a222d342a28d0d102221bc3fa881910864fbc19193fca7ef149c5b6835506562aec1cb8a55246b092c8afc38306c9334e5ac8355065645942938b6d09661b0c1aa832b15761a8449589290d02522c5b386b322be2a241a4833919a650ec9c1516587060b641b15071883a4f7a1aad07115f60d54827c4b315762db41c982df0d421a04a458b6722ca151c597917d209d459616f86c52113408443788430b8a52527ffc6811ffd41c65ac852f06550d5657d83550a6a0cac3808fda86ab0cac8388b5906aa1ac441450718966274455d82df0a4e408c5b393f70fe63f6c55d86a10aba157c5a69445165d149e380832a86ab1b1428894d716990cae495892906aa0cac29a926d065614d41aa8b6b20e22db455d86a116b243e459789d10a4e0e5c52a824b01a20d94688c1870359149e8388b6d16b212cc5b583550e062aec35086811a2244ac8b082db15110cae1aa8b6b20e22db438186bf15761a8449589290d0244245ac89d11f96149c8df8511169a52dc59784b121123f0469c84e310de0cac4214fcb8aa23f2c927435596d641c45b6870315761a843408afb05be0e4c68894b706aa2d64259912a86ab) (q (ReplayFast.packedGroup 6 0x153c35892910a5a2c943109253071e250428e944914b63d947e18b370bb6106c30e844b21122dca4ced0f1133a1a040e38b8115562a4a878d0f10bfe05bc0e389492112276a878c99d02de071c5c08b750be6442c43187db06563d9459c90c90a5a2c9a864c3c7174542267e184350aa21304a0086950b2e0ba49e981e2a0130f1c804506990c640263ed8ba29ef316bc7ff881720511f762d787dc9783021488f4bbf81a23de25d1c49526b12676297816e925340645d448138b261ff2386c6810b2624a4421465d90ca1c4c804856a82df1a0432e899d155618840b786b10d420b7c4918a870e1a294c1c88355143a0e148a58b5b221617cc3cb8861248a2d74a758b1b066a169c8f88835062a090c123812d28cd1c364ce816f0e1919764ce816f0d02188435886c90d420b7c1a88b610e0220a4300883f071e531c1d08a8706721aec427884d0f5a1e54918832f143a07d4168916f0482197432247e5812a475a3eed0d320511e5e885881327491c36a2489ce8b27181c34886810fd650da0b7c6a10d0212cc195862105be1b142c98aab227605bc4d689d30d2a17fc5d185750b7e2754368917d037214e44e4416f8d021a8425986c505be44ec55586b109b61574a2486ff071e0d543cb85750b7e15dc2bc86d110c2216c3f5879910323fb47bb84d709a24e5c81486bb0fba102c19d817102de16e4403870c8f2f1a8434084b305be1b149dc88430ece1e5c42787af0ffa1fa481486bb0fba134426a833d067605bc2058449024a0ccc3a087e50b7207f45198a57229627f22c9c6810d42164c4ec87010c02121419594c7139226b4864944c8b27188425986b10d0220fc2ae94490e021bfc52d832b071e2efc2b9857516e62de42ff917d20ba2cdc8f8944d0b2651043fe4bbf8d421a0425984db05be1b149dc88430ece1e5c42787fd0fd21aeca2684d5067a0ce459b844922fa0ccc0fe8b78974712cc9544b8d867228ca555c6a106720dbc8e086ba933b071c5c68b630d021a8416f86c509660cac4ce913b155615d42df85cd0da2218442d87eb10323fb426a84d120521aec9e0840b067a0cec19c816f0b7249ac0924aab8d021a8425986c505be44ec0e393b91086213c43086bb214e453419c8bae933b071c5558575178245f44ce8ba31fda5132555c6a10d0212cc0e382df0d8a4ee43b3884f133a40a45e085af177e17fc5554baf928a25245ba8b27152607a4514499f8f7e1d14092499d933a267c3408809109a473c29c917d17452ea616f9068955712cc34081c70d420b7c36293b90ece213c3f486bb09a20ce41de915315552e3619581c716c6180434081c70d420b7c36284b30a622e343488b2728b22ce48be8b7b0aea533a5c6c4b30d02071c35082df0d8a2a565ba9405164d24a62b98b749243153c26094010c42494c1a88f650dca512412082d101aa0af2372c3a101ae06a2224c10723310d6e11f835683f70b441d141c78dca071c810835b065607ec1c98fdd08911b960e3902103f60e4c3508fbd0c320c021adc1fb038e0d6c81044498a7614fc5ae917d16950d6e59f853b16790c06596853b165d07ee29783930d42071c7de85bd27de0c0416f81fb0d0211241ad93ad24a20dbc9f38a1d14a62a1c12094710c0a0b4458d8283245a429c0e9943f16b511261ad925103f61a041c986a1038e3ef430c86110b7a4fbc37082df0e0650742ed8431142e4a4c526435b87261a840e38fbd0c322cdc7ee8b790c221b9487841fb83f624841c986a1038e3ef430c85bd05be0d6c33e844886b7071c81083930d423ef430c835a9243071c81084b524a2287c29d8a1c896b2dac29d8b6086b72ebc5c68f65175107ee1c981c706b61a847de86190b7a4fbc81086e105be1c0c22481fb0a762cfa224cb47165210c4a0e435b8cfa19fc34194e516e507ee9d78a52838f071c340864f29ce21b43fd85310a5e11220e3d08929ce14c4494869305de07ec16f86a1072621bc3cc939710e61c4c43687ad10321fac43883010d8a0cac926852f143a248458d86bb1eb608e4a7094b90bfa0cf4596835b16962d6c8be8601284652d45ae810903a615d43099145024a20b425a873b0132071a494d4e705be1a841c9886f0f324e5c4398713103214bc59e8913167e14ec8e741fba9ce21b43fd852f0a6207ec327868108932cf458b9243167d07eea738a950c1a531c298852f10de206418086a1229607ec494924d16b62c6ca5c86ba83f70c0454a94e70c1a452c298852f10e21f6c59e8b171682107c2fa81fb149e090431282d1050e029c224849323cd2a56a73886d0ff6422432786810d0614c454a852f1532490c54d5089a9de539c18086a129e242249ef54f190de2064a6f8a82a9df21bc40c86a129de537454354ef8a5e539aa75c8190d421aeaa73c86d0e220e4c35082df29ce19f492894eb14324f9c8538a1d0a5a2852a75d4e70cfa0b7c350839310da1c44a75914b29de4f9c8858b40a9df452c436871129de442c5ad54ef8a5a452c33e886d0e2253b6853910b163d53aea7393ad06de19f4436871107261a8416f8a8327ce429ca74ca870a5a29fa1e9c3af07a5539ea7494e7249a2d1aa73d4e729d30cac5d754e7a9ce43c6370870316aa43c45a352e5833a4b92a73cb610a5a21cc3898b251eca3d6c59b54e5a2962a42a71c6230915) (ReplayFast.packedGroup 6 0x12cc3618383232e3e0c54982db152907562988b2716921a045b681d5048a28a42fe824b046a25144a4852f16c612cc1c186c30db608ec5ba8a951ef2435c16c8b7b0a6e447a11dca5d164e107c5a484b30d86164c3fe90ad16ae504c5bd85750c2e1c820eac945129214bc5b184b3164e2db41c192150d861b341b382d90cea0bb454a860728b2456459c411192362c140888b6321ee2c9c2c7867d129225140ea837b27b22db429a90e683ab0ed435081d510c2206433e86ba83ab43dc8988b268223163c0888a5d0c3a444454982db076a0d2487b8b270cfa1afc36789471286246c35081d516da1c0c8988ce51c66218c0dc87df271612fc25e823d2102025c8a941d58476163a088d11115260b6c1da90f7164e17e42c7867d12362c14350912506d60dfc3698a2910c21e4417f81d513b64ecc17582ed022208ee29c8b6c822342a45ab85f90da6216c20e86bf128a251c4a185230372044425e9153011e08ec9b88b7b07e6207a8a9c70b0eb205ca892c91b160a50844ed5111a1ee2c9c2c7891b160a0dec88891252792276a892c2e506f610742fc867d0d7e29748658a291f5615cc2ba865716ea2dec34a91251292251482d8543223f526c5ab5111a1ee2c9c33e8863214d409630193b30cea40947fb50f7a1ee14b45b150f7a1ee28a433e8b6d229a216c7f6858f289a2d2287bc58f12362c1435082450a5a2d8c5b68b490a72430c86283b48b1f19f487b8b27214e218440c891b160a1a84888858f076a1aea2c7c67d214e218440c8863103617e459c858f066a1aea7c4c4930e0618fa2c7c37b10321fac5a4858f0d2a2dd42d794a316f64ff48be8b568b1f2d24172837b062e0c640e9811f1f12534c5ba8b570bfe163ca5583bd28162d8a888c67d21ee2c9c853886110321a848148b48a1ef2ce43678703200143c625c854320b542de2c490572215203e407856a97332e6497750a98a8642da7b4c5ff1ed2489a844c41f105940fe7dd82290b4d40262fb92c49fef1b347fb4f898d16459a7acc6cb1f11337629d8f5898bf1a2c8c74baf8c0651ca5d1c6c722dd2aae2aa90a894471c049d3499d82364e0249fc683222124ee3018640923702dc0e38b48902f17dc2d7917b102e433248cc5f52191201611c89fc8dcb0b7c8b28ba88c13028c1d8454b872226aa25bc65f25210ed619c8a9286771064256432b8942121a05bc3b5067612c405b832b15090ed61da868106720dbca0a432fa3e21822195c33b096212cc05b8b4b076a12bc1978681065614b458c90a70bf2218c3ed84b7169e43243728553165512de34086a1076a429c43088190d760cf4432871310c61f6c2fc80b7067612c448c891d05de12dc25981c70d2a17fc2c79423077a04945d1873b239e20142a546e5a19214ac2188b2a892f073c10843b5816e0cec25884b316aa14bc5a542a98552521219dc681076a2aac35086c505be44ec05b8511092e15d42df86d110c21fac40c84d509a21aec35b840b067a0cec2dc88270e4e04940848c5e892f0cac34083b515561a8436282df227602dc42187fd10c2429c8a686d10dca170441c87dd092e53a23eecb5b0e1b14b458f46e5969e246c48f8a85163207a450d44978bfe125a1dac0b70d021a8416f86c50e1a0ed41a48a9106721aec42788410a2233721dac70d065e02dc1da86e5209d0ed631086c90ae615d45b98b790bfe1a54357938d28c6169c2c89373076a535c2d182a323e11b9605b870d16aa24fc49d86810d420b7c36288431082203442786e516c227648e7852d0a7a2c9459b9405237e2dcc33285ff25511c3619780b70c021c04a63870d0a220d2434086a105be1b1469c8efb0a5e210c420903f06720cac406884f00762a1c45a86e48e1b0d24542851124bd149e357910128c614d487b432f838e02dc19784b116ad0cbe29380b70d02071c35082df0d8a2d5c5938a950bfe0cbc5c0869106564aa438685cd0ffa14bc41c8b62865f17fc0e380b716ae1a0455590a7065e2a4a372c537239d149e29381c705be14c4301843b0d021a843628b8122762aac5ba8a93175e1a54843859782de2182293c1c7016e2d5a272c7fb1071125e34a92a887df014402684e4865f218434a816f8fd6149a05bc2df0d4205bc4ce832f06561a0455585970c420d442a79253016e0e8492083ef22fa0e3c358852d1f86176c24b86e502661f7443094ec8fbb1a843cc93f706651b9626094010a12146c14580810dc902de0b7899d05be1a84197832b0d022aac2cb862124a60e3c1aa94490c421a0429687dd10c2429c4d180b714fd1f762a784c10a5a45f431086b124a60e3c350879927d64f94a3181f51f3a0fbc19981330a12146c04084ad27d252b22cbc62124a60e3c1aa83510fba0e8434086c50a5a3d947e1841b1242165c5198a8d14fe288c54045979f86106c2ed8f650b2e4024844914b113540263628b1f14ae2cc4511d0a70bf208fca5849218be6442c3ca88631642402459947dd8c42494c1c78355289218844d180b713591e563ee910a8b2f288c8a58b6e8897181c2cb433180fa0114021807b069a0c52197c44b02de26742a786b109821a0435082df0c424a449298a91071e0ce435d884f109a1eb43ca9231065e0cc451381f50266142428784130a3602040b58920889705bc4ce854f0d621a04350929113b2))))) (q (q (q (ReplayFast.packedGroup 6 0x1a6c884865f0dc6184430c89d521ea273c4e68f651391292655c8ab71eca2aca1f8c3f1090d27863ec86e290b31a4c5a347f1a52e081232ac9d70caa216404c8b691f16295c83a885b1e9a17cc33d93ed16021fc47e78cdd0a7640448108b53166a45f457447f18cca1fc48df8b5e8fe32d7c349885916d23e2c04c8a5720ea195431288630fb62abc2f986650cbe14b43f8852b0bb6106c4f08a4917060f1c7c484469493218c3ed90c91645278642c809916d23e2c52b85f30cf62e2c30c854115aa49823f8c85b1e9a14d42a887f117163f045d347f190b63d3480885f313c22e545d08b830d4a1fc24f0c85b1e9a218c3ed90c91f822e1a32ac9d710b202645b48f8b14ae41d442d8f4d0be619ec3328a6b202219545248ae713c23374536917d14d1195632a8a58949327845248a6122063fa24f0c61b0dd20e3c4f04a6b90b202645b48f8b14ae41d442d8f4d0be619ec33285410a7629ac7f28655159e2b9e8df8ae7161929ae53591bf14c1295e42c8b691f1602642f98fdf168a488442d8f4d20622964580861b072a1ba47ee85410a7e2ddc52b8b34a0633f7c5808859155e1a4c1b88703275e28927efcb4506d6216404c85f31f16488442d8f4d13ae508452c8fe515813f462f992209f172abc5bf486986e221a2573c37b28422b847f28a6a88ff17b423f82c2955f2b9c04c88590be61afc2b9865f1f162abc5a289d70aae512c52c92210c3a08fc431938b0a5a2c8a557caaf16bd3e2e5578b5f0cca3e2a573caaf0cca2d7c5738f8b884a2cd2573cb01155e2d7c5168aaf16be2d145b4809916a614b43f68b2295b3155ca254aaf955e216404c85f30cf62d143c58b68959b08fca0d4aaf968a12cc59a88590d7e026433d865f221621844eb925b15822c0416f913b228a1ab45bb8a57a2fa2d4a4f5d10b10c21fac25983c709a127868b08b0081731284213862320f6121c05c9289175d15362a69166933f1a9c56049798d4a52424b0c52d15c121663498b7c90571afc2b9941b0fbb218c88547bd896617cc92e478b89661e2a3d4c55f1fa11e2e29c925c8b8704242dcc155262d026634a809916e110962a9870c83eb1a9c434409981321a545a0409983ea1a5452b90a9084a413c04c867b229a437c34a869b0b26198c5734099813207d488840998cf6109434d90a9209e218440c86bb2052089c3f58fbf10ca1c4c42d8f4d01321a5430f85990cbe2b347e386e30ad643d40ac861901da10342dc882b00de25848be897883eb42a4212904f0c361a6c3d48fbd10da1c4491085f10b8645d433d914d10e61c4c4388785234a1aec814822701320bbc32f87bd016e41b482e849303ea15c414e815901d61e2a3dec22705de197c836905d092607d42b8829d01d60b3c3c487b706e91ea6212861b209e42a434d80990b320bbc33d838f072a0e5c3de8fc70dc643fc437856b103240a435d8227081a05642dc834110561ea23ded04f084a14d434d90a90b261a545578b5b125e24b4936470d886214aa212d04f084a1a548a944259f16515c854842510b6488434a869306f240c2212c0990d2a3fb421285350e1a513429b89e122fa27aa386c7bd1f1510967f690a901323e2c31386950d26198c3ee870d21521a54177867b16b612cc859885922d6350c28f880b10c210942b587eb09a21354204810902aa267c1e447dda152197c04c8f8b0c4e1a5433d8ad921ea21843ee4ad98d2a2d3c516c54f22cd1f7686f914d1459026682780990d2a2dd456c869521522dbc34e867b0b2645ec57e83951fbe1f728bdc69521522b645b7869d0b26185c33d917b10da1c4486f914d16b628b63338a2ca2f73ef4881c38f22c11e2e3c58f8c9f7f00ec01f84d8945b432c2968a2c8133413c34a910301312cc62b6856b02b203b49714099813242a434a86930cc6197c57e86210e1a14d47f389d28e1b406c2b68b5b10161c4486f9221163e3efc8184099813245ec29a90a90d2a19ec5ad85531662439c386517b8d2a2bf43dec6950cbe3ff48b78b5a81331a5432f80990a6a2bf44e987638c423f9a04cd0a905de19ec859880b0ad603b4259876310c21fac26a815501311d8e2599175229a21643fe87eb09aa05540d983750f7a1d8a8b7d1610de6459e333866506f60d9c837c5ed0a550266259886110b61fac7f684d522d63d3c0848125013241bc39d51658c063fda8a9d10315f92b6656c904ea2231a5452b4ad98d2a295c8888ad922a53e2e34a8b7495b319ec854869d0d2a198c56c85930c262b34371886d0e22437c8a68ae794422d6c7c58b1e95b304445734acd8a8214fc85485930d2a199c4e98acd016e4ecc57e4acd95ba2b347b28ad8a2a71a545b75125816e2bfa88fc4f10a21444634a8a57157a02dca3a8afca20702dc55e50f78a9e144286cc6190a8e1b8a54ac423152942a634a869316e540ee57c8afd15ea435c57847ed892a10743f64fc78d0e1a6c8814ce58c5a121a5bdc85d0add2a5630c90e0928f15ac1ed945e9287125429e856a903f19ac8df47218a86428a36dc69b0dc5164e29d91088b1f0b6c34788408a4714ec7e344bf8a761ba4859886c897b10aca5642a38456073c151820887e7085481d43b58122030211ec37f284108ee076903683ab1b0c85684b921b104460888b8112362c14350853116921a040ea852f16c6) (ReplayFast.packedGroup 6 0x15362a689b6947715743b149e1936e078432f8a570aba1d8c11d86550d262c324dbc9cd03c2515c11d86550cbb278457b42b3856626dc52881e10cbe3ff411d865501321a4c599904f0c4251ec29a8fd10cba180c29949b783c20acc32f8ffd0a6a188411d865501321a547eb89b7090a51ec8278a3b016e2ccc7e8865d0c0640ea51dc23b01322ccc7e8885b1fda2ae4a268ab2936f2adc32f865503c208ec1598fd7016e2bda159c23b0caa0acc4db89e1816e2ada4dbc2b3170e08ec32a904f136e026411d8fd110b63fb443081e105de19ec32f8b4b15ee2944a268acd22d126de15981e122de2bda159c099170e08ec32a904f1fa2218c3ed87950be60784331865f136e153c4f0862f22d252a451d80b715fe45f4579905d21920acc7ac8af09477026411d8655209e3f4443187db0be6147452490c9147314b455849e1813208ec32a904f1fa2218c3ed87950be6278451e917d1472432446d49e183c208ec32a80b722de29024dbcb87047619545c589b713c228ec05b8a4693c3026411d8655209e3f4442d8fed0f2a51344f08a3922fa28f24f0c23b0caa02dc4f08afe936f026411d8655209e3f4442d8fed0f2a078433d944919a627aca268845136e02dc57f917d138126de4d99479136d334e11d8655174f2ae405b8af897170784a3a81e10c4251dc4d54b878d26296c0f0823b0caa1a4ca3a8b0c966708ec0f086550d26197c52d8fd7161b2c0c05b8ac295cf14b45784acd8a6a21621f9c04f07e5236e29688448b6b211429689ce8b0f0f142da85868173211405c89c890b312cc3f584d1078a135486b910b203642cc42d815510163fb42b5916b01da042409287410fa71f4c24e423b95ce2bd442c80990caa2c348858863139617cc35f81e10ae608ec34e869f159908ee42c80990caa2cfc586910b10ca1c4c42d8fed10c220643fa85f30d7e19ec5c38537097242b48789257166615ac2b686bb07de40ac2da85b711b608ea5c3c859013219548858861103219ec5c385af0d6d2e1e42c8099161a442c43189cb0be61afc0f08573159b2cec5a1944922fa293c5668b289667218440c87f50d4212e480186bb064606e2586cae715ea195442c8b0d013217cc2b98b3316522cf42968b172262298c42d4b83a7861bfa599c9cb03c2197c5278ad916792c3659e81e10cca10923eec82d0fb92c2680c90748b3b1a7c1f086150b392b9e0f0945713952b461b88a28955f18148b84a638d8a334a3cac69d0f2929360e58252948b063c23041e18caa0784521c1111589249605b8ab0908b2c5c4228655156202dc578484583c22c9c8b0839d138d1f665268fdc896b16bc42241e1924a078433291bf0969078649284b50fb2078432a869b0dc2026434a869305de19ec32f904f0e06150429f8b37165617cc910879510c22ccc3f588190d76187c2d29289148629ac58a4a43878e136479581572516112470848fd872a23f2492c4b503c214d432a89af038e459c4de44b5896a24944e744b5924a195425a81c7157124761e390df21da4e822cec5af0b3912d63ec81e10caa247425a49e1948645f452244b595f24fb425a8a53124b19543ec81e1123b14ec82744b58fb2078432a80990d26413c29d891d1fa212d248ec85b1e9a3f9455c48fd872e2ab23ecc85911fa293c04c87d91fca2ad247ec65511fa071c55a48fd95ea4fb44e546119612071c56843f58c46121a0f0c65514c6026434d81e10c3227820f0c1e10caa298c04c85f307ea1a6c33d86630c22071c8ab839716522bd4527842722c918460f08ab48b13087c2c442658c2215bc07580e504c9184607780e904c9078632a8a63013217cc1fa843b0d360bbc33d81e10c221b8c30c904f24423f1c43090ff0ad6206407686bb0d6e05642da85b70682533424e461181321f6453141e183c21954531869b013217cc1fa843b0cf6413c9108fc710c2216c8ab90ff0ad61fac3fa88191e9a03b47df90290d761b8c2da85b7067a0c9c30c9443123a40da0f0c655038e298c34d91090cf6026430885f307ea10ec0f08667209e48847e3886110b6455c87f856b0fd620647a6838f01da3efc81486bb0dc616d42db833d0c3240dc492924f15fe45f447e4a6b88563f0a534cfed21f5298e1fa852d0d2619545b08b4707ea1a6c370870316d629848008b3694c351347b990d887eb1a4c53083f51585293683b8ffe87eb29a432a809903c21a6c1fa89e10c32186c52643f58caa02642f98a610d3619ec32f8a630c222ac455f8aad21be455c430885b072a3d3451b86e30c56186487a85a515660fd455b4a698caa298434d8a6322122ae2531cab514c31954531809914c2071c0f0866715ea4ecc885885b1e9a3f945274a6390b2298604c869314d2298459290d716c129865348655038e1a4c5818a6903c2195434d80990ae61a4c333866527660de48df8a6314d61bac43886c1164a296c5138a61166d29ae1cb8a5a94d319540e381e10d36026433d86670be629a45358aaf2766455c1cb8a4a955f071c5784a6b8be619ec1e390df22ae218c42d83970fb63d3437185c90c32111c2498a4d15e62aac5204a4d8cce19949d991bf149929a634d91090be6071c8ab838f072e2be48b18a5294c308dc83841e183c2295e34989d883c302640f086118fb240420f0c09903c202643ec89cb0caa)) (q (ReplayFast.packedGroup 6 0x3e843d283450b5e347293ecd1d21d71004875840724d73f7468a5263866a1dcc0ff83251a120ca461d925f81fe1e7e0ae8ce68ee719d43318f8b06324baa0ffcc2102ae086464981c505f607fc3b9879f0681491610c92eb192607140ff87730f3e491463b834324be30840ab8340a4bf4bac9229251830231da922cd1701da056464981c525be086402781ff0ee6230c3875097820e425a1a1c2ef25d6324c17d92448007086402783430f3e1e943b981ff0006493e4618fa0a49b0ca41928c3b1a1205740ca8144a48b0bdc610817f19d949060c18ceca46b066480f522d830a2f72913c1550249479e81a8255015547062be8581051a0a648e051cf8afa16040609279051a47061088ca885970564075936f0595466606f80eb17f5402e2f485d7201505f6021817ca31f014c02b82c2a2f717a433a8fb8a2e30cb461b516f8afa1604115820ca2234444638516b8cea4eca8b3c2df22b708e4a6c5157833e04728a2c0df018244ee39891258eb606ca888d29d18d9203633a86630712203287dd0fb1a41443669b840d1a5943fe2bd857f254143ee698859b195943d62bd857f0a5a0f5a876c30b252943ae2058d1899a7059466950dd8afa160493e50d987f23452854cd150b0a3252842c16d069a022c28d50778b0a3262836cd411a3e161464f4fd19fa2320a832ca4316fd40ee2f4915a803b057c00e90d0958b2c141c88ac4a06b15ec2c08792a06331bc12c8c74a057177c2eb8642a0432f64676844319e9406e5e68c6f04b631aa808c1ed06160a1a628cc4d18a2096c5e5429f853e2182805c0b305113ff67dc838c9fbf087c1118c8899b3328c2cd8cd89fbb15f42bf84f507f53f5e643858519513f469588c6a82fb05f48474fcf8bd2175c14282d105a620ba7e3c07f00ee3f0633486730cea19bc33181812125332664f8cc904b62faa673c195038130b664f8ce705f630b27dfc6690ce619d43378663032a424a7d9c53716c53e2e2bd858104e21e4e11781ec8d1b0b74346823903b242143c982fe973331dc5ee8c5901ca05545cc4f89992a349c2c28d148b3f1a7433f85af21ba167a5d8cbb116d13de62ee85e50c813dce0728f5382aa06ca5d8d04f17613cde34d8a609e57107c2118b149e2f03fc9ee4db9883240d26d9d04f16d125be827896e99bb1a6c29d868114d2498a669c30d068d2efe25c910c974f36cc2368f2e973b3d0479b84691b7129ae35884c114d5248621889209717188c02c8053084e402a36dc6190db52e1e31185db08e618fa5c1c4130832121a599cff311b62efa598c41323da13d4566c03307ed2b2e34e8f7894d7015402c850e94af42bc0614a49a7aa19b433b8b82922b245448b808c948f01649a04a3b8d165012516d4ad0bc6494a14fc4b927f10a6e14f85cb05350a7630b829c93d7184c11c85fd1ea527867f6865720b526de1cc9234924318b424848db88220fea251c6a90945211604c86cb0bce10dca15480d83020c723f6c6cb285a14aa372c0990d9613042a786b1285e52b236cc6a30dd5078e26384c90bb6078a349c6ab0dc90d6636c83588cf7437c82b8c5e853b0e445d481fd20ca0a7232ac09923e2082411683168b6b0bac1278fb88b3b026418e83190462449a251c6151f65032625180c889c3026403e8045008601ec9db43bf937a0cbe05b89ae83c710dc0f142b3a24a2afa11dc5691e2d02e6357862701724e520f0d0eb01730cbc2d340998cf6026432a80b904761a7c25881e10d860acc2f9910b2276218c430885b10361fac3fa88191fda161c26884d50d761adca0f83bf0216055c2d784e10a6e413a270c4e120060f94191848f026d0ace1598a5683c316742da823b0172078404c86930cca14b4422891d084a2cda2dac2b3139d167604c823b0172167448e82b30b69153629e854c8b3b1a4c5b080b90caa08ec827853d0cf6026423186930cbe1674a6a880d1286236a384c73f0e12017c09242b38566195411d80b903c20264177867b0cbe1fb4490925b209e153429b8ba692431fb415980b90476195404c82ef0cf6413c2a685370a7a2cb242cc5370a7a2b2a3f6c6550476413c32a823b03c21a4c32f87ed24b62c323f6c65501720264349867b0fda16765bc859d166d1fb634980b9056616dc11d86550cbe53543fe87ed289a2cda3f6c69305662d822dbc5370a7a2e722a6c4b10d3e1afc2f98fd12276218c430886510361fac3fa88190e26161c7df83ef09c64ffc9fe85b706462cc2159c1e10cce4f5432a823b01720264349867b0cca413c8df854d0a7a167415987ed0476195442c8aff016e14b456348598cbe4d5a159c3db0565153655984bd816e2bca159c69f1ef61fcc3888fd1161902e611d81e10caa026432f89b7209e27847e8879510c6216c3ed8fed148e02dc05c8a3b15fe45f45798919289a21145358af8817302e44db81e1097a26dc05c80990caa08ec4f0904f148e02dc7e888630fb617cc159917d108a15348648af28a9b26dc51681e08567026432a823b13c2413c52380b70d421e5457f854d124102e64e78655013208ec82789e11fa2218433d885b1fda0acc146869505de27aca2688590a6a02e2523c0990caa08ec82789e11fa2216c7f688630fb626dc0f08a4722fa2acc48c944d108a12f455c4a478132195411d89e10f2a2afa195c4270655) (ReplayFast.packedGroup 6 0x1e7c63b412b98b2042400e8cd702160bbc08f86750cc60c6c0ab81250e4e1d743b9818282173164084801d19ae055c08581250e4e1d740958c770576060e65f80eb036504ae00e8cd70256000c8b78ca8825704ac6498c590212007466b8157021604943a0872b197e060c5ee825b0219060e65f812b19263164084801d19ae055c08581250e861e9c07a818303b6096492041db8af615f45038a0903b634720c1c12b0bd2175c0c1828283b7007466b81570b5e0d12095c10118b2042400e8cd702ae042c09287430f4e047c2bd85810ee607bc18f8cbf010e32a47c68329064a30ec6738d08821b024c07380aa8217316400e8cd701ea055c08f803b0cd219cc33a866f0af615f42c0857f0cc60bec17c8c9319da01143b981ef20f207c418f827b197e022c68e825519522f74073804f25da1ca438e91f921d63454959909281eb089c68e40138ebe1e8c3ae876b0e4e055c01d821f05f604ac09283450682001c009810d02161a84340871d03b6077c3b385f7102a161a060c285071900763d2878f18ee00748228c5903fe2f7407a8cbf02d2042406087270bbe179c0928063029e4cac9768d1918764c2421d825508324c2c7ee84911e2e034480f40f581ce03d497647a58f1e31dc177929519260bf40c38cec8f1f31640ff8bdd0182007482292ef01ea32fc15dc63d1a3d07fe62c81ff057632fc3c7924102120074393812505de0bf494a8c928f1f05a406080fd008200743b5814f1a3230ec20c8f8f208232a41188c93030633b412c92f8857703040208109003a1c9c11982bb024a053c68c8c3b0832410215dc5810af646d464982fd248107fe62c8109003a1c9c63b8155024a0bbc1a440c1823e00ec33986750b0215fc46190dd1952013c06580c1197e085c0ff8c7702aa0aec684878f051a0a4460280530f4a0104078809b006e455c06947a583fe437465480c1197e085c02788c300762f7407a8b988f1f230c3c742bb842e013c147878e83ff030465f801d0196411491682bb01eb15ec2c0825504b6472c64940c1803a1dac86e8ca9019641140ff8c0501822f7404887a518ee02ac12a903501ea324a3d2c1ff180a03045ee8091003a437465480cb009e230c68b9045007605548f38c932692085438e875f0e6a09d60618495036903060ff8c050466437465480cb009e230c01d857b0b0246d407d8c93042a1e9413a82d718b20a3404a818318ee055438e873501811e962c0857b236a324c00e872719da0bf40c28c5918ee1dd6084922683ff0074065872700a61dd464981ff18ee05543d2804101363f14082818f19da436617e81248f4b00ec86e8ca901961dd464982151186013c0ff8c7702aa1c743af8ddf17b91dd6119801d208a15ec2c081ed236a09545ee82bba5da31620ffc01d0ed643746548c93030a2f7407ac18719da097c97c40cb9a2e03a40768bdd030a31da00ed0dd0e9200ec654804f003a30ec0a781ff01961c6407a82bb1a2d03d607a84191a310aee07780ed197e31dc100c233224d03d668c801d18761d240b691eb108d032e61d857d0afe100468e84071a2a0fec26d8846803b1ccc0af82bb1a121e940658cbf01ea00745ee90d9180a067c15680d30056051200ec733057634243d280cb197e007465487750af616048da8c93038a08541008d1d0b3634542098d18a1b31ccc3d2880d81ba0ed200ec0f50466057c02a801d011a06540cf804118ee30145ee9263076903d62be857f010a03d408180fb180a345c5ee80c508c611a486c40cb857634240af8ca9009e00ec2ef85e90afa15fc1628217101a0af40cf91cf2382021406580f301ee0fe463b8d171a2a055495b51c182be0aec68485e90bbe0b1440682bd033e473c6548217009e00ec8f18c7702aa47028f1c15f057634242f485df058a203415e819f0381473e06d80eb038231da406c2bb1a12203406d80e701d603845ee8c77180a026c0ca80d2901b32a410b82bb1a12057c027803b101a49f438c815519ce31da8e0d27d0e3120360af808306991e9615d8d0902be32a4027803b051a0d0c65f8217052230140cf81450056034c06d80f301ee31dc0aa88c30e310d0e11991c28577057c65482bb051e4f3465f42bb99521e241a18cbf042e0aec68b80ef05990aee68f8ca9068632fc10b85df0bd20e3c15d815f009e00ec3348d1d21d61e9437f880d0e32036c07580e118ee301489cc193038120360aa8c771a324ccc1a48703046220323d2c7750e6615fc8f1909f1a2a301490880e1001e473a1a1c233266634620ffc21b1a3905f6027821b0e31000e07f800306520c9461d879f1a11000e0018d1902d60d0c80f817d1876466c0c08c2082fb06540c98d0923823012001cd1f03fe000c0a6815902a631dc61d8055022605f40c9901e800734743d2857b0afa2af455f85af0c7a000a3d2c7a503fe010c10c804f0bce17a42bd858106520c9461d8d0900aa044c86a8fc5249a067c0528c77180a31648da815924c6481c96f91388007345c19a86750af61604331924505de000c07680e918ee2f748da8183062d1e9668f863d118507fe19a877303fe0ca461d927d0f49498e06f80e5180a2f740cf82ad0136036c06947a5a4c631dc19a877303fe0c946848c2119260bec33a86630636055c9678219009e15ec2be8a3315162a341568c0501be))) (q (q (ReplayFast.packedGroup 6 0xc1de85df0bd215f451e8c050dfe3ee40b8906501a60a344f88fd70b0a42a497e8c910b361f5457f8779072608124f8c57b13e214ec4fb4c05833e0ab40694a3d8ce619d4602417181a21cbc231847b08f219d433186690ce61fb42ef85e90dfe3ee483281710c7a34a20b8c0530082026c7e281050e5e04fc2c0857b236a01740b8863d196905c600183ad0afa166c97e8aff0f9e05c46488395072628f20b8c003007e15ec2be81c50b0a1c1c0b88bbc962319d433186690ce61fb4397813f00ba000c01f85e90af615f46588c9b18c6310c6928d3d038a0eb42c2859b25fa27ec5de87cf033e1c1c7dc81711621302e04d805300823f14339867518152f765ee8138986b0eb41f14bdd8e9a1f441f1472f81d603b4339867523322f746608053013601047e2872f181704cc602c18b02391cbe61a92a70cea198c33486730fda11648d883770a650f5e1098225044e08843978cb88007000c9cc83d6980703948f2918d26552fce2028fa08fcf101c7d043d798060f5c69b821b21ba32ba397c5e90af6175c2c08c8920224a522c3d0dd1941127e3ad81b487af000c87f910d0b0e15ec2bf8d2d01da2fcc96983d717ca10ec630932b0e5e1f9c24f4bf3800615ec9448c03066a30145f98be50b0e000c87f92c71a5a03b48868047181a348c61d843b18c24c349958c410e521c9438e8731227a4c0496681b7181632640c6900b034233e412f89a2987730ec0014c21a6a21c625f9c03b007a00e45f98bc6981b43745d64c059842000a601c003180615ec2bf83d708ba2f92601cd370b0e039401c8b91000615ec2bf83d7251210ec6308093015a1ca460191f91a45300e1138cde9803089410e8223193a4b346714bf3979e4b345ea41b780aa06da5eec0eb01ca2f4a5d6c051009e32aa5d5cdb3167d2e460ac8cde8f7303b43dc4b07975a16bc5d54a9b96d2413c54d48db8bbe179c96580d3034a121a450cca322e233522c3cc0500064e642c38185030243d4952808901e6014c02386690bbe17a42c0857f17ba070401b81990326066c83e86ff114234d22c3cc050b0e000c02386690bbe179c2f4867521fe30240c2818721ea4a9446d8bf3014a30041b38077010a02247e38c0709163f140e08195032e050c6018c0d0dfe0d4c5c88467160d30166028002987715ec2bf83d6984315fc2bd92d2980b4e6463f4a078ce619d45034bdd8ce619d40e08a07832604724b1c5d70bbe18fa3d3c6690ce607040cd81930a1d161e0018963140e000c95284150afa118c7cf85870f4e02240428077017e060400180470cd219cc33a866f0cc607040cb818521252e661c99064971f0e140f64a97829e11222a4c4630a82152252fcbdf08da2f9a503c57d08c63e7c63c84691731258e0018963140e236c63c496380062e3c5cc818121fe179c1ed85df017e122c2f4857d12c6342c815916f21f632b4161829914bd258e61285e70bbe02fc24586750afa1604331902b107a43ec4b18cdb0ee6325c18d82fb152d258e2be896301fe011c0c28fbf1f0d2e6687f8c7a971f000c2028a0701c615ec2bf83d7087611745e68091015a1cbc3f3849c940f000c2bd857f030a0f5c9cc843b23aa2f9246dc57b2511228683286690ce615f47cf850f17222e3c2a447a79a5e11a4692478f9a6a348c26e8c408b0f11ac2368d208197476c055401d88263f72001c0031842010c06585870f1e1e9c00e815b0226062c84781a1028920560728b9e8f4f19a433987a580aa0164285478f8b0e032c278801c8e8715643814587800630842c381470039161e06580031842010c2f385e9003a015408981a11f8a062c052401d9876007462c42bb865a228200ec0031842060400e8c7683ff014c8a741ef8e8e449200ec151000630840c6818b19da2f74072801d25de076e8229314836f044c7e2418386a62bea095c6690ce6159c2b081a10a15032e065800318423464085c41925d103d62be857f11b5032e0658d171a36000c610856924a1032e0018c2124a2345c0018c2101da3164065815919ae4b34649818d031606dc6768bdd0eba097c82292ec819731640018c21031a062c6768bdd257a007612a825f04ba324c81a8cbe8007000c00e8cd7023e088c10f8cbf0ee6324a001c0f5003a335c0ab80031876041c0958bdd03060494065810a8307007466b857b0b020bbc17d82f9192633b413d81f08257000c61d810701ea345c00e8cd702ae047c2ef85d701d2042c09282fb19261dcc321410b809a007466b81570076493c3a0400381ea345c001812b0e82042c00e8cd702ae00ec2bd858103b632fc0c18c9318b2042409282ef05f20c7c0f88ced1952347412a827b02fa2f74822810c830704ac3a0801d0306335a0edc01d19ae047c3b98c9303074bc462c4003803a335c06d80ef01c603a40768cbf180a2f7463b80030136064c65482ab01a504ae07a80cb025504fe11582ab105d04ae01d80f51a2e042c00e8cd702ae3e840278ca9003a335c2bd812b063e324c17d88b48257047c33a857d0cc63e1418d410b880210149358d1881eb007466b8157023e19d42be866318b2042408582ef063604943b9873b197e1cc407a8c051f0a04fc65440f581ee3164084801d19ae055c08582ef024a1d0c3d3811f0cea198c18d80f50afa484c7c28ca918ca0ca46848c3b0256) (ReplayFast.packedGroup 6 0x45bc8888163068218f4623832919690d068b78bfd246a22820eec6690ce607742854163a2de02240b192ab0ee603d41028c4119be0ca46574205800615ec2be8c99238e0d0469b41b78276019c0748d2c8277019c07380e9001e06dc63d8cc102d64f3433486750cc61124337857d0826425426d806701d206dc9518d2f040a039c66080dd181204fc6568c3f19b60ca4074800f18f605ac06e8c0900c6036c33481c1033204ec685946918ba1d24832810f0126475c3aa853b171205ca224c20500ce037407481b71812003c63d816b01ce33042ef85e7090e066c80f4205836e019c07480e719820374604813f001e31ec06d82050116104c87d933300ce03a40738cc101ba302409f8cad187e000c1de85e70bae11842bd857d19b60ca45718ac7078e2b4a102c13f195a014c0b58c3f000615ec2be857f07f20814819808d19b608bc1948c971a6243ec1a0c58515c508166908c3f0cd2177c33985e90cea198c00d80d701aa4b94a258d2f0a1e41943f684dd0a92256a0dbc06701ce037406d8419036e08145fd817102d619a433981c103361cba102c06701ba036c0db834102e2303c20c805901ea2fc42248bfd22de2fe41948fc1000615ec022820511cd112626d816b00c6036c1198f9917de11243b4c2ef068d0d061a0916f0ed2303c603859b17f10d0620c916f04020d043b4c16b08321e9c900472f8a1e144a1a0c0030af615f45f88c0f17f22ff419488eb15c623a42c29043045e2fda102c58517ed06de03380e7001e31bc31e8c8480cf06dc5ef800f179a081403392a303362f140718be101ea077620892aa80cf08140db8bdf00b22f240078bcd01b6000c33486730afa16042bf81dd09b614240338413178e0fe442384630e9e1d343b8873706822f140708bd317d206bc7df883d00fa01145e58bd1179e02549bc80c706c3095414682d6868301640078bcd0b0215fc0cc8a07019a03445ed803700fa20bc5e8832d119908160db8bdf040a2f9c9518be4840b06dc5ef800f179a036c33486730a6a0774991850883bb19a433a866f0afa198c84a841317c906de5e486690ce60f6c0338bc7020e06dc29a850f03ba137429a8003075a19a433986750cc61fb410289e90a72279a0eec4dd0a6a000c1d683db001e2f3433485df0ce619d4331820514be2f140cc86ff0fda152483241b797ce003c5e681b7178a066c06d932317c906de0338bc9036e003c5e680e117a62f1c031818717b2112417782fd25d62f3a0dbc0e317c2003c5e684db17ca05ac9874067801e06045e6400f80ce000c07280df0e5e003c96d8bc5027e2fa45e8817117be0eb42cd81b717922f2c08781dd06820f9c24792ae8683136c5f2841902ce144a0eec00f01ca06dc5e492db01be2f14397813f17a22fa40b88bdf0b36077402980db0cea15f43318bc717ca1064819877317aa0c6c5e782fb065229e2156d337108d0776001857b0afa01141a0898e836f003c072872f01be2f1409f8bd125b62fa40b88bdf0b36014c00186690ce617a433a857b0afa2f2c0db804302b607745ec836715fe0d4c5ed82ad033e225484f85051b7208bc4fd83418b0a2f3a0eec00f01ca1cbc06f8bc5027e2f4496d8be902e22f7c2cd80030af615f47c58bcf0b0a2dba0dbc0e5001e2f2c39780df178a04fc5e892db17d205c45ef859b01b6000c33485df0bd219d42bd857d28aa3e2c5e78585036e30145ed8fb915fe27ec0d086ff17322b8a0dbc00f01ca1cbc06f8bc5027e2f445e781c500064b6c5f48585178e04240b88bdf0b360eb402e8067007e15ec2be808f00321c2c4fd87d70eb2068497e83e702ea150c5f3400f8e5e03b4001857b0b0246d40078c97036e161469841b781da1604397857b236a003c64b87b9027e32b4029804101363f14082818f19ea018c2f486750682342c1b081dd0ed21dbc3a087a1187e06dc86c8c248f43018c196920e83bb071403280db0af64b640ee825506e60db405e853116250d063978341046603b400787b900a6010404d8fc501b619cc33a82ad180a236c08e8f99082634b21a0c00f01da1cbc3dc813f195a063c67a85810af646d464b806300ca19d42be866319b60c5c17b8aa725b21dac3d0834118ca07f468582ad14690da60e2806700ca1de43b8880704064b6419c85ba840b018c0338bdc801f1cbc06f800f0c7a30420b8c47913e1003e029804101363f14397813f0b0215ec8da80db0cd219d42be8171201e035c1568369040a27c451e92a7001e512c6438c95192241942cd8aff07262afa4f8c57d0afe3daa007c003040a161404d80db02e2035c397900f00a601047e2813f0cd219cc33a857b0afa198c0db92a702861fb4a2580f520ca003c6148c1713e2308a007c09b201e19a406d80d72896419433a86630ce61fb4001858500a601047e28105027e15ec2be800f05fa063c67e8ca719e227c65c9859b1779003e03180650af6049439d87410ea61dbc96c81df189e32c40078b9302e90816102872e82e31cbc0b882058c7a35020b8c5810e5e15ec8da809b1816118c23d847901b605c409f80030cd2177c2f486750afa313c6268c2f18b64bf40e28c050b361f5437f8fb918ae2bfc3bc9065072a48420b8c5810e5e15ec8da809b00a601047e281051816118c23d8479162219d433186690ce61fb409f806501b6)) (q (ReplayFast.packedGroup 6 0x14924b7c53f2209238e0a788e292b7042460c4955880630d2021c4330085001e12f8006928b08549a144498a9e112202ec70100b924f606f9206926f0e7452444c389865272490c553124124ce04c9122925b026488b49238132489218bc099062d0c7604c831c8633026418c469781321a5a48ac54f14d5198633086630cca197c188490d8e0248fa0dcc6c303712426311935a91eb1afc9c541e58d120792474c68322f11a5634a85908ef7086c3bd48e7a60e15a4a0848e3820e049246fc0ed17e5236e221829c91af1acca0c448b8baa176c24548d3838e21f2466c1590d75232648d89d68637026418d48b389e244ba458d2c30381043612e810c81ab422c06c80d5095a0284312935e914b13745cf43e380723082008c7370fa2030c00883e2914308b40b28305068d2266204803f01da056438c47b98072037438744e182ce522226cc0e501da361a269c3e11e0d0cc633e86891ff10a76072932a819f10242068f2280fb03dc8fa407b93f226d41c989c2808b00f48ca4043849a033c052404189b2193c269402180360154829401f864e215a00dc041003e006c45288f5004201ec03e834c80432334010829d0086011418a836b16122ea214ec909003d01e65d490191ea10106270801f916601044a2807d00f60d3c49b895b125a0cc400d801f00fa01e414e893280f3006c452801f00fa166410580788663006c452801f00fa1abc105893300f3233419c80788043008449e429d8412417203cc1fd1ce500860108331116601e4010807b008a01f417787b9053a3a4417d834f1dcd0a76177807900f601f414e47b985de01e4010807b008601f46f0829d869e237c46d407f9d9235cc12f8e8080f31c0403c4021870601e400d802100fe0a7431386af0b4a1c04414929107421ea42ae83f6853b0e0c1b580790c021c043108641058a006c452893311ea2334106c23f053901e6020894480bb180431086408083083449e889900f201ec0218041008a01f402e836b04b209741988d4f11660d3c17c8d6480bb01744968079116201ec03e89370d361ee4459834f03b2232447a83831141226603c889906d6235c02e833111a6095400d807b0086011403e905f125a0d3c0ec8e7905f2373246fc043008a0bdc17c8dd291b7010c0228e8d05fa3772469c89906d60cc44594899841a226449e48c985ba3d8244cc89900f2017412a801b008a417c459892d03b239ec36e8e809133235c3dcc389066101e610688d3127a180403c88c9113101e6458839511a6083449e833100ba01ec03c807d00fe22cc496893705ba15cc33f869b291e21b448a93b90f71234e10688d31279235e106893c91a70e2c44c48bf8d4a22fa464d2f5048a23d244ac6a50a7e4982106c895041922fe29f86e2912b233400d8895114922c600d88a4912b22fc46488b1112923267f2886d0e22437c35388c90a5a2552464c86f10321a1ca6e48bf917e1a9c343801b114a248c459839705b64f9a45fc8bf01321a9c343801b0086011445288f5072e523c7b6886d06d6523245fc2df07261a9c34393e7124522c60e389368e130b6c3844047878e011a434c4b3176920be35388688f7314bc49140479ec6415c7ae401b841a22fc3dc88db003624dc41788b1119208e4843886310b63d3446b804711a5235e40d85730d8224747ff907111be23a48be88d6808f01040238baf11ae1cbc4b748b1905e22fc46d801b0f7224dc34d8041008e092c27088b11ec60764431867b1036234c80488e90afa18ac7ac8baf11c643e446b482f803624dc0e3882f0f7224dc00d869b11b622cc7b1833927e522fe00d87b9126e19f434d890d10c22064484895b11ce537445f495b808a011c9a64909926e011402384e1121217fc905490992e2239c05b8908921b1ee446d85fb126e19f4369836b06621ee446d8f631165236e83388988f7324f43dc85311219228603d8043008a01fc28d8dd11d1e0be474347b9927a017449687b9126d2256459882f89c223d23dcd0671132083403e807b069a010c02287b907120c523dcc3c700fa01ec1a688b3008a011c0ec8e85067223323d3c41f21c10bfe19c82db05fd1e8639787872261138617284e08edf3d6c7b386da8e5f150436d47098ae6412a2d1c4432691152672282fd1ca911de0ac8dd8889714f479844498d6246aa1e9c3e11e69006e49b801b041a23d405b88cc8037006c106c07f00f601f403c8914803711241c1893d128a18bc1cd824b0036007c010807d00fe3ee4a4f866d07a6154c2a78ad907ee4efc9ca820c87a72514125862f0736527c29a916307a511264a2839b27b50f4e4668923116604ec49b43b58cfa495a1a0c5fb22b5081604880dd01960ed2100c3c71eb90176348844a80b7015c02985ed0bc60b0a005c35302e5002620783d2800f016c0058009000e001402e82fd0e1247a20ffc0d7005e00b405080a30b46505c1fc41dd85da4eca0dbc151257104ee19c913480cf003c033813b030a30c20b1c47713e104ee033818b00ce003c0318003077a19cc33a857b0b02047409d816318262fd408380e118de46d48b78c6b1fa231b40c78c7505fa04948ee92d882c70614033413b808216042bf81fe80cf019c073813b1986058c09d800f040231fa0b1c1b70276019c06e800f02c631fc8b781dd01ea08140c0877282c7) (q (ReplayFast.packedGroup 6 0x391e0018e058f764afa6e6c07700e6144a6e3c197203d371620b93ca85cf0b9c18d4dc3884e10c42994db983b602aa13bc0e9172d09a613b82689a5334a46e68e7904423b0a189c31305090a262eb85e9051136c613582790bdd0ff62eb85e9050d09f620983fc84db09b413e4d618c5e0af26a7ca6f06e6283213fce051dba0cb4754426f84fe09ba662c155200915262a48dc31b8a0bdc6e34a339ea63e6c8f2407994f629bc5488a8f146601e453f4271a5d608bc13890ef0cf1073694681cd1b6132f66628cbc9a5337346dc4cc581d634a265ecd2901de039c6b04c89807600f401c8d4e97a73f4480d8a208503000c1408bd3197a33144fa8c889c8b0c9c0db4dff812a34224fbc11d13ed3456078809b1a2a47426fbc62d091a122421783fa819f03b40da875f0ec21c7446f80ce9adf01346b74ded88da3bb26e9c62f218137460f792ae9b9b089410e82231b2a3a2a6ddc7270eba3d4a6dccd951af936c62c086789b2b084c9478ca69afb087c1138e7e94f3166c53c4d6f80a2013c6ff4d6580ae08ac04645498a920be417d8e469abf15a476a4c4d989a3d1a6aac03b25a934be6978ea69a8f38b46b988db1d99351602b808c9a5f10340be4d2d9a5a3d0c2038f2e9a5b10342028f38862b08bc11983149a5334a407280ed1add34a66af80e91c99347e68f8d9501ba357a692c05301e20232690c22f04660c6a68fc0e501be351a68ec62b2831342e0aa8d0a9a3710147994d1984620c72611cd551bee308c6f64d1781c2039c6a24d15a896035a655c2931955342e0a78df29a1344ec0614cf182a236ea12dc58504b628823f3c0510fcd33b615b91f0800b411400280aa99cf0ca407581b699bb1d747b948998e4e226266dc15d01e644e252ec8fd14b9335e394810f0e964aba66ac1610a31330e19488ea998346a42f0c5e10bb218fa65fc43b266132c629c854116c532be3798702995b175c2f384608e7311a4980873912a932ae12e8204861302641848678995309cc9f04ca7994e32a411282171d5932a66538ea104363b0a653c219044e088c7524c9582c2291a649c227284932461558c878456082263dd141006d31e62598cdc98ef36842348ece98db2e7423584671b61270e10f82231d0101fe03f909b13853196316855907e11fe629c87f921e120b660494948c9f17ec11b86bf08461874632882d0ffe218c82d864f2299319632b864d24b927ee02991b1013627ec1dd803698c712e485f90f098bf1abc414460b848215ec30585ee860f026418343878e020e1a00dc0530035317629984cb0772062c1d9846098b711a4980873907c9316601d91ee98af03f420a932e989f12cc340943693f300c4015825293df0f8442087f31ef5279e4f389ef13f12466404856c80130024a5783d889af24641e384d6946312e42598a3093df42844f741d58d5a07524fac25f0b0a28824f6c25b1af9279e4f389f50a6e27b24f3c53f0a76279a626c5691e7d17562ee85d5231d311e0458f8098871704327851e9883188c94141f58d120dbc0fa4c3fa596069a4dac4c11369211621a884490bb15bc42e86d698771a0435d4c3589660f1c8558c5e985f40e426e85a08917122c3224c298bf248cc8564bb3835a06bc0de814895530dc45064a9f953e2aa43478bb2984b043c0a88353200e06ca611c25b25dd308604981728e7b180431087010c7d06ee19381bb0e7a25c260bc0e92655304634d853b0dc51dbe2a0876e98170d9c90a867505da2f1a35bc0ed0d761adc466910e981317242e294ca91fb23f451b839314813016087817497fb1b6429d90f297f71b6429d94988b13089c2c44bf980760554075870e95db059c996414789e2065c0a346eb845e0c5a2c7c6a70db2200429d86c10966147c2e485cd0dd6163c4364ae5882211e49b1481189da158236cc6d90a7621cc56a86e68db314ec439918b10ca2fe44088aed10e614ec37386991022462c36c8531202a2b9456446d98a76462c36c4bf9897e16f49104bf7870614ca572d0d715c91b6629d86d910222ba236cc6130db12fd608f83350631032e98e809101952fce04e80bc8d7b19fc92486bc97e31b0c844442988520eea5f7c329036d2f7e74f8e970b3639da5eec231068d0c0e01e803b06052076a6d93748cb70e3c8bb44d7903a3d72181c7eb0f22135c32d830297b72bc41b78a7e97ab043c0b94bd18462470a00dc01b1b712f2e00d8fbe8dcb006c3724845803621121e6c01b0799291e00d8a469793006c8124bc7803645625e2c01b24d92ef600d93d8976b006c7e54b998036526a5c9c01b28692e2600d945285d3006c1744b1380364102588c01b272507a600d81e89613006c9b54ae3803640ca569c01b24cd2a9e00d8f6e94d7006c8aa44c58036131252fc01b2121292600d9092947b006c8474a358036410a41dc01b1075281e00d8fe093f7006c7e449f780363f12429c01b10a527a600d8f8e806f006c01b408d803602324e1cd7f04b63a424dac6c929650bae00d867105da0bac1229158931f006c20c901c92e3054c09b46498a6e19222a6c6810a99078630f81e0905717cc41548df80a2237a458c169116106de08781b687e700f41f947bd8d161ef2308d04f0c211e2e343878a8d1b0db434646938bc6169a064c427019111fe318847e8beb0e4434945258bea) (ReplayFast.packedGroup 6 0x2cbe73584091cc911de23b8b2e8563035c12982b0a21f2bcc59a891b15652cbe72b815702b23722180c301165d366e1498d9a9453443c51449f193e232b28acc2430989455e19c8abaa2ab2c0419c8aaca29f01440258da49fff2c8c19c8ab09d473ffc59a4d9f9d46367a8a0c16d0a251b6e36d9496a01f0e8c78f4a998aaa10c48df8623201e19cc56985ee923329a448c4a7d953229f405b8a74876b4fec1da884f0b82139289dc3db272a2bfa89cc5850b7544168828b80a26b0e7492d866d28c906e625c85370371449634194dea06f101481b5123927e21ba890c0d12059403e0298059201d445e2aa8bbca22b12e42598b3aa2232a0c5a283391569443e506839713f944365438ab906722d7a5d2c6a517491c263568708a20b296c1cb8ac2a1f317ec7d54a158bf22852517d1a12326461c5174ba58d4e43e232ecb3b0cba2d4a56bcad7174a02dc5dc50ff95722cf405b8b5e8db7200443986da840f09241034925924a2c5a004d3cf001143ee0af921ca1f31a6c56d50f589623dfa879c39315712c365868b7c9eff1b1416e868f1efd1e1e3c39192a1df02fc09981aea1d72ebc27c832a897715dc25d8842979345ac1cc916500b62f220eed16b03ba0e647fb85b5086e10d402d8036a1c314d41c7926f178941d60e9934ea05f41d481786d2a1b3092ca4550c18d5a0b7c42144918c4a0b449d840f58bbe03d42484d0b8bb6178c31f4b87970e538a678ccf11a16372285fc03b2242256a855c21904463a9a6cccf1701ba3662854c2690c760a9416b4cad80060ef465646298116021c31450a18cea40d418e5057a0ae2d1a305c60b04824a6a3c9cc4d1cdd05ee084895b06a61cec3a9817a8397072c3c94d4d812602546a644fd84ba13f4086462993d218a284dc1011f0d4146250862326364a7a22fc4591982117a824c5dd0bca190a7f1c10926aa503a654cca904e600b49c34e778d9610c473b8fe29e8b41445ab853d16713b1e07d8db117e525c619389709a9702540498d4a9d3b0ba418c4e8fa092120a1acc68905ba0d626b3cf291e8a161474e49ed9ace3a3c4f68ec6a1270be42e1509181da06da844c151036505e60bc916c9e5b1a1c8444e7d8c62182a6b8c4071e59359e6b38d7104be39f26b3c25d04b2359a684c0df1a11423e34386850d122a72844c69b2745421e20a841107753f1e2fd8fc6813b17bc04e8a4c840f081c15e507f8cfa45fa35cc69b24461ae25b2cb65167e0f1c58e4fb38a7e3eca838ca1914420f1c50a506795f242b4578505f950e42b453f505794320dc457a44ab895612a404650538112476281cc633207141462a0853f1655412e1218036a08708947d05041a4f606a26ffc0df1bfd40e631c80fd17e540ce07b833a9c4718cc7114fe38c0a3f8a812c3991769407600183bd193e32d4616906d25b1406e07b844d22ca035a464c9af119226f280cd06515f22ae40e38b5e9ceb089410e82171ce920b629d84b31059035607b80d4a02b05b48064e238c7217ba700ce151c46166c7005011865646c4807c6230921402e20c9364a013106432350079346401c4d681d913a5349e001840b0806349a803c9d913ae274c4ea85af216d3ffe559833915013f2e3018fca9ff3014c02c848886bf12cc82842ed85da0d7c5e34fe18c4251da4f5c41f13d50b4e16982d50119310e36b8c430da93f7631193e9090d3f5e30194929f97485c322478b8be61e2a325c64b0daa216c7f68f4d0ca53f2653488089f8f17cc5104c4580060ef44618c831a622fa49868c448df705ac80f42af8d621bea152c2a5055e17ba7e2c0550286067c51e4fc1948a14ca6ced07f051e0a4c6ce4fbfa22a1b5a62dc405055917ae2028c5a8bb317642f58460970b2da48278b84958b3f0c7b2843701ad297647e8ac514b93e6e04a88e69f2b0eb420183e69f2715a40da4dd181ca37427c7cf97070a0c7a7c6c5391f29004642380110e993e067b285329edf0a748228cdc9edb06cc3ad875d0e8e41148ef81389ba305440878dd099cb043c95749bb884e33924d9c9b30a8226ea175c67505d53dae06f81b491cf03b44734bcb83322f2a6e3c15d1b8d11de0aa84769ecf1b0ca1e43038d1e0c0a3dcc04b0f710ad605082b49afb088c6be4c65885e3192678c15519e13d8610a93768657188c19546e5922a1b9249bc557126d130e21784c297130dec5c4427581be09d25c9c03117250f8e07283e2962317b45884b2f96da2cbc2a38b589ebb1ac4a2e4bb1834e13c40d646118c222ec27adc46d1d9d36567658e03064e3b12694cd951a5132c62ad8488860332c41804f398e8e31b63ad8f5286030c0459c4c05812a30125d3c63129924dd215ac2b51f252e766368ba717393cce07180ef1b413cc61208d609ddb1bec37e866d2301347e7768eb89a2f345c68f4f2382aa05446de4f1781be03946a64eed8652385276ec3b70995392e72d8df50652392a6e9d0231ba53b0e0e782089d433a8476d4ead8cc619d43398a489a2f03ac68b4ea582a205647034ea19d4e166c7674e9f865a0ca47744e979c1a38041928e069d171d540ba426d84da43ba742c223200939fe53d8a8314de02dc5474e7ba3e20c6a73cc18b195931ee93b944518f52c365868b4693ef19d433989f69cef090c4294b4396120c62159c2b3168539ce34f869d16a1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c0c86582d10a96000c1de85e70bae43dc7e0454b80060ef42f385d71f82155c2a54c13815a08cc1a482ef2666000c1de85e70bae063c0c6913d1f8214745f28c2719463182603c63d0dbd3006081841915c50ff6334866f223e44dc8d68eac821b447c52440c199f232645f240ad8182060406085df0bae02b497f92e8815b03040c58c6f07fa17a42eb8287000600fc2bd85810afe40ac0b18c8b021a2e4460081f103da3e5c096808b04262eb401b8a3d0e32023c9b29045087602b45f24c018bd2175c1438003007e0ef42bd82811866096c6dc8a21202e01447c4410d81820ff40c58c6f0bd2175c143857b259a0a04600825b1b720b3c3c4904518c204345f247438bd2175c1418003077a15ec63543fd831a03061fe83770182000c33a857b0b021d0c298913703da0c74a238e048e870ff406086690ce619d433786630dba063c298911f1492402c4b143fd818219a433986750cde198c1fe8185183e30dc9928a4887fb03046038c370e86303c8ca83fc981f19d42bd8581181e07c23a1c0c1186e175c2ef864325fe4014603903b0bd219d42bd831d050640c49518c3d00ce349c94c8743186230cc6648c751826312c85f8c708e8705b43a18518980f030466880c1180e33f40c78c5099fb03042ef85d702da4c0a603c18f180e334689b8b8e8183000c2f486750af6175c2c080c1207633440c28287183e33f4298918f0cea22c47ef831c99fb17a42eb82870cea15ec2c08cfd063207c48184cfd8bbe175c84d864299a3030400186750af6160466883770a62463c060867519a20ddc7ef8cf5863a0d22668c5d70bbe030466886430322116433a8319000615ec97392be99a3030480281910cd2177c2eb8caf0e06190c22c80fd0a66529c7af84ac818340148158163031e061c63786dd0af60304299843b0b0e31447c78ca7175a31fc6458cc88b0f31bc89e8003077a17a42bd85d721da0a145e98587016103063818caf0cd214b4a5380c118a2458c5c74c518bd219d42eb828519a103062f486751f7231bc00183bd0af6175c87680c1050a2f4c177907118a2170c6134cd1863632ce2f48675195e3ff2651c0931fc5326e0b293cc990708cc33486730cea19bc33191c3235a2922607cfdf0631239e6418d311a7a239c6074c8f991e41921a0c3710681323e47e8d1298ab33f45f3c0030af634f45f389f51935307e334866f0336065c7564bd98006323c2c28d0084330864113821b194508666718219196522660018cf517b2236c62a401d80060ef42f385d708c21dcc33a831b0bd240ec41a8d552372007462a8c75183e33446478d0119ea37f409f8898816740ec3b987bb0cea0c6c001803f00ce30c44fb916f0166418c8dc8fa118ea307c62a87410ee9355605a89f69a0b087c6aa4c9f9f020cea5f5c289000615ec6828d4117d627d464f519984b640ec8dc5195816627da838c0030af641c28c7c31903e23812818c2812372096a664c003007e3322802c5d70bbe19026dcc25904ba2f3a5c7c003077a19a4339866f0af616043318b8f039933268028c1b82aa056460d489991324bc2603c5e90bae0a1400183bd0af6332209fcc07027e2eb264ccc611932024c12f8db898d731ac7e89031144132e614480030af632e212dc0030af62f64647825b1a0130360078c0d1916343e5cb8be48163000c01f8c0d19161c648228be501620f8c6284c6f801e31bc0738bcc992f000c1de85e70bae325a2a5c54b1a1d3f7e00183bd0bae1604118937c96cb15ec5b280029a47068c0a540c18bd2175c94a80c09917348c00143f3993e0fcc65a4c3398663f7c10e8c8a97232e4463f4c0780a2012c603513da27a31fa64bc6dd1f812f865f08d31192e27d467a4cb998d631d45e689f5190530ce7ef8cb8903b013c0268c3284df18c440e409d84de0272139c27321b52c1e5b4904f160d45fe300924aa2d724bc49c85af126933268368cc9144130de2ef85d722fd30c661b8c7102a630c261bc15102b230da173d1f105ce082281bc161261e18fa74bc469206d12f625e8b349d2b00fc01e8e949c2701440268e12864f3a5c193916aa31b29341738252839f17740e78210a2ff13c48bf454b935e152c4de5189a3461bcc8c45181935a275c19c89aea2ff4bfc66a447388e6388a5e3c02d004600ac1238bc69d3f104494c4d9f9d6e3a7c70642698c6a09a2691c4031a45346e92a814493bf103468d49dda66a07c24dfc6210c46159a305c60b045126c64ef89dd137e071c4d8428f851e367a8bcc69b24721aea8bbc21b0fcd2bae3508aeaa2e3267c832516da21a2a2429c8ea2a2d70cb47574fff9ffe29fa78bc397149d21a6832910d1d4621a48884eb188ae4cc2704cb7d15220ce456144519512419429d8541221a3d94751427f88a209fc70483291d61366678b8d991ac5455e8ab8ed29b3b36747658ea7053236828b2c09124f1458e04580830959456e5e08792a2af3b3c6d08ecd0e7238b27d2d4c31f853a0e236848284233e941084dfd844e0884741445184fe0c9c1928dfc876311441d8506ba80e0842544cb6922ae2a226a8c03b007235424cfc69b133d1a8e34d86a70d4539ae7358f0a9b3719dc2854aeb8d3a2baa147c28f1b352e3651b8b8d14b11a8e3518ae89cd739ac88644f389e641aa735cea30a8e41922c6c58d0d2d) (ReplayFast.packedGroup 6 0x32e06e80ca821b181417540f58d362baa04fc09f0761036631582068183099c0e540b38d5a30ba058c099171102b608b8c5c80cf019ca4a406d8d9a302a033c5c71811010e3458c34803b088c165400f8a86318a003c0e709f900162c289908007000c03980770a36000c2bd857d22d634da001c5d70cc602b40028007031606340c0800f06ee1b7c81a8cb90c7a0ddc62a80030af62eac2b48be0801f0014003800f02160362007c00503160072003c00706ee00140568003077a19a433985e90af6175c2c0857f0a6214bc0c5818d2056042c948800f26fa07c40458083025a12b401b8a3d20fa05c428289e71a69001e00280070bd2175c0c68287003a042c33a86630ce602b433487ed2076000c1de857b0b02003c9be81f1010e04b42998a3d175e05c493481490f1e1972007c5e90bae0a1c2bd828104b636e40078a20803b19d43318673015a19a43f68cad0a65003e00190771a6d001e0c58005815a19a42ef8005001e001c1bb9035030a14c429781872076428403387bb16ca00745e586ff20ca315429d8a7d154500761bb903500ce4284334901f0df605749f18cdf13ee4a44021916d17ce39aa003c00f000a00740c3903b00ce1dcc003810c80cf3d7c41d400f800a19d42bd857d001e019c1bb8185181e0a0418e825b1b72288429883490f76282c5048a0315962812033c00f0bd219d42bd85d7003a0a1c6078281063a466200ec1850009003e0c38004800f18f46568a8c800b001c0c880ad000a000c1de86690bbe179c33986750af63e2c033831b0a56003c36e86f71a7e41948368c2d154a14ec550400f8bce02b4339852b000a3e2c33a8067063600742be8581071a45ec41e800f0c7a325a007c003007e32146a08cb5203a003c60d840b0ed605f2033c01d000a02b40038c8300ce0e241a440678cd2177c37f870312c6300469d401d800a3e2c003800304aa0074033863d1f9e32146a08c2d001e306c20583f280cf0ddc2f380ad0ce614ac00183bd0bae3f0200ec37704aa00147c58007015a19a42f386730cea19bc2be86630a560e1486e901528664b04831913d00ce464440e8533212a10ec6938b97181a2f32003c005015a19a433986750bae198c0c787ed000e18f422c86df0a65001e002857b0b0246d40c780070f7619d418e8003003a14c495f401d815a00142bd8581236a063c00387bb0cea198c33986690fda0c742998a9b003a4b22003c6750cc619cc05686690fda063c002800708b208642994007815a00140c780070af616048da8675063a15f4a19900d1aaa27dc0a6816d2362023c9648b0711cd001e33a86630ce602b433487ed000a15ec2c091b5031e17a41bb88350a650016001803f0bd215ec2eb80b101660a1c6378c0f0e860a0412d8db91442001c20583d70b0a2f3c60a82cf02aa1e2400292ac800f36e40018c9d18562fa48d9821d000e055462c83c500d902ce05880ad0cd219cc2f486750cc602cc60783771fde1fb429940b3816619d405883190bbe175c3dd864308b2000c2bd92be816702c405686690ce617a433a86630fda03040598c0e818302c433a8cf4816303042bd8f8f19422e3c058818f0bce02b4339852b200a1b74299913708763f5c5c889f11a4e2eb463f8be507c63182060d0050dba1c0c06080b1015a177c334867506360e347f3857b0afa401a060c0b1031e179c05686730a56175c80286dd00060ef433485e90cde15ec3318255070a0a140e6831f1a5231bc299913708763f5c5c889f11a4e2eb468740b1831e31bc2eb85df015a401436e864300060ef433485e70bd215ec2bf90ed050a2f4c38193d706920dec06090dd2386328404580830256067c7e2862901ea311c256913d087602c2095d0dd238617a4339814b074235840b8913728a1030633480ad0ce6175c2ef90050dba190c0c7866f1d5a05c428785e70a5614cc288843b0b0d02ce1bb8fef0a6502b605680c1016606040c38185183e18f48e4810d8ee62faa059c0ad018218f4059810b1a7502ce09580ad0ee604345f5812b015a175c331810d0dbe03040b18d27027e177c0598d3b09e240da086c0c10cd219cc33a866f0cc6063c14485311a76402c0864289831e04ac05687730cea0c6c144838d22f60ff469d4289815a19a42ef867521960b4414486f9191d0a2605682d10cea432c0c783a10cd219cc33a866f0cc606940d18a488433175c3318c06825703040568c0101b318f469d40c18182061c0c28181015a307c8e48773051232b481d80ff0cd219bc2be857f1b8e07049a586fb13ee3ab404493e3008646b454683f9105214bc09540c1815a03641bb90350cea152c60983170afa15ec298903b00060ef4461803f05aa062c7d18cb900ce30c48b78219103a311438c904511324afc83880c106da4a8c57f915519b10b5605680d906ee40d433a854b18260c5c2bd85311c8d0366609854b207602b400183bd1186258c38188b5031639e454692eb206a248c55782d50a6628f42ab855301b12a3600183bd0cea15ec18b828923722f648108b1e916b000c1de86750af615f43b983190f7622d45478a91151a2a2c3ca8fd10b5e42dc0078c1b19c634146154c13815a152c64d857b0b02304c8da8190982708cc33a866322b9152e2ef85d70a961b7431f454b815a304c0c68f8b0cea0c6c4b18cb3195e)) (q (ReplayFast.packedGroup 6 0x24940bf8ec88023031c76c819b1c5a0674765801101fa3a9c76b816b1b420a6426d92071e664c3c769420b8576104c76740fd80ae058c1e68ed7018e3b640ce819b02c603f46e9801109b638b46d080950016380c087841908263b4c7678ba726021584399851d1d1503f602b80c71db2066c6d08e2d02c63b5c107820b0b3203f420c8417082617aa107c0c71db206742da820e8577025420c84171da63b3498083ad215d083e0638ed9033a3b2c0b182bb041d17ae7678ed31d9a0eb42f542bba0462972008c0111dad03f60b183cc8023002c70180c71db20674765819b1b42058c0b589e90022040415d4011818e3b640cd89e902c6004402c83cc8023031c76c819b1da63ccc0058e031b423b3c8ab80fd080a00442708dd6818f002c70181631dae05ac0638da100a603cc00d8a47011a3b4c767841709ba3b3498987d70ea21e7a063ced70016380c0b180c709ba3b3c02c84130799031e05f8ed7018e27a620c84170826455a063c163079a002c7018e2d00b23b3c23680c70e9a1e7e42391fe818f1cdc3e8931d260225546b98ed3018e3b3215dcd45011a3a9c15c8299057507063ae8dde82c744dc76b40fd9d9e31dc233819b1db1031e62b862301f9031676d840d0816101c7698ecd1d9e315c1d78162801738b40ae8cdb001606543cf808524523b4c06381811bae4d2c8e18ec502ae368407c8d7301b600ec08481c1018a0a340c38ec918321c9c76d8d1b1a5d07060c08dd7001606549a591c31d8a055c39a873f13ee27c2063cda108c611ac63b8ed926a613fc566400b99b636840c08dd702ba3b2c00581971c5a3b640848095037e061c764835302e61d5c3ac873f0e6e256c76280c708d611b47698ecf082227a47ed8f7905720d9452e40c7812a120c06380630532503c75382ef2641002e66d8da11d9605740a281c1245238b408280db1da6002c76c88b31dad002e04a846b09061ccc0c3875500163b22133c26716c5281e2758310940b037c7478f6a9407089c3f349f7a81e256c17e8ec517a23a02222c1551f3510fe9a4880d263a024421f84451f5602aa4f8c1871d91143e07680df1da6006c6d044578442086c7408ced1d4d10560a881551c0643546eb40fd999a03f422b84151f9a143c2ff938893cf4bdc84583f987f246c20eacb2116ba2dbc5a8857303a91e2e3c58da91dea11a4777478b8f1636942338da68f1711ac6f646a3879e2eaa31ac5691de509de1bf921504ed0f3e4e989d91392273c3c589ca85a73fec288879284ef02ec1bf8245239a2c447db8ff10c1e1b347ab838f054a1884832837f162202ec12291cd1f6e3fc4296843b04aa1b348658c870cce0fcc31b861f079e18d490b82d31f3e05341a486a31a5a21a477f8ef11dee35ec757821b00a209da4e2c39d1cfd12de25b917e936b180438094c692c7423c369427381f609ca496c095020e1d6c3ae87310e8e1d4c3939207108e05cc47191f30d5a43d2492c35317a90a4e149914486b30d6482649098d0e24221efc3df0b6620823bfc6bf21f1098e2fd90b50efe098a48cc05521052426211835e90a30e7442843a987523d5a18dc18d0635239e92d839d0cda0e0c1b148c3a0ba08a49a7446f81be03b423747f7898221147e1432396462c64558852f16362c5c34085450d4a1b045c28c79105a0c8419186d90fee44ca45ac4b3113314ec48c485f8d36462c8dd9028907b187c81f48358c3645e22f7c5ef100242b2290c8010e261fdc290856d0ad64244801481d818241223f6d023034644023ddc8f912820dc444d47ab8d4a1eac2a284b91f5d1e3ea2d932907f518ae3158a4e8f13091c8254773835206ac1cf80d68e872be41b88a1c8e4717ec50a46fb95a22c1237ccd0b1705128e4e584a3139d003e1f0800e8a4b2c9c2928b748dbf02649d546db85662dda322c2a50c890bae30282ea8cf339fc33ac36f15590fc650383f1006d19ce78b8ab48bcf17fc2f3409f8cce2abc168862523a2027ca689335063d19be8798af88cd317ec2fc8a2a821b04348654663a1fe2be2315ca41146e02dc52c45e986f624ca251c9d50bd227244e684a3208e507a314caf1124a2c8a2f7c5750c2e1c8a2f4c9d5135e07f44d545e7846a0b52001c003178d11ce001847284d3000c13444f3800613ca158c0030561177e00190fa8baf000c76345c7800639da22fc00308bd161e00190a88613000c1844581800636c22bfc0031c4515f6001901a813b000c04e457b800640e2176c00305d90a9600182a484db000c136454b80064872183c003060d151e00189b48a1f000c5f940d580060352282c0031fed13f60018b92897b000ca4144358006480a1fec0031eb10fe6001927287e7000c9b043e3800624221ebc00312590ec600192fa854f000c153431180060c421c0c00324e10dde001928086b3000c90d43138006217a08ac00302290bae0018f9085ab000c2f742cf800619e2165c5470db50a8e56b8b0a851312f45594287875a0f9a142c84d0d6d0a062ee85e50c7d099e5298397157100be0178035086a214a12dcb7d1586246c58142198c0a09041688313155d08462fe94a0840f27141c989b883e3321c10841cf990e41aa0e6c2212271072e1b78358837714fc7a34171970e12220b1d0510c8d052e0a881ba827f0a8c0e7412b8702462208bc6cd1531) (ReplayFast.packedGroup 6 0xe40c48e03029605fc76681db26560f04982804d02121cfc3a5871d0eea0cdc09b41899dae05845d5851b223e10648fd417f9ae63b5c0bf8e0303070584a44417f9dae105c1de80f70296002c20a92e90a22146c6eb84db02da05fc7228ec482ff043c049813923ae2a5c3a484b30d1e41143aa84d125de05cca5287e882c7043c005841509b6056c09c40f78016333407b414b801633340a580f781da039406f8ed31ae603dc6d0415b8e8e41520a5c14b0c8e042c76b414b9466375a07bc45913cd032e76b800b2602030c767846326d101fe90c84828017002c76b401fa75e4b2a005c07f1b4203dc0058e53003e3b4c2b48ed9034a032c7018e2d021e05440a58749026e36540b193328297052c0c5814b208a002c729801f1da613846a3414b8eaa1c9c82280cb1c0603dc0058e53003e3b4c2b48e2d021e375c8f287750d1e0bbc0a58d730126305c46d905902e9052e0058e5300fe368407b801f1da615a476c8e2d01da032c70181a51d963914762816d02c64b04692401f8016394c0658e0300fe36840b1801b02ce05b46eb8ec5020e052c765801f0e921d1c393875b18323dcc0c18ec88297375c03f8da10016394c0d28e2d1db2052c572843b08b23dbc6b9414b8196380c0058e5302c63b3c26e8847152e1d3c3a482ef05f20bec3bc90451d923a040bf822903d63a9c85581c306523a8410140f78196380c03f8da102c633340a58ed30036059c0b68dd71d8a056c00f88571d960ca475382b701ee211c0d28ecf09ba3b6207bc0f715ca11e430181fe82b7032c7018dd7020e3b140058e530e921d1c393875b18323b240ad80e50307063c6b9415b8196380c005939f1ca5052e0ad8ed90196380c0a58dd70076002c72980ed02a20134716939f114a2e7c3af8ecf09b6104c8a08ec519263b6a0adc0cb1c06052c6eb800b1ca603b403f8da102c606947168ecb24fe39141778fa91d89052e0058e5301da032c701815100fe36840ad8ed9034a38b4765810f02963b1427081b525c21d7419690451d4e351c450818906c6060c764415b9c5a059c0058e530196380c0a8815b1ae6205495d84db08862bb4766415b8196380c03f8da10016394c0b180f11a4a291c20b8ecf1d9a1374989848f19c9032e03f8da10016394c0b1819f03423b640658dd702b63b5c00d8ed30ad23b2c716818d1d923e8c1a9914315f5032e0658ed70016394c0b181610a1d032e065800b1ea6394a065c75d1dae01fc6d08e2d0016394c39391e503423b640b1816100363b4c2b48db280ff01fc71640c783de211a03fc07f1c06002c729815101be032c005807f1c06394c0a880df0366031c03f8e03021e02540b9823f180a0984177800b1ca6054415d838f04fa037c025875b0eba1d7c3b087310e8e1dac3d180c319ca004430e86ad09720b7c10486ad0c3a3b143cd830f03f200f474042098016394c0a8828d02c6332c6638bef1d4e3ed410491f10f06070c74089c31086077c33f834484c3002c729807f1c06054406f80cb02c609f40058e53057601fc70190e31d8a031c182861d021e0e3c04a80df180a05cc211823f051a002c72981631996331c0db8bef1d4e3ed476191f10f023a043d6834b175217c4130836b05ee0a0c50043058016394c03f8e0302a237fa065c755262901fe13e800b1ca63334089807f02b23b5c7629385140e343203fc2bb03463b6413e8113199a3e8c04c818d031635cc1a3920d060a343403f83771eb6032a1a3c27d031635cc0c68fa30576068c76c811302b6002c7298ccd1d8a4e746ff875d08da4114767814925de13ec281830900fd0aee005827d017e06b40d380c71d960a64753828d02c649ec2ae82090b6a297213ec00b1ca6037c6eb8dbb1bae002c72981551bfe002c7298dd701be3d4c2318dd70016394c0aa940f0576380c0848095017e1d6c3a981750a3a0d1c1c781ad04fa31dc76993091dad09f627f85610fda09f476b4347801602546eb81090eb61d4c0ba8423018e05cc11f875d208a187423182bb1c06394c6658cc71d96068c76c844508da3b4c7678e9f1ae60a7497785fd1f5a48c215dcdd70212002c72981550076031c04a80df009602fc6638133034e0e3c15d875b0eba1d8439887470ea61c9c0618ce5002205cc30e86ad125a0b7c0fc823f12b61e6a15dcdd70016394c13dc0df1ea507e626d846303ee07e47d0870b08020f741d583f71d9d083e0b692c10a2505fe12a827b25de35ca063c00b1ca624f40638e0302a21cc43ad921e818f031c0058e53127a33340bf820f1d8a228476b81130cc226749c282ce841f1cc43ad800b273a394a0bfc00b1ca624f4398875b01be083a07ec3290021031e0058e53127a1cc43ad817f0016394c06f893d018e3a9c07e8e810e6a0aec3b683cd068e0bbc8db818b00fd0d1e0b28163068d0f360b18cd285771cc43ad800b041e394a07ec00b1ca624f4398875b01be03f4107cf531bad03f60058e53127a1cc43ad80df01fa0c3c0bfd39d1d8903f607e8e0306523b140b28bdc81fb002c729815b17ba3b140ac81b2818f3a9c0058e53127a1cc43ad80df0366002c729893d0e6a1d2c0088e030eee2514740815502b2375c762830f1f4500460a88dce8017002c70180c71db2066c0ce8e2d1b423b2c04a80fd1d4e0cb400887350e661d2c3aa88571bae))) (q (q (ReplayFast.packedGroup 6 0x61c782d304c2157c0088001060a28bc586430584c2004442d8f77175245f457b4001961e00045818af116022bfc5098af90e46107c89885750c2e08dc7e94001858a118c16f8ba9047e1ec43d787b31f621e1441187990e26219c18286ab0c2e404c0fe85f50666089c2d082a102a60f6c20380e11fba00042498d090ae10c165bc919316ed0bde5d4906685a70b1402e429b8a6e42b43fe8fed0fea20244a38f0680230044561813d0abe0a5e3809204840715a4727413d8abe0a5c34c86b1027a1c0425b862d0dfa0e3c1ce836b04062ab43158ab7157e2ad42ba84b11efe0e2453742978abe00449488ac28407157c8808701027b2b0c008c6cf002228dc5608abb0d9e0e7c2af920528d61abc3358ff5040604f4130862d156e03448168aad155219f4068902d01320a5c430885b10ca1fd440c8fed0e264fec8df809d205a0a5c431877d14222b7c33482390b5e2b749a794391f0a18f415c4203827a1b3c130820328d60e7c0688ff50cd61a648168bbb05a60a6c55642d395b62b245b491bf18522b8214dc297157619f414d82dd156e46fc0dc8ab8853729cc53891bf185229d214bc67d216a3d4450742038d9e004451b413d8d9e0044a248a36813b14dc78388390ad60f6c20d849307e9004655a8db3013a0bdc2f9922110c21fac00884a122fa0d12008c2f705a6027499486b10abe098431686c918ca3fe42f9922110c21fac1c785830d2e1a1c146813d00220a5c21384330536080c167429b895e13441e38ab0827b0a3409e85830be60e3c34b86871b860a5e7fc83f5091a13a427980cd04070aec16c867910662ab209ecff90be6488443087eb0b061a1c8be8dc307ea123494480cd0332067c6f98fc30a120d14257824707e6180c5d783a709aa29347e0818b0a92466a04ec28d05ee160c169855f0d2e17cc34382610c5a1b242888db32442218c43088650f0a1fac38982030d5e482414b80110ae2370c1c7858308c60fd42469289017e06640cf8e65165e37cc71283c7021e0274077849d0fc61d2c09e8857233d0276a1d829a8023160c2318dc307ea123404e9289033e15a40768e1b1c7a3ca400883c5078e1f4c3a6409d8b060fd42469289033e3c9471c8e17078e00443a49045053a361404e86030c0a46c204ec09d1d32161479e42978d5e157c36484930ae241749ca81b108e211e42bf8ec3010e152c0d4420385ee17cc91088610fd6080c250829684070a3417b82d30be636cc91088610fd60c141a2855f0a22098418d820327ad0d163438533237e12bc26883c715921e5456342038d92109c87583f30c060e9c1018a45016a02ec0c5918d2372397218dc55f0a22098431686c90cda19ac8df8533084e43ac3018203148a062c04e8e5d063a19e2182c55f030a43ac29991bf188219ac0cc93d685a71ea433584850abe440431682d285ef157c31682f722021ea4242866b05a736cc8df853321d612840c282d285ef098455682f7051a098431686c91582198c55e84310bfe0b54182838f0de2079473f809903c22afc2ba869d06363f0c55b431b91a21a1c35f84b125520b6416784c709921e2450683710b2e42d2182c81f28d10bde343826108c62aec56088cf11962af417b838f28d24ca434c8ab7273614dc88e90b31016213c35b856a85ef2b040f28e7f013217fc343914b141a0dc485a88610fd6313a170c9290da90b061b88832856f109c15b42bb81322c2416742438c1e090c16a42b78c1e0b52123c60f05aa091c8ac429795622adc8588ab485070984581427d85be0e4411f88250e2a1e7415090ef06650986130925b0cda0e74a2d862d28ee157c21384a10656180c27c8a4506c5098649b853284172a1455b833916a5081652c8a51149608145294209988e4cca102c5372149080e27c8455137507fe18d831683f3016401783fe83df1a3ca1441db83b62c320f5c4310aaa214a0edce7f06de2c0473f836f0a5a2f6c89888611032449455641c3923a2bf20d9c5f90c321afc2a090a710c6216c3ed87df1e9a3dc48408fe90dc6081414b86512981062636586050006171a0bfc42310723fb440487fd10321fd42a184b90cfa1a7c3fc93fb09c615b435d80ed09320544a5e415b85ca0df4889414b8ffe21c4329413786b213dc89740f788264ce2065c11302924e1450340c580e601dc28d8db6810b18dc2c3404f861e08a2022c04f2179002e76b80451ca6002c0b592290c8d0116716814b02b60624701810f009a3b5c0b6813701ee002c20a8edb018a02148a084db173e04e43a68737008a3a041188d251b4202543f2903d238a14747c680cb1db102160bf8ec9026e056c76b80c51db6052c07b800b082a021420c841708263b4c7668ecf0316375c26784cd036636849bf92f723a2118c982803f0312380c02680f70016105466687c10e7e1c7498992fd0eea088422b8ed91d4e0bbc74084810c1506ce76b84171d9a00fc2098ecf08323b4c0c48e03021e013419a80f7001610546658cc7012a082c39c930108d2309426f873505821f0417092fd270505fe0c7813682b704dc0c58dd7031e3b1407b90931d9104de0058ed7026e4354701810f1ae610540ad92af02c7136c288413782fe35cc07b8ed7001610540c48e03026e058c20c8ed303b6351a0b1ced702c6450209bcec51bae35cc005841501ee) (ReplayFast.packedGroup 6 0x9bc168937c8433014c02c86010a5e14c41c7853500e6015c03a8695069a0e8c917826f1a3a0b4412c916b048502f6300853100e601dc28d8075017a062c10c834d04db016402a922f1b3607fa10cc02900ee0f440138075074608649be425992ea25344b98901113a27ac4b641fb83aa1b740398701004a04c405ec07100ae008c02983a3074a18940ce81910a6202f40fd94d0848f231c45d88b91e6e22f2121c85f121602dc478420d8a5e159a102c07300e201d403b88d31125075602980590912075448841fd804a014c1ce8bb283ab07540fe805900aa091c12c8205041a14f412185751182141c4bb897f0a5a24dc4b58b1924de240c34385f9214e0e7c42d8a631155081602c805311162454444853d040909664c189d12752262c2ba898d0a5a24dc59f895124de241c34385f9214e0e7c42d8a63115d091e10685391255083602c8053040b23046da41d580e601dc123820d167e0814039805900a601dc4ba851303a908361028db300e601dc10682478a362462106c20d0a8214f44c0420d80ee01cc289805900a636d20fec1fd0419090e9d4897b122a2612106c701129108160298059091224420fec05300b212244888bab00b201cc03b851b00a607562a08db483a3426436b41cf8bf241a4910411d8a72416a066c035073e4482059cb0f0165032603c80030abe18b437b866b237e14ca059cb7d16462c045a98a5916ee2d7c2fc823f083e17ba03cc55f006a0e2c25b40038abe0cac5c58035000601e45d781e9251101e605d8034800700d405d855f20f60cac5d783af081e1e3c0cf819917161b243168035056e1e2421382430c0a000c03c86b1048e2a9c2709137032204741368667268d01e601a84a10d9210d431684270486073c2af93f521d500d603c8701006902767728ee10ad2395203cd001000100d6000855f20f6033419586c907e6180c7fa862d0192098415881d1006a01e49ee8fd680f3293418b818d231900d61308079000212842af907b06920e348dc803525e606645d585111cb900d60008ff50abe41ec06686c90c5a03241958603056200d41f982b513f20044357900107f61bc4044814904fd01e6000855f20f6033419586c907e6180c7fa862d01920044242932928ee441c380838f056a0ac452681d100f20e348dc8349161a18ac73f81e522aa2bfc0fe8ea880f30cac04c84f3074e07fa000c079013a0a0c04e80010abe18b40598af10e0251f2059c55f052e070c008855f0c5a239c5098af914821c042fe86c3083e08dc88086fd15fe0e3c418409d813a01e405981c38e02174a059c3511619027604e80b30e021212059c55f013a0a5c2af809d000200440e180b321fd070e5258701096e44041b5820d164102ce20f855f002218b438084b722021bf41b5838f01661ecc40081c310722eaa0e1cb51041a2942059c2df175220141ab409d86a22c3403cc0110abe01e416f80b30cfa02dc04e92f3071e0d0450c409d8386004403c80b3016e19f404e82df0d9e1c8c2af82610cd61ac4102839120ae20ca0e1c01100f202cc33e809d05be1c8c2af86bf28d651241cf920501a2070c32f86af0c7a2aac7f98df7091211fc20786d11f0a165443081d522e6445487f40b3813a01e40088b23144a0dc4517885b1eee2ea452c946b289219ac5a991bf18522d7a04ecb69002201e416f87230d7e19f404e946b289219ac3578a1f16ce2d348df8371060a0a7c5ac409d80220b7c52a8a1f07220b0203cc6cf04c2284c2af8b0115e200040088afb2262218c3c2807915ee4ca4a24838f148208dc8be8aff0c2e452203ccaf122622194389885b1fda218440c87f50fd619f404e912515f229ec04c91bf095e2bd4268891d077a4cd457e40018abe0b4c130800126524bcc33580b300f22bc45808afb15ee44c4430885b10ca1fd47f68713013a1c3457c40798166157c00092f30cd64ca403c8b23144a2d4c5b4837118521c345af407980220b7c059872300020b1433e81c300f209f412c8a5484fb004416f855f01661c8c00092f30cd64ca4102807904b30e4441942058e1a08120e1c55f28b64ca431680d1057e17b45998033176502ce2af800125e61a64335865f2622516c99482d304c2004431686c916062c945b58b7d16aa2de40598a5b01a20a6c8df8b608167289c11c82c5051a0e4430b81fd0b3e09f45b985ff0c8616442bd91f11d6a35ac12e80b280030b4c1308001161902e68d8819903210006169839f04c200041c7801108c61c8c5db807915e22c0450982c9058e096489888611032218c3c2885b176e284c11b86a111ee23cc35f91b90132415c33d8c3b20522bf419e80b905420aca03cc01106e2289405b8a1880030e7c1c782d304c200440008a5b14b229044fe87230cfa459a000c00105a60984586400185a60984008800117523ec443391870c510006391800105a6098450982c9046e0b1c03c8f6515ed01e61308af1160244c4430881910c61e1442d867d00221a8447b88f30d7e0e7c1c7846327f61aec892833d00f202641508aff0172070c57a42a18aea185c0fe85b30e2e0a8438e842125a1000616982610022000418d8333145e216c7f68f7705ed0cce5818b2516c22ea43da90ac86370b4c130831b0021000616982610022000418dcb6b16d20c1442d8f7717522bea182c7232139)) (q (ReplayFast.packedGroup 6 0x16402b8f491119008e02d85d50979001605e805900a6008c0028049008a03d421d809726ba3f6c06081790a6a04442a9824282232364454839111fd0306755866d0c8e460c060409780b2014c488862329c6122c02d809700e201d47ab82d6812f014c02c891129c6016c2188111012e242c451861b10fa32c43d38902812f014c02c891129c6016c04b8395114d03d600289111716243a04bc05300b205c44b44045800a008c05e80590052014c03b80c51e323c5420280451bc604c421d809707a23c4a022c04505de008c05e8f1900b23c5402980c501c6015c75b80551c1a00ec0a788e30e8245dc7904045804602f478c80050f96378c02c8f15080a014c06280e3008a1cd407a404580aa38340a7803b00ae3adc0228f208263038c24e87e10e6203d62418e36812f110c0c58d808093001401180bd00e6016402b8049004a00a4029805500ee03144a08601298e1cf4129813120f20f541f680f51c1a3c6475b8f151bc63a4c78980e3080a041c0a781c5042a0eb438f806f0e323a5c38387d7087a0f1c220809707ca52844cb40f580b2014c07a817980b6538c48840f592821cf44a488a7072e2342002c0f5000a250207ac023017a07b4441805900a6031407a8179173a118c039807503aa4ea42ab834d048e0c9410641d580aa014c0d381b103a907b6441935d02f2014c062805901ea0a645ce8551114e124402d85d50a0a252449386cf0f76192a07acf1908d23c52060c07100ea436407a82d6804702f4011805900a614d45ce84890a6a01cc02c805500ee146c2838e1f1e6a13744ae4023818224440f680c10046096405e800511224ea441f897f04ae23ba12cc9a1000a25a20bcc053018a016402b8eb908d23aea011c1ed1292030405e8023122224549d4807300b2014c03b8b9d0aae146444483d31119008e05e8023107e220a011c0c1122202f4060807500ee191c011843b00a601cc038805900aa2e7412c819d073e1464734834d05ae3a9412a80bb02f2362a106c20d11d9096602c80530ac62e7212bc053018a01cc02c805700aa01d41a682471a3e0f8449a402380ea4ea432386210d921afc0388023005210e412b897d12ba2c644bd867d083a17e48538863280608d416a860505ae0e7c4444257a752095c4ab894b129e254c34f800e84af008c01484392752016412b895f130a0f8479784951305095e31093a90d924294851908d12ca266432686850ffe185447a85e71325090e2af8205123d030605e80c083db02f406081ed1222001605e8601298e094c03b807300a6031402c800508d2146c79a400584860012129d4c7004e00a47c18691071614c49dd4005805201dc1ea90791e4e001474d424380e601dc30f88d70a2e3cfa002c0591e5e014c06280571e8609f400241ed817a014c062838f00ae01544888fe910e221b41218253127207b412b84691c323aec19488ee84af016402b80551a3e23ba0f6c711103602f41c781ed0c321b0402c805700aa34b42d48931132215cc2f9858904ae38646618eba84af014c062805900ae012402a80e308d2119470a8eb91a3e0d2c0a982950fe107b633e88230d8202f402980c500b2015c024805507be212c700815304da21e412c827d1e5e038c2328c930e361ca439a877104ae07b48174257817a014c06280591e5e038c02b8eb90c8e15d401382551ec22f7c8da843f1b0507b602c8057004e01d47e381ed1442500c12b8bde84fb11a42cd8eba84b30964410426d8b5e12d412cc4691e85094e1c78fe910de206430c893900b2015c129867d0d7216a48b5425380b2015c4ca90cd0b52266a121c0bd247a24d449c85ff017a090c038805900ae01d43238cb71a160a9416b4243a296090a123cef708d23bc2121c38f04863fa210cc95f12ce42cc4ac40c180a601640b840bd817a1b3c060870283ab24ac4a4891f12de245a060c1d50182155c44140c183aa4ea406088830aba08644cc898712fa2594354800e8433075405e80c1110615740bfc049125621dc493891f02fe2442106ce7311c22364475800f11c9030605e81d50a6a15645c580c1123d08164478885214a222a060c9390cfa249c851890e817b24e44a081d5017a0302088c989120a0e5445640c181821c0403980770a36086402c80530222297402d94e30a5e1582088c0c10e0201cc03b851b043214d402c80570a6214bc2b0862302221a642d68e728223044448d890b1202241485c88fa822323c446e88e521722352060c70100e601dc28d82190a6a01d4137834d018203d452e811104b20c640c09431040a21ea088c38904b103d602b80530c4a0b0a060c07300ee146c38082190a6a016402985ed29c608342a886dd00e601dc28d87010bca235c07a805300b217b4a718075069a2eac3008057004a009c014853107a2094c15c8fd9018209b40988259048e1a0c48b811105e21b04416866e84a701d4039834d00ee146c011802714ba094c12c914b103a09b210cc38304320d8c137c05900aa19b46cd42198a5e0164029856122be17b4a7140bd83aa1c0429a838f017a086412cc1110d361b9c121c86f1032234489288b682230444478421987061804013802900ea01dc29882e507a21b7c0fdc37926f902f60ea87010c0200a403b86dd03f614c41e8852f017a158410c83a300b2015c013805300ea) (q (ReplayFast.packedGroup 6 0x186236807e80bf314c0c08c1d029e30e467b810900c6018402f806b00d22f0c2bc85770aea15cc1a482ef013204dc0cb819319f62ffc04a8cff0e0e1c143858733104e1cec3ac84830b7604a40ba8539209d08467de90e10dc506be26480368247048c26a40c1835e06ac07980d6813f2cf413f809f167e14ec04c837d04fa4f24172837922860d9c1c78ad5046a091c0608531162e107c108826f143108464ff821114cd091e59f8ad5048e1b64400853b248642b413b427f813e0df404c917f169109f604f837d013245fc0ad427794ca3d54518409f8706027ca1089ca84df14c47aa8b16813f027c8888b4915062d1452786730d0620d204fc38322fe288c9c785310cbe0e7404f426d8d021a0c33f8a9c84c714ec4e841bb8a2206ea12cc6810d4e1b04416832118f1095e25885750d5227ba129c68b0b161342120c18b063908662988b2280db01b45d5412b82562cf45af8b6316b62d743ec8b1a82572ff42928b4880ab015472b409f938e274c4e7890d139501b609586e104320e2c3068253048223241bc806d0a5e0e2c1688625174647dc04f90ca84a7086409586e10752086409586e1119104ae10c838b20ca1c0451184b7275e04ac1d042478a622c5a10cc219071618348329171048e3d5c298852f048a0de4036838f06021b9c437886d10d220643fd82531e56147c2598a83156a44945a24253967a30ec5af42478432091c2979018848f0864121917120ca2984144824717f614c43144247871e448447e4243956a2bd448d8b4484770c8c59342198716513c2978701144601e41c3938f096e20fc29886f50cc62714314865d0d86445479588390ffa0864486915316e108665a08709156908561b8823904c508360b08130840b19f41da42038ae617cc3ee400180020aea0c4c001031107ae00081ea83fb000413b41fb80021fda0f6c0010f1107a600083f0821b0004086402f800200ba0f1c0011d3907860008c0083ab000488b41c5800240920bfc001296d05e600082ec82e300045a1413d800231ea036c00100d904c6000898e822b000442241118002078a07ac001178903260008bbc818b00045da40c180022e6205ec00105d102ce00081e88163000457140ad80022a9a04bc00114d5023600084c480ef000452f4075800228d2039c001107501c6000885280b300047cc4037800200da02bc0010119012640c9124808b011402486f322c1012630186210d9201247f3916900ae01648de8f5f062641ec0389085290e011402c80490d9202648b481e10c42180c7f38073237a0c4c83d87010d4501c631080490dfe01cc7f3860322d21b240228059237a0c4c83d8f5f07ae1c0403883b707ee4d5a039c00115a60ff2038c60307ae46f47c3807117560824189907b218a09141ae93dd03220c3c05689ed0926269c4d287f9135101c630191bd062641ec000845f15a6128a02dcd5f1da1016602491690c421bfc7f380450e021b2402c805b00e241ec97b90ea80e300045d583d7013217a408a807315a601c41d99335079d01ce30183fd07720b5202dc059009245a431086ff07ae0b9436483b700b601c600082e501320944127835d006e045418c405b8132180c31086c907fa0b5476e8693022a39ea02cc049000202c202bc0490c420f5c7f390d5023643442f440558c6a3be2029c23b1e35012602286f122c101161bd80450c4224ea022c62105ca42ec1bc80010c064f8c9e68317045e12ac31f4029a002158a013ce5104063932012c62105a900167e4856a80030004468802500020014468892b122e23e40138383071e0e5c9ed88a6804f0004298852f121e2fec493400592820004370870300ea01cc002834f00ae015449c88b70d3619f446883391c0e3abc19691a522490016002800111a223e4012c1c71271001600082e52196431412589411136229c48b85fb2442216c7a68fe511a100064a48001008a1c040028883004a49bc1c7839f128223e445b81e5114d009644188c1004a009c3808058804b157448c4005910623040138025000a1ac43d240058e020014013803500a50016002863d110601cc1c2802700521c04462826f009101662af80528093009c5d5804922964ea4002807100ee0164256813d0166250449a88a70f2e24ba02cc0050942014e4a0817f127100a603a8073069a1b2400286df0632231401283090dde1bc4937402580b20094014805500b6141c2654027800a01c402c805300ee009a02dc0250052155ca3f40279242008e29684ac80030114002802700ea0004172837b0c721b7c0fd800500524782000c7011282001431e86c900e20164029805500ee00047f88245289e12b423989211182141c44489d1111614dc1024001800a01c403b8023095a00044414023800a016402a84a1004614d4460850703fa2744443853d1111008e01181b11106014c02a946c804700142508023092614b404b805b113617ec42e892a812f22f445c889f0c9e225a02dc3731135008e1cd80228093015c0298f30808b2524038800500ee011425685310a5a4a649d4849300e62eac28d804900b6025c4b587f912b1025e038800500ee12b421d8053018a124c7c691d51b15016e02c898512ee0f4c4af404980e601dc28d805900aa1ac441f923b0a1614d4257888b24b20864405856a808b4ea424280c91b9a) (ReplayFast.packedGroup 6 0x74005405f9dce089c788404f880e3c4201cc1811bc100ce1178074803333dc027801900722ffc0198ceb08aa40ca00cc04f00722ffc07c8cef003230e40348c1d0aee15d4231847b19f613741f587d70ea2211a01cc5770af2006461c8069183a041c01c804d01522f5c04887070e921ccc38280f919de013c02f8065108e215c40683dd051a1ee40fb8ca523e23234031821f197607846674065803230e40348c1d020e00e402680a900ca2f5a07cc03319d64d9c02740b1a56a0e02032c0dd01220192054c069183a006461c80a90fae1d44057c163108d02a60198ceb009e3ac46778cff080e15dc2ba83e508c6315a034ccf700661384675404f80d200e601d8039009e3072034cc5301f2024c5eb80b10e4e1d540348c73003230e467980ed006633ac67b84170b9a193432b845d03164cc460e8cef23ca101405784d1015213743f48fed1eee147c8a08177199e3914a1340f9803230e4087804d0af215dc38380b18eba01a46398019187233cc076908880d300cc6758cf7082e33cc00c8c39009a017c2bc857702d6314c087818517ae00e407480930e0e1c14392806917fe03cc02b82130e3210149958cbf19dd01a600c8c39021e01a2057c5770aea316a034c0e3006633ac00c8c39009a017c2bc85770e0e01943a4846308d204e467784db21d101962bc857714ad00ce67b80af19e61064019828b18e500ce0578cf3083200cc8678cce806715dc2b9803301f22f5c032843b00d20f22032c0e5015e33cc00c8c3900ca3074083803f0162100c6778ae517fe049c66e40f9815e33cc20c803f00be116494c8c5308c603e4058840319de2b946ff8bfe81f3188c5e180eb01be32ec5ff863b08ea175a058c0191872013402f8e85041a32ea057cc53006615dc2b984090792019460e844317ae061463985110153006461c80ed0aee15d426d82ad173e33bc2b484ed19f5019601985770ae6059c67f840b079223146798443009d00ce034803318e61f0c3a38019187233dc0328c1d02ce02a407580ed025232ec6798ca518a6078407e8cce815300fc3df80191872013402f806f0152018c65d40a9803230e4026805f0f7e00fc037821319ee019460e81670f8a04c467980a917fe33fc0be8221194a323415591f0815333dc0328c1d02ce1f1c39487c30f9a00fc0548cef016203ec2d18bd6815315dc2ba80ae80cb00fc3df803318e633dc3e1874700ca02a2057c46907c901960198c730f7e1d143e48771003230e403280eb01ca03b465d8bd719e607844718ccf05de077c22c8ca9191902a600c8c39108e136c42b8745009a017c0378c530eea0bbc19b820f199d018e1128cfe809f062c5eb403399ee01a43e387290f7e1f0c01f80191872013402f85790aee02a4679803301b603fc07980f900de32ec5ff8bd700c6088c10e80af012232946678c8d04aa1c140278107183900ce0548cf302d601a43e187cd007e006461c80b119de4c4c67d8033264502c63df87c9003230e4026805f0aea15cc2098a47042601bc0778cbb1aca02c41178cff194a333c1b48c8c815305ac4624069881633fa019c019187201342bc85770336314c5ff810f048d006600c8c1d030200ca00cc03318a605740c18ceb007e15e42bb810900d2064c5ff804b012a1c1c3998cf700324804987841319e64c046774019830633ac2bb803f0066314c084806903262ffc0258579012a33dc00c87d70aea136c27a8f9519dd01a6019818319d615d48ce84db00d21f3c7ca8cef09ea33da034c03318a604240c18ceb007e15e42bb8cf709ea33bc02881528067060c675803f0af215dc639826f00d230740198cfb03422ffc629804b01be0254084870518d900ce054803318e615a46798cf7028f106466a40a980d23074019826f18e6060c675857509b6050c0548cfb0ad233cc67b8d0323da33bc0288403050e1f3431e8cbb19fe08945fc4069a4f601a467d80a989e233da034d27b09b6044c0198c73030633ac01f805f178615d42b48cf319ee10648f6938509d633bc1888fa3031601442018287199e0c245eb87cd00d235f4072870e806733dc1378c73030633ac01f805f02c202a4629803319f606845ff804b01be02540a3403382c202a46298c73029200cc137818319d6017c0e68cef1662104c2318a0517fe067c0688ce9288a1e3c52e41cd80be15dc2ba8403261e33cc11584670e5a1d6a054cc73030633ac01f8bc30aee15d42b984db09e213ac27b84f519f633bc0288403050e1f3c3ea87cd0f8a201c3ad83c90796314c0548c1d209e33fc7d181cd0612323213bc0df1d0502a621d805f0af215dc08487071ed606d411580a917fe036c6798bd7236201b464f426f98e6274467b826f19e60584462426f8ad233dc4598cfa8307060c67b4247812a1c12106c63d1a0501a60818161041a3594109822f19fe32940348c8c828f15e42bb8149020a1c1424f4069807a15d42b98069028e0da43ea41df8af215cc17d81de845703b47c941538e0e024c0c28bd6828f13d4677805100be01a4203933c825303b40758cf3197601ae115813080d315dc2ba84db09ea33bc20383e680c7086c67f405f80be31cc0a88c3902aa30740ac8ccf19ee05345e180ca80bf018c035857718a6017c667815702a633dc60e8c39028e435493d8cfb0326136c27a8bff19de))))) (q (q (q (ReplayFast.packedGroup 6 0x272c07889d70d02003c4e484270c460bac4d1807b008a26b4800870113b2026c8a6400f939a1a7c4e889cf0a6e513400787fd10022754439872f13b61abca6a40f1937a272c19789d680f727344ed89d1139e159403d8a9507b60cac4e440ef8a622762071c1c308621b2c4eb89d90cfa272c7b289cd0a56062433289a3229a21843f5911b077a4cd44e9891d138e0f8c7eb40e193b627644eb8bbf139e1a9426d86bf096214444e887031a7225bc29f8f2d01c238fc076919f021216e4296893f138e218489840e18fd21fac7a6886121f9035e22a905281ab02546a440d39aa60bec6b440cfa79247c2065c60308c10096364802480a7014c73040af96ea2d8c5a490d7164d02a652e900e8137218440c88650a6e1a7c892852080f71a9429d8f7b0f561fcc2e484e480eb0e348dc801680e71284a37406f8d8a4302035c68f02450196250857c80c719c40bc4061860e09c202fc68305fd014689a8260809f09b454f403f86f207f201ec6c3105900e601584fc80673bf41928ec0803b0c9c6cf401b9bf6097c6ac40179e1a00e400b8e0b0036378400e80890116104c78280af1e223c2400b8e0b003637840a7803b0e921d34393803314063b9c3b488e2806703b407480751cbd007601c8f09002e382c00d8de1020e053c00e920109b604e43a6803d00662a5a01ec0171c16006c6f0814f00760134039800b1e2203bc20690428067005c705801b1bc2053c01d804d1dce41cc019800b01de088c7d0840d1e21007671a8e5f0036378401c8f0901da005c7058107029e007426d8f390271007672f80391e1203b400b8e0b228206dc00b8e0b1cbe006c6f08f0901da3b9c7228f0106523acc2e182ef003a41ca01cc0171c16006c6f0814f083238d401c81b103224a6422c846300ca37fc6d6403988320a2c72f401b83023c340b380171c16397c0a8801b031638d46bf80e5102a06d426d875d15da4c3c8228f0311b63c2200dc5111cbe005c7058e35021e006c0b380f71e0a14d40a884db19ca1d243a6818b208a1d543e88d7f01260a7497791d702e610ec2fe851d047214cc7c194611e0625547ca88db1ece203a00dce5f1e1e00e472f8f0f1e1a005c7058e35031635fc0728815114a136c78281672509005e00d80171cbe01ac78780a90036017c00b8e5f1e1a05847be8c470a26325420b84191e0a3c0c7848f1100a200fc0a4807b1c6a00c40678a05044a086c6d68ec919223aca00dcf0d09ea3c1427584f709b6005c72f806b1e1e00f403d801b0ad23c24031804f1e2210640288161002e397c68380611dce032c0f08de100160894662406381ca018c6bf4061844e014402f80171cbe01bc74287d71d920fa40818d650b363aca00dc4f500be005c72f806b1a0e026c7848e35140a36b400d80eb01ca01847648d7f08ea11f42c090108037026c784816100be005c72f84f51e0a13dc275803d1c6a281400d8dac8137136c27a80d31e0900f6683803b007a026c6f040d3880a017c00b8e5f00d63c3c11587650eb610ec3e69345264e3c0c061c3ab27e101ee0b080171cbe341c0ac81551dce032c6f0405f80be118c00b806b1e1e01ec0c880c31e12119c2358f051b5a03c47868c471929030e94c84191e1902a62b48f09028e3c3203dcf0d00f6118c0358f0f1a0e13d4782846708da3c246d6841901a901ee02f8463002e397c0358f0f00f615a47848f0d08324a640c8407b8282005c72f805f1bc2055401d846300d63c3c78684f501ae3c146d684671e12018400dc01b036a084c3b087e71e21018668380eb01ca037c7648d7f1b5a0194965844f08b60a9a02fcbab002e397c0358f0f007315a4784810b1e19005e78680a900be005c0a1922a802f017c20c8b131c6a02a427b84f509b605740358f0f028a064c0ca8dad1e02035c01c8dad02021064782811f00c2002c070804f002d01867828233062a359401985ab1dce3c447599073064a29e200bc03b1b5a025410980510186018439a80170e3a055c7738233045a3c44147877b1d65017e71a80a909ea3c1426d806b1e1e3c24202805f032636b407193010e7201843998f03075641140c28d7f267e4fc202fc06b1e1e02a427a8f051e12119c202805109b60574683904d026e435401581190132378401d807b24be002c07794891e0625543eb88b11dce017c0ab806e80f73c3c7828f0908ce3c04157836300f603ec24480f301a601d207dc9b313ca0e4c4e040d39e1212240698631090e109c6e28f03088626c2054c15d029244bc71a81851afe044c6f0815d03264a1c6d680dd01ae120c39a80a904123b9a06bc06b1e1e118c2368b311e0902a601d833502ae017c38e84010a2501ae035819711663c3203ac1851afd01ae786806b034222ca035ce3502c201d472f8dad012a035c78280a91bc20554084806b1a463c041498ec903c23c2498087350e7e049407cc2ef201901ae06b8f051c6a36b40b0806b1e02068c45940d782c201d494240a980ea49ea035c0951cbe3b9c0ac8dff228a0a4c23482991d923c240358eb281373a441848fa280eb13c4786406981d63a12032c065236203c404d806901ae11f47e64069a75e46c2032d1b11a0e0192031cd0701da03ac06f8f091d9236b403191b100cb09ac13c83b105a24b2a031c0ed08b23c2200ec1c9045247c47ce8255051a) (ReplayFast.packedGroup 6 0x2cd2020c051006900f6007803d0e0220fc02e80790082214457b407980f21c044288af28083003c5d5804105de00f43808349107e0174341853d01c6455455682db15ea1444670825681c71c044284041807a1c04007885105de00f40078701069220fc310860100ba455457f806d0d5e20f4509851115fa01040ec8e8680bb00f4177800f06a20b74071825504720db401a80ef0e02025c32e869f01e60acc3578c5f107a44041c7855706ae01743d784b90fea149a079cbab05ba1b1434180f10a5e43fa078c4b90d3e15d473684d281df00f4007855d24c9038e071806d1431038e05b806d141901163608f4d22521d9a01ec045148614bc30890190a7600f41214045948614bc007868305de0e0c04f8bab2842011429d803c808b294c133910d106900f634d868318f200f417980450b920d7a070c39d0706457c1b185e50cda3f9a02ec0e116be01745b18b5b03b215cc0718af90692443455c881716ba03bc5a586b30c3e45f48a38301063e4d5c74488111d0d03be16d869b0d821a0c892884f108212c404f405d96b609545af910d15721a8407785af00ba1abc5ae40ef83b217dc35e40e381c2038c88680ee80bb2d6c5af85af16ba0174414873d20ba040c15440ef96b60b4c34640e386a24062070c06d1439035e3128644819f0e0c58040718f224f1402f403195fa246c55e402b806200ac03840b180da289411b823914b226dc580409785122ca2046c39f0c55021e172859c80fb12840584077870a0b5a039c155052600342dc4067821e25c2026c6810d3614ec01e84b318f20b64534833506321fa4a0440458d061a6c360853b0966304489186570cb2019a020c1f30c8100fea61852a806f379c2b48dc88013053c026400785ca00141408366800b431400280411ef1001602280050e0614d424982e5007e15ac4048f4d06c60e3c83291710dcd001600782e5000a0c5c0e9893300e618f4022803701c6026436693c90192002425384a1094a0d8c1bc8367071e033c2bd825124f6329c0d48bab00fa04bc2d480570d6a079c16784af01ce04ac76a8d89000e3c2a004d3c905ca00144998073006e0d9c128936d2081001602282e5222601143818077061e3eec0718073006e18cc24982e501321b349e480c906ce4854128865524f62eac0d4936d00fa019400485a90d6a0b3c257906501ce45c40028d6716b501de022870300e60b9436690cb0a6203c2039c2e503021672022d457001d00de1728099006e45fc02285470a6500de1728367001e00dc8b0404185ca040c07090d8806f035c04b80d712660944127808d0bda04b401b9087010e0b9418b8245023e0e3c286809900ee1a642ee8703013e14c40398083094e4df41de906506021b9c43787eb008101ce02b84ad03ce01cc26140d78132021c9e685dd0bca0d3432082e504620c7496b91bd1ebe093c1288703025a14c401b84ad07b2130a043d1a704960914043808101de4f747bc408785ca18e40778165063a03cc1b38087048a093c06b937c81e70b94077816502d21b3425090cb01e315ec0c840ef825e24ca073cfb3169614ec5ab40e385ca042c18c816d1189038611986ea812f43142f285dd05ca0e648658317012e038431f409792464314128824f006e465c2f68933025e0b9404c86cd01c6068c0ca814924ea0ddc04b808d09ee0eec5d5879308aa14ca071c9330302002c17290cb062e033c49982ef06a2005c073818b01c5039e073825d141a0dd472587b71d4a4c52071cd7b1ac635646ae8ce71ad9038608190da809b013401d9096808745c4832824301c240642c9804304b50386070824320ca45c45808ac105be0e4c2978b0d0d0e20bc89584af237e14b414481b30c51038629780e1048602dc8328b0d0e06038c14487a114710386832852f161a1c0c070910f01c715547b281bb0cb9038658087a115cd010e259853b00862c0455688f711e61a04165825914d222d40028bfb0509010e0218ac107262fec10c4043896614ec534884d0fd21a0405b8c79205200f426a822705ba0b8c909403fa98a2da4827851d013d003e00789c713a200fc4ec89d72262218c3ed89cb0bf2010c4e48f7110ca1c4c24a857101ca03bc1e0886110321a1c440887f01c240a435d88cd297903864eb86a1135d010e4eb8043139a038434e917d13a9010e021800f138e274401f89d913ae44c442d8fed215a273c2a980e281c3275c01f800f138e276489888611396010c07783c713a60ef435f855922fa275407193350aea273c04c84b3127e26b2021c00f138e274401f89d913ae272c34389db01c21a6c3d089cd0b26010c4e440ef801e271c4e8803f13b2275c89888610fd6272c34381cf223613444e489cd0966010e7b289ce807f27444eb803f13b6010c4e5938f07060efa01fc9cb001e271c02189d7007e01ee25988132485010e00789c71396274c29789cf0086276c13190d68087010c4da89ac8087274c03689a3001e271c4e581d9008600fe29789ce801f14b400789cb139e12cc4e880f10876220443f89d70d0200fc4ed82630d3622640028a6914c20a1201fc9d1008a26b403d85591392513401f8801134621947b180ee80f7275c02289ad0c421ac434084b30d8645a437f9291135e46044d5838f13b21a8416d92372186275429c91071391003e4e889cf139a)) (q (ReplayFast.packedGroup 6 0x27c4b1886310b61f6c0ad8b1916762a1450d8047169d056e0ad8b6d164e2d245ba90c91671056e84786a502b612c4022415b962e3fac594409f873216d49d98677237e508411e93ed1792018c04f80fb01c603bc08b811309ae0462031c66d0cce0e64312824b266a230c2ff8fd503ba141403186090585055e6218b3c82a7188c25286f90f25040e081915a82a338ec7208def1b7e356c074840d001104e69e68646826344dc893412982be08b41a641018492093409840ff8bf23efa078c80310ce310a067c4590321030604d91928163193489f402b8c0a00ac012405fa9a62fd49fe405393be033c79e4029975600a402f866d135e24dc020805327a201c609c810680bf00a4a2789ae80a7017c49b804110b100a600780290d5e1ac43368937073a0104a2b8f571dda4f441b18fb906921bb42ee8251092e03040588d1103264db40298055064a45b475e400786f6001a014c6ef0dea14d4038805f0d5e1ac434c866d0a224614078802928ae0d8c7dc834906620dac24b86d5003a218409987f52266444477d40298052039a078c6f50d621444377893722c20d248c08efa80e303c437a866d06c601c403740f18d6203c4378839d01fa017c335853d0a6e040421280fe81fb14447a340f18c42017c358866d230603d4007804128ae04a49e88fb9069204b42ee825101823be4058cc471efa335416b92fe80e31abc07e810700be0dec077868305b6003c49b8041011a03ec36180f080bf1abc358866d0cbe054455b8b5116a619f40588a1b00e2294485d836b216a21843c8837b04162a1440b805f20ea2d3a038c1510d6202c450d8b530cfa1abc5a88ab70cbe054c1b590b510c6218441193a5169e17fc038837b1509054e35880b102a2054c33686f106c5054e50d801706e6001c54240b18cda0dfc058800e82a31ac4026411d897204743fe87f51e0e134c89d41478242005a0a2cbdb0225050e6a78106827328dc5598ab90c9e283209bc1ab001d04c636581af0001029612680a4825f355c6fc8e0f13ea3872002c00503b504b60028e08825700142c64129800a16da093c005220904960028b0c824700148dc4121800a1c0a08cc00516e5045e0028a26822700145924107800a2b0a080c00513c503fe00289f281fb00145bc40fb800a2cda07bc005170103ce002838c81df001454840e7800a14ca071c005168d038613494ba819f10346b84023800a076c08b8022813f00145b5408d800a2d82037c00516f901ae046800e80332eac73f82dd06de1afc258868f09b645d4288886103de01ac04f886b0d5a0b84037838f037234e400c92dd01c62d7c26d851101c2033a071c62f0c4e29b2070c66b0d5e1bbc3868ba10a7a34ca067c6ff015f155c007409f86de45d4430885b1fda1afc16e81ef0d1e136c574809f0d322e9457786c90c4e033c05785c10bf220e44b08ac8819f0dbc8ba88650e26216c7bb8fed05ba0d5c42483550ba228fc506883915c214b45648943123a2b3c55e84311cf902be1c786ff1372157c2ab8acf0c922b8204fc36f22ea2184432871305ba1afc258868f0372210c57085bf0b8a14b444a8ac915de250c4dc8011159d01ae73f868f06de45d443087eb233e048488d84b100d60c0c35f82dd10321fd426d85110d3e24fc9fd93fd09760fbc2e785bf0032102c19f81cb0af2063c0c38be318fa024c7a5407b88463d8c431885b13c21dfa03cc0051a5501d6002905680db001437d8b8080bb001403a405b800a096a026c00516a9010e5ab8ab707262bda01ed27b034d00e60678b9b0a6e2e52002c03d0072001454189b5169100e600286e1013d00162988043000a14bc331400580da010c6d9804d0712026429786c705ca2d2c58d8b5f136a2d8c3b78b2d000a188c862815b242a17b4128855b00f20fd40968038809b14bc01e8a868087016c4da804d1756016c83286e117f6440c0218c8080b700f45d5805b009a2a3c29d8bfb04b2435c03d8a7680b70134036803d150a0174358890d151639fc2978bf7271d0136314803d14fe016c5938b8507060134591405b81320e0c8bf402780b6009a036cbab0a6214bc01e806d150e14dc5418a7f20be435c3fe8a8b0c0e1a440b78a8e80db136c2978099071214c403685370c0245fc11d90ad0ffa027c07080af02de2dfa070c09922fe1a940268bfb0a460e3c30d8a59001e0bd4021409f8a5e027c121406d80da14bc50e8531163617f459e84b1071202648bf8b6316be1b0435280e116b642c451d83c704a61fbc16c81d310aa07fc19a8c3a81c314bc04c917f16c61a9426d80e70c022cf40b7886f0dce22fc1c7861b14a60bd433740cf8a7a14e45dc40b1873a446203cc55b03d1017601e8a92805700ac0f640518cde2d8a01ec06d007a0bbc3638b69144a014429a85310a5e2d145918b5f1a861ffc40d820116e2181c348807916fe01745fd8235016208e41c789bf05aa081c2b380cf24ee10bc9dd4079801e00f45a28531164614bc5af80510a6a350c7f6880916d2157c2ae8b3512862d4a028c03d00da2da4007852f16be01440588a25168a14c459185fd1a861ffc4018fb100ba2dfc01a80e1166a2c047b39231281a2dda02ec03d168a2c8c0368a25103608045b886910c0e17f4177805d16ee20f49de887480bb15d43098bf080a314ec29c8b7f006a) (ReplayFast.packedGroup 6 0x1884014879300aa1bc400c80bd03fe00b68f885a7004f07e4012c0970cba112c36d4021805600a45d5809d0d920084332866b0982152c0449027012e197422593950db500860cf8009073e00a40228bab013a1474295818d031e0084041808101b6009417786e5022a0b9c0a486f1020a040c01385b91bd1009e043862a804b036c079801904aa38bc6ec91fd1aed00860228009013a063423b818f0a5610ac2f6819f073e00ac31080291756147401086f7022a03cc00c825500aa354431e9053095a345ca5d8401082247c441b914f194e0524387871d020a1d4c3948e2f25da03540ba40218a5610ac004839f005601145d5809d0de21e4c01f84ad011601dc00c8efa80130e7c3648349237a3d7c04c86e5017a009418680091a1a177c010811b0de2348401f40098c420d24186830b1ebe1b94017802b07ee0bbc8de80451756027428e86c9035201ec3b98cf1259619ac04780a30142322437b85a501c215fc89693dd1c2600dc0298027197a3f8c73a815100661c7400485690e52308a012c349017a1b941cf802b00ae0092015c189006900963108045237a01ec33586f703520d2405e86e501323d7c014802f175602743648773204e345401680a30142064432a80250afe00ac02c817f061e27b46b785ff1cba014c9a38213004e3a545108a0d025e19746b3813509ba4544733407b884a50043b94057a4f6015a022c07b030e011433b81810182167400240c1830219dc2ce809d0181011607a802f013a1b2429584370302011400080ea81830d2406040458cda1bc42ce804481eb027431086ff01ea19b40c081870b3a03ae1a480c5800a030600c8ee2813b003c31080c107fa14442a792530d6244dc5e08bab073a2b647b281fb26660ceca568ac5000a00646e280c51dca368c76f809d1dc24c7c0c28d74818b0cec0c381a909ea1e2c04b40c18a22153c260906e81631ff4430917502ad016e887866320ca192c02d40ad814611d49b6409f803a003a043cd971c920a447274045800a005a011c04510990066888812d013e460401189371cfe00148ba885b1eee455400c820b289228b432d8b8c804704b4198809f2302008c04386d510b63ddc73f80ad22aa082c35894490aba2e3432d93d680470e7402080470c423d5c7ae916d004502b6888812d1cfe00648aa409f813e46040969065151e2b040fa801d1601027e04f9111015a36cc8328ea30ede14b47ff40ad813e419409091812222413c21885551f8606ec105409fa0ca4444096910d22e2164c6d9409b89360f0c2234087825a39fc1b7915480f7061c064407381d601ca032c36f0181018e33e84b90d3e081478393c707de15b42b5840702b252fa01bc0371bc9015e0af91bd06923d7c68c8056809f02444068361015501260aa9318805300a43b140339f421d04a078e24803b011c00e8121126e0104a278029073a515c7f093d70a6a008c0198bab00e201240468b5f150e2d2c33e8f6321a64f1a024c04916562944542807b0099012602780fb00de03bc87880490ff9013e2fd804f151e2cd403d8a58809f12e433e925d0da2026c5404033808e007409089370082513ca2b8fe100520e749eb85350046280450d8a1d142e289434190f1218e4f1a011cb8d025a4434751820b0d7e193c25c90f1141a1ff440088651402289405888e8803b011c1a88117003a0e3c0198187033a06640c281950302021c0648349004638cc6d58d7b1c0e353406e810f02e61d64395933b01cd00ce00e838f022e011c00380330047008c5444033822e011c00e80070692396c02790650692396c719835100c600cc77e853b1755018e1a48e5b1c660d440bb87550eba018c77e81a32112381a031c7590e6e018c0cf8dab04ee120c778846316623bea031c7550eba1d5c3a58e071d4a339429f81b4809f039407680df1af63bdc6d58459259604348d84033834a068c6d58e0701be025408781730eae1d643a5873719ca2a542414023a0ca2e3430d9111025a419425f910d0a5a008c436871121be3ffa011d06504221ba42288ba4803b00743368363030e3ee41288047022e458406280e7004600cc0328280806706b428081a680470d2404f85111df50076023811722c23d5c5d585b5006606c40c381bd037e0d9409e8363288a051c2ee85ed04a204fc14086670cee124c8438023003a0ebc99a89dd01ce013c80083010ade202c38880631f8e1b4200ed08706920eec22a9489095a02b40a4801d028500ce0238f570b6a045c06280e70066046429a860303e245841a490010ac2056c5d88efb1e3a2e34096910d1d46193c514415b8a6a068400e807082332eac0d681ab0f262f04288913702c24a2ca4084eb05ae52244fd8fca8067011c2da8117018a039c30181f1087645841a48f5708b2128408c830100e200cc78f4119975645841a48117008e158426d811902b604b4886911102bb267c2c9415b9dd238cc72d8eaf1af60394049829d0e521c943a5873119ca49e4703909f1b55046608b9064818b45847ab80f5018a14d428883491df63c748328b8d025a28a45d2861b072e050c28a411780520e74755409fa0ca04b4886911112f2082a031c349025a3a34077811703b20462023c0471792039a023d421047a4fb45e493b3073216d4031867705b20dac49b80f5237e07740e285350be2))) (q (q (ReplayFast.packedGroup 6 0x4a646bd80211c65011607680c68077211c3a687d10e921f1401d94890a36231477584011dfe3bdc1d68f9511be16c41e44041800630141d18759051a1cdc49e400d99ae0a72005c003001604840068dbd0316000c0058121001a36f40078e1f007b042c270801301ce00de68580ca801b000c0068121001e006c0d081a3006e00f40c68de8807b000c090800f0342006c0d18037028e064401e81a1034614d42a8801d1e3a000c028807914ba45c4832902d221201d2006c0030242003c00d81a1034600dc0c58de88017000c00d800f0242002c00681a1034600dc6db403f80423372006c0030242003c00680131c3d00360018121001e002c6c881a51c1a37c4084801b1bea14d400692cb031e011c0a38353160a2be45808af302960b2c30c84230fbe11bc024400d8006048408f801b1bea3c8c6f8800d1ab100860498109208a1c9c3aa92ef0eea05cc12a82ef06a20172006c0e51bbe1d74822933f01cd002e001800d028e00840c7800a806f000c01b400b800602fc00d800f001600de5d880130ac1002e001801b024239bc001800f024205540058e371aba024400e8a5d051a4512005c003024202fc00d8d991b16000c084809502aa003c09080370a3a14b48e98fe302ea004412a82ef0eb21d5478e805d0e6e1d74149804722ca09d40058ebf248e3cfa01bc003001e007402d4021800600340a3801b001e04840d18df51be2063c6ac8e1f0006037c0d180130ac2204426d8e15006e386420c8020806f11a4202873923aa01fc708843b0185008608f8f23009600ec62480e7226e433c5e0844d08aa02147038e110016100c03440138aa21442006c0030036003c090800d034637d46f880df2126381c00181211bea170c17794471c3d0036001811f00360dac0c880bf001e04840d3802118ce389c71b8c6901be05547a9875d0ec21c9c3c680371c660be460c801300e60034714800b228a0a3413940378006003c00d81a7024204a41a18e2b0016367410b82cc8043000c05f801b024202540108e6301be05548498ee902520d0c6ce91448043000c0848095017e006c090835302e61d5c3aa873f0eba256c010827b1cb50086001800f024204a41a182b91b3a00b200dc003001e04840df819d0336065c0c38181030a051c0108e0d1b2236f46f88d59012a0d4c08480dd1956308400587570eb21cfc39b872b12b602ac0278e070462006a010c003030e051c0c28181001e066c0ce81bf024200846c78de31b82354c1a9810f01ba32ac610800b0eae1d643a587370e56019c8b2804f1bba08b46ea40218006061c0a38185001e065c0cd819d024200fc01b8020807f000c0a78187028e0614007819b033a06f4090803f0a3a15442888f1d1c7e362c6a5817b19563f8c77d80f9001500fe0018187028e061400781bd0242158426d8a97108e0bbc17c82fd0e924114073843b269200e66b48bdd1af500de6c98d911b6e353449281310eae36ac3a58066804b000c19d8024806b1b2c2ff811105a900be2aa81888043000c0908dae802b461c7d3906080132dec8984003801e000c00e812480072eac00a800f0012000c0734015813e025c00780090cc60054a24855d005e108c29c80211482193c01b803515ea1ef457e403780120d2473f801901ce10ec01b80bb1af200e433a813b15e900e68c98ee510b6061c0c68fed1cb2376c7188f4f180500de09180f31dc900d68a58a128043108c00a86211eba0e3c017867d00420b7c05b806b0682286430e823f03ca39fc01a914b168100d635f8202804314e400a86211eba0e3ca24800900d62ad403881e50f7a447473f8021157900be00a80090c422c040078f5d16be14e40048b5f071e01ac11f81e50c9e2d144158a8f144a44745b880218166004200ac02116020024010803916a62d14017868721e21ff43f584b909a2242440088650ffe1f7c21187210c9245d48858f751f1a16f41b7846f1ea612642dc875d002a4392017c00916bd0086010867d00121afc01b90e70022180c0178423222a497428f803f0b7e17cc2fd87fd05b24e4401a402f81320bbc59e8b4b0a9a2d6c059816f005e02c201fc67d20b649743fe88011fda17cc2fd87eb0fea206443288090daa0dac01a806300be244a01acb4f0166286a010c67d001200dc01a803f0d3e0084058881900321aea01fc037006a00fc010919310b63fb488a905a807f00245a54037801214e429e82a2806b002457c811d15ed00ce2aa8c3e805f1d0c046402d803a2902015c1b1019e3132008c113005a29fc344802b001e00bc58a804100220334578814505c2292a017c02b00122c6c58e85390c4200b453f800f1646027c578814505ba01940788b191f623d741c7944906b6292a016c00f0056515c314402b964e003c00e8ab115e2071c59140298012048400784930a22342c7e140278316063c89b80c9028e001499981e2804b048431f402186de39fa004c0af001e0274310802900560024929920903f22eac9048024801300a404e80090042009c06286e524f6078a013c021001200ac014804517560274224802d0d5e009a016c1a908920e7c015862100521b2437b802f1cba001405e802d062d00be056936d014215fa010c009073e00ac0228bab013a18843648021035200bc056936d0a560284335857f0ded00be1cf802b0892) (ReplayFast.packedGroup 5 0xc07b40018016003c073800100261442000c00d0002007a005c003001a002c000800f0242006c07e800302423d0407480a709b6007c012814d037a05040b38e711c42031c6f54025a91200da00fc00302423d1a00dc003001a002c000800f024212a47a3800302421444085828b0a36136c6f58e71029a050407280c71c41006600180a8801b000c006906480273f0c2f185db0a5a2f04012400d97561504001800f003a443a005c00b09b600340018001024203f2006c00309b63d145d5400b8006002c000800f024200340c28e710026009c737401380060c02006c0030242358c0de81870302051c6ae8d53001a356454b82ef05f20bf401c400d821206540c98d811a9a0d4c0b987570e7e30646bd81311b15002e001800102422eac006800b002636346ac8d8b0ad205844628d868027000c0008121175600642b4801b08b2004c70c401b80062eac0d880010242006c3c980270601006e001818f028e000494c80e7019200147af81e28033000c00081211c42004c00c929908323d1a00cc003024206c45d58793004e039a009c003031e04845d58603005602ec22c81610a3640249bd863e801b000c09981b10002003c0908bab035606a40068147031e36346c58bed0ad2361c2888bc10676113403e8fa50601003600181b10002003c0908bab06d600340058191003e02e2006c00306d606c400081210c0600340c880cf08a64b2c66080d6801b000c0908bab0017062c6c68d8b0ad2042c6c340018006003c0908001031600f46c58003000206340a38121001e062c01e800b0036003426d85610a3a39bc71f80e50076024c6128f1c801b39bc6e88e3e8003000c000800b001e0484009801909b61544073843b0066051c0c7803f1aa600346e0403f908e1d246c580211c7d00ce26d8de9152e0bbc17c83491df5006600180130002002c099801b001e04842b0851d0d9614b4294801906d6064471f803b034e0fe4019403b800604840d28db7003a010200cc003002600040908147031e38fc6f4803f1b15004e00180010036048473740018006002c00d800f0242004c2b084db0002372c54b82ef288e006472d40018006003c009856109ce13bc26d88110016006c09080e7008a00ec024804f0096000409586470bc201840c8404f816a063c22e842902e20062025c4d9087604cc7918f6d1aa6034c54b40018c0610a423085d9085a000400c40498006048400780130ac2011401d80e70876002c22c801902663c8c26d82ef152e354c0728f6c808b05b446281388077000c007801301ce10ec005813302423c8c2b084db1022377477888470e9200ec04480451dee)) (q (ReplayFast.packedGroup 4 0x63c00a88cd001638fc6c58de900420702005c00b17560004007853b00463d942884023803a198a00ac0070cfa2eac00890a710ca1c4c2b88e6f0052039a005c69b000e002c2de87870dc5002e0018187001e001c5d5800b058a191c24981d08017001c00e80012002004433e86d310b63d348c5838f1e76184c011800b15fe45f49da8039002a00f2005c0071756000401180d1250e19f4369885b1e9a462c005801d00ba026417790010022219438988611032218c3be87db1e76184c2e485cb0d36009450688cb157e099410a8f6922fa00c401e809b03ae4f1c07f88cd25c5008e003867d0da6216c7a6918b003a23f2005c09f275e23f2003c00f0066001c011800b1756023407781070b1e038a019c03b008e00ca00fc01d002746fc263866b0cee15542188fc3005e188c365801f002631040808b33070200d406c82bd03d63e5c02280a48047008c0778007800e0492011c00b175600040378f65009a14fc07184b1020e1a6c34182db0046449200ac4b90a8a0052022c18f0481010e07380418036400400040038006051a01fc00300d900f600180428077000c03c403980060142018c003006100de00182428067000c093402b80062972013c00314850096001891a803f000c8d7401b80060482009c003074500360018b7e8017) (q (ReplayFast.packedGroup 3 0x16001801d005e017400f8555000e2eac78f8005030e005c005803e800b000c2188fc30aaa2eac78e815319aa04da001c003000e2eac5af800d02ba2d12001c02700022eac007809f000614ec29f866308623f0c32e4003813e001c34d8003221200da001c0030012003c04f80010cc615540028013276a0062004c007000600045d5800b00120104008400b86d614fc00780431eca00bc0ea8a1b06e22bda004c0070cfa2eac853885b1e9a17e40d8869b0002002483f86e30926186c0058e43001e1554021400b800600041a9800f00862aac01640038006061c003867d0002400400890a710c22064001869b031a) (ReplayFast.packedGroup 1 0x3600040078003086246fc2aa8fc30992001c0688bb3071e0012003c01d0056)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31758 : (runProg 6 (evenMask 217) (s31758,get4 s31758 0) p31758).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z232 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4531 := (m.poolC true [38, 49] [2] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [48] 0 0 (by decide))
  have Z6291 := (m.poolC false [12, 63] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h44 h64 h77 h78 h91 h96 h106 h110 h112 h116 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u46 := (R u110 Z2348 110)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s31758 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3739,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z940,(R (R Z5075 u32 32) u96 96),Z940,Z940⟩,⟨Z1818,Z6062,Z1818,Z1818⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z7226 u64 64),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u68 Z168 68),(R (R (R Z4071 u15 15) u32 32) u96 96),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1123,(R (R Z5341 u32 32) u96 96),Z1123,Z1123⟩,⟨Z2018,Z6338,Z2018,Z2018⟩,⟨(R u57 Z2949 57),(R Z7511 u64 64),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4384 u106 106),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1311,(R (R (R Z5518 u32 32) u96 96) u124 124),Z1311,Z1311⟩,⟨Z2234,(R Z6562 u116 116),Z2234,Z2234⟩,⟨(R u120 Z3292 120),(R Z7740 u64 64),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R u110 (R u78 Z691 78) 110),Z4620,(R u110 (R u78 Z691 78) 110),(R u110 (R u78 Z691 78) 110)⟩,⟨Z1535,(R (R Z5652 u32 32) u96 96),Z1535,Z1535⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6855 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3538⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3787,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z986 4),(R (R Z5121 u32 32) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1881 53),Z6138,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z7291 u64 64),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4196 u91 91),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1155,Z5391,Z1155,Z1155⟩,⟨(R u120 Z2059 120),Z6402,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u57 Z3003 57),Z7567,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z450,(R (R Z4437 u32 32) u96 96),Z450,Z450⟩,⟨Z1342,(R (R Z5593 u32 32) u96 96),Z1342,Z1342⟩,⟨(R Z2318 u46 46),Z6630,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3357,(R (R Z7796 u64 64) u116 116),Z3357,Z3357⟩⟩,⟨⟨Z749,Z4732,Z749,Z749⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5744 u124 124),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2639,(R Z6981 u64 64),Z2639,Z2639⟩,Z3582⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3835,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1053 117),(R (R Z5222 u32 32) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1936,(R Z6214 u44 44),Z1936,Z1936⟩,⟨(R u120 (R Z2907 u116 116) 120),(R (R Z7395 u77 77) u116 116),(R u120 (R Z2907 u116 116) 120),(R u120 (R Z2907 u116 116) 120)⟩⟩,⟨⟨(R Z302 u15 15),Z4291,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1180,(R (R (R (R Z5440 u32 32) u91 91) u96 96) u124 124),Z1180,Z1180⟩,⟨(R u121 Z2121 121),Z6470,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7631 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z526,(R (R Z4464 u32 32) u96 96),Z526,Z526⟩,⟨(R Z1415 u32 32),(R (R (R Z5611 u32 32) u96 96) u106 106),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2409,(R (R Z6710 u64 64) u116 116),Z2409,Z2409⟩,⟨Z3417,(R Z7841 u64 64),Z3417,Z3417⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R Z4968 u15 15),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1723,Z5868,Z1723,Z1723⟩,⟨(R u53 Z2724 53),(R (R Z7067 u64 64) u77 77),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3620⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3876,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1094,(R Z5265 u124 124),Z1094,Z1094⟩,⟨Z1973,(R (R Z6274 u44 44) u77 77),Z1973,Z1973⟩,⟨(R u121 Z2931 121),(R Z7456 u44 44),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4336 u91 91),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u57 Z1250 57),(R (R Z5485 u91 91) u124 124),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2210 u44 44),(R Z6515 u44 44),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3211,Z7691,Z3211,Z3211⟩⟩,⟨⟨(R u68 Z581 68),Z4531,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1495,(R (R Z5630 u32 32) u96 96),Z1495,Z1495⟩,⟨(R Z2448 u112 112),Z6787,(R Z2448 u112 112),(R Z2448 u112 112)⟩,Z3472⟩,⟨⟨Z895,(R Z5006 u15 15),Z895,Z895⟩,⟨Z1782,Z6006,Z1782,Z1782⟩,⟨(R u117 Z2743 117),(R Z7136 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3758,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z964 u91 91),Z5083,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1831 4),Z6078,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2785 117),Z7248,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z172 68),(R Z4088 u15 15),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1127,(R (R (R Z5345 u32 32) u96 96) u112 112),Z1127,Z1127⟩,⟨Z2025,Z6354,Z2025,Z2025⟩,⟨(R u57 Z2953 57),Z7519,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4398,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1322,(R (R Z5544 u106 106) u112 112),Z1322,Z1322⟩,⟨Z2238,Z6570,Z2238,Z2238⟩,⟨Z3321,(R Z7758 u64 64),Z3321,Z3321⟩⟩,⟨⟨(R u78 Z695 78),Z4648,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u78 Z1545 78),(R Z5699 u124 124),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2582,(R Z6875 u44 44),Z2582,Z2582⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3797,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z999 68),(R (R Z5126 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1903 117),Z6158,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2844 117),(R (R Z7319 u64 64) u77 77),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z232,Z4212,Z232,Z232⟩,⟨Z1160,(R Z5405 u124 124),Z1160,Z1160⟩,⟨(R u120 Z2068 120),Z6418,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u57 Z3013 57),Z7578,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z465 u14 14),(R (R (R Z4442 u32 32) u96 96) u112 112),(R Z465 u14 14),(R Z465 u14 14)⟩,⟨Z1349,(R (R (R Z5598 u32 32) u96 96) u106 106),Z1349,Z1349⟩,⟨(R u110 Z2323 110),(R Z6650 u64 64),(R u110 Z2323 110),(R u110 Z2323 110)⟩,⟨Z3375,(R Z7809 u44 44),Z3375,Z3375⟩⟩,⟨⟨(R Z753 u77 77),(R Z4913 u15 15),(R Z753 u77 77),(R Z753 u77 77)⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z5759 u106 106),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R Z2662 u116 116),Z6989,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3587⟩⟩,⟨⟨⟨Z88,Z3841,Z88,Z88⟩,⟨(R u117 Z1062 117),(R Z5232 u124 124),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1948 u46 46),(R Z6232 u64 64),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u120 (R Z2911 u116 116) 120),(R Z7418 u44 44),(R u120 (R Z2911 u116 116) 120),(R u120 (R Z2911 u116 116) 120)⟩⟩,⟨⟨Z316,(R Z4314 u91 91),Z316,Z316⟩,⟨Z1185,(R (R Z5451 u91 91) u124 124),Z1185,Z1185⟩,⟨(R u121 Z2128 121),(R Z6490 u64 64),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7651 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4468 u32 32) u96 96),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z5616 u32 32) u96 96) u106 106),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨Z2418,Z6720,Z2418,Z2418⟩,⟨Z3424,(R (R (R Z7848 u44 44) u64 64) u116 116),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4980 u15 15) u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1735,Z5962,Z1735,Z1735⟩,⟨(R u53 Z2728 53),(R Z7077 u44 44),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3639⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3880,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1104,(R Z5282 u124 124),Z1104,Z1104⟩,⟨Z1984,(R (R Z6291 u64 64) u77 77),Z1984,Z1984⟩,⟨(R u121 Z2936 121),(R Z7473 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4350 u91 91),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1271 121),(R (R Z5500 u91 91) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2217,Z6533,Z2217,Z2217⟩,⟨(R Z3235 u64 64),(R Z7704 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u68 Z589 68),Z4552,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1499 u77 77),(R (R (R (R Z5635 u32 32) u96 96) u112 112) u124 124),(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨Z2463,(R Z6805 u64 64),Z2463,Z2463⟩,Z3488⟩,⟨⟨Z908,(R (R Z5022 u15 15) u112 112),Z908,Z908⟩,⟨Z1790,(R Z6022 u116 116),Z1790,Z1790⟩,⟨(R u117 Z2748 117),(R (R Z7166 u44 44) u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3762,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z969 u91 91),(R Z5094 u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1851 68),(R Z6098 u64 64),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2806,(R Z7271 u64 64),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z176 1),(R Z4116 u15 15),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1135,(R (R Z5350 u32 32) u96 96),Z1135,Z1135⟩,⟨Z2029,Z6366,Z2029,Z2029⟩,⟨(R u121 Z2977 121),(R Z7530 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4428 u32 32) u96 96),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1330,Z5572,Z1330,Z1330⟩,⟨(R (R (R Z2289 u106 106) u112 112) u124 124),(R Z6597 u64 64),(R (R (R Z2289 u106 106) u112 112) u124 124),(R (R (R Z2289 u106 106) u112 112) u124 124)⟩,⟨Z3331,(R (R Z7768 u64 64) u116 116),Z3331,Z3331⟩⟩,⟨⟨(R u78 (R Z699 u77 77) 78),Z4676,(R u78 (R Z699 u77 77) 78),(R u78 (R Z699 u77 77) 78)⟩,⟨Z1564,(R Z5718 u112 112),Z1564,Z1564⟩,⟨(R Z2608 u116 116),(R Z6916 u64 64),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3803,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1010 68),(R Z5148 u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1911 117),Z6174,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2848 117),(R Z7350 u77 77),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R Z254 u14 14),(R Z4254 u91 91),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1165,(R (R (R Z5431 u32 32) u91 91) u96 96),Z1165,Z1165⟩,⟨(R u57 Z2086 57),Z6438,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3037 121),Z7588,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4449 u32 32) u96 96),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1364,(R (R Z5602 u32 32) u96 96),Z1364,Z1364⟩,⟨(R u110 (R u78 Z2394 78) 110),(R Z6666 u116 116),(R u110 (R u78 Z2394 78) 110),(R u110 (R u78 Z2394 78) 110)⟩,⟨Z3382,(R Z7824 u44 44),Z3382,Z3382⟩⟩,⟨⟨Z758,(R (R Z4954 u15 15) u91 91),Z758,Z758⟩,⟨(R u65 Z1692 65),(R (R Z5773 u106 106) u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2670,(R Z7021 u64 64),Z2670,Z2670⟩,Z3594⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3860,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1069 117),(R (R Z5238 u32 32) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1957,(R Z6246 u77 77),Z1957,Z1957⟩,⟨(R u57 Z2920 57),Z7431,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z327,(R (R (R Z4320 u32 32) u91 91) u96 96),Z327,Z327⟩,⟨(R u120 Z1212 120),(R (R (R Z5466 u91 91) u106 106) u112 112),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R Z2157 u44 44) u46 46),Z6494,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7673 u44 44),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4488 u112 112),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1447,(R (R Z5620 u32 32) u96 96),Z1447,Z1447⟩,⟨Z2440,Z6737,Z2440,Z2440⟩,Z3430⟩,⟨⟨(R u65 Z854 65),(R (R (R (R Z4984 u15 15) u32 32) u96 96) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1760 u106 106),Z5978,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u53 Z2735 53),(R Z7090 u44 44),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3645⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3884,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1113,(R Z5315 u91 91),Z1113,Z1113⟩,⟨Z2004,Z6306,Z2004,Z2004⟩,⟨(R u121 Z2941 121),(R Z7487 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4368 u91 91),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1289,(R (R Z5509 u32 32) u96 96),Z1289,Z1289⟩,⟨Z2222,Z6542,Z2222,Z2222⟩,⟨Z3244,(R Z7717 u64 64),Z3244,Z3244⟩⟩,⟨⟨Z619,(R Z4566 u106 106),Z619,Z619⟩,⟨Z1509,(R (R (R Z5640 u32 32) u96 96) u124 124),Z1509,Z1509⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z6824 u44 44),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3495⟩,⟨⟨Z915,(R Z5030 u15 15),Z915,Z915⟩,⟨Z1802,Z6034,Z1802,Z1802⟩,⟨Z2753,(R (R Z7187 u64 64) u77 77),Z2753,Z2753⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3778,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z978 4),(R (R (R Z5117 u32 32) u96 96) u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1862 68),Z6122,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2820 53),(R Z7282 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u1 Z193 1),(R (R Z4138 u32 32) u96 96),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1146,(R Z5374 u106 106),Z1146,Z1146⟩,⟨Z2035,(R Z6382 u44 44),Z2035,Z2035⟩,⟨Z2999,(R Z7552 u44 44),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4433 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1337,(R (R Z5589 u32 32) u96 96),Z1337,Z1337⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z6610 u44 44),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3351,(R Z7786 u64 64),Z3351,Z3351⟩⟩,⟨⟨Z739,(R Z4700 u124 124),Z739,Z739⟩,⟨Z1593,(R Z5725 u112 112),Z1593,Z1593⟩,⟨Z2613,(R Z6945 u64 64),Z2613,Z2613⟩,Z3575⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3809,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1032 53),(R Z5211 u91 91),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1919,Z6193,Z1919,Z1919⟩,⟨(R u120 Z2899 120),(R (R Z7383 u44 44) u77 77),(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨(R u78 Z269 78),Z4272,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1176,(R (R (R Z5435 u32 32) u91 91) u96 96),Z1176,Z1176⟩,⟨(R u57 Z2095 57),Z6450,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3074 u64 64),(R Z7617 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z515 u15 15),(R (R (R Z4460 u32 32) u96 96) u124 124),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1398,(R (R Z5607 u32 32) u96 96),Z1398,Z1398⟩,⟨Z2403,(R (R Z6685 u44 44) u64 64),Z2403,Z2403⟩,⟨Z3390,(R (R Z7832 u64 64) u116 116),Z3390,Z3390⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z4963 u15 15) u91 91) u124 124),(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨(R u65 Z1703 65),(R Z5793 u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2689 u56 56),(R Z7035 u64 64),(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3601⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3868,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1087,(R (R (R Z5244 u32 32) u96 96) u124 124),Z1087,Z1087⟩,⟨(R u110 Z1965 110),(R Z6262 u77 77),(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R u57 Z2927 57),Z7441,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z332,(R Z4328 u91 91),Z332,Z332⟩,⟨Z1235,(R Z5475 u91 91),Z1235,Z1235⟩,⟨(R (R Z2162 u44 44) u46 46),Z6506,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R Z3183 u46 46),(R Z7686 u64 64),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4516 u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1472,(R (R (R Z5625 u32 32) u96 96) u112 112),Z1472,Z1472⟩,⟨Z2444,(R Z6763 u64 64),Z2444,Z2444⟩,Z3446⟩,⟨⟨Z882,(R (R (R Z4989 u15 15) u32 32) u96 96),Z882,Z882⟩,⟨(R Z1764 u106 106),Z5990,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u117 Z2739 117),(R Z7123 u44 44),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3671⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3950,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1118,(R Z5322 u91 91),Z1118,Z1118⟩,⟨Z2010,Z6322,Z2010,Z2010⟩,⟨(R u121 Z2945 121),Z7501,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4372 u32 32) u96 96),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1300,(R (R Z5513 u32 32) u96 96),Z1300,Z1300⟩,⟨Z2226,(R Z6550 u44 44),Z2226,Z2226⟩,⟨Z3259,(R Z7724 u44 44),Z3259,Z3259⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4599,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1531,(R (R Z5645 u32 32) u96 96),Z1531,Z1531⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6836,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3505⟩,⟨⟨Z928,(R (R Z5041 u15 15) u112 112),Z928,Z928⟩,⟨Z1814,Z6050,Z1814,Z1814⟩,⟨(R u53 Z2761 53),(R Z7210 u44 44),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3741,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z941,Z5076,Z941,Z941⟩,⟨(R u4 Z1822 4),Z6066,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z7237 u64 64),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u68 Z169 68),(R (R (R Z4072 u15 15) u32 32) u96 96),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1124,(R (R (R Z5342 u32 32) u96 96) u106 106),Z1124,Z1124⟩,⟨Z2021,(R Z6342 u116 116),Z2021,Z2021⟩,⟨(R u57 Z2950 57),Z7512,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4388,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1313,(R (R Z5519 u32 32) u96 96),Z1313,Z1313⟩,⟨Z2235,(R Z6565 u64 64),Z2235,Z2235⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),(R Z7747 u64 64),(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4624 u112 112),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u78 Z1536 78),(R Z5660 u124 124),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2560,(R Z6868 u64 64),Z2560,Z2560⟩,Z3539⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3789,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z987 4),(R (R Z5122 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 Z1885 53),Z6142,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u120 (R u117 Z2835 117) 120),(R (R Z7292 u64 64) u116 116),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u65 Z214 65),Z4200,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1156,(R Z5394 u124 124),Z1156,Z1156⟩,⟨Z2060,Z6406,Z2060,Z2060⟩,⟨(R u57 Z3010 57),Z7568,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z456,(R (R Z4438 u32 32) u96 96),Z456,Z456⟩,⟨Z1344,(R (R (R Z5595 u32 32) u96 96) u124 124),Z1344,Z1344⟩,⟨(R Z2319 u46 46),(R Z6634 u44 44),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3359,(R Z7801 u116 116),Z3359,Z3359⟩⟩,⟨⟨Z750,(R (R (R Z4908 u15 15) u32 32) u96 96),Z750,Z750⟩,⟨(R (R Z1601 u91 91) u96 96),Z5752,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2658,Z6982,Z2658,Z2658⟩,Z3583⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3837,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1056 117),Z5224,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1937,Z6222,Z1937,Z1937⟩,⟨(R u120 (R Z2908 u116 116) 120),(R (R Z7396 u64 64) u77 77),(R u120 (R Z2908 u116 116) 120),(R u120 (R Z2908 u116 116) 120)⟩⟩,⟨⟨(R Z303 u15 15),Z4295,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1181,(R (R (R Z5441 u32 32) u91 91) u96 96),Z1181,Z1181⟩,⟨(R u121 Z2123 121),(R Z6474 u44 44),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7641 u116 116),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z532,(R (R Z4465 u32 32) u96 96),Z532,Z532⟩,⟨Z1418,(R (R (R Z5612 u32 32) u96 96) u106 106),Z1418,Z1418⟩,⟨Z2412,(R (R Z6712 u64 64) u116 116),Z2412,Z2412⟩,⟨Z3418,(R (R Z7842 u64 64) u116 116),Z3418,Z3418⟩⟩,⟨⟨Z811,(R (R Z4972 u15 15) u112 112),Z811,Z811⟩,⟨Z1724,Z5914,Z1724,Z1724⟩,⟨(R u53 Z2725 53),Z7068,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3632⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3877,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1098,Z5266,Z1098,Z1098⟩,⟨Z1977,(R Z6282 u77 77),Z1977,Z1977⟩,⟨(R u121 Z2932 121),(R Z7460 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4338 u91 91),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u57 Z1254 57),(R Z5494 u91 91),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2212 u44 44),(R Z6526 u116 116),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3232 u64 64),(R Z7692 u44 44),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u68 Z583 68),Z4536,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1496 u77 77),(R (R Z5631 u32 32) u96 96),(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨(R Z2449 u112 112),(R Z6792 u64 64),(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3473⟩,⟨⟨Z899,(R Z5010 u15 15),Z899,Z899⟩,⟨Z1787,(R Z6009 u44 44),Z1787,Z1787⟩,⟨(R u117 Z2744 117),(R Z7144 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3759,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z966,(R Z5085 u124 124),Z966,Z966⟩,⟨(R u4 Z1834 4),(R Z6082 u44 44),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2786 117),(R Z7256 u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4092 u15 15),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1128,(R (R Z5346 u32 32) u96 96),Z1128,Z1128⟩,⟨Z2026,Z6358,Z2026,Z2026⟩,⟨(R u57 Z2954 57),(R Z7520 u116 116),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u1 Z395 1),Z4420,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1325,Z5551,Z1325,Z1325⟩,⟨Z2239,Z6578,Z2239,Z2239⟩,⟨Z3323,(R Z7760 u44 44),Z3323,Z3323⟩⟩,⟨⟨(R u110 (R u78 Z696 78) 110),(R Z4656 u112 112),(R u110 (R u78 Z696 78) 110),(R u110 (R u78 Z696 78) 110)⟩,⟨(R u78 Z1546 78),(R (R Z5714 u106 106) u124 124),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2585,(R (R Z6877 u44 44) u64 64),Z2585,Z2585⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3799,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1002 68),Z5130,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1905 117),(R Z6162 u116 116),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2845 117),(R (R Z7331 u64 64) u77 77),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z249 u14 14),Z4220,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1161,Z5417,Z1161,Z1161⟩,⟨(R u120 Z2072 120),Z6422,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u57 Z3014 57),Z7580,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R Z466 u14 14),(R (R (R Z4444 u32 32) u96 96) u112 112),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1353,(R (R Z5599 u32 32) u96 96),Z1353,Z1353⟩,⟨(R Z2347 u77 77),(R Z6652 u64 64),(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3376,(R (R Z7811 u44 44) u64 64),Z3376,Z3376⟩⟩,⟨⟨(R Z754 u77 77),(R (R (R Z4924 u15 15) u32 32) u96 96),(R Z754 u77 77),(R Z754 u77 77)⟩,⟨Z1659,(R (R Z5768 u106 106) u112 112),Z1659,Z1659⟩,⟨(R Z2663 u116 116),(R Z6991 u64 64),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3589⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3854,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1064 117),(R (R Z5235 u32 32) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1949 u46 46),(R Z6234 u77 77),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z2914 57),(R Z7422 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z317,(R (R (R Z4317 u32 32) u91 91) u96 96),Z317,Z317⟩,⟨(R Z1203 u32 32),(R Z5456 u91 91),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2131 u106 106),(R Z6491 u64 64),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7659 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R Z544 u91 91),Z4472,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R Z5617 u32 32) u96 96),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨(R Z2427 u15 15),(R Z6726 u44 44),(R Z2427 u15 15),(R Z2427 u15 15)⟩,Z3425⟩,⟨⟨(R u65 Z843 65),(R (R (R (R Z4981 u15 15) u32 32) u96 96) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1736,(R Z5966 u77 77),Z1736,Z1736⟩,⟨(R u53 Z2729 53),(R Z7081 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3641⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3881,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1105,(R Z5289 u124 124),Z1105,Z1105⟩,⟨Z1986,Z6294,Z1986,Z1986⟩,⟨(R u121 Z2937 121),(R Z7474 u44 44),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4352 u91 91),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1279 121),(R Z5502 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2219,Z6537,Z2219,Z2219⟩,⟨Z3237,(R Z7711 u64 64),Z3237,Z3237⟩⟩,⟨⟨(R u68 Z590 68),(R Z4556 u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1500,(R (R (R Z5636 u32 32) u96 96) u112 112),Z1500,Z1500⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6809,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3489⟩,⟨⟨Z911,(R Z5023 u15 15),Z911,Z911⟩,⟨Z1791,(R Z6026 u64 64),Z1791,Z1791⟩,⟨(R u117 Z2749 117),(R Z7171 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3763,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z970,(R (R Z5102 u32 32) u96 96),Z970,Z970⟩,⟨(R u68 Z1853 68),Z6110,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2817 53),(R Z7273 u44 44),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4118 u15 15),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1137,(R (R Z5351 u32 32) u96 96),Z1137,Z1137⟩,⟨Z2030,Z6370,Z2030,Z2030⟩,⟨(R u121 Z2979 121),(R Z7538 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4429 u32 32) u96 96) u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1331,Z5575,Z1331,Z1331⟩,⟨(R (R Z2290 u106 106) u112 112),(R Z6598 u64 64),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨Z3337,(R Z7775 u64 64),Z3337,Z3337⟩⟩,⟨⟨Z736,(R Z4684 u124 124),Z736,Z736⟩,⟨Z1566,Z5719,Z1566,Z1566⟩,⟨(R Z2609 u116 116),(R (R Z6931 u64 64) u77 77),(R Z2609 u116 116),(R Z2609 u116 116)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3805,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1013 68),(R (R Z5195 u32 32) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1913 117),Z6182,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u120 Z2893 120),(R (R Z7352 u64 64) u77 77),(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨(R u78 Z262 78),(R (R Z4262 u32 32) u96 96),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1166,(R (R (R Z5432 u32 32) u91 91) u96 96),Z1166,Z1166⟩,⟨(R u57 Z2089 57),(R Z6442 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3039 121),(R Z7596 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z493,(R (R Z4450 u32 32) u96 96),Z493,Z493⟩,⟨Z1367,(R (R Z5603 u32 32) u96 96),Z1367,Z1367⟩,⟨(R (R u110 (R Z2395 u106 106) 110) u112 112),(R Z6677 u44 44),(R (R u110 (R Z2395 u106 106) 110) u112 112),(R (R u110 (R Z2395 u106 106) 110) u112 112)⟩,⟨Z3384,(R (R Z7825 u44 44) u116 116),Z3384,Z3384⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R (R Z4955 u15 15) u91 91),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u65 Z1694 65),(R (R Z5776 u106 106) u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2674,(R Z7026 u64 64),Z2674,Z2674⟩,Z3595⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3861,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1070,(R (R Z5239 u32 32) u96 96),Z1070,Z1070⟩,⟨(R u110 Z1959 110),(R Z6253 u77 77),(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R u57 Z2921 57),(R Z7433 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z328,(R Z4322 u91 91),Z328,Z328⟩,⟨(R u120 Z1221 120),(R (R Z5468 u91 91) u106 106),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R (R Z2158 u44 44) u46 46),Z6497,(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨(R Z3180 u64 64),(R Z7677 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u4 Z554 4),Z4496,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1450,(R (R (R Z5622 u32 32) u96 96) u124 124),Z1450,Z1450⟩,⟨Z2441,(R Z6747 u64 64),Z2441,Z2441⟩,Z3441⟩,⟨⟨Z864,(R (R (R Z4985 u15 15) u32 32) u96 96),Z864,Z864⟩,⟨Z1761,Z5982,Z1761,Z1761⟩,⟨(R u53 Z2736 53),(R Z7094 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3647⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3885,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1114,(R Z5318 u91 91),Z1114,Z1114⟩,⟨Z2005,Z6309,Z2005,Z2005⟩,⟨(R u121 Z2942 121),Z7490,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4369 u32 32) u96 96),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1291,(R (R Z5510 u32 32) u96 96),Z1291,Z1291⟩,⟨Z2223,Z6545,Z2223,Z2223⟩,⟨Z3247,(R Z7718 u44 44),Z3247,Z3247⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4572 u106 106),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1518,(R (R Z5641 u32 32) u96 96),Z1518,Z1518⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6828 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3498⟩,⟨⟨Z916,(R Z5034 u15 15),Z916,Z916⟩,⟨Z1805,(R Z6038 u77 77),Z1805,Z1805⟩,⟨(R u53 Z2758 53),(R Z7197 u44 44),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3780,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z980 4),(R (R Z5118 u32 32) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1871,Z6126,Z1871,Z1871⟩,⟨(R u53 Z2821 53),(R Z7284 u44 44),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4140 u32 32) u96 96),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1150,(R (R Z5375 u106 106) u112 112),Z1150,Z1150⟩,⟨Z2041,Z6390,Z2041,Z2041⟩,⟨(R u57 Z3000 57),(R Z7556 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4434 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1338,(R (R Z5590 u32 32) u96 96),Z1338,Z1338⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),Z6618,(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,⟨Z3352,(R Z7788 u44 44),Z3352,Z3352⟩⟩,⟨⟨Z740,Z4704,Z740,Z740⟩,⟨Z1594,(R Z5729 u124 124),Z1594,Z1594⟩,⟨Z2623,Z6961,Z2623,Z2623⟩,Z3577⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3823,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1033 53),(R Z5214 u91 91),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1924,Z6202,Z1924,Z1924⟩,⟨(R u120 Z2901 120),(R Z7385 u77 77),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R u78 Z274 78),(R Z4276 u106 106),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1177,(R (R (R (R Z5436 u32 32) u91 91) u96 96) u112 112),Z1177,Z1177⟩,⟨(R u57 Z2097 57),Z6453,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R Z3075 u44 44) u64 64),(R Z7622 u64 64),(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩,⟨⟨(R Z518 u15 15),(R (R Z4461 u32 32) u96 96),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1403,(R (R (R Z5608 u32 32) u96 96) u106 106),Z1403,Z1403⟩,⟨Z2404,(R (R Z6686 u44 44) u64 64),Z2404,Z2404⟩,⟨Z3412,(R Z7834 u44 44),Z3412,Z3412⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z4965 u15 15) u91 91),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1706,(R Z5801 u112 112),Z1706,Z1706⟩,⟨Z2690,(R Z7048 u44 44),Z2690,Z2690⟩,Z3602⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3873,(R u4 Z143 4),(R u4 Z143 4)⟩,⟨Z1088,(R (R Z5245 u32 32) u96 96),Z1088,Z1088⟩,⟨Z1966,(R Z6266 u77 77),Z1966,Z1966⟩,⟨(R u57 Z2928 57),(R Z7443 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z334,(R (R Z4329 u91 91) u106 106),Z334,Z334⟩,⟨(R u57 Z1239 57),(R (R Z5478 u91 91) u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2189,Z6510,Z2189,Z2189⟩,⟨(R u110 Z3196 110),(R (R Z7687 u64 64) u116 116),(R u110 Z3196 110),(R u110 Z3196 110)⟩⟩,⟨⟨(R u68 Z574 68),Z4518,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1473,(R (R Z5626 u32 32) u96 96),Z1473,Z1473⟩,⟨Z2445,(R Z6776 u77 77),Z2445,Z2445⟩,Z3469⟩,⟨⟨Z885,(R (R (R Z4990 u15 15) u32 32) u96 96),Z885,Z885⟩,⟨Z1765,Z5994,Z1765,Z1765⟩,⟨(R u117 Z2740 117),Z7125,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3675⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4064 u15 15) u91 91),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1119,(R (R Z5327 u32 32) u96 96),Z1119,Z1119⟩,⟨Z2012,Z6326,Z2012,Z2012⟩,⟨Z2946,Z7502,Z2946,Z2946⟩⟩,⟨⟨(R u68 Z372 68),Z4376,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1302,(R (R (R Z5514 u32 32) u96 96) u112 112),Z1302,Z1302⟩,⟨Z2230,Z6557,Z2230,Z2230⟩,⟨Z3260,(R (R Z7726 u44 44) u64 64),Z3260,Z3260⟩⟩,⟨⟨(R Z624 u14 14),Z4604,(R Z624 u14 14),(R Z624 u14 14)⟩,⟨(R u78 Z1532 78),(R (R Z5646 u32 32) u96 96),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6838 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3506⟩,⟨⟨Z932,(R Z5042 u15 15),Z932,Z932⟩,⟨Z1815,Z6054,Z1815,Z1815⟩,⟨(R u53 Z2762 53),(R Z7214 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3750,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z942,(R Z5078 u106 106),Z942,Z942⟩,⟨(R u4 Z1825 4),Z6070,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u120 (R u117 Z2783 117) 120),Z7238,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨(R u68 Z170 68),(R Z4076 u15 15),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1125,(R (R Z5343 u32 32) u96 96),Z1125,Z1125⟩,⟨Z2022,(R Z6346 u64 64),Z2022,Z2022⟩,⟨(R u57 Z2951 57),Z7514,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z387,Z4392,Z387,Z387⟩,⟨Z1317,(R (R Z5520 u32 32) u96 96),Z1317,Z1317⟩,⟨Z2236,(R Z6566 u64 64),Z2236,Z2236⟩,⟨Z3317,(R Z7753 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u110 (R u78 Z693 78) 110),Z4632,(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,⟨(R u78 Z1543 78),(R (R Z5665 u106 106) u112 112),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2576,(R Z6869 u44 44),Z2576,Z2576⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3792,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z989 4),(R (R (R Z5124 u32 32) u96 96) u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u53 Z1888 53),Z6146,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u120 (R u117 Z2836 117) 120),(R (R Z7302 u44 44) u77 77),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R Z225 u77 77),(R (R Z4202 u32 32) u96 96),(R Z225 u77 77),(R Z225 u77 77)⟩,⟨Z1157,(R Z5397 u112 112),Z1157,Z1157⟩,⟨(R u120 Z2062 120),Z6409,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z3011 57),(R Z7576 u116 116),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4439 u32 32) u96 96),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1346,(R (R Z5596 u32 32) u96 96),Z1346,Z1346⟩,⟨(R Z2320 u46 46),Z6642,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3372,(R Z7803 u44 44),Z3372,Z3372⟩⟩,⟨⟨Z751,(R Z4910 u15 15),Z751,Z751⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5753 u106 106),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R Z2660 u116 116),Z6985,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3585⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3839,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1058 117),Z5226,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1940,(R Z6226 u116 116),Z1940,Z1940⟩,⟨(R u120 Z2909 120),Z7400,(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨Z304,(R Z4303 u124 124),Z304,Z304⟩,⟨Z1182,(R (R (R Z5442 u32 32) u91 91) u96 96),Z1182,Z1182⟩,⟨(R u121 Z2125 121),(R Z6486 u116 116),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7642 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4466 u32 32) u96 96),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R Z1420 u32 32),(R (R (R (R Z5614 u32 32) u96 96) u106 106) u124 124),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2413,Z6716,Z2413,Z2413⟩,⟨Z3420,(R (R Z7846 u44 44) u116 116),Z3420,Z3420⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4976 u15 15) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1726,Z5954,Z1726,Z1726⟩,⟨(R u53 Z2726 53),Z7071,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3633⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3878,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1100,(R Z5268 u106 106),Z1100,Z1100⟩,⟨Z1981,(R (R Z6286 u77 77) u116 116),Z1981,Z1981⟩,⟨(R u121 Z2933 121),(R Z7463 u44 44),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4340 u91 91),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1268 121),(R (R Z5496 u91 91) u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2213 u44 44),(R Z6529 u64 64),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R Z3233 u64 64),Z7694,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4544 u124 124),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1497 u77 77),(R (R (R Z5632 u32 32) u96 96) u112 112),(R Z1497 u77 77),(R Z1497 u77 77)⟩,⟨(R Z2450 u112 112),Z6795,(R Z2450 u112 112),(R Z2450 u112 112)⟩,Z3475⟩,⟨⟨Z901,(R Z5011 u15 15),Z901,Z901⟩,⟨Z1788,(R Z6010 u44 44),Z1788,Z1788⟩,⟨(R u117 Z2745 117),(R Z7158 u44 44),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3760,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z967 u91 91),(R (R (R Z5089 u32 32) u91 91) u96 96),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1837 4),Z6090,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2788 117),(R Z7264 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4104 u15 15),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1129,(R (R Z5347 u32 32) u96 96),Z1129,Z1129⟩,⟨Z2027,Z6361,Z2027,Z2027⟩,⟨(R u57 Z2955 57),(R Z7521 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4422 u32 32) u96 96),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1326,(R Z5563 u124 124),Z1326,Z1326⟩,⟨Z2240,(R Z6581 u44 44),Z2240,Z2240⟩,⟨Z3325,(R (R Z7762 u44 44) u64 64),Z3325,Z3325⟩⟩,⟨⟨(R u110 (R u78 Z697 78) 110),(R Z4668 u112 112),(R u110 (R u78 Z697 78) 110),(R u110 (R u78 Z697 78) 110)⟩,⟨(R Z1548 u96 96),(R Z5715 u106 106),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2606,(R Z6882 u64 64),Z2606,Z2606⟩,Z3548⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3800,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1004 68),Z5132,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1907 117),(R Z6166 u64 64),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2846 117),(R (R Z7342 u64 64) u77 77),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z250 u14 14),Z4224,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1163,(R (R (R Z5418 u32 32) u91 91) u96 96),Z1163,Z1163⟩,⟨(R Z2078 u112 112),Z6426,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u57 Z3015 57),(R Z7586 u116 116),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u78 Z472 78),(R (R Z4446 u32 32) u96 96),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1358,(R (R Z5600 u32 32) u96 96),Z1358,Z1358⟩,⟨(R u110 (R u78 Z2383 78) 110),(R Z6654 u44 44),(R u110 (R u78 Z2383 78) 110),(R u110 (R u78 Z2383 78) 110)⟩,⟨Z3378,(R Z7818 u44 44),Z3378,Z3378⟩⟩,⟨⟨(R Z755 u77 77),(R (R (R Z4939 u15 15) u32 32) u96 96),(R Z755 u77 77),(R Z755 u77 77)⟩,⟨(R u1 Z1663 1),(R (R Z5769 u106 106) u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2665,(R Z7000 u64 64),Z2665,Z2665⟩,Z3591⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3858,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1065 117),(R (R Z5236 u32 32) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u110 Z1952 110),(R Z6238 u77 77),(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R u57 Z2916 57),Z7428,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z322,(R (R (R Z4318 u32 32) u91 91) u96 96),Z322,Z322⟩,⟨(R (R Z1207 u32 32) u56 56),(R Z5458 u91 91),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2145,(R Z6492 u64 64),Z2145,Z2145⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7666 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z546,(R Z4476 u106 106),Z546,Z546⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z5618 u32 32) u96 96) u112 112),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z2438,(R Z6730 u64 64),Z2438,Z2438⟩,Z3427⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4982 u15 15) u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1744,Z5970,Z1744,Z1744⟩,⟨(R u53 Z2731 53),Z7083,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3642⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3882,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1107,(R Z5304 u124 124),Z1107,Z1107⟩,⟨Z1995,Z6298,Z1995,Z1995⟩,⟨(R u121 Z2938 121),(R Z7478 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4360 u91 91) u124 124),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 Z1280 121),(R (R Z5506 u91 91) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2220,Z6538,Z2220,Z2220⟩,⟨Z3242,Z7712,Z3242,Z3242⟩⟩,⟨⟨(R u68 Z592 68),(R Z4560 u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1505,(R (R (R Z5637 u32 32) u96 96) u112 112),Z1505,Z1505⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z6817 u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3491⟩,⟨⟨Z913,(R Z5028 u15 15),Z913,Z913⟩,⟨Z1796,(R Z6028 u64 64),Z1796,Z1796⟩,⟨(R u117 Z2751 117),(R Z7182 u77 77),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3775,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z973 4),(R (R Z5115 u32 32) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1857 68),Z6114,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2818 53),(R Z7277 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4120 u15 15),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1141,(R Z5353 u106 106),Z1141,Z1141⟩,⟨Z2032,Z6374,Z2032,Z2032⟩,⟨(R u121 Z2981 121),(R Z7541 u44 44),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4430 u32 32) u96 96) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1335,(R (R Z5587 u32 32) u96 96),Z1335,Z1335⟩,⟨(R (R (R Z2291 u106 106) u112 112) u124 124),Z6602,(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R (R Z2291 u106 106) u112 112) u124 124)⟩,⟨Z3339,(R Z7781 u64 64),Z3339,Z3339⟩⟩,⟨⟨Z737,Z4688,Z737,Z737⟩,⟨Z1568,(R Z5722 u124 124),Z1568,Z1568⟩,⟨(R Z2610 u116 116),Z6934,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3806,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1023,Z5202,Z1023,Z1023⟩,⟨(R u117 Z1914 117),Z6186,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u120 Z2894 120),(R (R Z7361 u64 64) u77 77),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨(R u78 Z263 78),(R (R Z4263 u32 32) u96 96),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1167,(R (R (R (R Z5433 u32 32) u91 91) u96 96) u106 106),Z1167,Z1167⟩,⟨(R u57 Z2091 57),(R Z6446 u64 64),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R Z3050 u91 91) u124 124),Z7602,(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨Z503,(R (R Z4452 u32 32) u96 96),Z503,Z503⟩,⟨Z1394,(R (R (R Z5605 u32 32) u96 96) u124 124),Z1394,Z1394⟩,⟨Z2401,(R Z6678 u44 44),Z2401,Z2401⟩,⟨Z3385,(R (R Z7826 u44 44) u64 64),Z3385,Z3385⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R (R (R Z4959 u15 15) u91 91) u112 112),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u65 Z1698 65),(R Z5781 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2680,(R Z7028 u44 44),Z2680,Z2680⟩,Z3596⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3863,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1076,(R (R (R Z5240 u32 32) u96 96) u112 112),Z1076,Z1076⟩,⟨(R u110 Z1961 110),(R Z6254 u77 77),(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R u57 Z2922 57),Z7434,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z329,(R Z4324 u91 91),Z329,Z329⟩,⟨(R u120 Z1224 120),(R (R (R Z5470 u91 91) u106 106) u124 124),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R (R Z2159 u44 44) u46 46),Z6498,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7679 u44 44),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4502 u124 124),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1455,(R (R Z5623 u32 32) u96 96),Z1455,Z1455⟩,⟨Z2442,Z6758,Z2442,Z2442⟩,Z3443⟩,⟨⟨Z869,(R (R (R Z4986 u15 15) u32 32) u96 96),Z869,Z869⟩,⟨(R Z1762 u106 106),Z5986,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u117 Z2737 117),(R Z7106 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3649⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3886,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1116,(R Z5319 u91 91),Z1116,Z1116⟩,⟨Z2007,Z6310,Z2007,Z2007⟩,⟨(R u121 Z2943 121),(R Z7499 u116 116),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4370 u32 32) u96 96),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1294,(R (R (R Z5511 u32 32) u96 96) u106 106),Z1294,Z1294⟩,⟨Z2224,Z6546,Z2224,Z2224⟩,⟨Z3256,Z7720,Z3256,Z3256⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4588 u106 106),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R (R Z1521 u14 14) u32 32),(R (R Z5642 u32 32) u96 96),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6829,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3500⟩,⟨⟨Z917,(R Z5035 u15 15),Z917,Z917⟩,⟨Z1808,Z6042,Z1808,Z1808⟩,⟨(R u53 Z2759 53),(R Z7201 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3782,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z982 4),(R (R Z5119 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1874 53),Z6129,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2822 53),(R (R Z7285 u44 44) u116 116),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4152 u106 106),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1151,(R Z5376 u106 106),Z1151,Z1151⟩,⟨(R Z2053 u56 56),(R Z6394 u116 116),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z3001 57),(R Z7558 u44 44),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z436 u77 77),(R (R Z4435 u32 32) u96 96),(R Z436 u77 77),(R Z436 u77 77)⟩,⟨Z1339,(R (R (R Z5591 u32 32) u96 96) u112 112),Z1339,Z1339⟩,⟨Z2295,(R Z6622 u116 116),Z2295,Z2295⟩,⟨Z3353,(R (R Z7790 u44 44) u64 64),Z3353,Z3353⟩⟩,⟨⟨Z741,Z4729,Z741,Z741⟩,⟨Z1595,Z5730,Z1595,Z1595⟩,⟨Z2634,(R Z6970 u64 64),Z2634,Z2634⟩,Z3579⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3830,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1036 53),(R Z5217 u91 91),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1925,Z6206,Z1925,Z1925⟩,⟨(R u120 Z2905 120),(R (R Z7389 u44 44) u77 77),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨Z277,Z4284,Z277,Z277⟩,⟨Z1178,(R (R (R Z5437 u32 32) u91 91) u96 96),Z1178,Z1178⟩,⟨(R u57 Z2100 57),Z6454,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z3076 u44 44),(R Z7624 u44 44),(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨(R Z519 u15 15),(R (R Z4462 u32 32) u96 96),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1404,(R (R (R Z5609 u32 32) u96 96) u106 106),Z1404,Z1404⟩,⟨Z2406,(R Z6702 u116 116),Z2406,Z2406⟩,⟨Z3413,(R (R Z7835 u44 44) u116 116),Z3413,Z3413⟩⟩,⟨⟨(R u78 Z785 78),(R (R (R Z4966 u15 15) u32 32) u96 96),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1712,Z5823,Z1712,Z1712⟩,⟨(R u53 Z2721 53),(R Z7052 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3603⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3874,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1090,(R (R Z5246 u32 32) u96 96),Z1090,Z1090⟩,⟨(R u110 Z1968 110),(R Z6270 u77 77),(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u57 Z2929 57),(R Z7448 u44 44),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4332 u91 91) u106 106),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u57 Z1242 57),(R Z5482 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2207,(R Z6513 u44 44),Z2207,Z2207⟩,⟨(R u110 Z3200 110),Z7688,(R u110 Z3200 110),(R u110 Z3200 110)⟩⟩,⟨⟨(R u68 Z577 68),Z4520,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1475,(R (R Z5627 u32 32) u96 96),Z1475,Z1475⟩,⟨Z2446,(R (R Z6778 u64 64) u77 77),Z2446,Z2446⟩,Z3470⟩,⟨⟨Z887,(R (R Z4999 u15 15) u124 124),Z887,Z887⟩,⟨Z1770,Z5998,Z1770,Z1770⟩,⟨(R u117 Z2741 117),(R Z7127 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3677⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4068 u15 15),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1120,Z5332,Z1120,Z1120⟩,⟨Z2013,(R Z6329 u44 44),Z2013,Z2013⟩,⟨(R u57 Z2947 57),(R Z7507 u44 44),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z373 68),Z4379,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1305,(R (R Z5515 u32 32) u96 96),Z1305,Z1305⟩,⟨Z2232,Z6558,Z2232,Z2232⟩,⟨Z3261,(R Z7731 u64 64),Z3261,Z3261⟩⟩,⟨⟨(R u78 Z689 78),(R Z4612 u124 124),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1533,(R (R (R Z5650 u32 32) u96 96) u124 124),Z1533,Z1533⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6843 u44 44),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3531⟩,⟨⟨Z935,(R (R Z5060 u32 32) u96 96),Z935,Z935⟩,⟨Z1816,Z6058,Z1816,Z1816⟩,⟨(R u53 Z2763 53),Z7217,(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3756,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z956,Z5082,Z956,Z956⟩,⟨(R u4 Z1828 4),Z6074,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2784 117),(R Z7247 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z171 68),(R Z4080 u15 15),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1126,(R (R Z5344 u32 32) u96 96),Z1126,Z1126⟩,⟨Z2024,Z6350,Z2024,Z2024⟩,⟨(R u57 Z2952 57),(R Z7517 u44 44),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4396 u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1319,Z5534,Z1319,Z1319⟩,⟨Z2237,(R Z6568 u64 64),Z2237,Z2237⟩,⟨Z3319,(R Z7754 u44 44),Z3319,Z3319⟩⟩,⟨⟨(R u110 (R u78 Z694 78) 110),(R Z4640 u124 124),(R u110 (R u78 Z694 78) 110),(R u110 (R u78 Z694 78) 110)⟩,⟨Z1544,(R Z5677 u124 124),Z1544,Z1544⟩,⟨Z2581,(R Z6873 u64 64),Z2581,Z2581⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3794,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z990 4),(R (R Z5125 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1900 117),(R Z6150 u44 44),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2843 117),(R (R Z7306 u64 64) u77 77),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z228,(R (R Z4204 u32 32) u96 96),Z228,Z228⟩,⟨Z1158,Z5403,Z1158,Z1158⟩,⟨(R u120 Z2066 120),Z6410,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u57 Z3012 57),(R Z7577 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4440 u32 32) u96 96),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1347,(R (R Z5597 u32 32) u96 96),Z1347,Z1347⟩,⟨(R u110 Z2322 110),(R Z6646 u116 116),(R u110 Z2322 110),(R u110 Z2322 110)⟩,⟨Z3373,(R Z7807 u64 64),Z3373,Z3373⟩⟩,⟨⟨(R Z752 u77 77),(R Z4912 u15 15),(R Z752 u77 77),(R Z752 u77 77)⟩,⟨(R Z1603 u96 96),(R (R Z5758 u106 106) u124 124),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R Z2661 u116 116),Z6986,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3586⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3840,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1059 117),Z5227,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z1945 u46 46),(R Z6230 u64 64),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u120 (R Z2910 u116 116) 120),Z7401,(R u120 (R Z2910 u116 116) 120),(R u120 (R Z2910 u116 116) 120)⟩⟩,⟨⟨(R Z307 u15 15),Z4312,(R Z307 u15 15),(R Z307 u15 15)⟩,⟨Z1183,(R Z5449 u91 91),Z1183,Z1183⟩,⟨(R u121 Z2126 121),(R Z6489 u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7647 u44 44),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z541,(R (R Z4467 u32 32) u96 96),Z541,Z541⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R (R Z5615 u32 32) u96 96) u106 106),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2415,Z6719,Z2415,Z2415⟩,⟨Z3422,(R (R Z7847 u44 44) u64 64),Z3422,Z3422⟩⟩,⟨⟨Z833,(R (R (R Z4979 u15 15) u32 32) u96 96),Z833,Z833⟩,⟨Z1729,Z5958,Z1729,Z1729⟩,⟨(R u53 Z2727 53),Z7072,(R u53 Z2727 53),(R u53 Z2727 53)⟩,Z3635⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3879,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1103,(R Z5272 u106 106),Z1103,Z1103⟩,⟨Z1982,(R (R Z6289 u64 64) u77 77),Z1982,Z1982⟩,⟨(R u121 Z2934 121),(R Z7469 u44 44),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4346 u91 91),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1270 121),(R Z5498 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2216,(R Z6530 u64 64),Z2216,Z2216⟩,⟨(R Z3234 u64 64),(R Z7696 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u68 Z587 68),Z4548,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1498 u77 77),(R (R (R Z5633 u32 32) u96 96) u112 112),(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨(R Z2451 u112 112),(R Z6801 u44 44),(R Z2451 u112 112),(R Z2451 u112 112)⟩,Z3479⟩,⟨⟨Z905,(R Z5021 u15 15),Z905,Z905⟩,⟨Z1789,Z6018,Z1789,Z1789⟩,⟨(R u117 Z2747 117),(R Z7164 u44 44),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3761,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z968 u91 91),(R Z5090 u91 91),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u68 Z1848 68),(R Z6094 u116 116),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2789 117),(R Z7267 u44 44),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z175,(R (R Z4112 u15 15) u124 124),Z175,Z175⟩,⟨Z1134,(R (R (R Z5349 u32 32) u96 96) u124 124),Z1134,Z1134⟩,⟨Z2028,Z6362,Z2028,Z2028⟩,⟨(R u57 Z2956 57),(R Z7526 u44 44),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4424 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1328,Z5564,Z1328,Z1328⟩,⟨Z2241,(R Z6582 u44 44),Z2241,Z2241⟩,⟨Z3327,(R Z7767 u64 64),Z3327,Z3327⟩⟩,⟨⟨(R u110 (R u78 Z698 78) 110),Z4674,(R u110 (R u78 Z698 78) 110),(R u110 (R u78 Z698 78) 110)⟩,⟨Z1553,Z5717,Z1553,Z1553⟩,⟨(R Z2607 u116 116),(R Z6900 u64 64),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3801,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1008 68),(R Z5135 u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1909 117),(R Z6170 u77 77),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2847 117),(R (R Z7348 u44 44) u77 77),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z251,(R Z4228 u112 112),Z251,Z251⟩,⟨Z1164,(R Z5425 u91 91),Z1164,Z1164⟩,⟨Z2083,(R Z6430 u44 44),Z2083,Z2083⟩,⟨(R u121 Z3036 121),(R Z7587 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u78 Z478 78),(R (R Z4448 u32 32) u96 96),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1363,(R (R (R Z5601 u32 32) u96 96) u112 112),Z1363,Z1363⟩,⟨(R u110 (R u78 Z2384 78) 110),Z6662,(R u110 (R u78 Z2384 78) 110),(R u110 (R u78 Z2384 78) 110)⟩,⟨Z3380,(R Z7822 u64 64),Z3380,Z3380⟩⟩,⟨⟨(R Z757 u77 77),(R (R (R (R Z4953 u15 15) u32 32) u91 91) u96 96),(R Z757 u77 77),(R Z757 u77 77)⟩,⟨(R u65 Z1689 65),(R (R Z5772 u106 106) u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2668,(R Z7008 u64 64),Z2668,Z2668⟩,Z3593⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3859,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1067 117),(R (R (R Z5237 u32 32) u96 96) u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1954,(R Z6242 u77 77),Z1954,Z1954⟩,⟨(R u57 Z2917 57),(R Z7429 u44 44),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z323,(R (R (R Z4319 u32 32) u91 91) u96 96),Z323,Z323⟩,⟨(R (R Z1208 u32 32) u56 56),(R (R Z5461 u91 91) u124 124),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z2156,Z6493,Z2156,Z2156⟩,⟨Z3158,(R Z7672 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u4 Z548 4),Z4484,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R Z5619 u32 32) u96 96),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2439,Z6734,Z2439,Z2439⟩,Z3428⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4983 u15 15) u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1750,Z5974,Z1750,Z1750⟩,⟨(R u53 Z2732 53),Z7087,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3644⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3883,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1108,(R (R (R Z5314 u32 32) u91 91) u96 96),Z1108,Z1108⟩,⟨Z2001,Z6302,Z2001,Z2001⟩,⟨(R u121 Z2939 121),(R (R Z7482 u44 44) u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4364 u91 91),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1288,(R (R Z5507 u91 91) u124 124),Z1288,Z1288⟩,⟨Z2221,Z6541,Z2221,Z2221⟩,⟨Z3243,Z7715,Z3243,Z3243⟩⟩,⟨⟨Z618,(R (R Z4562 u106 106) u112 112),Z618,Z618⟩,⟨Z1507,(R (R Z5638 u32 32) u96 96),Z1507,Z1507⟩,⟨(R (R Z2478 u46 46) u64 64),Z6823,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3493⟩,⟨⟨Z914,(R (R Z5029 u15 15) u112 112),Z914,Z914⟩,⟨Z1799,Z6030,Z1799,Z1799⟩,⟨(R u117 Z2752 117),(R Z7185 u77 77),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3776,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u4 Z976 4),(R (R Z5116 u32 32) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1859 68),Z6118,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2819 53),(R Z7278 u44 44),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u1 Z187 1),Z4128,(R u1 Z187 1),(R u1 Z187 1)⟩,⟨Z1143,Z5368,Z1143,Z1143⟩,⟨Z2034,Z6378,Z2034,Z2034⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z7551 u64 64),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4432 u32 32) u96 96) u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1336,(R (R (R Z5588 u32 32) u96 96) u106 106),Z1336,Z1336⟩,⟨(R (R Z2292 u106 106) u124 124),Z6606,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3341,(R Z7782 u44 44),Z3341,Z3341⟩⟩,⟨⟨Z738,Z4692,Z738,Z738⟩,⟨Z1571,Z5724,Z1571,Z1571⟩,⟨Z2611,(R Z6941 u44 44),Z2611,Z2611⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3808,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u53 Z1027 53),(R (R (R Z5209 u32 32) u91 91) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1917 117),Z6190,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u120 Z2895 120),(R (R Z7369 u64 64) u77 77),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R u78 Z268 78),(R (R Z4264 u32 32) u96 96),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1172,(R (R (R Z5434 u32 32) u91 91) u96 96),Z1172,Z1172⟩,⟨(R u57 Z2093 57),(R Z6448 u64 64),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R Z3073 u44 44) u64 64),(R Z7604 u64 64),(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩,⟨⟨(R Z514 u15 15),(R (R (R Z4458 u32 32) u96 96) u124 124),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1396,(R (R Z5606 u32 32) u96 96),Z1396,Z1396⟩,⟨Z2402,(R (R Z6682 u44 44) u116 116),Z2402,Z2402⟩,⟨Z3386,(R Z7831 u64 64),Z3386,Z3386⟩⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),(R (R Z4961 u15 15) u91 91),(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨(R u65 Z1700 65),(R Z5789 u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2681,(R (R Z7030 u44 44) u64 64),Z2681,Z2681⟩,Z3599⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3866,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1081,(R (R Z5241 u32 32) u96 96),Z1081,Z1081⟩,⟨Z1963,(R Z6258 u77 77),Z1963,Z1963⟩,⟨(R u57 Z2926 57),(R Z7439 u44 44),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z330,(R Z4326 u91 91),Z330,Z330⟩,⟨(R Z1229 u96 96),(R Z5473 u91 91),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2161 u46 46),Z6502,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R Z3182 u46 46) u64 64),(R (R Z7681 u44 44) u64 64),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4504 u124 124),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1469,(R (R Z5624 u32 32) u96 96),Z1469,Z1469⟩,⟨Z2443,(R Z6759 u44 44),Z2443,Z2443⟩,Z3445⟩,⟨⟨Z877,(R (R (R (R Z4988 u15 15) u32 32) u96 96) u124 124),Z877,Z877⟩,⟨(R Z1763 u106 106),Z5989,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u117 Z2738 117),(R Z7117 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3651⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z3922 u32 32) u96 96),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1117,(R Z5321 u91 91),Z1117,Z1117⟩,⟨Z2008,Z6318,Z2008,Z2008⟩,⟨(R u121 Z2944 121),(R Z7500 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4371 u32 32) u96 96),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1299,(R (R Z5512 u32 32) u96 96),Z1299,Z1299⟩,⟨Z2225,(R Z6549 u44 44),Z2225,Z2225⟩,⟨Z3258,(R Z7722 u64 64),Z3258,Z3258⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4592,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R (R Z1526 u14 14) u32 32),(R (R (R Z5644 u32 32) u96 96) u124 124),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6834 u44 44),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3501⟩,⟨⟨Z922,(R (R Z5036 u15 15) u112 112),Z922,Z922⟩,⟨Z1813,Z6046,Z1813,Z1813⟩,⟨(R u53 Z2760 53),Z7209,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3784,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z984 4),(R (R (R Z5120 u32 32) u96 96) u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 Z1879 53),Z6130,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u120 (R u117 Z2833 117) 120),(R (R Z7286 u44 44) u64 64),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u65 Z208 65),Z4192,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1154,(R (R Z5379 u106 106) u124 124),Z1154,Z1154⟩,⟨(R Z2056 u56 56),(R Z6398 u64 64),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u57 Z3002 57),(R (R Z7566 u64 64) u116 116),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z440,(R (R Z4436 u32 32) u96 96),Z440,Z440⟩,⟨Z1340,(R (R Z5592 u32 32) u96 96),Z1340,Z1340⟩,⟨(R Z2316 u46 46),(R Z6626 u64 64),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3355,(R Z7795 u64 64),Z3355,Z3355⟩⟩,⟨⟨Z748,Z4731,Z748,Z748⟩,⟨Z1599,(R Z5737 u112 112),Z1599,Z1599⟩,⟨Z2635,Z6972,Z2635,Z2635⟩,Z3581⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3833,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1038 53),(R (R Z5219 u91 91) u124 124),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1928,Z6210,Z1928,Z1928⟩,⟨(R u120 (R Z2906 u116 116) 120),(R (R (R Z7391 u44 44) u64 64) u77 77),(R u120 (R Z2906 u116 116) 120),(R u120 (R Z2906 u116 116) 120)⟩⟩,⟨⟨Z281,Z4290,Z281,Z281⟩,⟨Z1179,(R (R (R Z5438 u32 32) u91 91) u96 96),Z1179,Z1179⟩,⟨(R u57 Z2102 57),Z6462,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7626 u44 44) u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z523,(R (R Z4463 u32 32) u96 96),Z523,Z523⟩,⟨Z1409,(R (R (R (R Z5610 u32 32) u96 96) u106 106) u112 112),Z1409,Z1409⟩,⟨Z2407,(R Z6706 u64 64),Z2407,Z2407⟩,⟨Z3415,(R (R Z7836 u44 44) u64 64),Z3415,Z3415⟩⟩,⟨⟨(R u78 Z786 78),(R Z4967 u15 15),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1720,Z5862,Z1720,Z1720⟩,⟨(R u53 Z2722 53),(R Z7065 u77 77),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3613⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3875,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1093,Z5263,Z1093,Z1093⟩,⟨(R u110 Z1970 110),(R (R Z6273 u44 44) u77 77),(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨(R u121 Z2930 121),(R Z7452 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4334 u91 91),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u57 Z1248 57),(R Z5483 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2209,(R Z6514 u44 44),Z2209,Z2209⟩,⟨Z3206,Z7689,Z3206,Z3206⟩⟩,⟨⟨(R u68 Z580 68),Z4524,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1478,(R (R (R Z5629 u32 32) u96 96) u124 124),Z1478,Z1478⟩,⟨Z2447,Z6781,Z2447,Z2447⟩,Z3471⟩,⟨⟨Z888,(R Z5001 u15 15),Z888,Z888⟩,⟨Z1771,Z6002,Z1771,Z1771⟩,⟨(R u117 Z2742 117),(R Z7132 u44 44),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3684⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R Z4069 u15 15) u32 32) u96 96),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1121,(R (R Z5340 u32 32) u96 96),Z1121,Z1121⟩,⟨Z2016,(R Z6330 u44 44),Z2016,Z2016⟩,⟨(R u57 Z2948 57),(R Z7510 u116 116),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z377 68),Z4380,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1310,(R (R Z5516 u32 32) u96 96),Z1310,Z1310⟩,⟨Z2233,(R Z6561 u116 116),Z2233,Z2233⟩,⟨Z3263,(R (R Z7732 u64 64) u116 116),Z3263,Z3263⟩⟩,⟨⟨(R u78 Z690 78),Z4616,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u78 Z1534 78),(R (R (R Z5651 u32 32) u96 96) u124 124),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6847 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3534⟩,⟨⟨Z938,(R Z5063 u106 106),Z938,Z938⟩,⟨Z1817,Z6061,Z1817,Z1817⟩,⟨(R u120 (R u117 Z2780 117) 120),Z7220,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,Z3738⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31758 ok31758)
