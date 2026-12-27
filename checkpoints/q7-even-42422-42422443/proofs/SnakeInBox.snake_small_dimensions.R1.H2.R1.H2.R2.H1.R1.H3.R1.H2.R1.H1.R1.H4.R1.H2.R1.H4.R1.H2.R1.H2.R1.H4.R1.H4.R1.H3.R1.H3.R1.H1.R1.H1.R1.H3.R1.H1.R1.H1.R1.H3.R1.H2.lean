import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s34626 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457327) (lf 1153049058962374692) (lf 90117)) (node (lf 88858040197222780681601030) (lf 6040158236) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8412670172896167501956) (lf 125356405981236) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 9003074085041039229124) (lf 1022435873675477028) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1384593) (lf 3539291) (lf 140752253812792) (lf 1384593)) (node (lf 91277957943850287122169894) (lf 139646433181724) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 121510062301381) (lf 9371900864724097204300) (lf 121510062301381) (lf 121510062301381)) (node (lf 8389501029) (lf 1022431477776384068) (lf 8389501029) (lf 8389501029))) (node (node (lf 14026940557) (lf 125351036682245) (lf 14026940557) (lf 14026940557)) (node (lf 103915996881045) (lf 116558836662356) (lf 103915996881045) (lf 103915996881045)) (node (lf 46734814781461) (lf 123159664394326) (lf 46734814781461) (lf 46734814781461)) (node (lf 7852433461) (lf 990896381021896716) (lf 7852433461) (lf 7852433461))) (node (node (lf 50031738707979) (lf 1135009369605242938) (lf 50031738707979) (lf 50031738707979)) (node (lf 4094009373) (lf 15301640236) (lf 4094009373) (lf 4094009373)) (node (lf 1008925627771322520) (lf 1022413881966198798) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3195139) (lf 1153029266679037972) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1138823) (lf 3440955) (lf 7010591507102250238000) (lf 1138823)) (node (lf 7046766631) (lf 954862082686615580) (lf 7046766631) (lf 7046766631)) (node (lf 8486466157489772093574) (lf 113257214492726) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9076843046387410583718) (lf 1022418282294476848) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 10403045515) (lf 3391851) (lf 990910678028714046) (lf 10403045515)) (node (lf 8781505959783715618958) (lf 98966650126380) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100949364581849158054887438) (lf 13691125836) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7449927727) (lf 140754334384208) (lf 7449927727) (lf 7449927727))) (node (node (lf 7748434236364146507923) (lf 10604306486) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407855654) (lf 1294448) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134704738771093) (lf 16912449626) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577781975) (lf 7674593210272011567118) (lf 16577781975) (lf 16577781975))) (node (node (lf 1946329101) (lf 14362001413) (lf 1946329101) (lf 1946329101)) (node (lf 4228309039) (lf 918829989012013102) (lf 4228309039) (lf 4228309039)) (node (lf 15101255839) (lf 1022413882368851988) (lf 15101255839) (lf 15101255839)) (node (lf 3260685) (lf 6936768487716607623190) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1220741) (lf 3342661) (lf 990896383437815856) (lf 1220741)) (node (lf 15637881001) (lf 139646432886812) (lf 15637881001) (lf 15637881001)) (node (lf 14027399365) (lf 1144052852273938486) (lf 14027399365) (lf 14027399365)) (node (lf 128108541313192) (lf 140754334122032) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 112159649513604) (lf 3449251) (lf 1153049061915164752) (lf 112159649513604)) (node (lf 1466419) (lf 1008905283181477940) (lf 1466419) (lf 1466419)) (node (lf 53331750412361) (lf 1144027563506221134) (lf 53331750412361) (lf 53331750412361)) (node (lf 13577312605488510795824) (lf 7231790286609372577804) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 47832446984211) (lf 95666571690028) (lf 47832446984211) (lf 47832446984211)) (node (lf 94905178124558541550665754) (lf 1144013269854748716) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14564384979) (lf 139653412798566) (lf 14564384979) (lf 14564384979)) (node (lf 141304224653533) (lf 140752253468686) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 237585) (lf 1144039658604183652) (lf 237585) (lf 237585)) (node (lf 516145) (lf 1144009971320356910) (lf 516145) (lf 516145)) (node (lf 15101305049) (lf 846759199962005526) (lf 15101305049) (lf 15101305049)) (node (lf 3227927) (lf 6936768489915630878746) (lf 3227927) (lf 3227927)))) (node (node (node (lf 204817) (lf 3424597) (lf 7010609525898806263864) (lf 204817)) (node (lf 33538124849165) (lf 1144026463994478620) (lf 33538124849165) (lf 33538124849165)) (node (lf 13893214411) (lf 9371972912422530613306) (lf 13893214411) (lf 13893214411)) (node (lf 1941707) (lf 936852083230507068) (lf 1941707) (lf 1941707))) (node (node (lf 7600842271574514024582) (lf 3539327) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 31339638464533) (lf 12483543098) (lf 31339638464533) (lf 31339638464533)) (node (lf 1008921229322190992) (lf 116555749474388) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2023651) (lf 1153011673955860492) (lf 2023651) (lf 2023651))) (node (node (lf 5972893719) (lf 98964972421172) (lf 5972893719) (lf 5972893719)) (node (lf 9224218816401005428890) (lf 113255738097708) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 53332287348809) (lf 828739303894351884) (lf 53332287348809) (lf 53332287348809)) (node (lf 17249067255) (lf 6936768486617095995412) (lf 17249067255) (lf 17249067255))) (node (node (lf 55528894341157) (lf 116558836432924) (lf 55528894341157) (lf 55528894341157)) (node (lf 1613893) (lf 113261777895476) (lf 1613893) (lf 1613893)) (node (lf 1876195) (lf 1022425977399590938) (lf 1876195) (lf 1876195)) (node (lf 3227941) (lf 1153049058291286042) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 548871) (lf 3391797) (lf 1153018272770555942) (lf 548871)) (node (lf 96218610196643) (lf 138546786959388) (lf 96218610196643) (lf 96218610196643)) (node (lf 56630687948871) (lf 1144013269855240244) (lf 56630687948871) (lf 56630687948871)) (node (lf 9003074083391570215076) (lf 1022413883576811558) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1646761) (lf 3490145) (lf 990896384243122236) (lf 1646761)) (node (lf 105015240155303) (lf 1135030259721961500) (lf 105015240155303) (lf 105015240155303)) (node (lf 130306155323533) (lf 9371909871923351961676) (lf 130306155323533) (lf 130306155323533)) (node (lf 8389500973) (lf 140752723673156) (lf 8389500973) (lf 8389500973))) (node (node (lf 1543675923) (lf 126452897726492) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424759956) (lf 14362591318) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12544308436063486623764) (lf 14362214486) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16443547861) (lf 990906276626694156) (lf 16443547861) (lf 16443547861))) (node (node (lf 102815008776331) (lf 13690830855) (lf 102815008776331) (lf 102815008776331)) (node (lf 68723570810925) (lf 139646433361964) (lf 68723570810925) (lf 68723570810925)) (node (lf 12765696388194831515674) (lf 1022425976594284558) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3514795) (lf 1044956069761974292) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1204363) (lf 3350935) (lf 8560118009296671146032) (lf 1204363)) (node (lf 3825606697) (lf 1144013269854748700) (lf 3825606697) (lf 3825606697)) (node (lf 5973286983) (lf 1008922871206674486) (lf 5973286983) (lf 5973286983)) (node (lf 57731273498665) (lf 1130506872374657072) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 13624369291) (lf 3375473) (lf 8560181070686570725444) (lf 13624369291)) (node (lf 62125695688749) (lf 116558836432940) (lf 62125695688749) (lf 62125695688749)) (node (lf 114912858267791) (lf 954876378217087054) (lf 114912858267791) (lf 114912858267791)) (node (lf 17114718439) (lf 127558584336488) (lf 17114718439) (lf 17114718439))) (node (node (lf 83417800140907063963435012) (lf 10604306522) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3825655849) (lf 1144052854421438588) (lf 3825655849) (lf 3825655849)) (node (lf 9003002018649834406084) (lf 126458870415456) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1007675) (lf 990888684574605326) (lf 1007675) (lf 1007675))) (node (node (lf 87421577519247) (lf 123154228707424) (lf 87421577519247) (lf 87421577519247)) (node (lf 69823216705583) (lf 113261375242286) (lf 69823216705583) (lf 69823216705583)) (node (lf 17114521807) (lf 1022424877485293588) (lf 17114521807) (lf 17114521807)) (node (lf 3244303) (lf 7674674279463350894614) (lf 3244303) (lf 3244303)))) (node (node (node (lf 122887) (lf 3260743) (lf 8560172052492199690288) (lf 122887)) (node (lf 3959808043) (lf 102260621656092) (lf 3959808043) (lf 3959808043)) (node (lf 15638077641) (lf 927843785336537146) (lf 15638077641) (lf 15638077641)) (node (lf 893003) (lf 1022424879901212728) (lf 893003) (lf 893003))) (node (node (lf 9961593089371192508422) (lf 3391869) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 3959873587) (lf 1144013272002838580) (lf 3959873587) (lf 3959873587)) (node (lf 62128917192777) (lf 9371972923417646891086) (lf 62128917192777) (lf 62128917192777)) (node (lf 958515) (lf 8559955859918876213260) (lf 958515) (lf 958515))) (node (node (lf 10256777044238889312262) (lf 1089580) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 105016045559987) (lf 6040240172) (lf 105016045559987) (lf 105016045559987)) (node (lf 14564384919) (lf 1144052852273938544) (lf 14564384919) (lf 14564384919)) (node (lf 139104127525053) (lf 6493947549655459119124) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1297089471120080912) (lf 15435874311) (lf 1297089471120080912) (lf 1297089471120080912)) (node (lf 466993) (lf 963869282075590708) (lf 466993) (lf 466993)) (node (lf 17248821465) (lf 1022435872735952918) (lf 17248821465) (lf 17248821465)) (node (lf 3162395) (lf 1153022670011826202) (lf 3162395) (lf 3162395)))) (node (node (node (lf 598041) (lf 3490135) (lf 990895284463042616) (lf 598041)) (node (lf 90673421184014633310388236) (lf 13825064988) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 13893197963) (lf 138550948364346) (lf 13893197963) (lf 13893197963)) (node (lf 1958091) (lf 120958896332860) (lf 1958091) (lf 1958091))) (node (node (lf 3288473615) (lf 9060614149) (lf 3288473615) (lf 3288473615)) (node (lf 93091568025198314593337364) (lf 112160789971020) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5839167571) (lf 125358553464916) (lf 5839167571) (lf 5839167571)) (node (lf 2056403) (lf 7674638245168773726220) (lf 2056403) (lf 2056403))) (node (node (lf 466969) (lf 1135006071070359604) (lf 466969) (lf 466969)) (node (lf 4094124077) (lf 1144027563506122796) (lf 4094124077) (lf 4094124077)) (node (lf 12691792317210438467608) (lf 1022424876948422668) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 17114783983) (lf 7969786154746709934100) (lf 17114783983) (lf 17114783983))) (node (node (lf 125905424130211) (lf 125354929586204) (lf 125905424130211) (lf 125905424130211)) (node (lf 97926681079912863791333380) (lf 116560312827956) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876069) (lf 1044959918455324698) (lf 1876069) (lf 1876069)) (node (lf 3211559) (lf 7231916400593078714404) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 286739) (lf 3408183) (lf 1153024869840420902) (lf 286739)) (node (lf 8486285992611741450374) (lf 963865983540641820) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98531217821735768226848774) (lf 12482723894) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 108203214782563297027211302) (lf 1022424878693253158) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1812045835) (lf 3457381) (lf 1153035866433257532) (lf 1812045835)) (node (lf 131404458762415) (lf 1144040757645852700) (lf 131404458762415) (lf 131404458762415)) (node (lf 8117504253868195217548) (lf 8412724216084984234060) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16980484301) (lf 124809335324742) (lf 16980484301) (lf 16980484301))) (node (node (lf 10403094675) (lf 229381) (lf 10403094675) (lf 10403094675)) (node (lf 31339772796967) (lf 139648580960346) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311307530389) (lf 139652339056726) (lf 119311307530389) (lf 119311307530389)) (node (lf 8523800679) (lf 1153049057351761932) (lf 8523800679) (lf 8523800679))) (node (node (lf 102265185853578) (lf 113258758275150) (lf 102265185853578) (lf 102265185853578)) (node (lf 12685099188) (lf 98967723868206) (lf 12685099188) (lf 12685099188)) (node (lf 139103053717709) (lf 124809334865934) (lf 139103053717709) (lf 139103053717709)) (node (lf 3211529) (lf 6936669408524805292054) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597587) (lf 3522881) (lf 7305757426680649449520) (lf 1597587)) (node (lf 11879653543) (lf 116553870131228) (lf 11879653543) (lf 11879653543)) (node (lf 7047028805) (lf 1135024762163740726) (lf 7047028805) (lf 7047028805)) (node (lf 62129454227497) (lf 936845486160740400) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 24740957921293) (lf 3506545) (lf 140752253911108) (lf 24740957921293)) (node (lf 7583703081) (lf 139648580960300) (lf 7583703081) (lf 7583703081)) (node (lf 13893197967) (lf 963883575995449422) (lf 13893197967) (lf 13893197967)) (node (lf 17114718383) (lf 6493893502061884063756) (lf 17114718383) (lf 17114718383))) (node (node (lf 117110136283283) (lf 10604306544) (lf 117110136283283) (lf 117110136283283)) (node (lf 101716906541208) (lf 954858784151683116) (lf 101716906541208) (lf 101716906541208)) (node (lf 9003002017000365523092) (lf 126459138850916) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2072701) (lf 990893082621181966) (lf 2072701) (lf 2072701))) (node (node (lf 10671579279) (lf 15033491552) (lf 10671579279) (lf 10671579279)) (node (lf 140200551866527) (lf 9298122879135705120814) (lf 140200551866527) (lf 140200551866527)) (node (lf 139653010866382) (lf 1022435872601735188) (lf 139653010866382) (lf 139653010866382)) (node (lf 3178773) (lf 7674701301061115166742) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1171591) (lf 3440973) (lf 990906279042613296) (lf 1171591)) (node (lf 11745452171) (lf 1144016568389681180) (lf 11745452171) (lf 11745452171)) (node (lf 5302231115) (lf 963872582355566650) (lf 5302231115) (lf 5302231115)) (node (lf 909355) (lf 124809335210040) (lf 909355) (lf 909355))) (node (node (lf 96217938927759) (lf 3506557) (lf 96217938927759) (lf 96217938927759)) (node (lf 12148170915) (lf 1294390) (lf 12148170915) (lf 12148170915)) (node (lf 101553901350691461298454544) (lf 1144027563506401358) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 811091) (lf 6493947545257412608012) (lf 811091) (lf 811091))) (node (node (lf 7895918115861830975622) (lf 927837189676056622) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 103916399648923) (lf 12482723884) (lf 103916399648923) (lf 103916399648923)) (node (lf 14430134423) (lf 127558583541864) (lf 14430134423) (lf 14430134423)) (node (lf 9445872513899808129212) (lf 990876590349172756) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 11476967587) (lf 138547391594608) (lf 11476967587) (lf 11476967587)) (node (lf 97322144410151951708749891) (lf 7600977391653600460852) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 141302345474257) (lf 140754333909014) (lf 141302345474257) (lf 141302345474257)) (node (lf 3375389) (lf 1153029267081691162) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1253511) (lf 3277145) (lf 8560145035292481929272) (lf 1253511)) (node (lf 1433647) (lf 14227767324) (lf 1433647) (lf 1433647)) (node (lf 42336231399437) (lf 7896134317226884448332) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056395) (lf 140750105632828) (lf 2056395) (lf 2056395))) (node (node (lf 5435957261) (lf 112159112134684) (lf 5435957261) (lf 5435957261)) (node (lf 103915996995749) (lf 1144026466142371916) (lf 103915996995749) (lf 103915996995749)) (node (lf 14430150867) (lf 14227996756) (lf 14430150867) (lf 14430150867)) (node (lf 1728691) (lf 6936804511016068513804) (lf 1728691) (lf 1728691))) (node (node (lf 12416393367) (lf 9060614198) (lf 12416393367) (lf 12416393367)) (node (lf 33539064504349) (lf 1144030862041055276) (lf 33539064504349) (lf 33539064504349)) (node (lf 119311441764505) (lf 124809334849548) (lf 119311441764505) (lf 119311441764505)) (node (lf 141304359002337) (lf 6936804515414115024916) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 8412526037914533249156) (lf 138549069316124) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 125907840311491) (lf 117659824472116) (lf 125907840311491) (lf 125907840311491)) (node (lf 107598678076773038304280612) (lf 1022418281489170468) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3326247) (lf 1153018272636338212) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1138821) (lf 3277113) (lf 8560226090190170095654) (lf 1138821)) (node (lf 1384489) (lf 11677319196) (lf 1384489) (lf 1384489)) (node (lf 127008023109831) (lf 13690830902) (lf 127008023109831) (lf 127008023109831)) (node (lf 128108608413863) (lf 1022435873809694758) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 9597722763) (lf 3260777) (lf 7969930293024530235454) (lf 9597722763)) (node (lf 7010555477762724118670) (lf 16912449564) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8707854109071898083468) (lf 1026932872743518284) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584211023) (lf 124809335406672) (lf 7584211023) (lf 7584211023))) (node (node (lf 12013723795) (lf 138546786828293) (lf 12013723795) (lf 12013723795)) (node (lf 31339772698647) (lf 1035953269224816740) (lf 31339772698647) (lf 31339772698647)) (node (lf 134705007239381) (lf 15301640282) (lf 134705007239381) (lf 134705007239381)) (node (lf 7986798647) (lf 1153006176531857422) (lf 7986798647) (lf 7986798647))) (node (node (lf 1946378253) (lf 14228168788) (lf 1946378253) (lf 1946378253)) (node (lf 1564735) (lf 102266258800686) (lf 1564735) (lf 1564735)) (node (lf 138553297895628) (lf 1022399588717477908) (lf 138553297895628) (lf 138553297895628)) (node (lf 3326217) (lf 6494001593950499291158) (lf 3326217) (lf 3326217)))) (node (node (node (lf 172037) (lf 3195205) (lf 8560136023695180660784) (lf 172037)) (node (lf 12416524453) (lf 126450682740764) (lf 12416524453) (lf 12416524453)) (node (lf 13490512069) (lf 15301640246) (lf 13490512069) (lf 13490512069)) (node (lf 128108541542600) (lf 1044959919931719728) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 81000834017446539126980612) (lf 3473779) (lf 140752253927494) (lf 81000834017446539126980612)) (node (lf 97318457376912) (lf 95668115734574) (lf 97318457376912) (lf 97318457376912)) (node (lf 8781587041621250719886) (lf 9298122896727891165262) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 62129454063665) (lf 6051198665889813790732) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7822230218758660702340) (lf 138549069406332) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12416516248) (lf 837768490630152236) (lf 12416516248) (lf 12416516248)) (node (lf 12618104419557713788998) (lf 138553766936676) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1711436586065690684) (lf 1153029266276384782) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 12819095703) (lf 15301640197) (lf 12819095703) (lf 12819095703)) (node (lf 139650796044446) (lf 123156980039726) (lf 139650796044446) (lf 139650796044446)) (node (lf 139652339712158) (lf 1022401787874983958) (lf 139652339712158) (lf 139652339712158)) (node (lf 3293461) (lf 990906277297782806) (lf 3293461) (lf 3293461)))) (node (node (node (lf 139271) (lf 3457359) (lf 1153040263674527792) (lf 139271)) (node (lf 24741897609229) (lf 1026932871938015260) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107553867) (lf 102262098313274) (lf 6107553867) (lf 6107553867)) (node (lf 109412288176133264657432618) (lf 1022421581634715708) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 6420178585566483398790) (lf 3408255) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1482805) (lf 954865386187817018) (lf 1482805) (lf 1482805)) (node (lf 123709085573265) (lf 963886874530332756) (lf 123709085573265) (lf 123709085573265)) (node (lf 2023669) (lf 990876589812301836) (lf 2023669) (lf 2023669))) (node (node (lf 1253401) (lf 95666572230702) (lf 1253401) (lf 1253401)) (node (lf 102816351084699) (lf 13690830892) (lf 102816351084699) (lf 102816351084699)) (node (lf 135804116066455) (lf 1022401787203895308) (lf 135804116066455) (lf 135804116066455)) (node (lf 14093884496544902529086) (lf 990882087907393556) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 8338730055520019054755) (lf 98966650126364) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13624729795) (lf 7896134304032744914996) (lf 13624729795) (lf 13624729795)) (node (lf 827491) (lf 1022418280818081818) (lf 827491) (lf 827491)) (node (lf 3277089) (lf 1153035864151556122) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1253509) (lf 3391835) (lf 990906279579484216) (lf 1253509)) (node (lf 26941189316623) (lf 1135024762163740700) (lf 26941189316623) (lf 26941189316623)) (node (lf 12249124496039062568972) (lf 113263388508236) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7584194661) (lf 1022424880303865918) (lf 7584194661) (lf 7584194661))) (node (node (lf 9731956877) (lf 116553869918215) (lf 9731956877) (lf 9731956877)) (node (lf 103916265447573) (lf 13825720398) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430134419) (lf 117655261102166) (lf 14430134419) (lf 14430134419)) (node (lf 8389566549) (lf 1153022669072302092) (lf 8389566549) (lf 8389566549))) (node (node (lf 14564139161) (lf 927843786745823290) (lf 14564139161) (lf 14564139161)) (node (lf 68723570860061) (lf 7516930092) (lf 68723570860061) (lf 68723570860061)) (node (lf 8265118743802991411352) (lf 1022399588314824718) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 141304291885280) (lf 990895282047123476) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 30239724216359) (lf 102258474057756) (lf 30239724216359) (lf 30239724216359)) (node (lf 7822338331541218279556) (lf 98963563429940) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 134705812644005) (lf 1022425978070679588) (lf 134705812644005) (lf 134705812644005)) (node (lf 3457325) (lf 1153024869706203172) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 548869) (lf 3522863) (lf 6789194543922755797030) (lf 548869)) (node (lf 88859811084653856798556166) (lf 126450682658844) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1630279) (lf 9371972909123995729972) (lf 1630279) (lf 1630279)) (node (lf 9003074085041039229092) (lf 124809335046180) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1646737) (lf 3318163) (lf 1153049060304551992) (lf 1646737)) (node (lf 91277957943850287122169870) (lf 1026943867054456860) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912724033677) (lf 963882476483821644) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315693645) (lf 1022435875822960708) (lf 7315693645) (lf 7315693645))) (node (node (lf 14027202705) (lf 125351036682247) (lf 14027202705) (lf 14027202705)) (node (lf 134702322458773) (lf 14228373588) (lf 134702322458773) (lf 134702322458773)) (node (lf 48933972254741) (lf 125358687682646) (lf 48933972254741) (lf 48933972254741)) (node (lf 16980549861) (lf 1153025967607234572) (lf 16980549861) (lf 16980549861))) (node (node (lf 10404224881745549475850) (lf 963882479369502796) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 8389107757) (lf 1144039658134208556) (lf 8389107757) (lf 8389107757)) (node (lf 1558312547387064394) (lf 1022418280012775438) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3260675) (lf 1153030366190682132) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1204359) (lf 3473723) (lf 7231952435987167510576) (lf 1204359)) (node (lf 3288670245) (lf 1026919677798285340) (lf 3288670245) (lf 3288670245)) (node (lf 1646665) (lf 13825065014) (lf 1646665) (lf 1646665)) (node (lf 9076870067985174806694) (lf 846773493613166640) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 11476787339) (lf 3457387) (lf 1153040264614051902) (lf 11476787339)) (node (lf 8781505959233624260750) (lf 10603642924) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12322920481182758551566) (lf 1144026463994773580) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 8523735119) (lf 124809335472216) (lf 8523735119) (lf 8523735119))) (node (node (lf 1220629) (lf 102265185689658) (lf 1220629) (lf 1220629)) (node (lf 1515577) (lf 139648580960368) (lf 1515577) (lf 1515577)) (node (lf 121510330671253) (lf 17046683738) (lf 121510330671253) (lf 121510330671253)) (node (lf 1024123) (lf 1153012773601722382) (lf 1024123) (lf 1024123))) (node (node (lf 4093878293) (lf 14362386518) (lf 4093878293) (lf 4093878293)) (node (lf 8523341879) (lf 7896134300734210031662) (lf 8523341879) (lf 8523341879)) (node (lf 17114603727) (lf 1022418280415428628) (lf 17114603727) (lf 17114603727)) (node (lf 3326221) (lf 7231916392896497319958) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1351813) (lf 3162439) (lf 8560145030894435418160) (lf 1351813)) (node (lf 1400875) (lf 918836583665713180) (lf 1400875) (lf 1400875)) (node (lf 14564270277) (lf 8265060181606887161914) (lf 14564270277) (lf 14564270277)) (node (lf 128108407095464) (lf 846777891659677752) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 112159850864772) (lf 3187075) (lf 140752254074968) (lf 112159850864772)) (node (lf 3691421747) (lf 1026919681690992692) (lf 3691421747) (lf 3691421747)) (node (lf 62128917192783) (lf 8412724217184495861838) (lf 62128917192783) (lf 62128917192783)) (node (lf 974965) (lf 7305577262904345001996) (lf 974965) (lf 974965))) (node (node (lf 10256632912558071889926) (lf 98964972404780) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 94905178124558541550600218) (lf 102258474139692) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 119311441748119) (lf 9372081023002843512934) (lf 119311441748119) (lf 119311441748119)) (node (lf 141304224653501) (lf 1153049057485979662) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 794653) (lf 126452897808486) (lf 794653) (lf 794653)) (node (lf 4094107697) (lf 138550143057966) (lf 4094107697) (lf 4094107697)) (node (lf 15101305041) (lf 1022424877619511318) (lf 15101305041) (lf 15101305041)) (node (lf 3277079) (lf 990888685379911706) (lf 3277079) (lf 3277079)))) (node (node (node (lf 335889) (lf 3473749) (lf 7231970454783723536440) (lf 335889)) (node (lf 59926403915789) (lf 113255738097692) (lf 59926403915789) (lf 59926403915789)) (node (lf 13758980291) (lf 126456320278586) (lf 13758980291) (lf 13758980291)) (node (lf 1941675) (lf 1022431477239513148) (lf 1941675) (lf 1941675))) (node (node (lf 1187857) (lf 10604306437) (lf 1187857) (lf 1187857)) (node (lf 33538661720085) (lf 1144016570537721914) (lf 33538661720085) (lf 33538661720085)) (node (lf 1008921229322158224) (lf 14227816532) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2023635) (lf 6789194529629104635916) (lf 2023635) (lf 2023635))) (node (node (lf 204821) (lf 98964972896308) (lf 204821) (lf 204821)) (node (lf 9224227823600260169882) (lf 113257214492716) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332287332425) (lf 1022418279878557708) (lf 53332287332425) (lf 53332287332425)) (node (lf 141304358953151) (lf 7010555462912068419604) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 88253503491431971867082756) (lf 117658348077084) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 55530505183301) (lf 9298086853637220974644) (lf 55530505183301) (lf 55530505183301)) (node (lf 1892579) (lf 1022431474957811738) (lf 1892579) (lf 1892579)) (node (lf 3260709) (lf 7674593222366639472676) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 155659) (lf 3424565) (lf 7674674288259443916838) (lf 155659)) (node (lf 127005338443943) (lf 139646432804892) (lf 127005338443943) (lf 127005338443943)) (node (lf 98530627489893313900199942) (lf 138550545711156) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892455) (lf 1022418281623388198) (lf 1892455) (lf 1892455))) (node (node (lf 7379454317793767374980) (lf 3514795) (lf 1153025970828460092) (lf 7379454317793767374980)) (node (lf 97318524477583) (lf 15301640220) (lf 97318524477583) (lf 97318524477583)) (node (lf 121509793800333) (lf 112157702963276) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315497005) (lf 140754334285892) (lf 7315497005) (lf 7315497005))) (node (node (lf 1812111379) (lf 7516422149) (lf 1812111379) (lf 1812111379)) (node (lf 9002839869819446395028) (lf 125354929586266) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12544308434414017740820) (lf 1135024762163953750) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16443547829) (lf 1153035863212032012) (lf 16443547829) (lf 16443547829))) (node (node (lf 837756402512576650) (lf 1135019265209892940) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 68723570810909) (lf 16912449580) (lf 68723570810909) (lf 68723570810909)) (node (lf 123709890928845) (lf 936826794463068174) (lf 123709890928845) (lf 123709890928845)) (node (lf 3547567) (lf 140752253517844) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335435) (lf 3375425) (lf 1153022671488221232) (lf 1335435)) (node (lf 7046832169) (lf 102258474139676) (lf 7046832169) (lf 7046832169)) (node (lf 7047028807) (lf 14227767350) (lf 7047028807) (lf 7047028807)) (node (lf 62129454243913) (lf 1022421580829409328) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 7453250302387237781643) (lf 3408241) (lf 1153030369411907652) (lf 7453250302387237781643)) (node (lf 7583703087) (lf 10603937836) (lf 7583703087) (lf 7583703087)) (node (lf 14027448463) (lf 116562057658446) (lf 14027448463) (lf 14027448463)) (node (lf 16040911055) (lf 17181728988) (lf 16040911055) (lf 16040911055))) (node (node (lf 83418980732527781374738436) (lf 123155906297863) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3825655833) (lf 810743593928343596) (lf 3825655833) (lf 3825655833)) (node (lf 8117540287063797563540) (lf 15033303136) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2072827) (lf 1153018271159943182) (lf 2072827) (lf 2072827))) (node (node (lf 105014032031895) (lf 15033171973) (lf 105014032031895) (lf 105014032031895)) (node (lf 69823216672815) (lf 9298086850338686091310) (lf 69823216672815) (lf 69823216672815)) (node (lf 14430101663) (lf 1130511268542185492) (lf 14430101663) (lf 14430101663)) (node (lf 3260687) (lf 990893083158052886) (lf 3260687) (lf 3260687)))) (node (node (node (lf 188423) (lf 3293511) (lf 1153029268558086192) (lf 188423)) (node (lf 3959775267) (lf 102262098051100) (lf 3959775267) (lf 3959775267)) (node (lf 15638143177) (lf 113262180548666) (lf 15638143177) (lf 15638143177)) (node (lf 892971) (lf 1022425979412856888) (lf 892971) (lf 892971))) (node (node (lf 81605370723237347941498886) (lf 3416479) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 3959840803) (lf 112160789856310) (lf 3959840803) (lf 3959840803)) (node (lf 62128917192721) (lf 126457662455886) (lf 62128917192721) (lf 62128917192721)) (node (lf 974947) (lf 1153002877862707212) (lf 974947) (lf 974947))) (node (node (lf 87421443301523) (lf 139646903238700) (lf 87421443301523) (lf 87421443301523)) (node (lf 105016045559979) (lf 442412) (lf 105016045559979) (lf 105016045559979)) (node (lf 135804250415303) (lf 139654889193596) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445872513900345131228) (lf 6789095454835348815892) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 2617548835) (lf 1135033558861054054) (lf 2617548835) (lf 2617548835)) (node (lf 1441185969646010416) (lf 1144013269854765108) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 17248821457) (lf 124809334931478) (lf 17248821457) (lf 17248821457)) (node (lf 3195163) (lf 990895282449776666) (lf 3195163) (lf 3195163)))) (node (node (node (lf 598057) (lf 3178841) (lf 1153024871048380472) (lf 598057)) (node (lf 90673421238059478307651596) (lf 1026937269984591900) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 927853687049044106) (lf 139650460008506) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1958059) (lf 124809335242812) (lf 1958059) (lf 1958059))) (node (node (lf 5435957263) (lf 1089543) (lf 5435957263) (lf 5435957263)) (node (lf 103916265447603) (lf 1008918477321011276) (lf 103916265447603) (lf 103916265447603)) (node (lf 6107603027) (lf 9371972926716181774420) (lf 6107603027) (lf 6107603027)) (node (lf 2056371) (lf 7969786150348663422988) (lf 2056371) (lf 2056371))) (node (node (lf 729113) (lf 1144013270325116980) (lf 729113) (lf 729113)) (node (lf 4094124061) (lf 116554273030188) (lf 4094124061) (lf 4094124061)) (node (lf 12691792317210304249880) (lf 1022425976460066828) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 17114783935) (lf 990888684977258516) (lf 17114783935) (lf 17114783935))) (node (node (lf 125906229436579) (lf 126454441230364) (lf 125906229436579) (lf 125906229436579)) (node (lf 97926681115941660810297348) (lf 9371900851529957670964) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 64328477483045) (lf 140752723329050) (lf 64328477483045) (lf 64328477483045)) (node (lf 3227943) (lf 7674638258362913259556) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 548883) (lf 3473719) (lf 7674701309857208188966) (lf 548883)) (node (lf 1035920284480454790) (lf 95663551791132) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 127008023060679) (lf 1135009369000722486) (lf 127008023060679) (lf 127008023060679)) (node (lf 131407277777063) (lf 1022425978204897318) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 5033271307) (lf 3408231) (lf 1153040264479834172) (lf 5033271307)) (node (lf 131403519221903) (lf 917532) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707800064226900869260) (lf 1008918474234003532) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 138554371768524) (lf 1044959921408114758) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 12013707411) (lf 1089564) (lf 12013707411) (lf 12013707411)) (node (lf 31339772796951) (lf 15033679968) (lf 31339772796951) (lf 31339772796951)) (node (lf 121510330785941) (lf 9372081014206750490710) (lf 121510330785941) (lf 121510330785941)) (node (lf 8523800663) (lf 7674512145478718750734) (lf 8523800663) (lf 8523800663))) (node (node (lf 102264984453258) (lf 13825515598) (lf 102264984453258) (lf 102264984453258)) (node (lf 138551150198964) (lf 9371756733043346669614) (lf 138551150198964) (lf 138551150198964)) (node (lf 123160135106764) (lf 1044959917650018318) (lf 123160135106764) (lf 123160135106764)) (node (lf 3227913) (lf 990876590483390486) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597603) (lf 3547567) (lf 7674692308155511570480) (lf 1597603)) (node (lf 12416524455) (lf 117653515976732) (lf 12416524455) (lf 12416524455)) (node (lf 5973352521) (lf 1144031961552699446) (lf 5973352521) (lf 5973352521)) (node (lf 13282128667113555558440) (lf 1022431476434206768) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 42334217805837) (lf 3359091) (lf 1153049061109858372) (lf 42334217805837)) (node (lf 91882494582086001678942224) (lf 95668115259438) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 16040714439) (lf 8265105228598277226574) (lf 16040714439) (lf 16040714439)) (node (lf 16040714415) (lf 7674485122781442850828) (lf 16040714415) (lf 16040714415))) (node (node (lf 117110136316053) (lf 1294469) (lf 117110136316053) (lf 117110136316053)) (node (lf 12416614568) (lf 95663551791148) (lf 12416614568) (lf 12416614568)) (node (lf 9003002018649834291348) (lf 9371981942711529554020) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1711436586065756268) (lf 1153022669206519822) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 12819095707) (lf 1035953267681312868) (lf 12819095707) (lf 12819095707)) (node (lf 140200551768223) (lf 95665028546606) (lf 140200551768223) (lf 140200551768223)) (node (lf 123159665295518) (lf 124809334915092) (lf 123159665295518) (lf 123159665295518)) (node (lf 3195157) (lf 1153025968278323222) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1237127) (lf 3457357) (lf 8560226095687728234544) (lf 1237127)) (node (lf 12550758563) (lf 927853678659469340) (lf 12550758563) (lf 12550758563)) (node (lf 5167996995) (lf 117660227125306) (lf 5167996995) (lf 5167996995)) (node (lf 811083) (lf 1044959920468590648) (lf 811083) (lf 811083))) (node (node (lf 96217938911371) (lf 3539325) (lf 96217938911371) (lf 96217938911371)) (node (lf 12148170899) (lf 138549069316150) (lf 12148170899) (lf 12148170899)) (node (lf 101553901350691461164236816) (lf 138552290541646) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 811059) (lf 6789095450437302304780) (lf 811059) (lf 811059))) (node (node (lf 963853893275631750) (lf 927837189810274350) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 103916399583387) (lf 1144016568389681196) (lf 103916399583387) (lf 103916399583387)) (node (lf 118211661586583) (lf 1022395190134030348) (lf 118211661586583) (lf 118211661586583)) (node (lf 9335178535360133824700) (lf 8559982885914686996500) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12013838499) (lf 16912523388) (lf 12013838499) (lf 12013838499)) (node (lf 13356277955) (lf 7896125296833490157620) (lf 13356277955) (lf 13356277955)) (node (lf 141302345441489) (lf 1022407285701640218) (lf 141302345441489) (lf 141302345441489)) (node (lf 3178785) (lf 990900780007997466) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1384583) (lf 3293529) (lf 1153025970560024632) (lf 1384583)) (node (lf 26941189349415) (lf 1144030862041055260) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535388872717) (lf 927853679464792140) (lf 44535388872717) (lf 44535388872717)) (node (lf 1663147) (lf 140752723607612) (lf 1663147) (lf 1663147))) (node (node (lf 401425) (lf 112155286536199) (lf 401425) (lf 401425)) (node (lf 103915996995733) (lf 954876381304094798) (lf 103915996995733) (lf 103915996995733)) (node (lf 14295916739) (lf 1144030862041284692) (lf 14295916739) (lf 14295916739)) (node (lf 9224480056518695862450) (lf 7010591487311040937996) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14563877015) (lf 1089590) (lf 14563877015) (lf 14563877015)) (node (lf 68723570860085) (lf 117653784674348) (lf 68723570860085) (lf 68723570860085)) (node (lf 123709622509721) (lf 1044959917515800588) (lf 123709622509721) (lf 123709622509721)) (node (lf 141304291885280) (lf 7010591491709087449108) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 1026919682161262724) (lf 139648580960284) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 125908377182403) (lf 9298122882434240004148) (lf 125908377182403) (lf 125908377182403)) (node (lf 107598678076771388835266596) (lf 846766896543399972) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3375405) (lf 6936804524210208047140) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1204357) (lf 3309881) (lf 1153035864956862502) (lf 1204357)) (node (lf 2751782949) (lf 98959670804508) (lf 2751782949) (lf 2751782949)) (node (lf 7896134315035445444742) (lf 1144026463994478646) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 135805189808295) (lf 124809335062566) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 10403029131) (lf 3309929) (lf 990906279982137406) (lf 10403029131)) (node (lf 8781505959783715651750) (lf 17046683676) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1695823) (lf 125358016593996) (lf 1695823) (lf 1695823)) (node (lf 7584210991) (lf 1044959922079203408) (lf 7584210991) (lf 7584210991))) (node (node (lf 14161207443) (lf 138546786828295) (lf 14161207443) (lf 14161207443)) (node (lf 65424767508519) (lf 15302115428) (lf 65424767508519) (lf 65424767508519)) (node (lf 121510599237781) (lf 1144039658134208602) (lf 121510599237781) (lf 121510599237781)) (node (lf 7986667575) (lf 7674584203072756809742) (lf 7986667575) (lf 7986667575))) (node (node (lf 4093878299) (lf 14227767303) (lf 4093878299) (lf 4093878299)) (node (lf 4228341815) (lf 9371783754641110941742) (lf 4228341815) (lf 4228341815)) (node (lf 1135030266232471756) (lf 1022401787740766228) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3178765) (lf 7305658333195195957270) (lf 3178765) (lf 3178765)))) (node (node (node (lf 303109) (lf 3227973) (lf 1153024870511509552) (lf 303109)) (node (lf 15637749925) (lf 7516635164) (lf 15637749925) (lf 15637749925)) (node (lf 14027399367) (lf 917558) (lf 14027399367) (lf 14027399367)) (node (lf 128108541542568) (lf 140749300326448) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 81000834017453136398098436) (lf 3506547) (lf 1153049061244076102) (lf 81000834017453136398098436)) (node (lf 11879694480) (lf 1144009973467955246) (lf 11879694480) (lf 11879694480)) (node (lf 1712209) (lf 9371909873022863589454) (lf 1712209) (lf 1712209)) (node (lf 13577312605488510992464) (lf 6493920523659648335884) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 954862087049461892) (lf 139648581017726) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 101716906541208) (lf 918833285130780716) (lf 101716906541208) (lf 101716906541208)) (node (lf 12618104419557713788950) (lf 139653278580836) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 14020088513050675347516) (lf 1153030365788028942) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12819095695) (lf 15301910628) (lf 12819095695) (lf 12819095695)) (node (lf 139650795946142) (lf 125356003328046) (lf 139650795946142) (lf 139650795946142)) (node (lf 1843297) (lf 1022407285433204758) (lf 1843297) (lf 1843297)) (node (lf 3326229) (lf 1153035863883120662) (lf 3326229) (lf 3326229)))) (node (node (node (lf 204807) (lf 3178833) (lf 1044956071641022512) (lf 204807)) (node (lf 33538393350181) (lf 112157702848540) (lf 33538393350181) (lf 33538393350181)) (node (lf 5302214667) (lf 12482986042) (lf 5302214667) (lf 5302214667)) (node (lf 1958125) (lf 882808887701962812) (lf 1958125) (lf 1958125))) (node (node (lf 7600770206283894702214) (lf 3441023) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 29140480991253) (lf 102265185321018) (lf 29140480991253) (lf 29140480991253)) (node (lf 1008921229322191048) (lf 117661971955796) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2007267) (lf 8559982881516640485388) (lf 2007267) (lf 2007267))) (node (node (lf 1677910037) (lf 11678031918) (lf 1677910037) (lf 1677910037)) (node (lf 9224227824150620029098) (lf 1144026463994478636) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9076770979996205891734) (lf 1022407284762116108) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1720444884832141374) (lf 1153011674492731412) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 1351717) (lf 10603642908) (lf 1351717) (lf 1351717)) (node (lf 14161600707) (lf 927840485325258804) (lf 14161600707) (lf 14161600707)) (node (lf 843875) (lf 846761398985261082) (lf 843875) (lf 843875)) (node (lf 3326241) (lf 990910675612794906) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1384581) (lf 3440987) (lf 1153035866164822072) (lf 1384581)) (node (lf 34637904994319) (lf 7516930076) (lf 34637904994319) (lf 34637904994319)) (node (lf 121510062301387) (lf 9298086866831360507980) (lf 121510062301387) (lf 121510062301387)) (node (lf 8389533805) (lf 124809335259198) (lf 8389533805) (lf 8389533805))) (node (node (lf 11879456911) (lf 117656804573212) (lf 11879456911) (lf 11879456911)) (node (lf 101716973625493) (lf 963886879093735508) (lf 101716973625493) (lf 101716973625493)) (node (lf 963886882651390098) (lf 14362034262) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 8389566517) (lf 990895281510252556) (lf 8389566517) (lf 8389566517))) (node (node (lf 1269787) (lf 102263507779642) (lf 1269787) (lf 1269787)) (node (lf 4094074925) (lf 737324) (lf 4094074925) (lf 4094074925)) (node (lf 1008925627905638552) (lf 1022401787338113038) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 17249059040) (lf 1153024868632461332) (lf 17249059040) (lf 17249059040))) (node (node (lf 30239724199971) (lf 112155286667292) (lf 30239724199971) (lf 30239724199971)) (node (lf 8412634141899923931268) (lf 12080332852) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 128108474179749) (lf 936838889090973732) (lf 128108474179749) (lf 128108474179749)) (node (lf 3506477) (lf 7674701308757696561188) (lf 3506477) (lf 3506477)))))) (node (node (node (node (node (lf 90119) (lf 3309873) (lf 6936768496512700645414) (lf 90119)) (node (lf 88859811120682653817520134) (lf 7516553244) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 47834058006599) (lf 9371981916323250487348) (lf 47834058006599) (lf 47834058006599)) (node (lf 8707908163813707907236) (lf 1044959919126413348) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 1384601) (lf 3375457) (lf 7674701321951836094524) (lf 1384601)) (node (lf 105015240155307) (lf 123152819290140) (lf 105015240155307) (lf 105015240155307)) (node (lf 130306960662733) (lf 117661435084876) (lf 130306960662733) (lf 130306960662733)) (node (lf 7315693613) (lf 124809335308356) (lf 7315693613) (lf 7315693613))) (node (node (lf 936845489248256140) (lf 125353386082332) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 6936804533563976614036) (lf 1144030864188883028) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 64327403610133) (lf 9371972927815693402198) (lf 64327403610133) (lf 64327403610133)) (node (lf 16980549845) (lf 1153029266142167052) (lf 16980549845) (lf 16980549845))) (node (node (lf 10404368996933625331722) (lf 112159112249420) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 8389107741) (lf 1144040757645852716) (lf 8389107741) (lf 8389107741)) (node (lf 1558312547387064346) (lf 846754801915494414) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 3416479) (lf 990906277163565076) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1335431) (lf 3506491) (lf 7674674293757002055728) (lf 1335431)) (node (lf 3825541157) (lf 98963563118620) (lf 3825541157) (lf 3825541157)) (node (lf 4899528773) (lf 1135020364117164086) (lf 4899528773) (lf 4899528773)) (node (lf 1908841) (lf 1022420481317765168) (lf 1908841) (lf 1908841))) (node (node (lf 13624270987) (lf 3539307) (lf 1044956072580546622) (lf 13624270987)) (node (lf 1450033) (lf 102265185058860) (lf 1450033) (lf 1450033)) (node (lf 14027448523) (lf 139651667968076) (lf 14027448523) (lf 14027448523)) (node (lf 8523735087) (lf 1044959922616074328) (lf 8523735087) (lf 8523735087))) (node (node (lf 46731190542357) (lf 113260301967438) (lf 46731190542357) (lf 46731190542357)) (node (lf 3825655861) (lf 16912728188) (lf 3825655861) (lf 3825655861)) (node (lf 134705007206549) (lf 1144052852273938522) (lf 134705007206549) (lf 134705007206549)) (node (lf 1040507) (lf 6936768483318561112078) (lf 1040507) (lf 1040507))) (node (node (lf 4093878285) (lf 14362001415) (lf 4093878285) (lf 4093878285)) (node (lf 8523341871) (lf 927837186790375470) (lf 8523341871) (lf 8523341871)) (node (lf 15101190303) (lf 846758100450377748) (lf 15101190303) (lf 15101190303)) (node (lf 3162383) (lf 1153018271696814102) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1613957) (lf 3211591) (lf 1153025970023153712) (lf 1613957)) (node (lf 3154485291) (lf 927843783054671900) (lf 3154485291) (lf 3154485291)) (node (lf 15638012101) (lf 112162668904506) (lf 15638012101) (lf 15638012101)) (node (lf 909421) (lf 1022420481854636088) (lf 909421) (lf 909421))) (node (node (lf 1171471) (lf 3219847) (lf 140753059414120) (lf 1171471)) (node (lf 3959857203) (lf 98966650617908) (lf 3959857203) (lf 3959857203)) (node (lf 62127843418185) (lf 123159127523406) (lf 62127843418185) (lf 62127843418185)) (node (lf 958563) (lf 7674512144379207122956) (lf 958563) (lf 958563))) (node (node (lf 10256777027746147745798) (lf 113258623778860) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 94905178115550791936065562) (lf 112155286749228) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 14564384967) (lf 16912449648) (lf 14564384967) (lf 14564384967)) (node (lf 141304224522429) (lf 6789077440436839301140) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 794649) (lf 15435874309) (lf 794649) (lf 794649)) (node (lf 499769) (lf 139649654702126) (lf 499769) (lf 499769)) (node (lf 17248821469) (lf 1022425977131155478) (lf 17248821469) (lf 17248821469)) (node (lf 3293463) (lf 1153018271965249562) (lf 3293463) (lf 3293463)))) (node (node (node (lf 598033) (lf 3490133) (lf 7674692312553558081592) (lf 598033)) (node (lf 90671650296583557193433100) (lf 1008919572671741980) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 13758980235) (lf 12483166266) (lf 13758980235) (lf 13758980235)) (node (lf 1958115) (lf 972880880249536572) (lf 1958115) (lf 1958115))) (node (node (lf 1140973581) (lf 113258757996549) (lf 1140973581) (lf 1140973581)) (node (lf 64324987297813) (lf 927853684028194892) (lf 64324987297813) (lf 64324987297813)) (node (lf 1008921229187940496) (lf 1144030862041104468) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2023603) (lf 6936768482219049484300) (lf 2023603) (lf 2023603))) (node (node (lf 3825410069) (lf 12080685108) (lf 3825410069) (lf 3825410069)) (node (lf 1548349) (lf 13825065004) (lf 1548349) (lf 1548349)) (node (lf 103971162662587912732344344) (lf 846753702403866636) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 17249067247) (lf 7231916391796985692180) (lf 17249067247) (lf 17249067247))) (node (node (lf 88255274378863047984037892) (lf 10603937820) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 55531042086981) (lf 9371873829932193398836) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859779) (lf 1022435873004388378) (lf 1859779) (lf 1859779)) (node (lf 3309861) (lf 6789194542823244169252) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 286731) (lf 3473717) (lf 8560118003799113007142) (lf 286731)) (node (lf 127005338427555) (lf 918829986595848220) (lf 127005338427555) (lf 127005338427555)) (node (lf 98531217785703672605851654) (lf 139650057355316) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273252903) (lf 846767996055027750) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1138699) (lf 3391845) (lf 1153029269363392572) (lf 1138699)) (node (lf 131403519221927) (lf 1144039658134208540) (lf 131403519221927) (lf 131403519221927)) (node (lf 130306960629901) (lf 13690945612) (lf 130306960629901) (lf 130306960629901)) (node (lf 16980484325) (lf 1022431477910601798) (lf 16980484325) (lf 16980484325))) (node (node (lf 1812127763) (lf 8926396444) (lf 1812127763) (lf 1812127763)) (node (lf 9002857884217955877012) (lf 10604118106) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 121510599237843) (lf 1144031961552912470) (lf 121510599237843) (lf 121510599237843)) (node (lf 16443416757) (lf 1044956069225103372) (lf 16443416757) (lf 16443416757))) (node (node (lf 86871821664394) (lf 963883579015348302) (lf 86871821664394) (lf 86871821664394)) (node (lf 68723570745373) (lf 17046683692) (lf 68723570745373) (lf 68723570745373)) (node (lf 139103322218709) (lf 1022431474152505358) (lf 139103322218709) (lf 139103322218709)) (node (lf 3383707) (lf 1153049057888632852) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597579) (lf 3408193) (lf 7010609521500759752752) (lf 1597579)) (node (lf 7046897705) (lf 112155286749212) (lf 7046897705) (lf 7046897705)) (node (lf 5436416069) (lf 117653784674358) (lf 5436416069) (lf 5436416069)) (node (lf 62129454243881) (lf 1022424879364341808) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1155085) (lf 3457393) (lf 8560226106682844512324) (lf 1155085)) (node (lf 3288703017) (lf 10604118060) (lf 3288703017) (lf 3288703017)) (node (lf 131405666967695) (lf 9298113889528636407886) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040911023) (lf 17181925596) (lf 16040911023) (lf 16040911023))) (node (node (lf 83418980840614172431630340) (lf 126454441500774) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3825639465) (lf 95661135872044) (lf 3825639465) (lf 3825639465)) (node (lf 9003002018649834406036) (lf 138553498501216) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2089211) (lf 6936804512115580141582) (lf 2089211) (lf 2089211))) (node (node (lf 10671579287) (lf 15033475168) (lf 10671579287) (lf 10671579287)) (node (lf 105015911243935) (lf 954858786031042606) (lf 105015911243935) (lf 105015911243935)) (node (lf 17114521759) (lf 1022425976996937748) (lf 17114521759) (lf 17114521759)) (node (lf 3293455) (lf 1153022669743390742) (lf 3293455) (lf 3293455)))) (node (node (node (lf 319495) (lf 3342663) (lf 990900781484392496) (lf 319495)) (node (lf 11745452195) (lf 12482723868) (lf 11745452195) (lf 11745452195)) (node (lf 8560262142083443769540) (lf 116560715481146) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 909411) (lf 1022431476971077688) (lf 909411) (lf 909411))) (node (node (lf 9961593105863934074886) (lf 3441021) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 3959840787) (lf 116558836432950) (lf 3959840787) (lf 3959840787)) (node (lf 101553310987325458780586000) (lf 13825343566) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974931) (lf 6493929530858903093260) (lf 974931) (lf 974931))) (node (node (lf 118207768879251) (lf 139647037456428) (lf 118207768879251) (lf 118207768879251)) (node (lf 105016045559963) (lf 138546787041324) (lf 105016045559963) (lf 105016045559963)) (node (lf 119311441649815) (lf 138001326563388) (lf 119311441649815) (lf 119311441649815)) (node (lf 9445872513900345131196) (lf 6936669407425293664276) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 87650737709102135901454371) (lf 1144040758115811430) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1597507) (lf 102266661453876) (lf 1597507) (lf 1597507)) (node (lf 123709890961617) (lf 1044959918186889238) (lf 123709890961617) (lf 123709890961617)) (node (lf 3244315) (lf 1153024869035114522) (lf 3244315) (lf 3244315)))) (node (node (node (lf 79791760605869320014184452) (lf 3211609) (lf 7674701319752812838968) (lf 79791760605869320014184452)) (node (lf 90673421238057828838834188) (lf 1035944469373550620) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1679437) (lf 9372080998813587701818) (lf 1679437) (lf 1679437)) (node (lf 1859787) (lf 1044938474623098940) (lf 1859787) (lf 1859787))) (node (node (lf 139277) (lf 2953019397) (lf 139277) (lf 139277)) (node (lf 101716973740197) (lf 112160790151244) (lf 101716973740197) (lf 101716973740197)) (node (lf 6107619411) (lf 126458065109076) (lf 6107619411) (lf 6107619411)) (node (lf 1859795) (lf 990888684440387596) (lf 1859795) (lf 1859795))) (node (node (lf 5973155865) (lf 113258623778870) (lf 5973155865) (lf 5973155865)) (node (lf 8389107771) (lf 116555749425196) (lf 8389107771) (lf 8389107771)) (node (lf 123709622509781) (lf 1022431474018287628) (lf 123709622509781) (lf 123709622509781)) (node (lf 17114718399) (lf 8560081965106489327636) (lf 17114718399) (lf 17114718399))) (node (node (lf 810740302977712260) (lf 10604118044) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 97926681115943860034904068) (lf 963869282344288308) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 57731139018789) (lf 1022408385884373028) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260711) (lf 990888686051000356) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 548899) (lf 3522871) (lf 1153025969352065062) (lf 548899)) (node (lf 1035923583082487942) (lf 1008901980485435420) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 118211393151171) (lf 1144016568389681206) (lf 118211393151171) (lf 118211393151171)) (node (lf 135805324288199) (lf 936839988602601510) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1812062219) (lf 3457383) (lf 140752253845564) (lf 1812062219)) (node (lf 96218744414351) (lf 138546787516444) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707854109071898132620) (lf 123158993305676) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584211047) (lf 140752723689542) (lf 7584211047) (lf 7584211047))) (node (node (lf 14161191059) (lf 229383) (lf 14161191059) (lf 14161191059)) (node (lf 34638441930791) (lf 1135030262003892320) (lf 34638441930791) (lf 34638441930791)) (node (lf 117112149942421) (lf 15033172058) (lf 117112149942421) (lf 117112149942421)) (node (lf 8523800631) (lf 1153002877996924942) (lf 8523800631) (lf 8523800631))) (node (node (lf 837756402512576650) (lf 1144027563506122757) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 16912982202) (lf 954858784151748654) (lf 16912982202) (lf 16912982202)) (node (lf 138553499295956) (lf 140752723230734) (lf 138553499295956) (lf 138553499295956)) (node (lf 3260681) (lf 1153006177068728342) (lf 3260681) (lf 3260681)))) (node (node (node (lf 7158066364012550996100) (lf 3424579) (lf 7969840213335401267248) (lf 7158066364012550996100)) (node (lf 15637749927) (lf 6040240156) (lf 15637749927) (lf 15637749927)) (node (lf 7047094345) (lf 737334) (lf 7047094345) (lf 7047094345)) (node (lf 13282160193960348811304) (lf 1022435874480783408) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 80999653353768227677749252) (lf 3391859) (lf 8560226107782356140102) (lf 80999653353768227677749252)) (node (lf 97318457376912) (lf 918829992099020846) (lf 97318457376912) (lf 97318457376912)) (node (lf 13893165199) (lf 963883577471844430) (lf 13893165199) (lf 13893165199)) (node (lf 62129856716849) (lf 1152999579327774732) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 810731505810817156) (lf 1294471) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12416614552) (lf 11677319212) (lf 12416614552) (lf 12416614552)) (node (lf 1761367) (lf 15301738596) (lf 1761367) (lf 1761367)) (node (lf 14020088513050675347516) (lf 1153024868229808142) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 105014031999119) (lf 125353251962980) (lf 105014031999119) (lf 105014031999119)) (node (lf 105015844126878) (lf 11677679662) (lf 105015844126878) (lf 105015844126878)) (node (lf 139653010866334) (lf 1044959918052671508) (lf 139653010866334) (lf 139653010866334)) (node (lf 3227925) (lf 1153029266813255702) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1368199) (lf 3490125) (lf 1153035865627951152) (lf 1368199)) (node (lf 12550758539) (lf 112156226453532) (lf 12550758539) (lf 12550758539)) (node (lf 6107537483) (lf 9298122885732774887482) (lf 6107537483) (lf 6107537483)) (node (lf 811051) (lf 140752723574840) (lf 811051) (lf 811051))) (node (node (lf 113811198697611) (lf 3359103) (lf 113811198697611) (lf 113811198697611)) (node (lf 12550824099) (lf 139648580960310) (lf 12550824099) (lf 12550824099)) (node (lf 123709085573325) (lf 139651802185806) (lf 123709085573325) (lf 123709085573325)) (node (lf 679987) (lf 6936669403027247153164) (lf 679987) (lf 679987))) (node (node (lf 963857191877664902) (lf 963865986829303854) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 105015911276699) (lf 927853678659469356) (lf 105015911276699) (lf 105015911276699)) (node (lf 14430036119) (lf 1022398488668962828) (lf 14430036119) (lf 14430036119)) (node (lf 2089087) (lf 1153006176934510612) (lf 2089087) (lf 2089087))) (node (node (lf 11476983971) (lf 17046741118) (lf 11476983971) (lf 11476983971)) (node (lf 13624713411) (lf 9371864822732938641460) (lf 13624713411) (lf 13624713411)) (node (lf 1153045214430691536) (lf 1022408385213284378) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3211553) (lf 1153030366593335322) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1646727) (lf 3342681) (lf 990899682509619256) (lf 1646727)) (node (lf 26941189349391) (lf 1026938369496236060) (lf 26941189349391) (lf 26941189349391)) (node (lf 12249124497688531386436) (lf 8412643151291691417676) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 9224444023323630321834) (lf 140750105829436) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 663569) (lf 113258623778844) (lf 663569) (lf 663569)) (node (lf 99517816152213) (lf 963883580558852174) (lf 99517816152213) (lf 99517816152213)) (node (lf 14295916691) (lf 138552693194836) (lf 14295916691) (lf 14295916691)) (node (lf 2007157) (lf 7231952416195958210572) (lf 2007157) (lf 2007157))) (node (node (lf 12416393365) (lf 138547391594550) (lf 12416393365) (lf 12416393365)) (node (lf 33539064438813) (lf 14362001452) (lf 33539064438813) (lf 33539064438813)) (node (lf 123709622493385) (lf 140752723214348) (lf 123709622493385) (lf 123709622493385)) (node (lf 17249059068) (lf 990893083023835156) (lf 17249059068) (lf 17249059068))) (node (node (lf 1026919682362613892) (lf 98959536521244) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 117111747322053) (lf 9371909858729212428340) (lf 117111747322053) (lf 117111747322053)) (node (lf 130307766132933) (lf 1022420480512458788) (lf 130307766132933) (lf 130307766132933)) (node (lf 3391789) (lf 7231952429390097743908) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1335429) (lf 3359035) (lf 140752253665318) (lf 1335429)) (node (lf 3288670247) (lf 837768490630152220) (lf 3288670247) (lf 3288670247)) (node (lf 8486430125394151096454) (lf 963883575726948406) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870068535266394310) (lf 1044959919260631078) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 11476770955) (lf 3342697) (lf 8560226103384309628990) (lf 11476770955)) (node (lf 8781442908838841073806) (lf 1144052852273938460) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 44535523106831) (lf 1035940071998275660) (lf 44535523106831) (lf 44535523106831)) (node (lf 8523735143) (lf 140751447810128) (lf 8523735143) (lf 8523735143))) (node (node (lf 12013756563) (lf 10604306476) (lf 12013756563) (lf 12013756563)) (node (lf 34638307581975) (lf 1144039660281905252) (lf 34638307581975) (lf 34638307581975)) (node (lf 134704738771141) (lf 15435874394) (lf 134704738771141) (lf 134704738771141)) (node (lf 17114783975) (lf 1153011674090078222) (lf 17114783975) (lf 17114783975))) (node (node (lf 15944730714125) (lf 1035945571099918422) (lf 15944730714125) (lf 15944730714125)) (node (lf 4228341807) (lf 7600977388355065577518) (lf 4228341807) (lf 4228341807)) (node (lf 15101255887) (lf 1022407285298987028) (lf 15101255887) (lf 15101255887)) (node (lf 3195149) (lf 7674593214670058078230) (lf 3195149) (lf 3195149)))) (node (node (node (lf 565253) (lf 3260741) (lf 7674701315354766327856) (lf 565253)) (node (lf 12416589993) (lf 442396) (lf 12416589993) (lf 12416589993)) (node (lf 14564270279) (lf 16912449590) (lf 14564270279) (lf 14564270279)) (node (lf 1049465172316979368) (lf 140752723509296) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 79174300680324) (lf 3539315) (lf 1153040265822011472) (lf 79174300680324)) (node (lf 97318457376912) (lf 918833290633904180) (lf 97318457376912) (lf 97318457376912)) (node (lf 53331750412365) (lf 113257214591054) (lf 53331750412365) (lf 53331750412365)) (node (lf 13577312605488510992432) (lf 6789068428839538032652) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 954862087250813060) (lf 139648581034110) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1531963) (lf 963869282075574316) (lf 1531963) (lf 1531963)) (node (lf 103367511405016791359471638) (lf 9372081021903331885156) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 141304224719069) (lf 1153035863346249742) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 855771350710796430) (lf 15301640199) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 516157) (lf 9371972905825460846638) (lf 516157) (lf 516157)) (node (lf 6510288977) (lf 1022408384944848918) (lf 6510288977) (lf 6510288977)) (node (lf 3162391) (lf 140752253534230) (lf 3162391) (lf 3162391)))) (node (node (node (lf 335879) (lf 3244369) (lf 140752253747248) (lf 335879)) (node (lf 26941055082509) (lf 13690830876) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107521091) (lf 123157785346106) (lf 6107521091) (lf 6107521091)) (node (lf 1941731) (lf 1022424880169648188) (lf 1941731) (lf 1941731))) (node (node (lf 7600842263877932630150) (lf 3473791) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 33538930286629) (lf 1026922980225876026) (lf 33538930286629) (lf 33538930286629)) (node (lf 8265082710607389065360) (lf 9298122900026426048596) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2007251) (lf 1153006176397639692) (lf 2007251) (lf 2007251))) (node (node (lf 204823) (lf 1135002772535476270) (lf 204823) (lf 204823)) (node (lf 9224227824150620029082) (lf 954876376337989676) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1777753) (lf 1022408384273760268) (lf 1777753) (lf 1777753)) (node (lf 1720444884832075838) (lf 1153012774004375572) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 29140078338083) (lf 112160789856284) (lf 29140078338083) (lf 29140078338083)) (node (lf 14161633475) (lf 8486430114392524308532) (lf 14161633475) (lf 14161633475)) (node (lf 811075) (lf 1022420479841370138) (lf 811075) (lf 811075)) (node (lf 3391779) (lf 1044956070164627482) (lf 3391779) (lf 3391779)))) (node (node (node (lf 1646725) (lf 3473755) (lf 990910677626060856) (lf 1646725)) (node (lf 34637770743823) (lf 737308) (lf 34637770743823) (lf 34637770743823)) (node (lf 114912724082829) (lf 9371873843126332932172) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584194637) (lf 1044959920871243838) (lf 7584194637) (lf 7584194637))) (node (node (lf 14026940559) (lf 6040027143) (lf 14026940559) (lf 14026940559)) (node (lf 134702591025317) (lf 116558836482132) (lf 134702591025317) (lf 134702591025317)) (node (lf 1744981) (lf 1135024762163773526) (lf 1744981) (lf 1744981)) (node (lf 7852564565) (lf 1153024868095590412) (lf 7852564565) (lf 7852564565))) (node (node (lf 50031738724379) (lf 102263641997370) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094074909) (lf 139646433181740) (lf 4094074909) (lf 4094074909)) (node (lf 977398781112287384) (lf 1022407284896333838) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 17249042656) (lf 7674701299961603538964) (lf 17249042656) (lf 17249042656))) (node (node (lf 56628540137507) (lf 113254932512796) (lf 56628540137507) (lf 56628540137507)) (node (lf 8412670170696942895236) (lf 1144013269855060020) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 130307497435301) (lf 1022431475628900388) (lf 130307497435301) (lf 130307497435301)) (node (lf 3522861) (lf 1153035864822644772) (lf 3522861) (lf 3522861)))))) (node (node (node (node (node (lf 155655) (lf 3375413) (lf 8560081975002093977638) (lf 155655)) (node (lf 88859811120685952419553286) (lf 360476) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 56630151012419) (lf 12080513076) (lf 56630151012419) (lf 56630151012419)) (node (lf 9003056068993060733092) (lf 140752723410980) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1646745) (lf 3408225) (lf 7969849227131725791292) (lf 1646745)) (node (lf 97318524510351) (lf 15033171996) (lf 97318524510351) (lf 97318524510351)) (node (lf 121510062301325) (lf 9298122895628379537484) (lf 121510062301325) (lf 121510062301325)) (node (lf 8389501005) (lf 1044959921273897028) (lf 8389501005) (lf 8389501005))) (node (node (lf 1204243) (lf 126450682527751) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424759972) (lf 1008923974879150166) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12544308436063486623812) (lf 126458199326806) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16980549813) (lf 1153030365653811212) (lf 16980549813) (lf 16980549813))) (node (node (lf 102815008776339) (lf 13691297868) (lf 102815008776339) (lf 102815008776339)) (node (lf 33538661785629) (lf 917548) (lf 33538661785629) (lf 33538661785629)) (node (lf 1558312547386998810) (lf 1022424877082640398) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 3449251) (lf 1153035863748902932) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597575) (lf 3522875) (lf 990893084902883376) (lf 1597575)) (node (lf 7046766629) (lf 12080021532) (lf 7046766629) (lf 7046766629)) (node (lf 5436416071) (lf 1144027563506122806) (lf 5436416071) (lf 5436416071)) (node (lf 62129454243941) (lf 846773495223779376) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 11476885643) (lf 3285391) (lf 140752253861950) (lf 11476885643)) (node (lf 3288719405) (lf 112160789856300) (lf 3288719405) (lf 3288719405)) (node (lf 14027448519) (lf 7896161339924160348238) (lf 14027448519) (lf 14027448519)) (node (lf 7449731119) (lf 140752723837016) (lf 7449731119) (lf 7449731119))) (node (node (lf 46732801187861) (lf 117658348478550) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339772813353) (lf 17046945918) (lf 31339772813353) (lf 31339772813353)) (node (lf 134704470204565) (lf 125359358771296) (lf 134704470204565) (lf 134704470204565)) (node (lf 1007707) (lf 7674638246268285353998) (lf 1007707) (lf 1007707))) (node (node (lf 10478020865789331144716) (lf 1089626) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 69823216705591) (lf 8265069182209072152622) (lf 69823216705591) (lf 69823216705591)) (node (lf 17114603679) (lf 1022420479438716948) (lf 17114603679) (lf 17114603679)) (node (lf 3211535) (lf 6936804516513626652694) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1105927) (lf 3227975) (lf 990899681972748336) (lf 1105927)) (node (lf 3959791659) (lf 954865381221548060) (lf 3959791659) (lf 3959791659)) (node (lf 14564335817) (lf 7896134307331279798330) (lf 14564335817) (lf 14564335817)) (node (lf 893027) (lf 1022421581366280248) (lf 893027) (lf 893027))) (node (node (lf 9961448974183116652550) (lf 3375485) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 3557187619) (lf 12080889908) (lf 3557187619) (lf 3557187619)) (node (lf 62128917192781) (lf 125358150811726) (lf 62128917192781) (lf 62128917192781)) (node (lf 958547) (lf 990873291277369356) (lf 958547) (lf 958547))) (node (node (lf 84023517546404981246148614) (lf 9060614188) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 94905178124557991190806554) (lf 117653515976748) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16577667287) (lf 17046683760) (lf 16577667287) (lf 16577667287)) (node (lf 139104664395965) (lf 1153003977911222292) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 794641) (lf 15436128358) (lf 794641) (lf 794641)) (node (lf 499761) (lf 9372080992216517935150) (lf 499761) (lf 499761)) (node (lf 15101272273) (lf 1022431474689376278) (lf 15101272273) (lf 15101272273)) (node (lf 3326231) (lf 990893083426488346) (lf 3326231) (lf 3326231)))) (node (node (node (lf 335897) (lf 3424599) (lf 7969840217733447778360) (lf 335897)) (node (lf 90673421238059478307651620) (lf 113257214492700) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13893198019) (lf 1144016568390123578) (lf 13893198019) (lf 13893198019)) (node (lf 2056431) (lf 1022435875286089788) (lf 2056431) (lf 2056431))) (node (node (lf 139279) (lf 126452897726469) (lf 139279) (lf 139279)) (node (lf 93091568025198314593337380) (lf 954875281792467020) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1728595) (lf 123159530176596) (lf 1728595) (lf 1728595)) (node (lf 2056419) (lf 7231916387398939181068) (lf 2056419) (lf 2056419))) (node (node (lf 5972893717) (lf 12080021511) (lf 5972893717) (lf 5972893717)) (node (lf 4094124085) (lf 1135020364117164076) (lf 4094124085) (lf 4094124085)) (node (lf 12691760790363645214744) (lf 1022420478901846028) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 17249067199) (lf 7674638249566820237332) (lf 17249067199) (lf 17249067199))) (node (node (lf 88255274414891845003001860) (lf 123155906297884) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926090784102505085681668) (lf 954862083089530932) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1859747) (lf 124809334964250) (lf 1859747) (lf 1859747)) (node (lf 3162407) (lf 6936768495413189017636) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 548875) (lf 3522869) (lf 1153022670817132582) (lf 548875)) (node (lf 783718705347707014) (lf 927837185984806940) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 98531217821732469624815622) (lf 9372080995515052818484) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108203214782563847118798918) (lf 1022421580158320678) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1006739467) (lf 3424613) (lf 1153030368875036732) (lf 1006739467)) (node (lf 105015240155279) (lf 15435874332) (lf 105015240155279) (lf 105015240155279)) (node (lf 8707854109071898132676) (lf 1144026463994593356) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906676941) (lf 1022435875957178438) (lf 15906676941) (lf 15906676941))) (node (node (lf 10134659219) (lf 7516422151) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424645268) (lf 1294426) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311307530437) (lf 138552827412566) (lf 119311307530437) (lf 119311307530437)) (node (lf 2023543) (lf 140752253452300) (lf 2023543) (lf 2023543))) (node (node (lf 102265185853586) (lf 113258624057422) (lf 102265185853586) (lf 102265185853586)) (node (lf 139100906021045) (lf 1144052852273938476) (lf 139100906021045) (lf 139100906021045)) (node (lf 139103322218701) (lf 1022435872199081998) (lf 139103322218701) (lf 139103322218701)) (node (lf 3178761) (lf 6493947550754970746902) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335443) (lf 3473729) (lf 7231970450385677025328) (lf 1335443)) (node (lf 11342766245) (lf 113254932594716) (lf 11342766245) (lf 11342766245)) (node (lf 5973286981) (lf 14362001462) (lf 5973286981) (lf 5973286981)) (node (lf 62129454227529) (lf 1022425978875985968) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 24740957888523) (lf 3482023) (lf 1153035866970128452) (lf 24740957888523)) (node (lf 7583703085) (lf 1294380) (lf 7583703085) (lf 7583703085)) (node (lf 13893198023) (lf 9371900865823608832078) (lf 13893198023) (lf 13893198023)) (node (lf 17114718415) (lf 140753059471464) (lf 17114718415) (lf 17114718415))) (node (node (lf 83418980840616371656237060) (lf 10604290160) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 11511025036863824265240) (lf 927837185984806956) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9002984002601856041108) (lf 139653010145376) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2056379) (lf 7674674275065304383502) (lf 2056379) (lf 2056379))) (node (node (lf 105014032031887) (lf 15033171975) (lf 105014032031887) (lf 105014032031887)) (node (lf 140200551866543) (lf 116559910174766) (lf 140200551866543) (lf 140200551866543)) (node (lf 17114456223) (lf 1022431474555158548) (lf 17114456223) (lf 17114456223)) (node (lf 3326223) (lf 1153024868766679062) (lf 3326223) (lf 3326223)))) (node (node (node (lf 581639) (lf 3375437) (lf 1153030368069730352) (lf 581639)) (node (lf 12550791339) (lf 1135009369000722460) (lf 12550791339) (lf 12550791339)) (node (lf 1663051) (lf 963872580879171642) (lf 1663051) (lf 1663051)) (node (lf 909387) (lf 1022435875017654328) (lf 909387) (lf 909387))) (node (node (lf 96216999387275) (lf 3473789) (lf 96216999387275) (lf 96216999387275)) (node (lf 12550840499) (lf 10603937846) (lf 12550840499) (lf 12550840499)) (node (lf 101553901283135817486237712) (lf 1135020364117442638) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 974899) (lf 1153003977374351372) (lf 974899) (lf 974899))) (node (node (lf 711652314142883974) (lf 810743599364210734) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 103916399648939) (lf 139646432886828) (lf 103916399648939) (lf 103916399648939)) (node (lf 135804250415255) (lf 124807724097604) (lf 135804250415255) (lf 135804250415255)) (node (lf 9445872513900345000124) (lf 7674539170375017906196) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 11208532131) (lf 1144040758250029158) (lf 11208532131) (lf 11208532131)) (node (lf 4765294659) (lf 9371783757939645825076) (lf 4765294659) (lf 4765294659)) (node (lf 141302345474265) (lf 140752723296278) (lf 141302345474265) (lf 141302345474265)) (node (lf 3277083) (lf 1153025968546758682) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1187975) (lf 3227993) (lf 990896383974686776) (lf 1187975)) (node (lf 90673421238059478307602444) (lf 116555749425180) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 44535388921869) (lf 7822347340931912024140) (lf 44535388921869) (lf 44535388921869)) (node (lf 1859755) (lf 1044959920737026108) (lf 1859755) (lf 1859755))) (node (node (lf 3288473613) (lf 102258473926661) (lf 3288473613) (lf 3288473613)) (node (lf 101716973740181) (lf 13691502668) (lf 101716973740181) (lf 101716973740181)) (node (lf 5839151171) (lf 9371981933915436531796) (lf 5839151171) (lf 5839151171)) (node (lf 1859763) (lf 1153018271025725452) (lf 1859763) (lf 1859763))) (node (node (lf 10268893333) (lf 117656670355510) (lf 10268893333) (lf 10268893333)) (node (lf 33539064504365) (lf 14227767340) (lf 33539064504365) (lf 33539064504365)) (node (lf 119311441764553) (lf 1022435872064864268) (lf 119311441764553) (lf 119311441764553)) (node (lf 9445881521099734106302) (lf 1153018271562596372) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1026913085091496068) (lf 1294364) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 117111747289283) (lf 963869283820683316) (lf 117111747289283) (lf 117111747289283)) (node (lf 107598678076773038304280644) (lf 1022413883442593828) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3309863) (lf 8560081973902582349860) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178809) (lf 1153030367398641702) (lf 77978150488493595035746308)) (node (lf 1035923583015338118) (lf 1035923578652311580) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 127008023044291) (lf 1008918473160097846) (lf 127008023044291) (lf 127008023044291)) (node (lf 135805324288167) (lf 1022431475763118118) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 5033385995) (lf 3539303) (lf 1153049060572987452) (lf 5033385995)) (node (lf 105015105872015) (lf 139646433361948) (lf 105015105872015) (lf 105015105872015)) (node (lf 8707854107422429315212) (lf 9371954907919625748556) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523751535) (lf 1022435876628267088) (lf 8523751535) (lf 8523751535))) (node (node (lf 10403111059) (lf 1105948) (lf 10403111059) (lf 10403111059)) (node (lf 34638441930775) (lf 1144037461258649696) (lf 34638441930775) (lf 34638441930775)) (node (lf 121510599237829) (lf 1035953265466703962) (lf 121510599237829) (lf 121510599237829)) (node (lf 7986798679) (lf 1153003977508569102) (lf 7986798679) (lf 7986798679))) (node (node (lf 1946378261) (lf 1144027563506122759) (lf 1946378261) (lf 1946378261)) (node (lf 16912982196) (lf 11677384750) (lf 16912982196) (lf 16912982196)) (node (lf 138553499295948) (lf 140754333843470) (lf 138553499295948) (lf 138553499295948)) (node (lf 3293449) (lf 1153011674626949142) (lf 3293449) (lf 3293449)))) (node (node (node (lf 106501) (lf 3178821) (lf 990895283926171696) (lf 106501)) (node (lf 11879653541) (lf 123151745204252) (lf 11879653541) (lf 11879653541)) (node (lf 7047159881) (lf 15033172022) (lf 7047159881) (lf 7047159881)) (node (lf 128108608659625) (lf 124809335144496) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 81000833945388945089052676) (lf 3424627) (lf 1153035867104346182) (lf 81000833945388945089052676)) (node (lf 11879694504) (lf 95668115554350) (lf 11879694504) (lf 11879694504)) (node (lf 16040714383) (lf 117661569302606) (lf 16040714383) (lf 16040714383)) (node (lf 62129722695761) (lf 5682263784414951669772) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 954846693886673028) (lf 138549069389948) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 101716906541208) (lf 1144009971319816236) (lf 101716906541208) (lf 101716906541208)) (node (lf 48934106488855) (lf 1144039658134306916) (lf 48934106488855) (lf 48934106488855)) (node (lf 1711436586065756220) (lf 1153025967741452302) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 10671546511) (lf 125353386180708) (lf 10671546511) (lf 10671546511)) (node (lf 139650796044462) (lf 1008901981559586862) (lf 139650796044462) (lf 139650796044462)) (node (lf 139653010800798) (lf 140752723279892) (lf 139653010800798) (lf 139653010800798)) (node (lf 3277077) (lf 1153030366324899862) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1630343) (lf 3440975) (lf 990910677089189936) (lf 1630343)) (node (lf 33538124898341) (lf 1008918473160097820) (lf 33538124898341) (lf 33538124898341)) (node (lf 5302214723) (lf 9371909862027747311674) (lf 5302214723) (lf 5302214723)) (node (lf 614443) (lf 855787289937690684) (lf 614443) (lf 614443))) (node (node (lf 113811198828687) (lf 3383707) (lf 113811198828687) (lf 113811198828687)) (node (lf 12550824083) (lf 918836589168787514) (lf 12550824083) (lf 12550824083)) (node (lf 114912858316945) (lf 9372081009808703979598) (lf 114912858316945) (lf 114912858316945)) (node (lf 111830139851395718072385586) (lf 7674539165976971395084) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 963857191810515078) (lf 95666438012974) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 105015911211163) (lf 112156226453548) (lf 105015911211163) (lf 105015911211163)) (node (lf 16577650839) (lf 1022399588180606988) (lf 16577650839) (lf 16577650839)) (node (lf 1720444884832141422) (lf 6936714443421567451156) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 12013854883) (lf 10603560988) (lf 12013854883) (lf 12013854883)) (node (lf 14161584323) (lf 7822347327737772490804) (lf 14161584323) (lf 14161584323)) (node (lf 1859683) (lf 1022413882771505178) (lf 1859683) (lf 1859683)) (node (lf 3244321) (lf 990906277566218266) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1187973) (lf 3359067) (lf 990900782021263416) (lf 1187973)) (node (lf 34637904994343) (lf 14362001436) (lf 34637904994343) (lf 34637904994343)) (node (lf 12249124497688531386380) (lf 927853680941187148) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1941613) (lf 140754334220348) (lf 1941613) (lf 1941613))) (node (node (lf 5436219409) (lf 113254932381703) (lf 5436219409) (lf 5436219409)) (node (lf 103916265447589) (lf 1008919576832639054) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430134467) (lf 139652204838996) (lf 14430134467) (lf 14430134467)) (node (lf 8389566565) (lf 990893082486964236) (lf 8389566565) (lf 8389566565))) (node (node (lf 14563877013) (lf 139647037456438) (lf 14563877013) (lf 14563877013)) (node (lf 68723570860077) (lf 1144031961552699436) (lf 68723570860077) (lf 68723570860077)) (node (lf 1008925627905638600) (lf 1022398488803180558) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 141304291885280) (lf 1153022669609173012) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 1368103) (lf 3624239132) (lf 1368103) (lf 1368103)) (node (lf 125908377247941) (lf 1026919677798596660) (lf 125908377247941) (lf 125908377247941)) (node (lf 134705812644037) (lf 1022424878559035428) (lf 134705812644037) (lf 134705812644037)) (node (lf 3440941) (lf 8560118002699601379364) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1597573) (lf 3391803) (lf 6936804530807277813808) (lf 1597573)) (node (lf 3825541159) (lf 918833285130780700) (lf 3825541159) (lf 3825541159)) (node (lf 8486466154191170060422) (lf 113255738097718) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076870068535266394278) (lf 140752723427366) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 13624254603) (lf 3359083) (lf 1153035866567475262) (lf 13624254603)) (node (lf 8781505959783715651726) (lf 95668115193900) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12322920481182758551622) (lf 126457528238156) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 7449927759) (lf 140752723771472) (lf 7449927759) (lf 7449927759))) (node (node (lf 14161240211) (lf 95668115922990) (lf 14161240211) (lf 14161240211)) (node (lf 65424633159703) (lf 15436333158) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311307415701) (lf 917594) (lf 119311307415701) (lf 119311307415701)) (node (lf 17114783959) (lf 7305658328797149446158) (lf 17114783959) (lf 17114783959))) (node (node (lf 33537051025429) (lf 117656804786262) (lf 33537051025429) (lf 33537051025429)) (node (lf 8523341883) (lf 8265060175009817395246) (lf 8523341883) (lf 8523341883)) (node (lf 17114603735) (lf 1022408384810631188) (lf 17114603735) (lf 17114603735)) (node (lf 3244301) (lf 1153012774138593302) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1155205) (lf 3293509) (lf 7969849220534656024624) (lf 1155205)) (node (lf 15637815465) (lf 138546787041308) (lf 15637815465) (lf 15637815465)) (node (lf 15638012103) (lf 17046683702) (lf 15638012103) (lf 15638012103)) (node (lf 1049465172316979368) (lf 140749300523056) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 918813498284261508) (lf 3252619) (lf 140752254009424) (lf 918813498284261508)) (node (lf 11879645328) (lf 98966650437684) (lf 11879645328) (lf 11879645328)) (node (lf 62127843434573) (lf 13825163342) (lf 62127843434573) (lf 62127843434573)) (node (lf 111225344864161882050265136) (lf 6936642381429482881036) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 1237015) (lf 95666437472300) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550665770) (lf 98962086723628) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12618104419007622332438) (lf 138553901154406) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 141304224719037) (lf 1153040261392826382) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 237593) (lf 1135032459349426276) (lf 237593) (lf 237593)) (node (lf 516153) (lf 11677859886) (lf 516153) (lf 516153)) (node (lf 193520556769360) (lf 1022418280549646358) (lf 193520556769360) (lf 193520556769360)) (node (lf 3211543) (lf 1153049058022850582) (lf 3211543) (lf 3211543)))) (node (node (node (lf 598023) (lf 3342673) (lf 1153049059767681072) (lf 598023)) (node (lf 33538393350157) (lf 1135019264605519900) (lf 33538393350157) (lf 33538393350157)) (node (lf 6107521035) (lf 125356808634426) (lf 6107521035) (lf 6107521035)) (node (lf 2056429) (lf 891816086956720188) (lf 2056429) (lf 2056429))) (node (node (lf 7600842271574581174406) (lf 3506559) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 33538930286613) (lf 102265185501242) (lf 33538930286613) (lf 33538930286613)) (node (lf 941365585509941392) (lf 9371909876321398472788) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2007219) (lf 7231862344203410636812) (lf 2007219) (lf 2007219))) (node (node (lf 3825410071) (lf 1144009971924451374) (lf 3825410071) (lf 3825410071)) (node (lf 9224227824150619963546) (lf 963883575726948396) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332287348821) (lf 1022413881831981068) (lf 53332287348821) (lf 53332287348821)) (node (lf 14093884496544902529086) (lf 6789194534027151147028) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 29140078370853) (lf 113260301500444) (lf 29140078370853) (lf 29140078370853)) (node (lf 8338874188302428700867) (lf 927840486801653812) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 811043) (lf 1022424877887946778) (lf 811043) (lf 811043)) (node (lf 3195173) (lf 140752253567002) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1253521) (lf 3490139) (lf 1044956072177893432) (lf 1253521)) (node (lf 34637770711055) (lf 138546787336220) (lf 34637770711055) (lf 34637770711055)) (node (lf 121509793849485) (lf 116561923440716) (lf 121509793849485) (lf 121509793849485)) (node (lf 7584194605) (lf 1022425980218163268) (lf 7584194605) (lf 7584194605))) (node (node (lf 11879456909) (lf 123151744991239) (lf 11879456909) (lf 11879456909)) (node (lf 134702591025301) (lf 1026937273877037140) (lf 134702591025301) (lf 134702591025301)) (node (lf 48933972369429) (lf 1144031961552732246) (lf 48933972369429) (lf 48933972369429)) (node (lf 7852564533) (lf 7674701295563557027852) (lf 7852564533) (lf 7852564533))) (node (node (lf 50031738707987) (lf 12483338298) (lf 50031738707987) (lf 50031738707987)) (node (lf 8389107765) (lf 15033172012) (lf 8389107765) (lf 8389107765)) (node (lf 1008925627905540248) (lf 1022408384407977998) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3162371) (lf 990896381558767636) (lf 3162371) (lf 3162371))) (node (node (lf 56628540203047) (lf 116553870049308) (lf 56628540203047) (lf 56628540203047)) (node (lf 8412670172895966150788) (lf 123157382692916) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 134705543946405) (lf 936838890701586468) (lf 134705543946405) (lf 134705543946405)) (node (lf 3408175) (lf 1153040262869221412) (lf 3408175) (lf 3408175)))))))
set_option maxRecDepth 524288 in
private def p34626 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47f6878882aa3f70104022852f0aba16fa3d2c2450501032602488c30f4a03228fcc04901911e4e45f879300d91f6e42f81c910521f6a8edc4d123a7474c03641e380da476c0f1488f911e230446651f782e2022a8fac289042147ce43587bd91861ef28f8c89510f922d646588b50dad47860e491e10f81255613c853712a947be43687b3918a1eca8f6d1df0f2147ae0848144a25b05cc0a7479da25a1e7245bc8c1116e1b5a404c8cb101121be45f886ea3d31f4c8f3c8c30f4947960e491e390de478645f87d6a3bf23143ce51dd8f3a23143df51db8fbe1e428ecc56b0f2b01b43ca8870a3af01b426991d3a3a61e4a8eac86f23a722fc42e51d185b20cc28e7c05105451f8645f87e0a1a303f4045487fa1a20f2a3afc1790115064638984ed0b0a21fc445882511be0d0c328875e831f0644014818e8a67435437c86490e6514ae29586dd0a65473634483830e71472e16b82d508c5461e39686b1230d209e413883311014726396871d0d521dba125c2470496078a8a0c72b2281468e8d1876e90cf230443351c7a15e17b47fe48a18d2e1c4c45051c58206022a87dc72902fa43ea8e1c833104d22564578894a2871ca41d3914285070a9c14148d591aa20743acc7250eb21b3c19f51c1a1e2231a8dfc7290736450a8dec10309ca46ee04482bea37319fc8aa51b79196221a8a5c5db229546d6388869d0ead45b607d80da911322248b651b3a19246c611e833aa35f02cc1f28478a35b111404551ab89da160a3e4c8c30f9146a63ca806ca34f08ec320481b9106206a8d2c6190c7d1e363c687f290f321e43ab51a38dca0d6a8d0c6970ead228e45186588f0b1e144645145897e1b0243cc72711aa23643c68785118e21e48a286490e71456e39384550d0e456a8cfc24f0ce945fe1fb848e90ef1c9c444916d10ee1d5c3c686c322fd467646b8876a2db1c9c2c385850c9e45b23aec7250eb9466e351875ca3332324465882ca32f1c543ad48898e46235446c878d0f0a231c43c91968f131e2444451978b0e161432486c70e65465608b8156a3271a5c8c8c7150ead15ee2af853a8aef15dc043857a857713cc27a8034856f0aec04082b6a31f21dc3c688a90d81082610482a2a31b1a94392871507561d62233c46908ce00d28c5c23f0c7d18462ed8610a313178c35584190e42188a8c3c3af0edd461611a822f0c05460e2f185e7042122864508756913f1e3444f86588ff7215444587faa3031e2443f517f918e1cca8bec68722f71c948bc873321d7231c3c6887711aa43aa8bcc4590d461c9436186c70eae13842c15177919621e2231c46508c600d28bac75709c3138443c5173806206328b8c6f307bb02a41ee811f006945be15786bca2db1b343ab516b8bca179c01a51698e261d5a429c8af10a5459e2c786910ea1459633f84bf08a202cc23b51638d7a458646488cb1155457e86788a8a2bb16343bd515b91b21e1443c88d50f1a231c39986c70b05456634b91578e4a1d628aac2af0d81454e2f087030d1a180a8a8c8c70f1a23543ab514f849e0a7a401d13911a91e2e3c5880287870f0c190514d84920a0219ac3350cb1452e2048610a29312ec36051478cb221f445788a2a28b1c9c2c186c70e6d450e164833e8947192c32b86c104ea128a89fc6650cb644fa3abc7250ead45062c687050e9544fe3818602a27b160c23b887711ae213a89dc8772273235c4634801915e200289bc801115e237289ac20f0d5a084a40cc06d10321e564538794a2670f4c20e461380aa184c1468210861f010c11781cf03e10c1618286df061d44c602a82310512083a897c7b3225b23143ea512b822a044c3795129859e0d6a893c5410a8e1bca892c11f0a1e13ea891c04102ea022a890c619087e441a88fc1cf03de07b488ec70b0611446e0e781eea2330c24182870b047618fa88bc3090e1a17dc1fe511580ae0f64230841aa22717842f283fa895f12bc1ec841aa22305e4225910ca21f118433a510780aa441a886c0550466022a885c1110269442608881750269441e1098033083d441621d84a709c50d5e3b383b907760d5c356829ca207015c21f808aa203178c396871d0de502f601f80bc8fbf23143ef50fd80aa43f287fc22f00aa073c10950fd842600740454001801e0014000806d08161e3c421c8c3108543ee1a286d50b110e1e0f0838704d943e6395868d0e061d3287bc44901151cee87b873b118e1e3440e88b3067e195436b50f78c8e192c36b833f0f0f22dc46088208be7043c09d426d87ca1bf405985d90be6223c3c387f710a209b432b8478a1eb100c879c4e90abe14e2878c8d71039439e87385be89c31e1446c44db89b6020c270426d8d1609b2877c2cf061918062f08600a1db1f0445f87a8a1d71c9435184590eae1b342c150e9824e3d5a418c78b1061439e8678884a1cb1ce4325833ea1c717841fb8608a1c31bec34483890e69436e1a086c921b5437e46c881f9196207a136c0b304d94376162833ea1b70d0c3258734a1b31c9443b88790f1a1e1446388d90e6619143ab50d78e4a1a9412287591143196446c833591962282199c335010a0cca86ac72709d6160a869c2a70d4a0e941e5875921a320ac867c8d711a943363828752a1971144204849ea19301fc863c085057d18ee1b4836b140d18e631c80890c75) (ReplayFast.packedGroup 6 0x218a945c8690fb94a262c79246a50f1aa438e843d08961872942c6a90e3a188c30e9283846a190a940c68122f5033e12880cf053d49fe1fd8528a4fb08d4107527b82ea0cc293cc2ef026949de8bb8582a4eb0e2c39a527387ce20a403652718d1a1c0c3a5526f849e0a8a924c68d249149b605080d8a4d7045c0b8814ea4d305e42c05267848218f2932c2410c81498e3c887ef0401498614f82a1049a084a92fc2210f2549760ba8134a4b7093c1ad52598cba1bca070c0a101c1495e8958134a4ab465c88b525391b245dc88b5251a2761cd2299d1770f0a14ca927c7810f4d49360a3924b8f7a1e0a924c7030c0145fe347917ea48f1a443a552458142036a921c6870e654906347870907ee180245fc4bd117d48fe3469140a47b44ec39940df81fa037a91dc85910f94806348874ca3ff1a442c8874aa3eb15142bf51eb89da473622a8582a35716441fe51a388b2160a8cbc507108221ea89ec23f0c81215e42b913990ce14e2892c2451135447e1e9841ea22f115486a435783660d5a87dc03723fd228639288a089471a9c25150e58e4e44f286ec045222d436e11c8336a1a71c8c39d50cb8e46439246bc45521f5064639481908a671c8c29948cb8086447a462c72321b5230e39290d291831cb48d1426d8d1609b245fc69f219522f639792009177068c76a48b98e524372459c04b23d522be02a91f4915b1c9489c424b8076092a453c7272355229639191cc914705c41984209849a082244ec725232d22662a09124911b03fc15f43438e520d0a2f7c5d90bdd04a601c81288c1f176c30741e5807607920f3c03b03cd0fa601e83e887cf00f41f343eb807a0faa05cc037017102d601b80b4816f00dc05b40bb806e02ea0a3c04b028d051602581448293012c0a441438096050a096c0390259031e02480c68197012406540cd80920332101c04d04050816026820484030134100412f807204ba1f6c03d07d9081e0268206825700e4095440d809e1032207c04f081d102e027840a8823013c208475b8e4a1d6a0e6c8cb03991fd646587f49117232c446479791ae1e5a00bc8a7002d20f6453883c8fdb229c3f647e3914e1f8a3d0c8a70f41212645388988f57229c3d54847914e212241dc8bf10751fae45f87ea8f8322fc3e047b5917e1ed2419c8bf108d20564198814901f20cc40747fd90661ff2434c88b10d12196445886490ab222c42a489b915e228a430c8af11590f4646083d090172304405484191822182414c8291081220e414889c90eb20a443a485f9052217a426c829109920e6441889a900b220c40247ef91061fba3f2c8830fc91e064628780906b231441c47cb918a1f2a3bfc8c30efd1f9e46187e68daf22f436b47dd91761b5a3ccc8b90dad1e5e45986d68cb3229432c43d1906a0f420e6c7dd039901b63cc806c8f231e5c036478f8f2201b23c1c78f00d9005e3c180168f031e0400b519b8e4a466a19fc729067d0d1e394834686831ca41a043458e520d12399c7230e651ce639187388b0f1c9c2c345838e4e160a2c2c7270b09162639385888be317642f843878d160e1a910c051244144b6029912ca2db01448b646138462184a89ac055226948e607f80bca19b1cac86651858bc24612899c057226546560299194a2cf1cac8b352378d4645a2894c72f225112be02b84aea23708bc88d510980824422890c2352241442e020910aa307026c05e420f80aa083a108c0550421084e02a8212842f015410b441f80ae107a20ec0570839106e02b841a8843015c210476f8e5a1dba10ac055042907be02181ee86c71cbc1b1474f8e561d3a060c03f018107662f381d887bf17941ef413b808204ea09bc041026d04d6020813481bb014406e40e180a20382311c5e30c4517ce02085f282a3014c0a8415380a6054a0abc05302ad0556029815481bf014406f40d980a2036206dc05101b502fe01f80be818700fc0614139808204e20a7c053029d04f6020813c8c07178430146078bc2181a310c5e30c41187e2f1861e8c3b178c30e41ed808607b20fac04303e907c602181f083e7010c0f943fb808a0fea1fcc04507f10ffe02283fe87fb01141fe4401808a10021adc72f06b50d76397835c86bf1cbc1af43618e5e0d82870c72321c118162f086048c13178430447538e561d4a3a8c72b0ea11d36395874c8e971cac3a5511380aa460a770c0452225096e12f825b1dc11dfe3bf8016a46b029433a52338a2e4172918cbc305563512917c41f0bca0f6c379522d8cde095412986f3245713dc27c8034a45342442de9092a44f19bc33680ab22d54896802901f06323e82911d06b079240ea910c0a501b5487e02880550539487634281e104cd486e79b82792029486690a83c9242f3f140cc8eeea42b3ddc0cb8fc89eff3c040d08f7ea427065c0d08ed8a36f05e419848d58042008c0c648c9a36e232240ec72311a91e363c6881ca4231bdc34087358e461cd2907ced51e991fe645787f8a41b116486a520b8f92060a904c249237d1cde3918736a1bb092486e513989da161246ac7352272235242cc8af10b13b560cb81a11da922460f086850bb21bfc1bd82c3064a17c41738891115e2032903c24706d246fa3d2c2a70f49481640088228f0f1e1c36b5203843638728f6d1ed00d94806143828f06c547fe03691ed0175)) (q (ReplayFast.packedGroup 6 0x4412a1cc16f02e23c541708f32a86f073c0f651ff8e0a47faa1ac2d504a60d6a93ec62324fa1872a19c609047618025cec4c709862e72a18c177221550be2768588a85b1c548ab542b8bc61c8497954298a5e122c29654278f561f3a960c38f25814bce27892f2a84b16248c088df246d508e276871321b15086399913b234545868a8916122dd1e5e161871b0f2d507e017820ea83b05c40aa541b8b224332a0cd1c311c2455a871c70921c5505e313869522dd50568ab8651067d504e1578266a8231c8430e516f8cfe45baa07c89f0fe54d4644d8798901f4d44161880ea81b1a5c1cf935ca8170e7c1239358a3fb468c8c088d10e7122c68fe83ca90ab21544585409855e0f2aa03c247067d501616790ef060e05d409b54038cf64acaa00c5fb0a5d222e44588aaa7ff433c8ab53fd86f21ce21b9c6fb06e61cd29fdd15f0ead4fe61fb8530a7ef0db439c53f58df21cca9f9c27f04014fc60a993ef8236046437953ed813203e405e53eb909a1eba9f4c503021204b224cc65b0cd2124a248c4990cc2124223fc48d08fe19d23edc0f50fb613329f3c2d504a60d829f2c60d04054f8e07a93e18fae07229efc0ed006e058c09787b70f4246a400280b6a7bb05c411983368fe318341018411109a1fc2887c3fd07f21a3c88753db8f7a050a9ecc03701e21e0a2a5c6150a96107a9ebc0ed006e012c084878f0f664f429eac6630ce612529e9c1a101754f460d0812aa79f042c0cb812aa79b1c2c30453cb909a1f1a402c503079e0f9a159c791100a0aca60ac39d074230529e0d3c10c814f2608184e4a78f121c27253c58202138a9e1c089278302142bf53bfa7461392981c08526054ef60a1801104014eee36c86e30a594ee632d866909294ede41487baa76b112c32053b382f20ce29d8c7bd11654ebe044808109c5032604a80c8a75b045c89653ab8a3616028b1c67b22c54ea62158792a74f022415e53a58cf61bec1bf8734a74711f42448674a743089401d804b02be46a29cfc2410dfd4e760b381090a6e051a28ec50f0a3a1bca9cbc15b021204ac9cb91f8a737047404d835103254e661698336a72f1ed43d453958bf60ff29c9c11d0de54e46084812a89b3106c26c857e83a7074c0f8538f85ea04d2181c23b005e44ac181938d8bf207c29c5c54b0af94e26117820ea70f17ec32153858a3e04da9c1c5cd0b014e06094800b01694dfe2a68152a6fb185431f537b8a6a15e29bcc111026d4dde253855508354dd604d80bea6e717dc3215371814e06323dcc7e50f714dbe04791f9016e4db68ef87a6a6d704a498d81448197023c06553698a3604da9b3c4e326cb01fc2bf53638bee14741fe5361813203e406d4759a19e43c43ac535f905a20ac40f90cf0eb14d76394935b1136208c46e8758a6b71b2c3699359a2ae4d5e86f833ea6ab040405f5163a2c61cca9a9c23903dd4d46161832505cd4d3e0ae9341021a1ea43e08144a69b072c0f382050bd2182c31f51ad808a46b29a5c4330b7a03d48ed4dab807200f46d553498f0e22e2447c7270e4a348a2f7c88f0bdd4d1e367833ea68b04340a1534382ea0be419d5341812a47e299fc07f01794cf62198e9aa67705d418653399d1e38643068ea4a66f021c0448338a65702049955335810201fc19d533382e20ce2998d33117160db45a8533187060da4634532fa0ae16f4828532d981a1c0467b532b80fe0ce2994c0870671447e21c911e93f30d9c1bd837d13f14c9e14780fb05694c9601680bca6471a2439c532182ee04f298fccf31946302469b83871711200e4018738a63b0b5c1b0531b8f661efa98cc09b03194c5e050818ca62b03e406153138d4a455a988c707071e0b3c3a6866306c14c3e380832505864c3609382e899174be4645530b844e46a2984c3af049e461c3728362a60f1e843db5305858a0d9c1a0530380fe0af2980c24f06c54bfe1ed84faa5f746a497d47d1a33a1f4292cd2590e994bf608f84fb005a063295fc3af257d4bee4388566a5f31a1c39c52e7870a4b9a97bc11702a14bd6366864f0b054bce38686f2a5e301fc09b52ef816611e220cc6ab0e42106430e46ff8896190a2f8c1e10dfe17c2976c657068d4bae1b988b8a5d31a943ae52e78df21cda960c7070e99230696088c10e994b962758584a5c70d4437952e189c2161a96fc73310061d6a96ed22d06c14b6e34792d98e1618020c8c37902fa064293ac6fb24e94b5e0b7814ea5ab0b3c1ae51258d4e4492969c38b0df61cda968c157232a04641ae52cf8f2e231a966c7930f514b2e04480850b0115ee274857aa5930b241a052c782e60552407c80f0dad4b1623085b2a587189430148c18cb6198c46052c18db21b7c3b7866b06b54afe358824f11814af604183faa5770a9c1e552b9a276161a95bc70d06114ad61f78528a5670e1439c52b180fe1392957c2cf06114ab61a6818ea55701fc2c052a9871e1d4a953c369048e0d0a952c6b30ce9474e16786f2899f474c26752a3a302237c3ad52a191b21e14399529f8d021bdc399529d84a6095415d529b813a02f2299c4eb0a654a661eb83f8a2a31a241c18734a1b343642c186490c9e454439952958e0222da299c6f90a6643642c188d925294a5e8678583252b193c3ab529390061cd2948c6ad0c394a3e0e981eca51b0f4c20d486390a6) (ReplayFast.packedGroup 6 0xd9c1ce88b890ff0ecc1074759873e091c3ac42938e2a0e8c192887f22ad0a1e14382930ce9544e2118083106e201423680bea5ef06b497b55118a6e0512a87c10b05c204a2137c25d01710996132864b04dd4e1e2229386a3c707248f185648bf317e4187550d8076058402584372615542e0ae810d23c2050aa84c7450eed4da60bb9368aa0f12d420d55058436072c0f35503896a4912a80d31b025553fe03f80830af953f642391a90006102aa7dc1c9225e04aaa7cc439096a4a3287bc10321ed53de145821100560372a7ac03d085e46a2a79c4410902148c1fc4eb7812a031a45dc8bb1d6e066c75f54f18a6e3732a77c3c1077a38929e9c0ed27a553b6050916aa9d7039c9a754e99bca16f46f154e79cde066c6f454e580a201bc15182bca99716f472742e3a99637c472282e31b45538e0738d8c94d71bb436d83e10a0614bc53554e18a3653325eec60d17b90b7e16f81650251537e0ad94dd8212050aa61c4472791327e3138c9ea407530c743842d1d3537b66f692031c09536e0b581631b6153668d494d78f6e04aaa6ac0f901320362a69d3b10f05534607680910169533ea678e45078e3882a67c3c5079238929d5c177275546ae8d583faa99b05bc0878136a997532c6d382dd1b39532e16f82e11be9532673185bd1ccd4ca62f185e104824ca431f54c7890e02fa99dc33326760ce26f6c227044237b2a62c03d007637daa61c43508623a020f1c1cb03c537766ee81a30336366a6eecda7032e3772a60c0ed01ea35b29c0c7b3270152fe0ba8338a97b148c24583fea97700e401e8da8a97352b46b381a11b4d52b60d194aca96f008403780bea96b516c6f4543985f650e2a59c23d067152c674d85bd1d4952be04c80dca95b06946aa54ab861a0ccaa54d4a91c72087470e54a9845608847045469887a51a2a53cdb10b7a36baa52c1971bbd528e0cb8de29b3336b429b8d98a943516c757549f84f2364aa4bc087292d527674c949b8d7238daa4cc15d02c6372402d8db0a92f022419d4ced99d2189c6765495828a47cc2b25493822204eaa48c8710ad5016e0b7805a8f3b1e740e4548f864a28f2a1cc5e10bce50e2a46c7451d51522e01480bea91337646e982e11b35521e0ae8144a90b20f43e15483809e012c6e254818dc21bb42f185e50ab6129c20e547f889618faa3ec5e30bce084aa3dc5e10bc618e2a3cc44b0c7e0904a2454778ece1deaa3ace990b7a3a8aa39ce890a063a9aa38c1bb28df12ac9b0546d89da1612770c5e10bca0ff48ff8ee0a8d717842f2851707f94cce2f085e324ce462c99954698bc617942a2841ea8cf207c19f54659d4e16f474f5463890211041fd54618366063aa2fcbfb064a30d279ec0411e7951767028db505c2394aa2dc5e10bc651665458a930c4e2a3a9b3c5af0b5a111c9b34a6d82ea04f2535c5e10bc629bc536862714d5515e22094558202120c272545391b2514640f8340a89f35c40d08db2a89b394c1e48e38a89737c42f68e48a89339441e48e36a88f35c40d081991b6650c46f3544184260a6a9e3c101278d50fe08084dca87308e40f8537f82c608849eb53339caa0f2471e51a584820cc279ec111013645aa6cbc51b2641365622c8586934b11244b3c10309c5212638187528f2b10fc4d240078096001c78b45598f2a1592209c65b0cc60a7a02fc429079e140c207805d8ace211c4384007800e17a40268f231b2a365c0278f3b0826186c2ac93ef0c323d0c305805f00ba18cc4248871234a3cf40a94007800e013479193dd1e6636546cb804f1e76104c30d855927de0c3c78e89672872441e17081351e2915660278f3b009a3c8c20986191e86001c2ac870927ba0c3c79993331e39104e0268f23009e3cec6cb8d950826084c01781d726fe154c8838152a6ff013c79d804d1e46104c87f8f1d000e156438493dd1e664ccc7a1843f0c7d4cce384943f1e72259c29382e11e294bfe0b9937e8827013479190ff1e3a013479182331e660214003896705c23c5402dc10f0269001e0278f3b0aaa156416c84fd000e016c20981331e7a3c5443687b30259104e20985590e1a0134791804f1e76365c6ca92fe9e7b156427e805b00be05cc79f8f3d0ad546962ac84fd009e3cec02d805f0a6a15342b38f3e88271564044808701061c3420949a5846a46924cdc3d307f915660278f3b0aaa15622ffc83d10e115660278f3b26663cfc2ac80870872054c79c810f28823c522acd3331e7e013c79d855902a6055c0b78f1513362694281855f1e7226bc2d2928c8ab31564018810f1e2a17fc38583fd1e725106281899a8bff15640268f2327ba3ccc4cd89670a060b8479c8f1d0bfe0ff2999c04f1e7605cc21e857ca5ff054c01893ef0c36107a475c61b0425104e0268f23009e3cec6cb8d950826084c01781d70aa6054a209c04d1e46013c79d80531b2e365430d93ef02a623ac209808a8ab30134791804f1e76365c6ca93330aa6510430d93ef25fe1bca2a9c5530ab21bca999c04d1e46511c0eb944926663ccaa24c3c9077e3cac8988f36a88f08c411994459e560f2479954438faa1ecc0945441809a3c8c0278f3b223e3ce487f91211e3a181c7a1943f8bda26f2883c087010a441aa1ec233042550ee087816f02a53cf60278f3b0b7616f479e843b26ee1554018815300fe))) (q (q (ReplayFast.packedGroup 6 0x17042bb538d81da03d40738ee520663c942e384ab287e4ade2439036a1bb0f3c225804b00be041c011801b0a6a051c86e87bf0f86182c41a88472352102c071849b011615cc31f80ed01ea17a4772903307d211b4a1f50ed9ec2019c37f9034a1bb051c475d3cb081d232e225802f00624e542fd81f105a64e6486e406782b6041c0178031273a1efc3d98067205e4e542fd84fd03e20b640964067a73a1efc3d9815b00ce4fa42f482d903e10bfe0ad804b00be00a42248445206640bc9ec95131dc9017e017821900d6232c7d082ff203e08941168fe72072017c21f844b088a40c481a902f11d63d84ac082d9064e07c42f4806691d70bfc80f822d207208947f3821f200a08640178e251c5223aa02fc2ff203e08b481c82251fce087c8028219005e3894714805f11d75614181405f85fe407c10f9005043200bc02f82128c3743b40a140678a060f3c9ce948507d5017e01882ff203e08947f3822d2072186c9ca902f1ec2087c80288cb1f42019c3058619206223ac02f903491d700c417f901f044a3f9c11690390c364e54817821f200a186481883cf005e086447586170c164e347b088cb1f42018c7128e29256e15dc2dd94010de6047c7e081970652542aa00c8cb1f42018c08e8fc1032e554ca8552b791963e840358067020e14d4207884d0f8e0512475c2ff203e08b481c821905a60c2438586428c370bfc30d82d3256d186e0178f6105fe407c1169039044a3f9c10f9005043207c49c6821305fe407c1128fe7045a40e42fd902f0bd2008c00d802f00520aec27e821f200a01ac7128e290c32185c81886f3079e04741f58fc110521eec9e742ff91d640e41138fe7005e08640f68219005e23ac81c8221200a084c1138fe70046006c01482ff057613f40358067020e389471482d905a604c417e942b1ec2186c09690310f621edc41e9401206a05e4aa7857f0106110c223902f20660f3c1f3846d2a0255a2a00c7bd11963e8403381072a2123ae011801b005e00a417f82bb043200c47128e292a8e3d844759031087e510c802821b1fce562438682fd0c2a152ca00863eab1346dc0f8938d2801551e098927a91d723acaa2c2d9066523ae09182ff09fa232c7d080670432041c09687b10f7a23ac81793992a2240d29ccc445006238a40bc957726c646dc9cc830d285617ec31f48eb820e019c17f84fd025a1edc41e88cb1f4201ac10c8e29079e56041f590350bd205e4abb844b236e18fc9cc942a85ff232c7d08219006223ac818833305b20b4caa382ff1ec255141869395205e5624ac0c3cf00d6019cac093e90a0617a43db883d07d5551617f8f612a8e0ccc16c88eb2062232c7d0821900621c2cabd902f2b02562217fd54706660b4c10c802f1c4a38a408a82ff2a8a1bcc80295858c2e084aac0c53700d6019c9f485030f621edc3dd8843107a21d4ac08564aa8f00bc47582192072088480282130c160ccc46582271fce0bec7b090311f42551c81795852b134ecc81a558580ce017e29b805eaa8f086419c802f11d6086481c8221200a084c30583331196089c7f382fb1ec20b648188fa100d6019c03181070062021c03f817907f240d423685372b063b940d081290f621edc42187a12a8e103aac1c029017955e62ff8564aa2b103ca8a83eaa887186410948eb80ce018c10c8107005e00c47128e292b0640d4ac288eb1ec20ccc19c82d905a60c3404395792072088480282130c361bcc27c811f2b0e3f040cb9443039155e64658fa100ce041c0189395205e4fa43d891e70f7a521c03180311c4a38a429a95790836185424d95070de63c9408f93411f8123ae10c802f1c4a38a40ba912b066e55144759004ab0f16f4819843b094e106aac2c3330dba1b647128e2905fa1c2c7f3821b044e40143ca9038ab0708649d9558180d608641e7840b081e0f9c30584bd0c7e1124819557f89163b94abec19d2ab955ee22283fcaaf310fc20f557782f255d62259573aa9e15faab8c48b017d55be0bc956d889615f2465d56d0432087c80282251fce0c8c0878119119555b680f817104320ce2aaad5551e4955ae23684732ad302fc772556784264012ab2c4fd0a060fe4817556387a610e41fc556189061372aafc4430af1557604880b6aab7109c20551e182ba47840a255598482022aa80c473206e145c817481b90361f12a6ec15b2a025372aabc08f01ca47e2aaac2972059554e10c83292766407aa38c0ed01ce3b94a388f24aaa310f420d554f8b9240eaaa6d3ed1e49552e04083392445552608792fe927b043c0a9493b927a24ec0455547801e02daaa2c21f0436407c17d8fe6a6d304449b453a9809e4ea2aa1c01b0046022aaa0c0190042022aa9fd12b026d0bf617e82ed0de554f60d693aca703477c9c0553b80fe020c2bf84f10b0154e645a88930c2154de22384a70a8a106aa9ac48b0a2e0fe2a99c04f079e49ca09cc13905de0bfc37955318d56187a9e7c163279d027e17c9108813b027404f8674aa5f111c0b985490af154b62fd83faa72b11149ca552b84fe031aa94c22f286d549e24e91f8aa4b020404480bf005a0fe2a6cc03929b1548e01c816708665362a90c3cf0c1a1032936c1af24d94e160889384aa3f1634a8ec7050e9d546e08182beaa33111c2e984e4aa2f10941e7840b07ce545641a88449173) (ReplayFast.packedGroup 6 0x41c09587b700be03b422944ef80be041c2118449290a5362229d4f526e640ba1e8c1070062112c9b1902f07a23e840ad812b0f621ef422995012ae5114e0ad805f280240c421293d687a3112c19b805f020e008c00d81730116038c0b194d9084a40c416dc54d2ae5098e7b08e251c52098c0ad816702ca3e8481a901f09f24fba131cee501da3b940498125020e3d8409587b70f421ec43de833700ce3f9c01c805f0052008c00d802f0062388c7128e2929b2108c16d846d09fe548c2178429206640bc81883f9057614149f786f31f4204747e094430122401405a81cb04c6005c229847510a20f4427781448a0b389471486e50c2a107c20e8553093612a47d08f25011e4e5a27fcf6100ce3f9c0928ee501260b6c2368337020e017ca6c842302561ec43de8031206a13fc81783f90a2e40da27fc423020e00c47128e29084a40c42a593ef1f424464a4385352aed0f8e23684230bd20f8c1fd902e85b70cdc083805f29b2108c09587b70fc61e84011801b0062389471480b7001a02440478fc11e4a045c08f811d1f421bcc16d90350a9640c4213903301fa022c0bc901f05c2079c2f4864285b7041c02f94d9084604ac0189523273a40cc81884a90c2a1072049c337024a019c7f38f610072017c08380311c4e388c7128e2909fa15cc81a81670a06141427f902f206e11141fe83f90bee11b4240903301e210cc8d4878f0f2643ec3db91df10ba098c12c8129016e0b6c04880931f82047c08e86f30e1e16f49a884d30d3213322b9c4fd024a019c7f38f61206e112c4658fa102e615ca465c15b0072041c07688cb02520b64170901f26ab05e48d248cb8096112c02f810700621ec43db87bd2352232ca009031084a109c817903309020fe2465d5010af904967b0812511950bfe2459036824b049427e803900be041c0148031032e06847e08ee5206e045c9ef8fa100960bfc87690352a6a40bc9aa9033085a46a43e194870a6a55bc2bb85cf24454d5608080bca1db140cab2848b205d232e0338fe71ec200a446590dd1f42065c0d08fc11dca40dc08f811d21da40d49ef9513086610bc819902f09024d52a89c15b009600e402f810723521edc09682d905c2542e199901ea7bf038c07a9375090e40ca876c15b009600e402f8107005200c4a9a902f21da40c421293df017e01fc07191a92a9e1f0c2bf95018a6a521a9efc42508da121ca99937d81ea40ca876ce251c52056c08380310a961bcc28c90ed280205e43df901f0f660b8409650edaa8616042e7954aa1bb045c0cb8fc09197020c211843f0892112c2229031206640d4817816705fe232c7d042ff889640d40b3843f2062108c08390ed05fd232e01c805f0052045c7e0819d1dca4fb405f8f2508da03aca9944f98a9e55da19bc02f26f9019e19b80671f42045c7e0811b1ec2017c0178031032e13e48178445272a17eca9688cb09fa07c423682d90e1a4f7ca148ee489f33d840338fa1022e3f040cb8163066e017c0838023003600bc27c90dd206611240458173206a140c9be94d901da039c9c1d54d1dc94df6027804d2062510c80250dd80ce3e8408b8fc11ec203d488e903502e6112c86e511d81ea065c0b18107223913e67b080671f42045c7e0819702c60cdc083808300fe038c27c903321ba40d488ec5030b7a53ea86ecf6100ce3e8408b8fc1032e058c19b805f020e437427e954f29b215fc027854d206143760338fa10ae715242be44f981c601fc04181171f82065c0b1805f020e03f4792804929b213f426cc503206a4e0c81b433780ce3e840188e251c52108c86e903126fa40bc217842d206a40cc0b9854d09b2550a033c0311c4a38a4033903126fa40bc19b842f085a40d4a9b9032866f019c818843f1ec200bc01884f90a9615cc03f833703da07bc169911c866f00a4011801b005e3894714957724560bf419b457382b6012c01c805f003600c488194010f8615cc8d4540182f24466083813f290e050c29a9121244915ce21f80f501ce40cc79284a9083615cc27144f9805e40d40f684f90bd23d847148e2500ce40c49be902f0a06056c025803900be00a416c93e90f6e20f48d483ed01c611b405f80ed1dc913e67148e2500ce40c49be902f087e3d840ad804b027e00e402f8107005e07c416c82d327d21ec43db87bd235213e488c8619244a050a27cc02f03e210fc0188e251c5218fc07a80e70c2a40cc79282fd095213e420d537d887e00a4011801b005e00c49ca85fb057607c4169870d26fa1bca033cf6102b6012c01c805f020e00a4011801b005e00c486e8067206a50048178445272a17eca9684fd057607c416c870d025a14b4a1487b709023b948d4948581e240caa00c15b020e00bc1e78503273a4fa416c81f10bd20fac8768836a73b041c3d890ed8f7a5442033d0dd00ce3d8422588cb205e4e348768642a71b04fc011801b005e038c0458179203e489418b820f01ce5552876c5e9079e056c025813f0072017c017878300da210c41483e907d611b427e90ed271a084c9ccc33924494e36225860b081e14d42be50ed889604fc03f8179203e489418b8213041e40b43058297081a3c9424d849d09be40ca86ec429084a40d4465902e80cf3d840ad804b0072017c03390350896232c81783cf21ba4e34036882921da17a41f584fd206e)) (q (ReplayFast.packedGroup 6 0x3e4792414b884610d42139039029640c2226c199012200dc07a815d00961e0c3c787bd0f92477c0a18145030a060ca6880b709da0cde90388272399052e7128e29085a10cc817903526c6152c3794125a682051424d85350835024e236955c80cf4df419b81171f82019c81c8093206a04947b0814b2066113488e902e8f3b0ce480f444d8b7a045c7e08197020e53ec2de81171f82065c01c805f089a10e481893a927c1113681b85bd022e3f040cb80312aca43b42368ee5012205363ce80b682973d8419b81171f82065c9be80672072024c81a8437024a00e402f81070062052c772809110a211040a6878f29b2477c2269564829b008c00d8031009e01248188f25095203f420d814d011521469be833700ce40e40499035086e04947b0805f020e00c4817850329b2013c818843b26ed052e7b08337022e3f040cb937d00ce40e40499035086e049402f81070052008c00d810110a240bc28194d9009e01248188f25087612a4045814b01b521460808850a73b03d407380ed20663c949cb8ee4a6fb4df419b80ed1dca4e5c0738f24a72f06dca37538d89fa140c81790370872558c8768481290a3b929c1c43b0952106a9a6c55506ad0cde0339039012640d421b81251ec2017c08380311f42012c19b934d205e140ca6c938d0a6a14dc818835786ae10ec9be534d866e3e840339039012640d421b81251ec2041c9a69383271b04ac9d887b0a70710dc9c6934d00964e0a9c6d34d009600e402f8107088240cc07a878323521ef43db814702520c9416c9497203d4e0e81b84370072017c018956521da1204772903301da16f49b9d1a910e215a29a8d54502514d36025803900be041c01885350a6e40c421c841b06ae126c253879329b240cc42e855f2aca11b4266528b890240da8f7c12b223347bc2b34e278822232e426806c90a300a43ca48058c161834ab3444d88da02da19bcfa10096019c0499035024a3d8419b90310a6e11323cac483017d1c3e7728553aae240da226d039206a10dc01481a10a0a154c7729037089a020cab843379f4200a419b8083087610e4819902f2ad6185404990351ec2140c0258067207210dc092803900be00bc8d4878f0f6e20d49f483ed05b217a42f681f11fcd185607880eb27050cde7d0804b00ce40e40499035086e04947b083370a6a154e01c805f005200c40cb81a10a0a3f04772903720664f7c87685bd0ab10cde7d083370062012c0339039012640d421b81251ec200e402f87c323520d5e20d84a72a0e40cc0758f24866f00c420f841b09363e8402580672072024c81a8437024a3d8401c805f020e00bc0a184a72a0e40cc79280eb0f06479c9a080cd1f8209c41079005063a40b41ab903a8127049403390391ec200e402f8107005e00c40499031087a0cdc81980f5086a154c86e81a11f423b94025878323ce1ef40a281430a6a106c24d8615041e09c4066954c8c2b48940bc95728aa7019c81c8337206610d407a8093206210f42ae81251ec200e402f80310a8a106c24d85531f42045c7e084b50ae73c9402492cd2681154e07a803900be041c7138e2300961e0c8d494d90f7a1edc0948701028a050c274871b0a720b0c94544ffa3521f640e44337812640c4131c0312a6d024e092806720723d8401c805f020e00a4027842b012640cc223850504c63e840b9954301c64ea4a6c87d709fa0cdca97426380523d8404990330a0a111c09281070046006c017826301c64e34045814302f21efc80f87b309fd098e049903300523d842828067207210ac02781250072017c08387830f7a098a282c1a11dca40dc27cc101298d098e0a1804f00be019c81c842b024a3d8401c91a90f6e041c09482d9064a46dc80f4093809e017c0339039085604947b0803901ea46a43db803104c6021c03f8179203e024c8178505034213e2282c1251ec2041c01784ff82520b6417081ed1fcd13e67729535206d024e7b08039009e019c81c842b00be049407a878f106a00a404942639ec200e40278067207210ac02f812501ea1e3c41a802904c6550c221902f01270f3cab583e900ce40e4017809284c7020caa7826289df065c0e443378b7604947b090dd0391098e027805f00ce40e421581251ec203d408382631f424374a6c829789fa1602131cf61024a019c81c842b01ea013c01c805f0f061ef4131813f080600bc19c9225226a084ca08857e84c7041c0a1412582c63d82049c5e90bda07bc7f340679ec2058c0498337024a019c7f38f610072017c08380230036098c81a844b052e022cab980e301f2040429a8f25206613bc4598fa1022e15347e09031012a109c966952689df1efc3de87b30fa604ac0e483d189fa16ec2c0429788960cdc01c805f020e00bc0b981791f42407c17081290f621edc8f387bd0fce1f8c88c83bf206240b41e884ef271a083c8d48271052e3c940668405116513be083845382524f6c3d843d1a00a48949a6426381260cdc0928f6100be041c018826302561ec43db87e7107a0f44229846d05fe40bc21794f5100a0fb41f390310bd2005421f87950c7e4014305820304e2039c07a8f25206612a4a5744539ec2049419b80930062098ca4583d180be041c07181012a4640ca131c4fd0a0640bc81b844509160fe2049cf61024a0cdc772809304c60f4481a816709de) (q (ReplayFast.packedGroup 6 0x8bc7f38233203e045c7e0950f0f6e4e748d44015809e0d5c0498fa1021e3d8401c8003010a020402f8029002a3c9403380db093612ac81981151fce08ec81c860d0822212c421883910d61e0c31a8155099615242b49034822b0054792804f00ce045400180810052036c25590330fe2407c24d835701263e840878f6100be041c17081290f6e1854a7e411581263e840878f61022e3f040ce81148fe3005479280290006020403380d904e2036c24d805f047209047f3903903961fc2033c093036e3e8200ac0931f42043c7b081171f82005424d819701263e8408b8fc1009e0d5c0878f610072000c02f80e723521e4c3ec879f0f52019c0e4401581263e840278357021e3d8401c805f10360054205884301ce1e0a40dc04f06ae024c7d0810f1ec200e408b8fc10006020402f802910a21044205860d079e40e4817823b04823f9c80f881b23521edca8780bd033a3b9240dc003010200a407580e5103521460498fa1022e3f0404a804f06ae043c7b080390006020402f81070052211442187810f060f3c07580e5205e206e81987951dc90d5e0498fa1021e3d8400180850112059c81a85492ae5024e00180850112024c29a835702c21f12402c32f1036050a1abc0930006022429a808506ae1f16ab990348967106ca98841e823f047c9c94357812614d40018089006214dc818841b0966107c3e28fc1023a04441ab82330472090430f86d929551416047850486af407c0498537206200c400180890a6a106c25390330866017c02583570f8a3f040888f61007246a43e1813f020e050c9128317045e40b47f3830503660b8456347c5812614dc81880310006022429a841b094e40cc21995071e4a126c1ab804b027e017c08393410f521f043c9814300763f9c11c822f24491e7631c85538d1e438a2a5c003011200c42819565251640ba282c0e5016d13661e7955a822b4fb477240938096017c018815d01263f0408f811d02223d8401c8115206603d40a594d2822b024c7e081111ec2057408380290a0a521c3df87b3025613f426c8115205d136627e8003010a022426c4125886246a208ac003011200c494583f88127041ca4387c50fde049479280932066045425580030102017c01480dd04e251c481683bf203e08cc11c90051fce0c7417fc1cb0401045604990330096057408394870f8604540928f250f7e1ecc001805f23c216ec17f902f007a46a4212903109524eba17fd03700060224018848129e60fe47b084fd279d024e025815d020e521c3e181150f7e477c001808900be00c407a91e10b7a40d481b8263205e54d428b8ee501260fe2131c03d085a46a208ac0030102017c0148031032e06647b08ee5206e044c08a8553017e40bc243803d206603d41314125820e521c3e1815d0096000c040805f005200c40738125032e06647b08ee5206e044c08a8553017e40bc243803d2066098e0a591a8824b039c9a7849b020e521c3e187ab0f7e477c0ae804b00060204044805f006247842dd80672062106c2a290350b7a53d4819902f206e120426e40678b76025404080890bf640cc26e846d016e4adc772400380be041c0188067021e3e84025815d000640cc3ce8f2501ce21440929035100a0404772803704c640c42a594870f8646a421282ff205d152e0bb854a84c7000c819812504c640d22a5c5352ae50496428879d1e4a039c001903300ce043c7d0815d02223f04025805f020e00c42a59031206e53cc817803d085e53d43c187c323ce04929bbc49b0835152e3ce8f2501ce019c0878fa102ba012c02f81072a221f0ca7a854b205d21463ce8f2501ce000c8198067021e3e840ae804b00be041c21d8447088240c481a902f2a2253d43e1479d800640cc07e879d1dca4adc98a479d80ce000c8198805206a152c817810f1f4205740888fc10096017c083803101da06643ce81c929ea1f0c0a295110a6a561c81848058046006c0bb844701151e762a5902f007a019c0878fa102ba012c02f87d70fb21e4ca7a8423206a05dcaa1454b800640cc033803105ff53cc81b400380ce043c7d081111f820454089805f020e00a4018814b089a3b943ce803d205e000c07c855280071e74001854b207200c40338113022a052c07a81111f8200bc79282ff206217ec24e87a91066201420642ff8f3a00f48178067006210e417f83f90a4640da17fc79d007a40bc083805f00ce04447e0810f1f4200c408981150296113417f8ee48f3b00c40338113022a052c07a810f1f4205740888fc10096017c083802f0f06479c3de8143028a14d43ce903110a23c949a08eb7093609c420d820f010e4e6288ec43d01152146083805f00ce04447e0810f1f4200c408981150296113477280f92b051e76033810f1f42041c0ae81111f821ef40a191e71086152c81c805f0062044c08a814b089a3b9407a8023003600bca888805206a05dc2fd8f2501f2022c221902f079e103424d9361037640b418b879c8bf70254a93454b8062019c0898115029603d40878fa102ba012c02f81070bf61e0c3de854b028a40c429a9511206a05dcaba45fb80ce00bc018803d007640bc7f393950bf604c40f8454b887e041c02f806702223f040878fa10062044c08a814b089a3b9407a815d004600bc8f387bd0286051429a94430836489424d91232682) (ReplayFast.packedGroup 6 0xb5cab986b30d5a16e4899855b029e02140f68641227d55ce022824f0e5e19d41ea83f923962b5602a91ce95772aec1d08ad4aad719043015569a86619043005565aa8a02242229564aacf4ee41fc556583da180aaaac62522dd554e33f826aaa9b5534592554f8c061824222913caa9b169c3ba554b86720c2aaa3c0fb057d534638d85db081253443ee831d10d214faaa2c609286607b2a9cc8950c2154de3898cdaaa6b093c1d68362aa67115432c889b238621f446b5531a2d213b493b88d8aa5f501c877552d81360302a93d16f2a47227c45452d98b1e4b62877c2cf21dd54863839435059e0d74877c813022243bc9a9830890270b3ca0281ef010a08e409b830886430c841408801102505460b88150aa27093c8945511821e0542a87c715219e43c48ab8651237d541e38a8c2a8c371a6c30d5503808601ec020807906720c12a80d33b060d53f6a0393e6a9f71bdc67a54f78d2e0dec1578292a9e70dec15382452439539619283a120c153761b68735118e43c41cf8715237e19448e0538d918e19449c6540f887e106a350c6a10c4e186aa03c02b005e0632975c6d50b114a4e1548245281e09aa8e0d29322ad0dce1b991c125d50dbe162836f280d53462ed953894d7157453553bf82024efa96ec72f25b92bd633d8af4a72719ec9c947c5885e1f128f7c16329f5059e0b391eea98f1094a99480582be201209cc175027152be03994e4a933013ca7e534b82d64d2a916c72f245948be02b922ea1cb1154872539d8e2a4e72458c367116117fe21485fea1ef10dc87b461b8cf6186a3acc3690eb1478608691e0889b043422644ef82ba13ba9ebc15d27ad4b5e08792d6a76b09049da53c188964f029adc64d26b549562759254a7330b249cc53958d524e52a16c697285943b621b90eca073059481c548b82ca543a2fdc0eb0bf509be077826ea90b03aca93547188625482a37c1612a2151ae0b59498a88703eca7b53d182c64f429b7c0e526dd4f9611093e4a717112c9c541cd8bbe07320a5c38f02954e160bb9384a70f08ec9c3541b846a510aa0cc4432a6950060d89502a7d30664a685363888a4d8a065c0e5019522ce11b81ee915f056c4594899846222ba1ebc3d711314f8611e888c800f0124003499b8872266a9efc0f9295d4f6e221946aa7631a44a0d528d88724a32899c4392265446e021911aa73b0e9ca0c9142a733091c1d3833ea72b1c7493e52a186ce0aac4584af5a54250b2169c2d315e94e4e949942ca7231d543bd48b1873a22c445c538da1e20cfa9c4c4e122ad4d66322864b26b14df622585808ebf08f43af5377846e07b22ffc161079e14dc1f585ff0acd204645a881106414d9608080c2a69f1c24303534d888e15f296cc6910ea5149e21d84a70841145628a85270de518863908620a59f07b496c81eea56f022404182bea51708842f681e583960792912c0fd0956474e0d89244a30b1acc25c50f7845a05b60b68792a1db05b42b550e3807a20ec3c9800907cd437607f9182a0730b8409750318202121c9ba501fa50a18e2802c02707f53e8611f90f69e4b02a405386749c53120428b95629c4b02a4235479582021e52659d18504252bd6168803490a308fc321484b813a02fa424c10309bd206e0e793888fe312ac3f1c0fd09b91f16abc83e68f471cbc8e9470f8d620ecc3b7466b85a20b4c233463588a211d230dc2ab0d79185693a82c3259d15ce21d841c8a974d04086861a8543020c9b24299854219ac14c43e386ae2bdc2d68cb286af169c2cf85a315e90b6e3468848829744a4383811b8cc61d4a08cc5e50bc20ff208ac537211d024e05e849080cf07847f3405f8212537200ac15b2721000e0018089010a005429a87c5002a14d41ab80931f42043c7b08039022e3f04001808900be00c408a80670a9655942af903308da40dc8768ee501e255f43cf87a30f26217c02784cd26ee40c208ac429022a40c2033c35701263e840878f6100be041c0339031009e04649ce94d88233024c7d0810f21ba3d82033c0150a6a0d5c0498fa1021e3d8401c81171f82000c044805f0062106c24d80670ae600c40018089002a14d4a8340678062024c9a68fa0802b0054818811506ae024c7d0810f1ec200e408b8fc10006022402f81070062019c81a8119205e046c0a5822f200a01348f7938d2aca1e3c236903723be55fa0a5c119205e046c0339035002a40c408a835701263e840878f610072045c7e080030112017c0188fe702964e34ab2846d206e122c772957d0f3e1ed43c9950f009a407c119900482970464817811b00ce40d400a9031022a0d5c0498fa1021e3d8408391ee8237024c7d0810f1ec2045c7e08003010200a40ce870e8233024c7d08067206a043c7b08503002a40c408a8357022e3f04083819723dd019e00a8067206104560498fa1000602140448115207210dc16d9034822b00c40498fa1023604640a5903300ca0d5c0878f61022e3f040018081020e00a411a823b048240147f3901f05c2019c81a854b025a1edc3d087e32a0a0f8cabe842f1dca1e54817406781263e84001808501120b6a00ac0931f42000c0428089006238947148015085210942159035205e40e49b195730a9e4fba00ac0931f42043c7b081171f82065c0498fa1021e3d8401c805f009e0d5c0018015200a))))) (q (q (q (ReplayFast.packedGroup 6 0x1fb43e14ab98006466468f86f9170e4544463919d0b4648346664aad955a0a9c55c4bb396f20a9c5d95199a332000aac7c5a715c1562e38587a2aa5f0efc8205199a332169c58751998df219ec39988c7233a169c2d1920d15f131068a89199188147a68f481c8829b02440768199029950260858128a25f44bc0e453e7807200f428546058d1e18128a4c8c7233a4b92620c383281118ee0be836b188107669f382808007076469181d91a8e563c6a5858f171a0abc0018c6b048e19fc348863b15361ca4275817d22920d14369958b0d9254baac5c4bb09aa335434c84592b1554be27582af0b0a21f443d87f91082554c0568491034254ba8a4c67f104620943fc88612302554c2c480ad2291563e00181d918d6329454d836b1a4605f45e088812386561461f4c41ab0a3102ac6c7290592481c38d8786ab17548c36055898c9e1622ac3c36b048e419c1e092a6ab0b0e6c9645581802e1f0aabfd177103e55e62c495778cae0d0a5e0c17d178155ce0148136aacf03d48f0554f823e064aaa6c0850c851f463fc826a834f2f043e881a6aa8f40dc1368efaa293113c3279149092954be1f0850aaa4346742c454d1a19252caa0bc6a90e3a187a9f1c79327c550162758f70905b20b41e553e783ee187a237c46f0d814c061b58369141145c601680310329451608f8194a0d31b4c44d506781661a2c135506381fe02fa7f3cf7903423bea7e3c68b1135000e0ec800287ab0f542354fc182ea4de27b8c4590b113d8634c91449817302c1928c3c99470be48134c0f875e4c025e0c4eb10252aee7e381991ded204e22a85888e7b0d840d9835a8007000c3ba426d81fe030a054c65b0cd2123a001cabb01521cbc27e8c0f00060adc127826d0b9e163c39e874110260b3c949888baa5e0d82409d0c929660adc27e81e9027a2e3440990611c8a419c7b882910a0619d483183d507fd09b60548abb1116000c60782b704da1c1c94984fd2a5d09b65c690c904d9222e55d80a90006303c15b8b8d049e43241b082cf04db46c40f4881320d1000e2e28003181e13f4445870721de4b64019802f07fe50140ed8b8d17822a5c69b8ca3070209b25e0c2af206e0e045468a6107ca411a445c4fd29262e344099037055e302454b833303d2049c7b84813a82e45c2001cc0f27ce13f45e0858f0e7a222c167881306c200c4014824f07fe030410580031ec20e0454d4f619706282c5ad83e5034a3b9a445c1f31116487c27e8b8d055e000c7e08fe702763d840cb8a8d03c228a25e0cc0f17820b3c383811b82360d8290fd21f282f0e041be8b40981f1d141c78bc1282e0d3486491b1181d505e54d81e909fa432409e91b1227d4cb634d86bc97832e346a382af066607a48134abb97822aec3ba52b7aa8a55941fc5173805a45ca949c3ad2a253b9677281991f81487e514837b141545c61bd8a2897832f041c787749a7b01b442f84cc978302a45e08d3d072d43a67b581971f8534f63a28d3d069a43a2404c809105943a6591833303d213f487490c9027a27cc89fcfc7032e3dd2874c33303d255fc5584d3d8e8a34f2105c20b25262e225e0c39701521d145e083ad1a7b0ccc607c1e920dd2f063a2888f866607a415b8d472afe2e320f4cc0d064a30fa054c0a903b31dc4aa640a987320764a1a80a909fa07a469e8b8f111e093ca89835f181e07cc0f0837b153a524c874488f978e0e8462041e9873255e492d86df25b213f4a9081e8911730245c48a971a6e0e1c65145b980ae105c01a406786f6019a0ecc1d90c0616e231bc1012305180e2d38b248be3446c14d82a3046e551a2dcc1d90ee912be33c8627282e222c2f8428d847e0afa105c2af054e2f020ecc7450e861dc405481d9049e55e20ecc38f06660e6427e81d906c6303454d8c3f164e049c192818702763dd20ecc38f164e0b5c16a86ef0dca0b0427e932d0e5e16942d0957903b2223c6a38c3f1a4633546a08d1109d61a64a6841d98d5a19d40ec81e9981a2e3469d8a9b070e32920ecc1e900ae076425741e98d5a188c30e80550416190c0ecc07d08c502a6aa680a9157503462758588815302a43b88745071e5604127839909fa1a34381872f2ae654d40c381890276180c0688c0d1a8e2e34ab38a9a81a31a34381923903b2553ca94937703d20a8c06882be83b31a34381913f051a4adc01981d92ad20fe40f485b88c0717843568675243e180c15f807700de03441519577041a45c2301c637046e180a90fc5e10d5a19d490f829b2a5255dc10686090de601141ee5573866613f434687030bc20b54aa295652ae61ab489f8c0d1a8e2e3461f82af064a409aac0c7712af155fe1579026aaf32f141d08c3eaacf049c1578f6aa5270aac59b516d897e4092659c0b3252502a60548abb8b8a0b6a2dcc2bf02064ee2054c7711576093c1c787450d1a1c0c2f083990e5e13f4aba95452aca16e43728363196602a435986ad227e0a649f680a1248a063407e80312acd02a633a829b054602a41ea910f22d932ce6599577aa52185c30145b9871e0e643b88abb09fa1d142dc513f8e061a34ab2913d26ee44fa2dcc7030d1a093caba95650ee217242e585b8aaeb0b54a0383628b73093c34687030bc21cbcaa280450b720d8c37988d5023e0f7494c818d0cea026c9dc45b98d1a1c0caa285e10de2) (ReplayFast.packedGroup 6 0x2f0c66984c3231e4832283c5ad0b5e2eec33c86d90e1e1c3437a929f119e233446388611082467461c84eb241a2ea465b86a12b76157c66586250a0e1aa430f85ed10363ffa61ccbaf1956130cad94bb59a42347c68a8681253e233c4308bb52b6616bc2618cbe97771c2c61c870b1a722eec1c28a8a9777317c3858d390e0e1b646819685119e21849c98d270efa34d48c3867b177656cc2618cc70b5e2c6a9c9c5a71635340e3858d390dea34ec1d193931a69317e69c870b0dea317c1b68d031a761c54aea4d038e1634e462f870d1a0633a2b42cd390dea1cda681c36d0736434c68185ad1635482e21f823b0c851846027804d0c214356001877c812f13ac46688c71082467428492e521aa042c094809724161ec269cc70b0e0e34e2b41c6a30ead4e269c488acad03233c430861aacff1d54001567d8c4e34e223cc25908f159ee21e841ea47b1a1c36686c3247a4732b3cd307002959de24e8fbaaceb063c7ef555988925562b39c4552a6159c634b9530acdf1a2c872c0b321c959b61578f609193130c33d85bf11921ccab35c4590d4654c245ac2c30e0222d2b34c2ab048a554ab33c385100559963c28738acc7145c24c56618ee24a22b2fc4b901ae16d20f1c21b03c54ef63e087eb2779597604780c6acb7110c022805101f61d7ab2cd0591ede140c8255657878241cab2ac0c1018654b4136802900fe04d4874564d830e593486490dd22163af2b26cee31ebe59348c1565380064a22986c37d26195946060952d04aa0d82b27c0292c9b01fc09a564b802e1f3c0c15609a1c20e240f0960911994a9612792a4ac9313b48d15647a3da4fa2b15c36b2c5557b608494d88e7713b439d55e98bc257b2ad4c6ef2bd156761c095a887c710c4ace435786ae0f8aabac2532ae94c061b69300ac231c4cb08558b8bc2562a308c7110c2153ee37e94fa8c2b1bec30a56458102190ab21c16329b10f5605283d4ab7b111c26e46558e3a56f21a2c87b110222dc8e186550689590625d8494a48f1c1c9235637810e58da0eac1d5042d58fe0d0936eac7b1c1c944453d809e012c29e563b89d613a467f55b18d1a56c2b1cc78d067d4aae04192aaac6f01fc26f5635910e16fab19c69909861aeab18c3e10c4a49229b5c10926d558be124833eac5b169c4f84f618cfa3d82b15c369141558a61b5836d1539589e3bd90f8a5930dac96452ed903e45dc976558189861b027e3c6a31f8d07f60fe9580a92b0584a4a41338e1a14a429683f502654bb69768588ab2f1a1cacb56258cd2125ab11c7290d4a092444d56218e0e1d3a780c1a51e0131d626184c718e9587e2218530a4a7494c8ab535ba6b65842099c133011558761f08530a5c34b84b08561b886e1e4aac4d1c311c220948c084ed2b12455ab0cc67305394b260be92c8ac2f0b641c852ef88aa1a2c977561582fa204ab09c6a317bd58463519156ac1b1a94b0655d585920e9caea560f8e421ab430f560d8d462eaa445c5931115582e9ac91c084d309141548268a8231ab4a0853938d2e4e4ab04c80b05cd16e62dc8622ac0b196cb02531783624c5ab03c67b0e6558169dc84970882138a968c1ad25a1580e11e9122a03b429c7de831d2039105620a83deac03014c02881bcabff091c9ce55fd853208d493055fb82e2054aafcc44909b92bd634b8af4abef092489c55f5871e44a433192c0abe71ca41238fc788a23f1a270c8ad09c245a2af8c69722d157be7928192a0d30dd4123867f20d157b62f186391d5d44e63538451113d1a7689c88da8c231a7430855eba47a4832ab5c679113555960f695652ad5510e1189442abd31b6c2f0911b060d579e38f86f2abcb1d643f955a785e21bca19ac81f2b4e0cd2af1d26920d554460b79510abc30e9498955df8666420296ec72125b945d68ba9116aba71944ae95595ab2a0c1aaeec4e12419576e839874520dd57667ef81971f15575e86f95848daf1c9436b55d5a6b2537257bc729103e2bda951d2a31159574e46c9156aba308bc10853ffa7fe231aa0ac3850e6d3d667ad87451eb14d6e27091a28daf4d6c36b88b72386236ca0a535b8caa4d6aae7d093211a140c7bd55cd8d120e0c8e055cb88861602ae4d08107924172ae3c72d0d62467a8a2cf2522894e9e04193a6ab8b3e2c0d08f0e960f0adc82e4af7ab4e22d21f1c3e315ee16a458343e38b5e0f8a200c4410801570e3b381bc88a704240ad8452a4ef194c93b55af871e56baae0cf252a9d56fe43e88810ff2470cac3488b871e0b6c383838f02960b3c3a983b10cc6222aaa6d37d08965532adec6a90c3956ee155932cab731c0cadbc68d0c1156ce15595b2ab6b21ec88b55b38d361b02ad8c04500861822ad7c3af2a2556b61bd94e4a4d3525c934518f85561a6c8c755abab0e2d3a3e8c68922a20a9c12287d1119d4aee1d092baab53091415390668e770db4391839b05921c6c39d50d385921be48695069a0d20d12ad3c6550da60cfa869c4e921a556963bf879aab470d8c1af82cf072d5686a979026ab3f1a3c249559d8bda0fa231ac3e50c69566e3988774ab33093c1d6835e95730b3ca9a400380061cc455c8774ab2f114444d481990320cba869c71b21a556560ed8266a80b05f4a025593848e0abc95381992aa55646878919d09d605f4abc519980aa015c31147ed8402)) (q (ReplayFast.packedGroup 6 0x3172172c67b0e690a064128a871a2a02bc62e836b02fa561461b4267a302237c44091c3073e1c2a129c6230c3e0f64a07414185aa094c1b140af815e2c4c13383ad028254d41678333186e2ffc192824f06be576c1cb426796fe2ee415382e504ce0cac69786a5186e22741c782809187027491c489d9a5e1c543528b7f015e34b48ab88d911371e144524587a4723c0a195c26706560e3c6968b130b5a34045bf8b131a2a2294463919d2c9216bc662432b97fe0ccc61b8b1307622dfc5dc82a7015e0c9415b902084cf2ee41728b7f054e2c4c0a080af186e099c1d8835d205a0b3c98191b129ca2ffa133cc3705ca2dfc1538d2f0d4a099c140c29317fd099e69786a5186e1c541728b7f054e09140578097059e099c696868922ae230c46e83230ff25652133c141059e0d7404b8d2f0d4a2c4c61b871505ca2dfc1538245015e26c44d6889b11862374191832b0ff2200418392af0502076c0ff831904ca099c694868b25ba053481a94cd1f210b965bf8381150d050668a81411a5e434c61b82e51a5a2dfc5438381015e34ac1578587205a0e3c5ff8333064a40822c3c1411a5e30dc1728d2d150e02bc15b90dd21925344ad7910b17fe0c9477981a11ee50b960a08d2f02f62dfc45288c7233a16142c384ed08b20d5a0e0c77b0ea10506057814111b245dc3aa817b1112161c9728d2d08aa339c64a877b23fd050644e8c36815f30dc1d18d2f23362ee458985ad1a021c6c68a84ed0d62093c1cc80af17fe0b3cad78c0f02f61df48e485af036234a42c28cc5054621f434f840903ee54e2057cc3705b20ccc4d689b116260e8c697919b17722a1c05782d9072e05046078189030e45ac0bd8325058616b4680871b1a2a13b439386b106ca093c1cc8b7f0b5e06c4662829f05461164152923903ee162443e887b0ff222540e080b3192a1a44ae38463041a34a40eec69f2295070616c82651ac222dc172964c828326c458989ad074634bc68a919b177216b468084ed015e2dfc37286ef230e16bc3a18cc51a56571c33f91cb192a12fc87240afa3362ee4127839916fe26c44d689af135650d41ad835f2a260b5c61b833317fe0c941d1837b1a5e2c4c35885ad03124b440d88d01150e00d47d3829f1e5a0f340a081c124724ddc7788ff3015e59740ee924ea3370e8461b518f8e864b0c35e51638276524c98e514987621dea8a1c68724e9226e1d6889aa1a70ec458950a3813600d282bc17b08b24b8281acd011a2a0e3c39782cf206a13b482b918111be57845dc92931625415e1c793b1239a325281ac7110e2634a4a158d009fff1c5461b4fc78daa1b34363836d073e4d64b05938d0e6934e6b148a51070a31b2693c097008601041854d0f812e01ec021804100f2552a67ac1eb19a7446c311920b0c3d2a7e1578a9e98bf40d43a29056972f17645cb4c398e5257da2f7c6810bde4a7a5e1c673091d2eee82585ed1fe12e561d183a517292ea694186229733467494b4b978d0a4492569c3a315a52d361ba8b4c963f0e8c44e4af5874a4ba244dcbb9231a30da3c3cb97074e2e6223cc85308a211e47e3470d8cae11e2385c75d0eb619449a34289a4a248320ecc72505921e1c8a1409783b2347c14480970dea1c2c57a8c348e170e8c61a47078c4e2c7a251d19315a10a260ec87071a41076604b870d03b20a2467885330e2a30ea144c289012e07645dd870d253e231c867950723410a2604b81d9177630e40ec80970a661c546818c2f0b562b420eccba9012e1c945dd85d90e0e1c3467a8d451a5a19e434b81d919a61164261920d2a6221f48c08d0f10b2218444d88df093e58cc25191b5080618945e194111a7d076604b8ba90e0e35145dd870d0eaa1dcc38581d90c7234fc313859521890766355809717521c1c6a28697177619e43868cf509d61d543b986df0db207645c582af051245bc45588a922ee1d649728c6902f654d459242898d5634b467a86251a4e187c6878577187a157c82c83a30512428a0eccd450d2e2f0c91883a50eba237446c880110c245dcadd85830c4a195c0ec4ba99752317c38385a51649349e3128627083234fa62fcc5f0b3a2ea262fc09718be340c5d485a51611340e389853298bf025c38686f519e230ac1d18af49753025c5dd87070e1a2ea404b8bbb0e0e30e466995dd012e1c1c8cd83a3187930e6340917b253e333446390cf2326308a5d4ccf5250232aa283c6970eb9025e5d48c5f0a0e2be4357870d16062eec61c86810e0e0b6437a86d921aa168c2d4876f16262c24587839927ea157c0e181c5012e0db48698ad098bf141c58785070e1a2c0c61c8bbb0d021bd4af54c398a0e1c1c5924ba9964e141e28387071a962ea45e28c3918d60db45dd9211118e30fc1cd8a9b0e1a33dcac88d2298731c1c6a5870d19ee2eec36f92932a6a0d94691817b229248425d4c5071a8e1c1c6a58bbb0cf21c3467b87750dea09c434d82ab175234bc9fa9163119e189431388611a8256cc2618cd5083234442bb82b7176b157c82c4ba98a0e1c1c6a5870d19ee1bd454d9415118e46742d28d23241a3352283c5a717761c1c38686f50db21df43878bb50b5e141c6668cf11a8a13ac350c6812841141e2d78bbb0e0e1c3437a86790a0e339c69695eb1989141e5dd86790db21c3c383870d0b5e16b42bb850719ea) (q (ReplayFast.packedGroup 6 0x44401a4361966e17845de820b0bce07cc3e88b9284af0d845c1838f04ae199433685e10bc618e49058e7d178a34ec6358b8d1a82196434292070e321a5415788231c722254430828f0c1e1afc6c98403093a12ec25c8cd49707301465085e11706178c5c2820b0bce07cc6f88c090c4e18e47294ca1980a3282662c1b5024132862f0820b0bce07cc6f88c09055e3884146820b1a56394a146cca1051930161928c0c92bf178c2f3823504250d86105895f1c8a1b6c10586ef06c207a2548c5e10bce1b6c459830692bf257c90f49cd9b7a37343068dc492bf1bbc36d820b06c30c1c68a94ce84af178c2f38271042e0d841db82571c1d1f4619281e11be10d861b083bb84e20ada1b0c2710416178c704895f03fe27341b08d01077633121b0c5e30bc207fc699820b0cde1bbc1b083651dc238846eb8325180a0e3c5c28d43152206643e84ee18bc607fc1538b849c13178c2f38271042e38242f185e704e2085c10583c91c15351679e806f2305095e6a08c3f03fe2f12105d32924621dd477091b104ae3a5499486650cde0ccc8a0800329a2482c7028e3904160a749f68d7304ba35145b851418bc219742f286db22824a241ff4ee1a66e095c927877b1dc14a0670b8e8ca4a7126c899524fa6521ddc918ceaf241734ac32c5209a41210dc21a8e96a4134cf475251f1885610a475251b58bc21794a314e179d36183470b4d519aa23aba8d8c23922bb179c2f081eea29710c421b8e82a23b37dca828e109d2b178c2f3943c9c8f05e419c80890b01354670f860d1d2934a66809534939f1d141cb49779e7a0d824afc977139e07fc4af42578bce17849a9825694a308f4a8d4257a23a34ac69493291d0e294412b8d510eea4ca4723948d1cdd391e1c08b709aa334a432e86db1aa2391c8ae87529c8f1dd46944d519aa21d143ba4d518dda1b6c2988a8d85f20cca12bcd2926523a1c5288e050dda178436d8a7304ae1dd43a28e470a620be451442579a524ca47438a5114e638146a8911d1cde1dd42f08a8d0cf2178c54886950bae4ec45058a611502095c22a952694a34ca4702866f0dde17842f386db09fa46c4737914b1c8e58ac5148a5121de0d828d8c4fd233636d42818ea51d52173ca84519b85f229b28a5c4fd26521bbc36d94ab1f82539a88ecd290ef616ec1494d379d5e3a242f68e069a534ca47578e891c0e17b46944d01830e06248b54c099a6e340460450e5aa8202f2869c44b20c143460d081991b3530de1208c36a0c308fc30f463f8bc2178c120863e9cc7359c72e84731cc518fe222863ea06b51cc6db47d18dee1f427ffcdd31bae09746ac4ff38896187a7d3ce371c0609746b84f9187c214ba7b8c48307f53cb62f185e50a9a107a779c51f1a593bc62c583fa9c8f282c0f08a8c9ac30b847004d4781f2022a6a2c65d0b1a433437686db05f217242964d35a9363aa2697ce071caa0b846db4ca18bc2178c0418ca09a57178c6954d2d88860462695cd290c4e3502694c5e11a75347e35c8e3c9a2b17842f388b29a1352747544d0183c22e22677ce030bda3a12675cd691bbe03b40b1964699cf002c9e84ccd822e53b2662ce47079238aa650c0810c793256a4f8e1c98cb4aac61dc44709c530de224861e980f111c8684b13962623625f5c67b22f52efe86185bd217d2c86590905c895f2fac6778b7119e612bc6754b87a0aa3ff412e8f0a96430f04853435d872e0d72549c2a7055e255a543d63522ee1e148e686c7248526468ff8580931f01c403a857e912f1aa438e919891271164a9842e587160b92141c245050522261c18689074a200c98948159322263c01a4811a49e47e23fec7450ef91e2e1e383c12115081618c82048787015c88e41dd8d4e0b241cd871b03fe07744498897103e1e2c40a92090786453220ac46107de1052367d19d1111196654981c3052519468f881dc85270a4c59043d985861c041928810852702bc1498a9286871a941ec42938526319468f817d06d630dc1a18825230222746848d1f02fa36542ce8ccc86870e7c1a183410ca21b5436791572afe2362149cc370526351468f8b870d1245ec2d28ccc85270a4c1d68a930cb20e3ca89465998760e8c6038333064a0df4aed9060852730dc5438d45177e30ec1d586a50e2a347c14986590b1a163c6789253194119665df92711a6a32546508b870d06347c22a85d90e4e091432c87fd2b3a2a4a64acbbf187658f46038333064a2e1c15b82a7204d0a4e61b8a871a8a2efc1498c3a98bb1c049864293a31a23743528d1f0e4e17142d28ccd08b22e1c1538b971a6a0b6c1b2838f0526301a61bc5a71a8d2a1e5498bbf18760eac352871527fe2a1a5dcc689071a1cd2543c385150d2dfe3c292d2950f2a1c39c4b13a2ee3652543c689170d0d1e276958925da574c1a349b189da3dc236bc2a5053102be0578d1483bb1c5c0ee428189d21c4c36b40af850234bc5bf8fff015e31741408d2f073e2a1c0be92a7238623848ac8d2a935f13ac94a489d873e1c4c276836b02fa1624ac495768503227466282812302592468085ad162526ae2ec956a913b16bc589481d873a4112385c67f2c72504a30fc5e30bc218fa195c32b1a550f6640e83d90d924d5a1ecd1570d862072195cd2f186e1a5c33d80af18ba0e9c38a915711b21e1454380af27fa) (ReplayFast.packedGroup 6 0x3a8c70188171b95384e21984cd23aa1592708c0cd088a187c120823f2891383e039861e9c1303cc0768d5e9bf3377c3c791df016e35c26fbd1f11d1e10dc7494ddf82d605746e44d818d72360424e8e2e9b87013c0268e12979f2f3c7484da98b4e168c9b04d8782d605a47274d69807600dc6ad4d4f809203342f18d45039209c43e987d923ce4d0424d91331a9e46a401d8dfd0bf637e26a7c219222637b26a2d1e91d6d350e07a94e29a8312743ed4d3b807200ec6ce4d339bd23a6c6e695671a573a94a788e929a5334d432c4d27821a525268fc46d07fd3406120912299d717842f284451de255ea665c4a92265331e21c8ef113353316a3d94a099433a6c24e8e9298c3056c9b54c098bc2179427e83ff1d3211b424585051ad930166658257198d2ffe0ad95ec8f5b1fbc3d6416d885205b25e7cea30a6e372a285c4e90a152e6e37685e10bca1b6c1ff83fb088614b242dc0eb0bc644cc24d80c9899a032442d4b939d5e347c74f4b85808a1bb437785e10bc6015c88f899b244e148c2aa812096a708942ac4b1d8bc217942208f708bdf1bdc2f74ac98bc2179404d848b257a55c20f1c053022e078a4e0c5c50e8a165a4bbc119010e04da4a5c2131c3503360668e8486374db405a40cd8636033244cc6e10dda014c02b855a902f5434a4842b382ee111c2bf40cd9d0a0acc0668e888bd7466c3a643d1821e45aa12fd573017903363a283d11cba03346d4866f0dde245c503836904be29344bb8d6887a303346d483d11ad235142f58dde8c1f121c9b243d1834a0f422f5c19b07a3205c72e43bb80a2183a159c77d1d11097e130825f05650c6e2e28e88856738b468a8df683c7179c2f2803f214506be118828b222506ae13089f4819b06ac72485e30bce0efc1e48e791c5a226470883bb019906ae0f191df03560acc716831b01e60f440d79183035e0acc71683c71cba0f0473c834d01e60c6c0b181e31ad217acb0b9380902f1d1474447998936102a268c22b27510f4608080fd1ad2361c2f5808f01690c6e0d781ab034235a48188e8486230a3c93642b394a206aa0d7cddf0216078c3d994a502c64d420d5c12300721bb437785e70bca3a54708804d102e06ac716821d02c60f0473c82b304e209e46c38051035e0c4401f80f9013200d466280d8862306bc74a8e11035638b410e804d063600e46b485eb19d506be0d58e2d1d2a384401c804d03c6205c10e81631d020c6c1e08e79056609e46c3805104e20c443c9885d0f66179c2f281af24da0284070808300ee01fc07c8035093635a4083934b09a24f441e88e8285673a04188831b0f261ea4336865d05660f1c2f58e891cba35a49f68d871d6e377ca96834d091e1d141ca45eb8bc2179c12e93531bed06ae0d58d8727c235a404781e31d2a384440b804d06363a048ef803902c634540d08df70a0a086c3c987d70f5211e68fc84bd03910ad6085894a83573a54708881708f20c6c0b18df7043603ec11e82b5264e09c473c81ab063a0a346e14479847a457218dc4230635078e74a87bf0072384402684791b86056c0f185eb0f1e1e6440bc0f51d011e6623c8dc302121e643df84470876205c741479988f2370c3df81090dc21bbc37385e30db61e647419481245e205ea378e7e8f3311e46e187bf02f222bc29a85c70afd17ae6e185e30bca108c18d8c371d0e10ac73f841f0baf14d4457431b8bc2178c18d447988f20a34716447981e6384410e8e11009a00e42f085e302c61e3c211881724ce3a1a197c08106710c6e9339202862317842f186b90c723a1a146c1712965078e110947b1d0d059602682210f1d03360b489c102ca033410f8d15035701346fb94c50396498a0b2c0cd02ca087c02685e10bce0c6418a8dc31cf24b5c0da81ab1b0e377c459816903c63adca6292cc819b087c2f085e308463a245648dc30632462c5648dc300d201942118e872406452c21581030ba639fc271849b0952361c06693bd0f51078e07380ed1b0e35a40da828f0132038c06c41658646345419783191b860c6c1888da91bee0b840e586ef0db60c2c0b294bb043e07dc0268d4f0bae27047448ac90f1e1e4c3c1806d03c61f7c42e87e710ea4474101828d0d0a3a1c30686270bd639fc58e843b087a3a0474185bd0ad64d2c5ff937309a613a400184790f312c762f185e50aaa107a564c5e10bc6108c40b918b1d0d205e211914b08563cb473f432f9b52059410f8df703960b8410087e7102e0cba4e0c0f31c5a039c0768d871ad2253604c92389297058c09447d1843e0c64100469585462e0c14f42dd9ca6381416e8e6e86c3039c0798d8084af189c32c420b84161dd45c2420b97262e6c105838f18d5082e1058c3f04ae0e841b0420b9726082c37787d10d2a2f3c35f8ac88fa3179c2f081f317262d4c33786ef04ae0e641b18c3f041627043e8894d1562252c68049c18bc2270435f8b1c96a730fc10585e118c21f445a94b9b987e095c1cc820b0cde1bbc2f085e706b631845a983a1173630140f987d1179d3016332866f0dde1b6cad483071a2a0a6a5dece53062a38725c9c257073630fa12bcc3f04ae2e162f085e30c7248c25c1c5e30bce2cde11882128d7f1afc02a86650cde0eb48e786be84af095c3ba496ba59a3ada35fc6ef1a511a56693896a8c1f01042f385e50142)))) (q (q (ReplayFast.packedGroup 6 0x66469446b781da00dc06685e10bca02bca2d8199034a331c35b84fd0a4647640278dac8d6f02bc8da85e10bca04641ff808708da163c4878289009e520ca668dac851317842f1806d23b2217c44184d3099a1adc14486331a3a34fca7d95ea851359f431386f905123462487cdaf26f2378a484c1a128b5241e27e891523b1205e6c380cd026246d490485e10bc652c440b94a7120e393c11689091d1e447c4cd855509fa4f5c6e44909845a06840768037019a17842f3804f27521e3c3cf87b3121213f4097903905b207cc7004909806e1e3c3d985e10bce179408c83ff011211b405b800b025207bc6b04907819a04c48da94b1102e529c0d085bb01da00dc3708d872412011437685e30b7a393411688fb120a3a3402793a90f1e01b43cf87b310ea241c27e855f181204646c6807501123334a3e855b2502341a483c6650cda00542b38dc70a6a014c0d68ccd097216ca482c0cd0bc2178c88f899b0aaa13f49eb8dc691f706840668131236a03b405685e329d223ec7469133096a2e1247dc10b012200dc2f085e5009e4ea4a6c879f09fa347c05b481781da00dc6c380cd026246d42f085e50a4604641ff899b010e11b49bc94e90122066405b879f102e4ea474785bd1d19205e4b5822d299504c609881c302621bb436d80cd127a110408c852d09fa205c01b80ed033206947518de71cd605ac1dd809f1b22394402488fb1d5210dc11691d891f704c437686db019a24f422081190a5a06646f381a51cd6027c8309448902f205c6b84133938a095c4dc4131a8f624f440b85e30bce04cc0408103042604c2099ca0302d617842f280cd127a11041fd846d0dda1b6c08c852d102e178c2f381331c1223ec10982191ae238dc4829481223e37dca41890f07763282482c817127a17842f280cd08820fec50186db11f635c42f190ff1ad2179c1098219010a085c0998e0902d611b437681190a5a011408783d1029e023406980b7120e325247dc133102e04c66b894a9102e3824501816b0bc21794066893d08820fec23686ed0db6046429680450bc6179c01b8d332902447c6fb8dc30f1e43ec8ef80b70a0a023404888fb22d604c408881f31ffd23ee0288d908267280c40b85e10bc62e0c099805300ae2264484890511f6273469585370c52353c6b541339706033449e8441023217842f283fb102e01140998d711a9f2e0c501816b0bc21794066893d08820fec23686ed0db6046429685e3006e03b46999481223e37dc6e1878f23be02dc28280911b220eec6f34d3381da00dc0b580cd008a0f4404680b723be3aa470d843702c9325664a91ec82671bb42f085e7043237b409981f0921f00dc2f090fb0f2609743cf911b2aba374a483c5e10bc6012448189071b26189c4874c95886e32546c94ca1806e17843c990fb0f3e0974282911b1af932562f085e5019a11041fd846d0bc637dc899849b26dd280e49e80cd0882280c8308e35019a0f2431f8e4e94071bb436d80cd127a110408c852d0bc217941fd846d102e35bc0768d2923be325401b8ea5194237dc99c8e1914060592694c0b70a0a02446c783bb1bc9280e6b785e328d6361c17c94391cce38041308a02994324f440b8d6f192a37dc7528e8f009e03b401b85e10bca033422083fb08da1bb436d81190a5a011402a8d291b1e03f41dd81af1bca38d4048822b016e37e43cf805b194204ca694c0ed006e178c2f385050f3e084c650c2190466361c9d44c958bc21794066844107f611b42f191331996126c9b78d8e927b3a8c74c80cd0bc2179432e88170cda12541fd843908460ffc27e8b9b28ea05ac49e856510e2325407a8d71006e3a4402791a9045a089c72894391c05325606685e10bca1974336849507f61114754493d9d3203342f085e50cba205c336849507f610e422284230112021c1ff84fd17363aa449e822d1ca2178c2f39439042637b24c6cd5b2872358a49ec535127a17842f3898d006e35a4a1c81f10602358c1e28d66927b24f4a41498d82d603d4a3a91d892d708b41138e4d287237f2474c5350a6e371c0db9510902f033458e881711cf03d474c48179c223aa4a2d80cd0dda1b6c40b852d0232020c8c188e59bce065c6d948179c5a38440668b1d0cca19b44b583bb26f2078c79e84fd00ae2264a5b84b908da205c6c98d2b1942263240bc05703c6377c9049475102e217c43a856b1d2e363c747849d0999205e336866500ae12e402a804703c6377c90494750bc6205ca54806d11ca23a44738d812501205e0f18ddf0bc2179c459881692d725ac199896b05f232546f3819b1cd5325670894b512d650e40668b1d1c2251d4a2d8c9487a3014c1e84c95819a2c7490480450bce17947528d3302d6014c0878d4f006a02646c9496b819a2c74708920928ea01142f085e30bce17946c3896b1c5e516c029810f1bd200d404c8d931a8a353c13888b31c72574464a496b9c42361c0668b1d1c2248246f3819b1d323aa47288e6b1a5208b418092391c06026415b803b1b2209c4024896a9c4338b409e805b09fa3882717ce2f296938866c380cd163a384490494750bc2179c0f98e209c5f516c699c0cd0bc6373469991e10a6a447a716c0cd163a38449049475008a1bb42f085e70bca1b6c043808500e201fc0ac811907f604cc27e852d00b607c4710cea9102f) (ReplayFast.packedGroup 6 0x46d4a6d8db11d2e03d421c80391d4a3a3c9d487d707ea06840e4443987ea033409891b505123a5c07a8133064648242f085e30bca44cc21c899b09360fec291858b08da122ca6d8db1099a35bc44181a110ba23fc3c943f58512033409891b5241217842f184d31ade0fd488f899b0aaa13f42918dc927ae529a1fac1330646134c44182891ade033409891b51d2e03d4904886f1d1e15ac23686b702320fd46f2844d120e37243cf8793299a536a35bc0cd026246d427e852329b6529c3c781a123be02dc00594d887eb033409891b524120a242698d6f02660c8c441886f1d1e15ac23694651d2e03d42f085e7010e02241fa937929b6529c3c781a123be1ecc05b80bb001604a40f782d91c0209844e794c88ad7033409891b51d2e03d42f085e507fe0fec27e8523010e536ca53878f00da06849eb890523be2134a6c8dc929d2002c00992f7016e14d425e955a89a7033409891b505123a5c07a8133241217842f294bd0916536ca5383ff07f613f4041843910de24149ba94e88513033409891b510d6134c2de8133019a04c48da92090d6e21bc144816b0bc217942b580390f1e01b48ef87b3109a1e641ff83fb09fa020c474890529d2205c9ba8d6c902f3a340d093d127ae04bc0098dc705b2103c9ee92808f33033409891b50d6e16f474685bb02d6011437086ed08da122c6b681a111f602dc282800b001e36349e88051199a06c42af855b0f3216ca2b5c4d30b7a04cc0668131236a482435b886f02d60c8c2f085e5294e148ca5e817507fe243c4418d6d08da15663c791df120d134e09980cd026246d490486b710de0a240b583230bc21794269846d07fe0fec27e8523010e205c2b588830f2615643eb8535127a35546cc92f721a2072249ec86f02d613f419188830ab2021c4828535127a516c0d08d6b0a6e4bdc6ab493d9ab24344a2d456b826203348da920902661adc2f285e109a611b41ff84fd0a46205c49e83fb010621bc0b58ac9262a02fc046856b007224143c98de11af61ea4a42456b82d636b46cd8d770bf615ac3d4493d90de05ac06691b511d236bc01c8558902f03348da8d43262a5302269c0cd026246d44358131019a46d4904813305121adc40b886f02d60c8c4b58977110624f43c7806d23be217c48384d31b5a37842918fc089a746d44dc852302ea046448793790106022426986b9057e375a4dcc49b1b5e366c269849d0d7235dc6d0898d81f6474a49ec86f02d60c8c441806d10be24f24bbc0cd236a17842f294bd091636bc6d6849d262a35da4b5c131019a46d4904813305121adc40b886f02d617842f280390f1e01b48ef87b310be242449e848b07fe13f48ec493d819a46d46b68d6b09a6127435c8d531abe03ec11e82be921304cc06681a1016e002c9e8812909fa0b64a4b8118902f21bc0b58323019a46d402285e10bca205c27e811907fe01d4043848b2982220c3c7806d23be217c2668e8d1ada241c4878de3034202dc28280011b1a14dc6668dc6920f0664aae4883807200ec01b898d1aa921be74a8dc2902f05ac06691b5102e220c47484cd10ba15ae437856a91d314d40b580cd236a0114336866f0bc21794746804f0a6e371c0b892f71bc624146d794bd07a223a40554905832e25aa441c0cd236a21ae0718d4329820264ab8481782d615944358843102e03d40798d431d1a38cc20881af1c2d205e2b288711c26526474646b7819a04c48da85e10bc617948998439223e266c24d83fb0a6a13f4291846d0916162c40b94c10d6d205e09880cd0bc2179421c83fb0916266c29191b50b7a529c4828d6c8d6f05ac2b28e1310ea35b46d78037034223fc036428982d6033409891b50bc2178c2f28e9b296203d414491330872447c4cd849b07f614d427e846d1c250a260668131236a3a6c07a94b102d64824749804f051235cc01b888309fd0a26749804f019a04c48da8e9b01ea52c40b592090bc21794a5e848b1b6a0ffc01c84fd051104ce0668131236a48242f085e51b0e205c35b81331d4a3a6c6b994b101ea52f42458db507fe0fec01c84fd08723a4c02782898ab21e3c69587b303c64f3c6f44133819a04c440b86b71b0e46d490485e10bca0a2427e85230266393c7268d631b4616f407a848b00720fec21c8e4b009e15643c785370f6636fc9e781e31bb104ce0668131236a0a2409988170d6e361c90489090262033429184fd236a24f474b8db11ade03d456489070f1e53a43d993ce927b04c4066852309fa46d449e85bd294e35b42458ac9262a528ca748d4312d7042ca6c493d8262033429184fd236a241c05780f51a86162c98a8d6c826717842f18132921317842f189bd04ae2722483c131019a1e3c03687b310ea43b46d88d6f279e2b246f24289819a04c440b86b71b0e46d490485e10bca0ffc4cd846d091635ac6b78d6d009e16f407a80af0b1e241ca668d550072516ca568288920f35ac0278d6f0dc21bb42ad8d570a6e26849b948178bc2179c10c8817045a089c0f78df0902f08642f185e71ca6087c1098e1c8d6f205c07680371b0e033409891b524121adc7528883120e033408c808301120afca264883819a06840cc8db51bd2148c08889768d6f205c07680371b0e033409891b5241217842f289090d6e36c4291811907fe266c043846d1d1e4de49d48de50f3e)) (q (ReplayFast.packedGroup 6 0x36ec6de8dc5139a072c1e793e518c610e43f4428f8bc617942b940618262026407184ab01ba0a3c138828900a200fc8b58107035e0ffc2f385e1116601840318dcd1c3a37a47028e7d07a236d40cb84cd02521ec43f382ff14a22ef2266c5e70bc222cc9f0945c8873033401e85e10bc6072c2f687810302345a1ffc44920c10a26098809900a200fc8b585e70bc222cc08384f905110d861e7840a851304c40d7806100c6038c7018e1b039612ac06e8271051e39ec18e81338fda050a098c0f301ea0d847048e33013213e471b40cd819a0ffc0988e09163a1332098c4d10b7610e40b1803907fe033409893db1de6110c099944f0bde1efca3d8ea9289205e474a857f1c3614d40b288af0856372c7968e9083c708641158227051104ce06681311a5a13f421c8b1d0c7e078c35b93cf0f6e04cc2f787a727b6110c7968e91009e05cc02981630072011474c84270bf646a46c882191a8d18fe0668b1d0872058c01c83ff02624f6c3eb87b71d3238dc6e5804b28d23a4421391a9045608a4754863f1ca11f5e21c816300720ffc06681311a5a13f49ed85e11d3238dc6e5804b021204b4a3482d91d22109c3eb91a90f86537c1998e5105c20c64701830f1c351f5e2f085e70432088c0f88e028bdf03340988d2d09fa10e43d993cf27b63bcc5cd846d102e00542f786b703c6372a35bc0cd02624f6c6f345ef819a04c49ed8d7089a310e40b1803907fe033409893db1de62e6c2368d2d09fa17bc58e8e09289e1adc42d885d0faa1f5c40b8d5f09a235aa42ec0cd02623bcc9ed85ef163a513c1ff8e090872058c0e4485b8bde033409893db1de62e6c2f1913309aa02ba35bc5e10bc618e435b83ff28991ade2f78c370d6d205e8ef87b319ce02da2f7c5ef07fe033409893db289117be1ff947b099a033409893db1de62e6c21c8163007211b469685e30bde205c35b8435015e15b488f8d3510de475a40bc3ff0bc6179c10c821329511ade066813127b63aa2266c3ff01ea03cc71943ff899a033409893db1de62e6c2368d2d09fa10e46b880ed07fe3a4440b86b71bcd0ffe066813127b613346b8865d1de62e6c336849507fe11b42f191331996126c9b78d90902f033409893db099a35c407684431de62e6c8308ea90872058c01c83ff08da10ac40b8d910a0a1e7c8ef93a902ca08b470d8e951ca1205e066813127b6110c26690611d5235c421c8d2d09fa011402881af199a386c9bf8dca8f5f03b435bd3cf260e241a266c0cd02624f6c7798db321ba03340988d2d09fa4f6c26686b71b22379c9e794690f623a448f385fa899b058c86e80ff019a2c741ff81311a5a13f49ed84431de6011437686ef00a202640d7916b020e04840b98f2d0116370c7488219047e1334a6c842708563a6a266c1c7019a2c7409893db11ce43740668b1d07fe04c49ed8ef3173611b440b8daf1b3621746bb886b0f5e479c42f87d3039201a4266885b093a36b2435c0cd02623bcc2f185fb2682494c6d6485d8bce178445980cd02623bcc40b8d9d163a36bc86e8d3b07fe110c02286ed0dde014404c81af2cb645ac6cf8da30242013410d81691e5a36b421393e2902f03341ff81311a5a13f4022881700a202648b5810723dd205e86e80ff0bce178445980cd163a0ffc0988d2d09fa110c02288170ebe217443588831b72179c2f088b3019a04c477980ff008a110c3af90dd29122c746f186ef0db60c2c332866d0bc605cc796808b097208fc1188dd51bc237a424e8bdc9107042c8f7486b82c603340988d2d09fa110c6c18d7b1b1a35f46bc82251e5a362402784271209217606681311a5a13f442e481782c603340988d2d09fa014c02b85ef102e217608491ee902f033409893db1de62e6c2368dc51af2109c6a045ef819a17bc0984799884e46a235bc0cd02622c742f7d3db1d3115ae21591a8887303340988ef327b636ca1ffc0cd02624f6c779944f21ba04ce066813127b63bcc4724131819a04cc2229061019a04cc31f83ff019a04c48da85e10bca04cc22283fb09165304abd846d0a4646ac67586250cca19bc2f184391d2e36c46b78e4f1c3238d401c81a1045201342b586b7084e3a3c89984b51b1e0a7413c8a188ad72a0c2f78a88887303340988133088a17842f283fb091655ec29191ab0dde1b6c21c94b90c3e08ec185839689a735b40d08dae8873033409891b5026633ac31285e1087217bc54184d30ad510e62f285e1019a04c40998445235633ac8da8a89087215ae2de8e3289a7033409891b50bc21794099844507f6122ca60846d19d655ec2f18903150624042de8e4d1ada08a435b84290ac23a3453a91330b5627a221cc0cd026246d42f085e5026611141fd848b298211b48d58ceb2af6178c48d8919151216f47268d6d04521adc21485611d1a29e489985ab13e10ffe4af8132851317842f381ef1bdd04ce1448219026617842f381ef07fd0c4607d831087ff3a546f643f583324782144c133019a04c48da92090bc217941448e9707ea148ca5e81751ade4de46f2844d299a37221fac28908723a3c099886f019a04c48da8e9701ea3a9490485e10bca536c6d8803927521e3c3cf87b307ea13f41ff846d091624246b743f5851236c4a6d8133087221bc0668131236a3a5c07a9209120a37941fa8ac91add0fd614480cd0262) (q (ReplayFast.packedGroup 6 0x1a0601f80450fd917be34d89a70e4e244c2f791ff2a3e261c1b2845519662522302c7272a6517be195877113a9179634285ee8a5f0da4aff432b90ba14bc19585731376217446e87f90bca25fc4a494f312ca0e3ca8145e58cb22174155832b0ae626ec00d807700f60af402180450cf2237443095bb1776236440f87f90bb20e9412488b92c462594a81894906ca1d0c13595930bc90cae19589d28bcb113c01f80450e8a125c47884710e49140602180450c090cae195850086870ea41a1432b90ba0cac46390cf0a5f46344b9432b86564a7c02189870aa626ea195c52f0cb219ec398875500ee00fc021807d08da139419584c70ee63ff478585e5119e1ce413089488bcb01dc03e852f0cb211b4272832b098e1cc43aa8773008a42bc0218ffd0d2e19ec43086bb0c4a17b4340432b8a5e1d54195452f808200fc022852f0a56139c37a89868a5f179429786f50cb21a5c2c588f1130a260c389838510f1179637a85e50b16261a2f2c0970bca1cec4b290e112911cee46390cf0cb21a5c8b489a28deb1964435873b0dea581a39dc6590d2e1cec29789a290d7269c43588c7219e006c8c6895a90d7196434b967322fa25bc2ce896c90bb006c4ad434384920d0a3ebc6fb12c91af634b86bc8e4b00fc02180451fd23b9c82382610e8a40ba326c69722dd096634591ae83b3012c5ff401b8036076412c850193321be44a4915111a620c4466880b07061a24392807900f625cc19c871529ba0e8c4bf95cd06be19344b2884d05860ba41e588b7054a140442e41d99292274c43581d903c20964020804313320dec3eb8913024e3d620ecc5d904b2006c4cc89650dfa540c1c7836512fe091c4d384eb12e61c540ec486b8ae626ea3ebc9990082010c3eb8f5690bb00fc02180451fea3bd412e90228faf049c48946a18386244a297c041008a13c42b6852e84b31a8412c801b0fae16344d389d322fa264c42e859d13452176b3986970cb11f5e12c85e513461a843eb801a8fd31a5cb3947d78cb21a5c39dd673134d1a8612c8041007e011435089868d9b012c926435f859e343a12cc25906be006c3aa80af0d9a261c2f480770086011403d807d0cb2190c2728773098e471c86046cd86be261c00d80af0e0a269c22a86590d2e131ca9889a309e247ec443888522ee433c8e686cd2341096639d835f00361d543928077007e010c022807d015e26ec4c385730e1218243b986770cb213944a48697098e3c2c7fe90af1d3a1aec23882592a451cee02180450c4a1a069a789ba86bf006c3aa835f0eee006c39d862506be010c2a989bb13a61bdc3408257138e10644d19423134d1a061af89d30086154c4dd89930d0245ec4d3473b80f601f402185530c86006c020803f1e223e344dd86590cf21a5c1af89d3134e244c0ce88768d43162c29584e78b8e12421afc079008200fc022807d0e0a16448ff852b0a62124427885d30afd006e1af801b13a9007e3f484968037006c2d7893280371cec03c80410086011403e801b13a6007c278857f0a56268c4c989a72c924604468929f1376154c2cb401f803e01e4020804500fa14bc3eb857e88d70e54a81401f8036274c37a8709126616b44d189931376269c27686a08037269c49987050ae61ac439680790082006c00c801f008a01f42d683b30afe14ac297859109ce1bc437186ed08d61c3c3a2874124b619d40c982430cb221ac47a8979128a05f41ba885c90d71c9c22c91a30d3221f44d589ba90bf13b48fe485d808200fc907485b8cf61ce2426c965064a25ca40bc6f10a611fb61f280b31dcd1fa623084e286bf0d7c4ea46b79d7e06647a6435f86be1fb44cc86b7015e1cee2d389328d6f01e403e85bb0b0225fc4b987e90b52268c4d386b713a61be439d47e98fd2264c2dd807700fa157c32c84e3098642f23f6c35f133225fc4b980030efa1adc3f4c9a30faf16b449946b78ae626ec37e85d909d256344a4435f933227541d7824f06be1cc43eb86b70e6243523ebd0d526110d7e4ea86b1075e093c03b803f0032007c022807d0fae0d7c1b193090dde43543b887450e861fa4ae3829f0962138c248846a8fd301dc03d82be8faf093c4ea83af0d6e1d843eb89d28d6f1ac403c807700f601f48e490fd0d6e0a8a3ebc6b100ee007403d807d0ae60afc321829f0536500430e82128d6f006c98b463f811e039418d965c8bdf176444f87f32439179602080450ada14aa2b9c7032b61134602a80510ce619a415142d7879e01b4a63884d09fa4dec2054187830e0b5ca9a44cd814619d221cc09706650ffe99080972a7d0a2628885210de504c61ad818e80cb140c02f40618dc21bb42ad843b2901016603280e3019a03b4073813100b253046a983ff035e35cc6ae80611ad60f3c30682891aae48946ac810d0872103c9e59486887301846b585371ade12ac2e38c3a87a323ac457428980b203b409880e71aa606bc6ae94c107fe35cc0308d6b0c1a033468a8d5b0bda17842f181b7163101660988059129a350a02cc1311706039c02c82891b12033409883ff1b26179c2f088b31afa17b46bf860d0bc2178c698428f80ca018c41c86328513129c147406189520a3a02cd22500a200fc04c916b026206bc1ff85e70bc222cc02c80e30dde0a2425580dd04e222f4030828f272e041c06685e31b72) (ReplayFast.packedGroup 6 0xc1c168820e929f120c1fc494d82c215a48f980aa929303c4abe4945821a06124a1c2af054e2e8249fc3bf18b924f639c87370c8a1b0c43c4937925e1d6c3ae918125e904ce43e8881238621da063c03902c603cc3c1400d843a4ef43d480c700160034099493382ee147caaf492f91be141c32c46d5887612a43f143418daa0d0248cc2470d2e0abcaf295528893112427246178c2e43fa489c2a92659243e09a802f03d9243606080c300524bc2134c67f04d124261b6839f22ae236440f87850e6e1b248654907ac32461242bc4eb27cd1c5e19995da84d300dc01d82688d3f04340c1441d84f613da10bc215042e0224019841c893f1c5c204869f08b213b442b849e8033006460346bf80321afa1e1c019078516e600c85b88cd7006433542d380320b4a3afc0190ebd240e00c8fa09203006494e48ff803248aa47dc01924590f7600c83dc91eb00648e544678032119a231c01908c50aee00c82ba91e3006488648eb80324442474c019220500d600c80348117006404547878e5e063a1d5cefd04ba3fe21d4c78707560ea460848e78dda587406648e58e5a579a466c2a12a3122fe00c8447238922f60af8142916f120ca92479982c214dc24e8e128e1b013c3cc46838e4e26ba1ffc17707fd05b6027816c868f1c4c1a346358d0618d2325c64b0e1922ce3899388913f1becb0446698df257aa091c12301990a4e374829288d31cbc95242538cd2094a172c6fb05c9003e0ad800e85bf042c16f4361884a0d8215ac197056901f6234807c80cf10f403342ff84360bfa27bc0e71d6d105627b8414910f0394b2e4883812e4aba3d1c0970f450c1e04b8306861b025c1864309812e0c2243fc3752b2521de39490688e47025c87746158e461852437c6692c09048e0918a6a82330464887486b8cfe504a42ec3c92a5d21661d1950e909b00f4a63484780aa52ba094c39b259101061809528801f0424094400588e6438c3cf80b7000a003c02047ed8bf2186491745f9812e17e23ccc0f50f311f6e239833a8faf0efc8354383870a0e0a330c65b0cc212e236ec6d90dba156a3b9c38f05b51cee8f5923b117d12de9f684b8896312dc258867485bf067c16f4733872a0e5c1a8830b812e0c2a398c19729151c962a492c68dd747942b44525812e14942f9415582e2053c0aa855727dd1a8600c9558851305dc14483fe8ab300dc2ac468781ce35121c1c37f070627d2205c7ab108e47e4007840a8d0b0f3c21283ea8ae705d493c4501885a00f407a81690f1d128601b80e50f0511ae28f81772b95107e07680f51e150e2604180810c810dce06b86b3075a49ba1afc6f919c50cee0768906865710b421a90a8852705dc28883fe84fb137c220852a84eb006437591cb233d09ce7bd81a11df908461e4965681ab10bc1f340d180764c2a055c161028901f612880d5015501ee41291c32302234c2c486490e7101e69648827102501de00c805323ed019e2a692ff0062107a022c31729bd010e37c925101a1010601e8473085a49ca00ec5a30835006600e8019052611aa01fd665115500761af801880370aac82a40198526006c00e807b0656006401f8625008227444c58501137e189c2b989ca808300644c389490036256c01f86250a021a841c48041055209143424041807e1894280801b00ee01ec15e86a10526010c4da8a93072e019a01fc659007e1a8414989d32d024e9201fc01b008a1a84149895d12ae254437d869922c224fa00cc045132621741088019097a26a419585a7125d006610886a100ee01f4022846d09be006400d80dd00f2010403d8273007e3c4c17083311e5d00fe108829313a21a1c35086fb0e4601dc03e804508da137c497803f04f609f413a9139118e490a13ac01b00ee01ec15e8e30807f0a4c4e8868700ee01f4022846d09be0cac3508041007e0dcc4bd83b1121a3bfc0d08f7c84e70a4c4e886870d421bec39186a700ee01f4022846d09be0cac00c801b01ba010c6fd8f1b125e490c46788c72b2e30e413e897b07623fea108c07700fa011423684df0656006400d80dd05260074021807b097e08441398dfb1bfe3c6c49b82751ff621fc7f182bd04f23faa13ac67d04f609f47b09139115109ce139801b00ee010403d82bd05563d9a139c6a1003601dc03d82e104e60af4155902484e701e403d833a842319f435087230df61ccc25f867d0d4e114403b807d008a11b426f832b0032006c06e801d00f6233c463885910c21b0435d862504ea12846c584032272195413982111e4109d625f867d0036007403d827504f244e41078e148deb19cc2494045808a0cae19589d4808b006c4ad8045055616bc49740458d420a4c00d807900ee01ec15e804512ba274437a833112ea0c941d0902107624a844c046f5852624dc022c659003601144ad461b8b461df2022c6a1274a233c430867b00f601e419d801b00ee0af424d8293008200fc022861b2b6610d4426902b1ebe408c771877d034211cc0b185bb0fb51a86149801b12d2253c4b1896107421f5c4268c4112851a1687088cf0ff248744dd4681a0763bbc1308ff085270a4c35089ac8bdf06840cb8ed08ae7083ca0b42938ae626ec00d895b122617642dd82930cf217bc4cc807b00fa15cc321801b00ee010c02282b912920aa434089870b1e416c82385ed1fd9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35ae22591a69ad349242258d349a3f00e401e80371d81074e0f681d31a3d23362e988cc9ab7358c6ad909d0782414a315c62b065642d421290ac9acf0efc1e2908498231514150910495d7172446685a909b50d5e2d485ad0a6a304457584bf06ad2bae6088aea9ac7570c3834d6187820f248384d5f8896190c80f80851a6130e69438c389abb4ebca8d4d53a192354a6add5c31a6506562d681949a1f32846874c3781e630da00fc4470a6254ec00f4d57807200ec01b8eb89aa70a848dd857e9a9f111c00f4d47a082429435c909a966b0aac1578b348e0f1c1c58d4d31887a47d2195c427065518ae317862b1a61351636d88e69a87350c8368fb10632404a6a1cd431f520c547ce4d43862e0c748054d41a9aa16bc9ef48178dbe205a5e1c6631785131626484c515d534ee9d393030afd341e6839065078e409254fc2ab153d34d63208639047656da699cc11015d33d60258cf4977b03cc5de4d298d624982675c3c907823dca5ffc16317fd1d8e7b183bf1ebd0d26396876306921bca5d0c23f1741097621885ed19d6097268bc2af21f532861158223045234747fb41d9855e0aac31f40cb811e00dc3c980cb0f3e0aa405a40058976345c65081d9000a3b32687cd1d1a1d00160ec80051f45347e2f386f29a3b0864a1b8a569a2f10b421a90489a1f08941168fee996703d421a8cb303b21ecc9e78f8e9a0f0f141e49032819712848f380ca99eb013c0268f9a99d71e7c41d83ec99cf198c12692ce943b28740574ccd9c8238f43794ccb885a0faa119c17904660ce2316c6310c5a34c243bc05110ed331e7e28eef0fb6412a650cf671eda3aec7af8ca11ec932ce01c843503b205947cc4ca182d208b42188004992b0c7402f4c63812e0c3418286f102f214c44ab90050115317662e90c1085642da62ec435084e42ea620cf2b26de3bba61cc3db0ca930de07680f51dd1304626384c315c9302607680f501ce3aca603d025077e40f25d4c4471ede3cac7778fa5001e1edc56087a11752257a601d029077e410a5ffc16902ba3d120e8c09706161bcc15d81cf03a20a725eec05101f2022a5dec0e701ea3c9a5dbc0ed01ce3ac250acf6f1f4a3bbc50a808f1e552ea62368504974f112c2bf4b33855e0aac599401f803e1392597c2af05562cba5cdcf771f5a3be45cd8f32973f0a941e39222973b1b8c44b8cf5057511161e4907a87e71b94222919905a60f4c1f98ba88147014405181d1057526165ce8985173d2e8632088970115097612e80ba86370c6caab41478212051a097c163225e04ba1edd28d08360f6c2984b9b811e28525c2cf8d15823efa4a0c2af05562502598c3c7212d15ae027856a963b143c4e54b198202139256ac17302a5055e2aa8156959314c41e982d28013058c9e789050f6e002441e83e68baf012c01c81d90f0613f43de85d70af12b062bf85810a6a2a4e27e8a89915e4c6c00a4a85887a1534541c1730afd29d601e92728eef1d9c3bb4a678a6a299a535c65d0cda124a533c49d0bf629969f58360816f03c43c1879323ce1e7caab84bd016d0bd604b82f50de5295e52b8a65045608748064a6594ae400c110902894af087c1168229200d28e60e791308d0b4edc3424a3784da02f4347809c882314dca3793cb082122ee4f780b3155d1ade35b81a51175287632c84c7098631e22adc7210ab51afe25f86be93eb27e450e836913e91ade76a86b6801b09e40064a2d8332065c7654a179582070c4ec4a15acf202d2509d0bf1e1e11cc858478d9e5612748274681844a08a47f843ab885a001212dc68104b60eaa385c78d1476076c4f48a03058227dc12383690e151e360ed89e90cb21e345034a1190fa29f48f58a0f93de16b453b478d848e0da4903878d10d528361f7803493ab27545264a0393aa27a61678a4c93ab0e6c51e49d3945e28dc51d8a33146a28e4261849e8e77284c50a8a0d141e284439d8a1693a3110427249cf82a606f24e6c2af16611afe23a88dc8d771afc23444758cfa218442984752c621aea13ac6ef04e9272e04b95a68033014400c49c988824f224a6c10d086625324e3c66d0cca12e24dfc0a1014e0a7a4dec101088255824ddc16b23c50ff61fe83fb09fa11b43d749b981fa01440bc86a082a3045c0a849b5812e4aa249ec3851732231c49e49af84ce227229dc15d02d614ea4d6c4bf2cdd26ae6828387191126a6359965e868f05f41a349a783ae084a4d1ca2d14c20e9c521499b8cba1d2a4ccc17d15bd21de07d808a8d6b1a5cb094477816619fc1238455178205f443e888110a61fe48e1847720ce1ad443b499380aa08d40454401a11a1004848498ba1ce141a4c3d2010b251bf637e8701180526165db84bf174d260e26384bd14cd26065428a57097e2992130c2610bda2e024bfc213054525ee7e28fd90d723f824bcc0d7082518161ba860492ef198c32d8ad492eb00f401d80371dbd25ce0be84e092df5504aa181928d17022404285788c0b091c345860492db1714988411b812e0b3c1c7811a92d70b440f743d989d60f624b4d5d7232525961628367067d258e379852907c20332237c697048e0abc1cf83690eb224649ae88a908dd25861d1871506da0b2442cc85926b2231c9fb42818e020b14140495f810e4ac24aec23b04820c2a4adc68b22a9255eb0f852c92a3) (ReplayFast.packedGroup 6 0x1d143a08251031a047408f866f06b509460508d431e4907462d193c30e0a2354a0391730d5e1cb46a2811f031a4c5c23389bf1e4a12e4107868d087a357c259401f8c36028a002c0a30b4600144c1877c800b028c2d18005003e1df42c88aea803f001422380a30956129c25285a315aa1abc3968d450efa0a84575857f0e0a1a440b986752536007c0e883f71abd074632a92411ac635ec4f7400589fa028c2d1877d05424f0c38281d10a1a145c3fe87410b22030c35b80051abe4f0430491010e164a3a002c0a30b46354c56a8c3727861df43b3924907aa35bc0fa8ca11ace360496386b917fe00120e8c0a30b464f0c9d980a30b461df456a8d451aa61d843b386af0e5a09446af93c10d1a0a7c20981d1096a12c414a862288272cd487489e70bdd0a7e230917e84a3028c2d18d53173907466a28705053e0a64209914f0ce609441268055219a0e448c282bb159207425cec7671a8d2c766ec903695ab16bc05149d3888e174c2bc49c19a120ffa4c1c7710aed25ae2308691092900360af800c8deb198c37a48cd9a5a377a2f7cd7d180d028e0518dcc8a1f35ac3ce44d3859e5942051c5c901461d9c2d982a1017a00a48c193ed15aa06f2052c0a51df606647e540a58336367a051c0a30b9216ca051c0a3014a147c28d88e709210bce26982d50d72143a052c5c901460bcc05244cd9f12068478642f3854230ec04b872d0efa16443488491092a110c1f784650afe01c4169876112d5028e2e480a305e50fce28f85e11b3a4d3a179d3c3119a354c9d98a1d1a0d028e0528097014605dc5d3851f0602181c179851b0a221cb43b08cc30de50b6e12093b28147172405187650ec21d9c05293c3119a025c396877d05b6143428b874107aa1784ac593cd1b761bcc35b870a87ab4ecc18242db9aa64f0c1508d93219a0b6c3318d5f18c617c488d8cd328b23002051c9c11a8a1d943b08767014a4f0c46680970efa354c3a1838f1306028c9d985ee81474f045d38d5f02e635143b28767012e1cb40de83d50a624f34051923517390f563b381bd0eca1d8439683d50a3a13341f945ef812e1cb461c8d450bde35fc60145ef812e35a458e9152814b029428f851b11ce12442f7490f8e0e5132473c5d3056517be46680a50a2214840bb81350226440428d851f0e5a17243b093c3174e362c487934f288e2604a2c8e9a8a1f35641a48f5289a736d42f781991d750d6694683f725090d260d08eda814b029426987050ee216449d886910542354c6b78d450722343c61d850f08864a341fb834906b1134e26983970efa173c40bcd9313dd134e0528d8f0ee216449d886910542354c6b783911a1e30ec1d88443251a0fdc1acd01f1a8d02962e480a4869f277c25f89dc85ab0b5476281991e9d0b560cb81a11dad036e77681a11ed5029615088cd0efa354c6b780a50e8a036c8e986b71a7d036e3be80a50e821d1428687051ade1d943b08767278623342ae80db2a7a0b542f1947d13a6287426942d59ade354c9e1872d0de6260c1ac82d5053e083c6bc40db9ade23346dc40a59ade1d9c4668dd70efa1c1447382a10eca1d843b3872d07221d0c40b84430a3a15fc1a8834f02e619d46ad80a507aa036a6adc3910ec21df438288e70e5a1d9c3b28743102e147416a834f251a354c6ad93c1053e49f240bc8e7102e14c427985b31bc205041b1960104aa0aea6f0c3531c4a19d26adc3910efa1c144738d530ec21d9c9e188cd0e5a110c946851d0afe19541a8928f02e6454c6ad4ddf8cba19b424743098cba19b424b4305860a0c22529c2af13ad283687486b914a50f7e2318a0d07bd25ae4738d8c860b25ac1824dd9834a3bb234ac66f0d2936e635b8db89baf364c6dc4d9b8e5a047c6cd95c09bab0b4c184400d863200326e9c1a1130137362e485769b93112c32080850af9371e9d393030af9371677481a11ecd32469438c910ca9353e1e0906e9a1f353c2484ca19a1e32847f282272051074e4e581d29b7f484c7a881991d8d36ee3a095c09b7326046b34db58bde3d226d8ced303423d2a6d7c19703323b047618ebd1d7608a44264d59832e066476447fd8b9e1ff26aad0d11aaa065c6ac466b8cd6362a6d1cda30511300ea2c8c029b5b1cb42f1871d2202368e1798d8a9b4308fc43b4d9f834a3b62543c9e7150d35be0bc94970afd350ea3489c693cf277426389e6950f27944f389dd150e27c269fc9811a0d0d76185835d0725330e26d8ea91d3233bc63a4c05823e0d34af74c0193021cec6b79052919334fc6008d3f015e23246024c91a82e106c019820e93a726046a189d298eb31d46618c75097e32426cec17722564e3c1444d9b876206326ccc1110325024e04980be9b273f9c0d281a31d8d35fe8748d7f14a73f740cb8f8887ab0f54ae149838e5a57024c0c9811306130c5294d91815e070ca2c4d8f8b921df2210c43d0841363628e84909b1705dc92b4d61864a308a601cd610c72300a6c1c7071b0335846014d7f8d7235f61e483c120d935ee9098f88807f00fc3604c018dee1bec6004d479a8e0f04ad0429d8d620a72595c2af05562caa1efc03505760f7a6b3cd6720da0ef48324d798532287459a8c069aef568435c8d609adf427413b901899d705cc97b476399d61d8a69fd67d1a7d24160b189049adb013c02680491e3d)) (q (ReplayFast.packedGroup 6 0x1dac4c7829f02ee0acc28f85210a3634c40e893ed09210a7e15082f3015216cc357872d053e111c18284871a8a0d72182cd53053e111c17980a90b6612ac39682530afe05cc1bf82d908c21abc002830514a62ea2182d1ff0d6e0c141a5839486ff354c14f84470afe05e417980a9000a47fc1cb86b713b227c41bf9222853f0f7c9f682a105e602a42d983df000a354c6a186af0e5a0a7c94d847e853f0a7c4af43df81524f0c15082f30b66118400282bf07be357c1fb959e87bf25ec1ed819913dd0d7694d93be860b355433a84851b7d0a560ce819f1df9094e17980a90b661184357800523924f04920825302ee0acc28f851b1a6212dc2484253a7821c1c7c68fe1049b065c4f740d39192400486090bb210642cc7a18fbf044a057c075884c8153354c9b38005015205dc28d824c815300149e1936701520a842d782f309fa034c3b5876d03720ecc14a928706b232446af85530d1e206c311825308364c942494295a7864f0410a89ca81a702a49b382f3000a47249e09241060a5164598905e81534d9c9e182f30e5a034c28f85210a3614446ef8bc3015212446d68da30ed60a5491c802b013225fc69d429581a64d9c28d800502ee09365d3874081a70bcc00291ff01a634ec98483948467068476e41219e223e343d78fe081a70bcc14a871d0b5e10843b587690dc61b944c793c3000a47fc24c9261036e034c09083df049a0a6c87f823306b9126614a871d0ed64f0c10a800527824d9c4bd82f3248216bc21084fd08da317424c8d4107b606643d794591f1912669e0897b278613f40de8bbd1ada05cc19c8a570c350a5600282f323fe243c14a441facc621ba14ac2f3000a47249e092410b5e10843b7870f26ce4f0c8ff846d1a7631744bd8a87052a05640b98179037a350410a841f07b633d452b8558852b025c332872d0afe110c24c8d4105292a1e9e093c30aba46dc4648d80942b3efc7d286b91f7527e6804860d209d27ae32d962493970c144e589eb20be3dbc8048163044232ca4f5c6b91661279e4fc83811671278e18e831920e5274e7d98f9f062a3eb24c2c98518ea0aac33949cba1220f1c82a48b1864a22c22bac0ff17410bce179857507e7169c4f742f38aea17041f982f3014a53fc06145758aee0fce1f985750a3627bc2e082a105e6030c35b4983973e198e91183c5205518f65cf905c8aeb001417983f3212a3f7c0cd89ee87e7169c6a985a7278616bc47382f3000a0fcc28d859721f2357c18289812766341a1f9d0951fbe42fc0cd8980860b25ec0cd81971ef50bce2ae82f302ee18f418285770afa168c2d385c1250e112c221826d027a025c180860707e50c1631e89830aea0bcc28885211b5a44f413685a30cc6146c002855d060a49c41f943058c7a260c2ba82f30a2214846d6913d04da168c331851b0aba0c141f9c34f0e0e272a182c5210a3e1cb430383f3056e08dc673876b0609272e7ee81991e19260e6a9863c90971c1c86246638c7a169c6a9463d85e618f42e08177000a1cb433192711096112c31c857d28f61c74482c5211b45198e17981771096112c2be947b0a3e1484288844b1b5a19043968da31b5a1dac31c94330cc60c12425c00511ce18f42e087408c7b001447382f302ee2e9c2bb851b0e810f6e7778f110d723c2a1a4c70706910bce17983db0b82354a1a4cd5906923d5224fc3b3056d0bce1ed85c10aee145c39682a1000a4f0c473863d093e1d2448285b30d5e212c28c850d13de272c179490587b6127c3a485c10aee00149e188e70c7a145c2d789d32492260c98a81bb05e647244824983800a0f6c2e093c311ce18f424f87491306274e2e085770a2e143428c93c30e5a272e6af93c10c121c7488089c193964a3a4c1c5af07b6127c2e0857711ce145c150924901864f0c1798981130606f42f781730671260e4c093c3076632446c8873b0556414a482c98128b24302385c70b1edd186e4828762893f0f6c2e0859687b70f6c136849f0b4e36fc4f7449f9aa60f6e47383db093e15da1edc0050c361c14938898311ce00142d1857507b6407c3a049838c36001493888e712bf357c3a048e7888e171c4af857e8e173e3435c8f868c37186c2e3849f8b4e168c002870a869f277c1a789e513c6127c4f5461b91ce243c002861a92bb279c85f461b8aba186a487c3b10729239e150866b000a47249e08741a17e417435c90c48e1742fcaec834e8ce72eec82f466b888e139231ec5e30bc251fc5c9461b8b2e57645434413872e0e54ac587a3059e178c20944b39ede1ae47c64445888a4152258c3c91eed129650a83c91735119e7eb81971f09104e5c9895d0c790f564bd81971f0d0d6e902914c860b568c1ca42f19ede065c7e24295a7e206f2144c2890a32143428b8a6b0de50a266a28d8c81470bc49474005800a05dc14489d3051253fc4c1800502ee028c39685a30ec22e9c2ca868b057e2702144c00511ce028c2d1800502ee2e9c28d8ad50a421cb43b3876107e61df49e18d530afe4a1c14a90cd0cba0a246c582ef1aee359a14ac72d1b464d0c48741d19a8612e43358288803f0e5418240058146168c2bb80050ec2028c2d18ad50e5a063c0e884a5003e0a84575918327621a442c8849706a2351428e41d1800a028c56a818f0ec21d9c2d186af0e5a007c3828d5303a2) (ReplayFast.packedGroup 6 0x11fe859847f2095124604a894488434dbc7a1441f81b20abc25243fd8f460e521f8c70927f10ea61d48c1507522f121ebc16302550ed61da83d703363d421ebc1a3076b3de40cb8fca86b3377c6d1865f0ce2123a1aacd450912120c05e85310dd202721a8c0db099a1ae47c281a11e110b465068466853b4fec360429b8cf219fc5c042519e1e06647ef4233993e326a109c44b2ad218e20fad1df198d07be225913c83a3111c4244131945a08cc7aa4119a16611cc78840e19d9e06847a340d981e62eda069c1a503463b2a054c5cd09b5024e0b1815d1e8d007e218842b215500766d88199032e3af200dc6650a3a0d62002c0a900360444002809b003a4e1404d936905420acc0494005800a02a400d936902ee007c2be934d01a5007e28f84e703a10016054801b0222001404d9375054200762d3818c800b02a400d817726f2239c054801b022205dc00285a31a624c5c2d786af02221cb4330825103190016054801b02224c5c0548005003a178433286e128d20a743b781b30bc2178c3838eae803b006c28f88e701524da4002801d0ed21c743b58421003e112c070913d276a57f42f78a13154e250c3c68ae4803f00743b587690dca006c0548111003e03649b8813081b30014054801b0b4e4da44738574803f006c290851f015204440bb872d026a0c04303801f0b4e06340c78f25071e1a4a00fc0a90036239c9b480d8803b02a400d8511003e169c00e87a3031d007e00d88e701524da40bb800505424f0c5d385b30e1e0ae43a0401d803650c4054401b8152006c04d801d0b820a8405e401d8152006c00e94ff2305007600280a9003e038400d8d45023212dc38e931908961cb4018811f0e12357c00e829c823302a4a96801a81c306cc2d391c92781007e054801b01c2170400f40e1800a03842e380a90036026c91c874081c3006c054863701b300142ba401f8542460a00dc0a9000a006c00f81b101b212dc8e480e10b824ab42d9818f280e4afc25a939481c312dc2259225036212440fa83d729f20d5494285f722010366054801f014248940d8801b01c217042d9818f280e15dc15093c30d5e12d428b80d90caa1bd41d782131aa60a6a070c0a9003e48940d8801b000a04643b581ef0b46063c070834d257d07be39683510aed0466054801f0362001408c85a3031e501c31141198152007c912801b2772001439681b127aa124408c8443014215dc15093c30afe47fc06c8179031e501c95f81ef0e650466221924107e253fc08c924483eb12dc38e86a90bc61cb424881f51abe0a742d1928c83eb124434785f72289034e2218490803f007c00d80a9000a1cb406985a30b8e17048b993b9092255441f08443019a0b4425b901f26c617d40fa91c885a3034c2d1801f015245ccaa885c105a21954002884a85a3034c2d1801f0152171c00d85c109220f842218005031e4904938857d02f20b441a683af1b8e260a168c55d07fa3dfc1df908081a7006c05480050e5a15dc9e180d31abe112c9e0861f0d1e1c248e486a903eb1c747928d9a81a70014054801b0aee007c96280d3031e45cc0fa84472482304494289ef05131c1c78881a11f1907d6357872d097259ec8e4871d06aa0a22069c5b3003f006c2d393670aee0014054953d0b5e06cc8e491ff27824904168851703ea4f0c23680d327664f0c00f42d18aee13f421093c1218a18b416841f58aee4f04150841f09fa4f0c15f914f069e286410a82ab0769034e2bb84fd08424f049e1855d236e07d4069429d8896407a00dc29d0152006c2d3818e803702a414e946101520a740c780050152239c8e493c1278616bc0d88d5309660d3c39d898100350d3e1ed81a10e150a7614e85c10b4e168c054855d280e45ccaa8861b069a0ebc9ca8d93069d186e14e85a70b82168c00291c90aba186a311d1c923a6263407080810d62093ca20461bab8a0d3a14ed3c327660a72168cf0f1f7a3e2c62e93d6853b15dc30d85190a1a0a7405480050e5a188c3b5834d05a1188e00285770c3614642cb8d53053a145c8e493c11ad2360a30dc0a9000a4f0c150861b069a0ebc15e863c8c3742041df90a6853b02a400285af0366186c4738d6f2bea165c14e461b800a02a40d991c92a7a4f0c2d78421278206c42bb84fd11ce0a7428b85970a3235a4afa81f50c56354c65083db09661c2c4c293d71f7515d66a987408933039c0768eb4876b41147d29009192a3dba1acc6f30a1a27aa1a8c28906aa063a179c1a11ddd062e04d835103150b460c7859706aa496214ecf0f217e374c7c540a985e602a42d185a70b8e170424c81770c361dac168844b28f612dc2be835909222f0c9b085750e5a05dc225857d0a4214446c58d9d0f46154c80f83b522420a72168c72d0c46147c29085112482377c39686f31b160b44002884b282e44c43a04623919a0ffa30dc0a90b4e12642e082f3000a472425b81770c3615f409e844325b6212a30dd1c92482212a25bc44b1b92190411d879c896747246944499815217042d380052bb227ba23fc6b9215d0ff64f889e513c2277c37c920d09d6465a1efcf111f1a0ff47f040a9815215da1eac19703463f321bfc46123090d764fc905e8697027405e43058b2a1d0214fc97b07aa065c2594253877e40aa0e8c2b30a3e1242054c2f3015216cc357872d04a6))) (q (q (ReplayFast.packedGroup 6 0x14d450a8545033a122c06384fd0a361c2c4578c5d08fe1efc41a83e7079e42dc85d86b9209d031e50a804b25561abc385815b115e1f0c3de870b0072317420a82b1018d0676092846d023a0674182851b07e10c160ce81250a8e11b4182872b07fe0fc629a8a150e1622bc3df91df07b60d3c9e983f10a0a0abc187c1b11e55067608e812507b6151c2a08a15061e14642b785710a360d54385897b033a2b02187c11d07b6151c2a083f10b2a1d1c1aa426f8b2a0472131c2630f0504963fe811c8197145cae540bb915e102c3e14001803e0004777904f2096032c795401f9e2242ec85980cb1e85000668f801f045602ec00081631d963e0478a80cb86c2023c9f591f88003001c3c980010f061ea442191f906c23ce205dc0071f063c1c0098f3b02c6032a05ccf111f1a58fc7a140139f060684783401182ba012c7b78eef20be412c45780ed034210c43e1857501a2175c16c8ff104420c3c804400b81e611b49e3800b1e223e3445781a10f7e477c05d400b81e6057402593c70902347c236822b08ce04947658f8108621e443c787830fde477c41a87bd028a002c0088013017209bc1f482a91eb6189c88d82031eb904960ae804b115e06843e181251e09119e11580f302ba012c9e3846d0902119c7658f810862345a233c22b01e6057445785d70f7e10c48ef8f0501770abc05d4415a0aa417c07a84350f060344110822d1fe2402481582f72a510fd61fa841503b2119c7e2426384c610c486041d98872076220acf95012610521facecf1dde3b740ae810d290e1f0c3d582b105563b2c78885d709ee10ac75a83f51e0d076608694870f7e477c19d846d0cd6136c07e849b03b1119e0ae82b105560abc7f08f550bae18fc2158f1907ea3f5221cc10d290e1efc8ef82af27d1105619d879b23ce1e7c01b8fbf1f4a08ac9d482ab1f6e221c78b83f5895214721f8c53512f60fc450a815d021a05143df91df082a4fa21f8ca1502ba0fd408683f102890fee1fa88af07e3131c3154357821a521a0ebc1d7226904761ab811c87272604501909e86b312ac28e411d8a920472175c11726310b4624d846d09fa14d492084190e0e1ba20ecd4eb1e55047616882eb03b20474316852106b21e1c32f435985d60b440ec83590a6a257412893151f7a42fc7ef8f411a66126ca754359823a076416883930a3e14841ac4393872605dc3034393a3fe491c990411d83b20bac16883f107f610e42b784f10e82119caec95c50f0e4dd408e8081071250ac321872107261c2425b446785d60b444ae443988ce1d021fdc3f103b20b4493886230ade13c4382874b0a62196c1fd802d006200cc3a086ff0c7208d421c43f1892e13c41f882d103b213343a084d78dfe1a5431c44cd892e13c41f882d105d607643a08d5f0b6d125e16881d9092e0c14233c46726f9125e93891ff0c45076616881d9092e19ac04093432b91125e0ec844702ee1604290851f05d60b4426684d7092e122428786010832212a287c2131326462224bc51f092d13360ec844702ee160428f93c5092f125c2a3890483b3133427882d105d607641f886a90a1e27bc31b95c483b3111c58c866b2b8a03f40ec46a98c721bfc9d78695846a4622287d5d909e20fc42b884470a1e4f1420c86608a1f576427883f108da13f422386550242516420c84e30a3a4cac20f44cd85a2111c2c0846782f25722168c2d106af0bac2f185e10c720d463838ea885a30bac38782d10ef60d4434a84f10e3e1cb4266877d1b460d543a18dbf08ce0d5c396850f07e21aa437f808106951a5617589ee86a31dec168844b05d64df404280710c821aa4396871f07fe4aac266877d0e8627bc1a58dbf280e3c9434a42d18ef61c7c396835109e20bac38784cd1b460d5416889ee86a30bac387877b0e5a1c7c1ff92ab13de0d448c182d08e1f0bac38784f10ef61334396871f06aa368c4f7853128ae36fa387c4b918c91a5647f8354875703c41d543f581da0fd22b9c67f122511be33e846e8227044c2b944a1809212820c5c37d261d047608e818a8ccb199434a414782b6051a2dcc441129d079610d81e48ab3174ca6142938dc60a4a23cc0e708f112ce381918e895b4a2426f444581da156221cc7210b711056157905487bf34cc2224355896e063a175c4b3151a12cc21c870f05d61cec28e84f101fa19ac1f889b908321054256856f02f20ccc04b853106aa5714a2c8b8503520f7a39dcd4509e21cea21cc43909661c3c175c4f11a8a1cec2b784b306660bac3a092651d5a50aa21cc4b30e1e13c43b49457087214c23b4c4b30e1e13c46a2873b2b8a0762210c49b083251642108f108e7713343bd88e505d60cca387ce4709650766787905d03b23d02258c211096206d456086f587923eb2374d0bb2a2e42ca357c17704bd18b60bb862c8d271b6c4cd46718b56136a32fc5471b45125e32f8671092d12ce25995c88cc351645c246559dde3dbc3d78fc48c7b26047c28ac11f7118b69be87408c57477419d43598a8e0d62311d54d0e81186e95591828c0f4df418245f7a0aa1e3462045f5a88a0f2431f8ef88b6741147d283172055094e1088253208915d67d28c611edd085e30c82168a3b03f461d4511838602ba273cd1d1941133639f877c897316a43bd44b78e5e4b8a259c5ad0ef5129660286ad076d) (ReplayFast.packedGroup 6 0x2e48ff927104da135c2a485470b5610646d183550692198205cc4b90141004e00080a901461c14278856f01421cac00987490e8a164428d851704da036492484190a8e16ac1aa834909fa5164090811901710286054872b002600042a085490a8e045c2d68105014615bc2b88705120a14c48938355014209b46df863c81431cac1f7869123fe02843b388c327aa1254423846511ea0b4c1c841178a8a151c054872b0026000408280a30ade1c14482877b24e21d2c8ff88510cb609b450e861d0171041605180a90b220004395856f0a821d1c3a4851701b2492450e826d0a8e368c3a2854500260adca0880b881c3075c7bb40d9847e07bc42887210339031e9108286817343047858f8703425162054c0a309e2151c1fe83968147024c00040a18d620ada049d0c9255646ec2c040138002111c4b393c9002616a4864877b088e264201fc285052219d2009c001088e259c25d83650b5200fc152855d00262ca458a8ad3131500fe00084470b56259a00fc67b007d00763828580802719ec39c88cf11a221843c486c10b7e1a5c58b4001823a1ff408e800100262e4c22393ab019a00f429a854900b23abc6e78db703c610c4025815d29a5004e000844b2665004690d827704f63c8a005c42707a1000608e87fd0016000408e80110c36146428b952d00261c840514013823a000400580110c3654b4278844b278e4eac29a8519096e145c27e809b08da4e6c0c9954f199a041c08b8dab1ba23a8474580f3290e012c0ae842d0f7e1f0c41a91a907da08642f486fe80230474005800108964eac008851909e2145c00e872100260d5200ec44b1a6a4ed46b587328027004408e8519000216b42b884f10016112c9d58721096e004c2cb872b0e92047c37995c103261ab435580a101520414aa0839104820edc0e98392802704742c883948023002c08e80110002112c9be80850c821c842ca87470a820d52008c11d0b260004225937d010a19042d681792a9a0474005868f0b2a1cac3a382530e420d34252400b823a1ff408e80010022002c009851709e2146422593c70126007400f872b0e9234d43048721024a1bca00fc597023900769cf84d707bd004e08e800b0a2e13c428c8001089600449e393ab0171002e08e85930002112c9be80850c821c8408e801101265534955848b091a09bc395874706961824355800a8023000416d811d0002024c008801d08964eac06385170a6a152490c8bff186e347c00f8013098a24ac06c40c78a2e13c428c844b0173164412e80a38c721a3c109401d80220004225811d0d52152400e84e50102165c28b85190e561d2489380a30c11007635485710a6a154c07082f7234900460498001089604749d5937d02f205cc05c80c70022164a009c01f098e0a22008c44b26fa0214320860b02e605e40ac954d25564eac236868f0022124c9c38d57186e14d405782630dea012c14482d5003a130c26485450452389c009428984c61bd40258c37003e132415782b1079243ec77c40c78a6a031c13140b9823a4aac33584810002553434780b8833b182405186f281270004225811d2756024c9e3819d0a3213c428b82890b2e151c39587490de604943048643053f020406142898a2e13c428c844b0b221234109825d8e42104a0ced54d0b26122c24680b98b2a1cac3a38609024a449a049c11d033a152400082db0ae213f422593ab0a8a024c33892190a6a098c258841e8127024c28b84fd08da097405c80f3003a004c6d78229109a3f42131cfa51f8a3bbc1318f6e833b0674000844b26fa15240bc811d275611b490c80b884c70fec82a40c7a432031a12ec4fd08da1952108c0fd0cd507d61e78425081d07668f3888683af068477c41d3842206a61798f6e824b08ec05140b98a6a02e4070c0e11f4a3bbc0ec8fc481c31bd41e48ef903b23f2205cc5350a8a02e206cc1c909fe1f5415881f48173007c05c81bb0bee031e15782ab0be902e610887631f4a3bbc1fd8fc4803f3c2c7dd905508723f6200dc843081d00462309220801715042ca85b70e5627044724001818e007c338801f023a02e428b857109e2146427e8125018e111c9d593c70a6a11b4920800109c64ebc07180110e42006c0058ecf1f7e3e947da8dd101c209740e98f968017111c9e3800a80371c84542861d0c42199c0eb801a8023031c08e8125017215c428b92410a6a152422393ab278e0a22000c46d088e4eac9e38535093610640d480d9084200042a68010835311b422393ab278e098c0d482898cc20046070800b80160042131c1210262516200fc0b9023a04940638447278e098c33584db01c603f424d8419053e047428b857127561c1c29a801f051215345c2429f8a2e49242cb4263823a02e4278851904c6151c1aa42638a92031c223811d278e4eac09280b908da145c13180d90ae214d4223813107e9098e28e84a905a102e60638c650b56031c223811d278e4eac09292ab18ca0d64272848108da106424d859524921c1c05c40c78a920474182851b0a2e15c42b784fd018e14d4092870b142a04240ad88af15821efc3d9812d05b20d3c98a85350e16285445787bd0f86056c01c829f26ea02045de8a15009646dc2738262869f047428d870b0ae215bc1a78ac084c7098c23f4305818e06762c9811c818f1524092846d023a)) (q (ReplayFast.packedGroup 6 0x433c298d191185910e665e8bdb0df6505446390cf087114865898b1f18611476a9a817b197213b42c2918111be2c7c612450f870213b4b068bab22d2091415388dd11b21fe48bb85830c9209ac0cc84e08a17222438a8c1c89e71c54616435f96d60d7c8a844f1870a4c8c42d8b7888ff30c4174c459064a0b0c58f88db11b2202c8bb85830d8e0ba40cb8d9488ef2dfc46c44678746307a224d23711b21e1442d8c8a8873464c60f43fb85ca2fea1f7c0c101864fb4014807f139d0dc663980b316c1048605785a502410d1612390670fe6467487888d684cf11543028375068906460b48d3c82670dd4aff4129870e346a092d5c528620942090c0af0b4e04840928c4918ce314435187130eae23648bb964918b104960908c4b18b631ac22c86992a62314a090c0af0b4e06440578541024a0484099850b2c7a099c67b8d2302fa501443e88810ff2470c09495ab1949099e65d8cc116d231f40be95bf087104ce04b8cf72ca60dac1338699068e0dc40be940508b2220409991c302522d3a1b8c36b16fa323c12382af06e10d1e6728cdf16e2320427689ac84cf33046578c7d08ee2da2090c6590d2e0fec13385530242163c23f41218d2e048428e84eb07dd099e1fd8697068e48dc1cf826709e50fee34b8cb70e2614c21b8c4f120cd04960928cf719aa348c0be940510f6220440591c307f61482092c125196e0d1c67d817d280a2fc444091c310f6202c1fd43478d461122092c713024a0d1c2748bfb07de143a1a3cbd717ce0a063518266824b0a041b882c5068e1c042338cbf0e260e7c092961088cf1c4c0be8466868f0b141a38ce08a1f143c5ed4281850215c4688452182522f2a08cc3e5023218d2140c6970a420a041338cfa8893099c66c42818d2e11244b9828117f51126389869719c611248c088df0ae9148665b836b0a4116de1ba84768aeb0e7c8ab4125824a2362140c371073e0a022a0c6590a82335434c8d231a222e340be8459026611222b8ccd51a46112444091c3025230fa2a0c191015e163434b8541196e11fe23f826782fa1164133447f8d2e2dcc090836b073e091c157867f12321a4423f856fa81a1b04056844f2c8115062a08553a46e237446c87f922ee207c224839f10fe2dea2a0c7130d2e14c64b9869716c21d641cf87f322ae437c43f4521935e32fa28ec6cb19f632143028b7488eb12fc23a45198e2a30ba287c36b135d142e0018cf289e7237446c87f9103e21fc5b544f18ff64592273d55524810d16362834480f305f403c44d79dfa06647e644cda606240a1a3c39f068d01e61cd8078883f0e6c0be841e83230644264c5a5015d0fd638984ed12790ef627483bc84cf0dac13392eb07e901ee7e3839f00f6231489d8340868b1b4436586d3068a1622210c38501250ef639482c50e024d220c8c0af0b4e06420ffd64903fe19420c8c191077a315c67f8d1306f2343461984cd21e204a21dec3bd19fa32e43518c5518620e9c38a842122ad0ef61de8cf918a232d41bc8092877b19ec1de8c4f22f6311a1dec379077a024c67d43bd86f2307465883a70e2a05f426b419183220ef466b8c6d1a4a112444091c30c750ef669c8cd50cb219ec42f8d2283230644634836b04ce2274690419183220ef433d86972cce45a21decc4918b20e142644191873e0de43898191077a32f43518908877b0ef48ac44d78cf61a5c8ac91c111b21b24a2844cd918e216a264c7130d4621e2262cc2923fe305a25cc17d06830d04abc43f78d1e0fda1c5c6fb07161cd430a88c70ca6548225bd66d10aa4592258c459228e5922252c4f325690fde1fb87092a89032607580c8892f236c46c92770d05123623086ba88ff22ac40f87f510fd0496274812488cf13b445683458e520d12224c17d136110e627696148843437c094434b8dc20d2a20fc4ed00f110561fe81308827061c09a426384c64252092c7010249102e7bd81971f990ff66df87450d6d0fee162893f26090fd61cf94530eb90fc68e188d310b50fbe1cf935a87db1f5c84541a3834642521efc3d51ef60f6e28d9094869f25ec0cc83da81d31bc41a7400d81d200321e8d135019d0ef633d880287271b6c3768f9101990d6606683e114d50d461928ad0869f24041b141d980be00541d081d90f610d2e36d86ef0dda258a1a4c6ef1a2a0c3218dc88322e23752185c44125310c16081844885e7418c015937685b71e2c81d83bd20890b56248942726810b4618b88bc8563023c18d429185764ad401a42898abe29da142c10126ca4a6c9d1427ba1863ef429b90b884ef1164a1240bb8a6e02ea137c6e30a51098e0d28f0e8347068c7c5425d8e261c545194213810659120f7d0a10b7a426a0f1c69722e9075e34b871322e9074e4ff8a31144253dc537419da9ee276a092c2c506ce2bda090cc8308de2dca08bc455022d047656c8add07ca2b5a08cc8630a15045e2ec86791141041607e95bc81b321746a795a08173033421884251d25028e45c88272419024e8bc90eb0e6d004e5cc88848003000400985e303de028c05c80930b5a15bc06c87450bc2178c1a840d9856e345437086ef0d26461c9d5839129a20c2a05cc5e10bc61df42d687072bd1028e3bd80a281530c2c1cb40a3815e070c66240a19aa226ca009c00101521cac05080a30ade13c42b887050026) (q (ReplayFast.packedGroup 6 0xdf40e180af019200bca8f91670242132408c8347024e3dec536838b130507ce348848c83d30aa400f41d1872e40ea058c4132bb100be0908043019213241b2802f016247fc0f981d103d2196413b84592ce2095213bccb70d2e59cc63c41d196f6196465f82af2caa323405984bf1dde3c2c1c5810303a209f20f9cd23171a335468884ed03e507a60f48277167a0ba45a342778d4659cc59d86a32ce60ba45a241e996c62d7c3f48b54816303240178121099207a419581d7068e09dc351920d2302237c058875684ef09dc0938be084ef09dc1578658868f54dc65584592d0623648bb858309da336a0ebc1d716c90cae5bd8ce317f61964157812704ef3e2c1c5905c83d313246918cd51a2233dcb24887b101630340c58c3e825304a40f48cc917ca31f45b48387195d075eb358b74805f02bc021858d0b1e132408c802f08b2075c351953116ea196412ac4b71909075e12a81e92c76075c0f9c659135a32920ebc45916ee2d6c5c496490d3211d443e402f8242010c26480af0192163c2c681190e8e1d2413b8cd503ae524c1c58413027a04ec5368087010a01fc0ac8031005e00a40c384df01ba0fe420d92b703e6507c61b8b87000e25d43218a5706560d3c8ed427787ee2da208cccbf0232196425b8c8c82332df41a3811883af0fdc0eb8ca917be31dc88b887b1016062c61041d78d2e0abc1fd81d718e22f44270812702f63dbc136813083af0abc0eb80b317b2049c13b43fb994e59cc63743f796c62d545ae81d716bd0d1e3518b7916ae2dcc22886bf246d04665bc8b3f16ae2e045b58b73097e1c04093811884ef3dbc1368eca84ab0d1c67941e9a63e0d1cb1d81e904aa592443d89ad10162f540c58c1a84ab26ac5fa41e98dfa2d045bb8b5b1702049c25f8118819302bc0908043019207a42e2833304aa0ccc15b81b301b109561d6925b0dbe4b64a9683fd1b2507a60f485c5076a104c05241e98b1e4ec41da85cb22c604f412a933f27a903260f48121008613243a280c9075a0fdc1fd827721ba10e213bc121008613243a281e901920fdc1fd83ad04ee027c1fec38b01b109de3a280db04ee46cc1df83ee87f70eb40c383fb27da06f402d8153219243a21fdc3fd0716082a1fbc121008613243a281e901920eb419982a501b10326021874502420adc1fd80c9069a0fdc21cd183266a03621fbc121069a010c15b874501b6027c06c40c987f6010c05782b70e8a1d0c1b2820b27da595423685c90b960fdc7e19051209a317c794849d085203221fdc36507f61962209c0c12c9e030a1fdcb2b055e0aac5978b3305d22cb21fbd28d091e119488a808301790e2e15b90c90825082e7e181991dd907a6057812100861d14105834d066607a486e80d883d307a4199838b07df3dd40d08ef68717442c86480d884171d14001888f071654d437886e5075a05040c3820b0e861cfc397960108c609d435683ef27da06f42e4805b27e250a40429565095d0fbe3a287430b9612521c5c745111e0eb40f4833307de2aea1afc19b034a3b42094cb7d17fa323c0948ce48583524c6c942779b7e0d347bf41bf874a4c4c89b87a481631c4c28c4043815e169405785a70086352c09080b100860d7c0df82cf2a6a05ec13b8521197109de058812106be010c0df82cf2a6a05ec2768277059e14720dfc04306be06fc1af8043024202c43ba80af2cd61c4c27683ad17c6333c34b95f109c254c40bd84552a6a31ec1608c25092e0e8c656858b214d02c6021835f0eea02bc0588cd71a922f1c3538d130e4e0aac5c782b70cfe091471d84b0816358340588cb91762342c1d282ab0eba237446c886122ee3d849068c8719ba162c58340b1ac1a224c058437182f622ca0dfccb917e60df423f40b18a1e2d9a021c35f02420dc4021838b01620b3ca9a929306ca32ec686817b08b24ae442d40b1859e54d40bd929306ca02c4b24918111a24a4c1b2885b26462e22058c995132e2da4668868909da0abc99188cf118e1fe4430919d285e204c32b864f10d609ac8b786c1044e02c421a81bf1a790e2e09083f508420b3ca9a817b25260d945af93230d9e231a021c12106e20eb4127835f0872568c1cb838302f6496ca1a82c107162fd465d8b771866116434490e1064a010c467889f19be214c68283f719124594686438ba4b60b0439384ed071659248c088d1089223441fd90e10e362d3a1c5c4ed17ca2da461386890e360e2a233c38510bd11269918b4088730d7c21083f517b24b4c46390cf183a0e8ca168cb486e30d7c21c8d1119aa59248c088d1171a0dc45e2443987ea108421c437188b21c9c3448bb906e21b1c43e91a288732e8c2858b5e87f7234437d92750c8e1f721b8cbb90d8a44921afcd211a460dc41fd8cbf08924b9c1af43fb997e0e1421c88d90f0a237443086a30cb248445bd84e71a310dc6090877507f60dc427884498d46231c86792370a610dc61678c7319620e1497c8713118e433caf08ba5075a54d4a96837108ce3c0a21cd23719f50fee6918775024210e4224839909e623643c2847707f62fe223bc47709e71a8c91b84f322ad11262248c2d07461502224c449070a10e491b88d90f0a48441cb943521164b9c1d1855317ee0fdc5f3455391b21e148708b488a830ccca2f907288930e1421c86a308922fb46419143118e) (ReplayFast.packedGroup 6 0x8841e7860d00361e0a097c06100e201d405480a11a8a1604097406180c202a405080cd007a0f8402c81ab1a8a05dc0d78ea9086204ec6ef8309088e0acc0808f3d0a6a022c6f382190a92372c025815d24960d5a09dc061027608cc9b281e0846702842ac8eaa83c3028403081ab1a8a06bc75481e1287251220f0c0a1019a0f846778626827701840508e99035e02a406680af28d204ec25e84731ae24c5428889c714d104ee050813b1d5106be05085e10bc6434ca3c41ab8142016403080a9019a0f842bb92ab259614d40d781e10116111c6ef81aa83c303340508ff31d5210c401e85e30bce05640bb817902e636cc7288dcb021208b43668319129506ae0d580cd0bc2078452e41ab81521442091c1c314e1018606680a101521b9c1a581ab015e51d475181230abe140c6d985110dce02841a594cd00c229da0f0c3e5151506be09181aba8f60284754412f9132148402b805500a602842f18ea91c363a445e785528153028405486930b9602a409780a10b921a4a097c6e701420d2c06683e11bbe178c2f086391d323aa4097813b08e624346b8413b8bc617841198c9904ae3272054c0a90142172475540a9815202842f185e10c723aa4373834b024659fc3ba412f8bc6178431c86e701420d2c0668ea31d5236cc281812281533aac050c0a9122e14442e180a90a4217142e0812f1726015c02a8d15014104be44c852100ae014c2f085e3133e26dc4e182571a5502a61c9947b025e1bbc05483491a2a183c528830728b639bc70282dd035635ca054c1af072604bc054825f0c3a0c3468a947b0dde0c1c5c18d870c460d2409d81e10cde27d48b1873d09fa285c31082e284bf06bc1c9812f0dde1b6ca1c825e869302a4288426182060d620d7c0a9025e0e4c2888d15069209840d74393825e3454054851128f603341f085e107561d141c943ab9a2a1df406683e10bc20e4e69b8a8a86b3111c3af412f81520c34a3d83590cba1b6c3a69477025d0d66288874529410c3605485110bc2178c31c877d294104bea7783c71c5502a62e185c10151048e2f085e319da33c2054c5c50152048c2c6865d0db61d3409785eb0a820c341dd93790a2a1994981430da99a15045c186011a2a01646c386050b761852097c0a90b1a163c2a08d150b76016428e830d05b203341f08db7206a04ba186c61b236634ba091c58f0b1a03341f086ef0cba179c486952d0186020c040861f259e14c43a296511bba0c3409142e3819a3a6c1d58d728153171405442619a2a1bbc36d825f847a4cea054c25f0152150468a947b04c1097e2e280a904be3cf4a3d94a11ce6066c6f5425f84be171486e8393019a0f842f085e30c722e4c81a8cf084bf02a46ee85c5198906be1718a268153171430285bb01520d6412f85411a2a18ac6c38493077630242cc84fd096205bc97b85350aaa06bc066803d1d4e381c5a98e54896334545c186010c0a033401e85e10bc618e46f691d91d4d124e054825f0a8218ac1ac859909fa2e0c68a8d870962033474f8d7509260eaa30ac0cd007a12c430a462b847a4d0a12fc3590c5502a605485310b16150407f90c704bd14c62f085e304da14c2054c6ef0a8234549f080a88c570e4c2cc46278bc23e9c5c046238c4608b41108e0a8c47394c10f8e1c8c4303341f085e1078a0deca258b808c3b1bbc5488d968c3703342f08a2314420f9450f40a1819a0f842f085e31a6e0282130c0cd0bc239cc7578d7504c2381a30ac49309fd181e0838152835f181c0d78dc2878f53bc1e38e58861b1bbc18689f48c1306e4a0e44939c0e086c70f41e1819a0f84336865d092617847318df514b2287c0f089fa8247399c73781231b4d181e02780491b111816066842d085e3a5a096c503025917ae32e86db0b1a17aa300c04d009636f21bac5bb0b4204821a2c375068917de35989068beb01d403784e48baf0d3c3a94575804601c409b4571831e4dc489445538c1a26722a0c5e10bc614c631c8b930cb1148603a8e0e8a3b36dc0cb81a11bd643746ba4519953e2ab2150d3c327660a8228ac1b32559143e25584da8893274c18b84488a170c5c7de44f38aae50ea278c5152a7d139e0bc93c3067104ee20993b10275138691480ae89932efc05744b19aea06646f5435f86be3b921a8c351158d12be5688715164d037e25580de85434f0c1508497857e094a24ad49301a5123ea4995c4891b16f40574477887611da23ad01513c63eca205d26904a50fe68ff847487ab102c1ea83f888ff110426e4477890e50fa23ac70524e249fa000c001000910e621c84d688cb22ec577446391f60d8a224c31d201d10e60cd81a51db900be01785a10a21038690a90dd01c10ff6241956287f740c4069c0d304e50fe60cd8f54833f3e2c7ef819f21290fde214842f21550e2e20991ff027704f409d807f2b050e267b481a11dd50dae59a8658825304a45f4434f8d2254b21a3cd6117c10ba607e82e8865718641c442e9895209f2154c5bd129909f621d84e284ef0dac4f3402f805e070c0eb425582f215e20ebc5a7015d04a61928c2a8233001432c40c9864a30ba017c02f0386010a017c1c3019202bc01791672a3e132487c8129038602bc26480c9005e0954a8f91670d6a04640eb827717de2f6425b8bd284ef54c4b39845917a1075e0eb8b7a84ab))))) (q (q (q (ReplayFast.packedGroup 6 0x90411c8ff12012072c01d8eef208a019c79580ed20be057412d90592a1a1f0c233851d83623f1212dc15d208a3bbc076824120be0204044808511e2402411c8219097a096c7b781a91581096e7f8803b009a12f4235904b086246a43c787c30fbe119c9458fc5013e096a28ad0591ede538482e4509836e3caa033c0ed2012013482f808f04fe54ac3d487eb27e6080c18e860b06ba3e94033905902d6586a278c54f0a8604e226bc22d0ad512f603c905c89674c5479544b1894e4a32257c433084e10b482c904f209612d42a2928c89334f1c82e4495848223a2249c17d28d911a638a92de877b025408487d30faa479c3de87c90f663adc4578183001e005438d83bc88cf043418e8142816f023c02480ed006e02dc27f44539e460c6478b42138462084a21fc4470ba61602208c46f0821107e1c7802e86ab19fc15787f910c20d520f4c5a1015d010e0f4804288231a5c33f8369048e04bc15792a710d60f2c3608225086a05a422243e5897626a21a7c4ed0af6157c22985088427206c4a841258f5a221a08bc71322d213b434e40b1822e1c142c685c90e9e084c1c7874b23fe04941a780b08427045c2b685bb024216342e491ff247e063c1f2936504da030c1098741161a26647ef43e5822e15b42dd8121031e16342e4825082332aac0c78fdf02fa2a9208bc56d0232163438285c90e9e47fc91f856d15360e1c1c7865914ee281c52e8a8b14fa29341238116870f067454d435590d60c1e0ed84b284b3481c51e41e9805e046c09041e3a5fa0d52093c0972a0102ce34d81e880f301e40598a7c819b2ccc5d9407980f2169c05980cd03c6163c2c6865914e2049c52e41e381662a6a0cec659140e28f4a7b8a26824f0c1c0f1411d85562732059c07906ea01e401780cd071e4a4c2c685c5071e4b04988843f056e3f044c14079819a06740938b0f13de163c577858d04b213ac059817d178201e443e88810ff2470cac38aa28167163412c858f15be2a941c082af08d202cc42987f925de09941f084110239096656c859f159a107c57d41a7855e0d12093c0cd033a163c3b8818b056e049c2c6841313da27744ec89db153e0c942d189df0b860ccc8b6418b8ee2163c95f93090e9245cc2d18e2506d9049e3b8858d0b1e104c0938afd15d22aac55f8acf070e062c585880d0d1a1c0c13b87f92612567455b41278b1a1dc42c7841307ca119c1c0812715da2af40d387f710f64b940bd9309156a0664b3441a79016062c565412787021dc40598259024e069c0bd9309222e21f443d87f9101656740c58ab284b30e0456282af04b211a643e911684b302cc22a88530ff24bbc12c826507c21044561446788262a9cada8aa11016062c55143e596022b9c55484b70b462bca13bd173280e4ada0cec0cd033a27bc2e282770b1e0f945748adb161a11bc55543e584ee063c570839f02fa0f9213bc9f30b1e16345788b11160a2c8c57185b7156106762e28277019a119c2c6841313da275c0ce89d888cf2a6c13bc0cd0b1e09dc5774413871e53f420942778b8a09da231c715169509de59380cd0b1e16342318277071e2c3455f8aab29ee2b3a13bd4fd0826119c13b952d0929119e1be8381167d118e59380cd0b1a2c0c32c8697095e45d2209d0f9082510fe1ea834f01a5104e39193108823076cadc43fb87f60f521ffc17d15b10f961dc8fce8037006c27843d18036495a17ac01b05e90a1600d8284807f006c01f435580360d521e3c01b146d055600d81548777006c234429380360a4a1d5c01b07fd0e4e00d8f2486db006cae3435980361e8a04ec01b01390a1e00d8286823f006c08f42fd80360bf209cc01b02710d2e00d92f28607006c9f742b380360c0a12ec01b0ce908ce00d86f2819b08cc0668a7f04ba169c4f2425d9502097446390cf13ca1694159425d914a2802066c23304ba58b412e8233019a168c2d3858b13c2277c334867b13d909761198a99019a08cc12e834b1a0629dc2d089ee8697162c538425d819a162c1198a7309d61be412e4309874e28fa12ec30921b227bc2d0825c861327cc54b85a50cf6508453442338466169c58782330c0608cc2d38233019a162c2d18b0315f248348c088d128061962119c23305ba2c92119c30904660b7458782dd0b3a196433d917b15f10d2604b82cf08c50c361e7840e86130b745934233819a16ec021858b06122c941198b0e861316ec0218b26846708cc2998b02860f1c5451e42e3931a094a133c17d04cd0ace5318a350d46464213bc3d50826135a066c6590566169c06682b305c62a7434b85a104ed033615985a705c629f406682e385660b762dd85a100850ace32c82b313dd033652e80cd15350ace5928b0f0cf60acc16bc5a30b3e2c242338af885672bbc0668b268563044498b407b82fa01ea13bca7f14be59cc53c425fa30e2862063c01b01f6031a12bd0d516050306061826d01024c5406080c3053200ac1e842338e262c22064c0c917e106fe35281be80f70db403d41e183324dba0d7c0ad093106ae07282b0827709dc4fa412f86d22462066d15b247a468205cc03d05ad02de02480b6815305ac37540a1887e1fb2030c0eb0f31016621484108037018405486e7014204bc2ba834b131e14d429080570172014c02c8055008e0284066803d1b96386c7488ea902ba) (ReplayFast.packedGroup 6 0x5b445882c92056032c1e283292012049c05b41db897a03140e88fa5005e078408680c304e2025407385b109364d040ed87a683c300bc0e88fa5021a03140618271012a14d42d683570f7e076e3e58183067a0eda0e8c1b9018b028c0bd80c5037a030c822827f201209c4004943b0b5a083c0a083a88147030c04a817b1ede0bc408580a31f4a07443d887c9030606e440e41d19ede058c0bd82f128120b640518fa503720024451825281473dbc0858163007205ec17880c3012a039c02480c51c7604fc0de839901461f4c3ea87d923ce1ef43e487b323f20d5c05c81830d4e1c6c1de82c90396092416f832081473dbc085816302f60bc4061809501ce07240cd87a90f9a47e40c1818503a21efc3d993cf014650220e8c0c304921a9c0bd80c5027e06f41cc810b02c600e404a80e700920d5c05c871b059222c415a87b70396453419087ff078a519a0e5c535093607e40fd91a9002e108c20283cd0353106c827419b9ede058c0bd82f1097a1ed43e093cf28120d5c05c84fd0abe0b64192853520b240ac0a6c179292e15e2061c17b018a38fc71d84f70f521e9c3da87c10f96030c0fb814d1f4a06f40ae835701720e6438d819b1ede0bc49e7940907b212420cdc4bd0a22044c81584f70f4e030c1e2903b00821a047f8814d1f4a1ea43e080b906260d5c38d817b018a06f41cc810d02ba1f2c04a80e700921a1c2488183064a13b4093c5350fc212f401d824b0f260cfc2b0882120b2219c4998539084a412a089c009022605b417d82f9024d05360dc814d04a613cc0878e41022657ec2a882330a4a41720a6c0c309ee1ea43da817b1ede0bc40b1940905b206e49ee8252818713dc04a80c52012030c14c81a9033605ec1788f6f02c61ea43da94090f4e1f2c085818306ce4f3c380818509d61f0471f8e3b29be0c7c0a6880e835300240d481b5a97e40aa0d4d009018a030c14c84f70f521f04065819b83723e92065c3190171030e80484f70f521fac04a817b01ce012406580c31fe200ec10d81cb04061c640a68a1920ba485c017819b20760be4815860f063205a482a8fa50f2610cc0da416d82ea0024198414d8f4e1f2c3d487b502f638fc71d8f6f05e2058c08593cf28121cc40c1818509d60d9c45a839b1059030e27b87a70f961ea43da809503b6030c0a68f6f02c6042c9e7940903060d9c1628701064a0e6c1e5880905cd05360a682fb0602198a0a6c14d1f4a0c64815817521b505360b790db20560c945c840cba01213dc3d487eb05fe3fc450c80c382f600bc178819b060240ea05cc15d268902de40d8ff080cf073ca0d4009801207447e2400980ce02dc0048081890e4172004c0811e56039c03380b7017212f4057905508da086425e85bd20ba4164245854520961a2c21684fd0a3600247b74081a7da019e0338323010206ec12940819e56001c77780b708da02e40338219010212f40b481e1029a111424d84c104fa415205bc0b900ce020404484bd01963cac05b84a709b902de0b4817b0432020482a816d01863bbc90b80b682db10b4219904b20b248ccab140cb817212f436a9055262a3bbc10c81b71f4a12bc22640b983a23f1405c904f00ce0c8c10c8085010202240f28eef242e41740658f2b02da4154213844d03523e920b6c089010202e425e84e4819703b401b816902da032c82a416d884e02da065c04f097a137424d93410f521e4c0b680ca83cb02e414f40cb884a4164065904a83a306cc033832304a506d6a709058835306d412940b9a0ba02e4777846d209e013c0338219010a022425e816901da06a482a848120961094426844509fa3f149bc85812cb106a6827804f084e11149ec8fc523ce06a4aab830e835306c43c640b988da413c027806706460864243848b20aa412c216803d02d203d40d480b90f063fc424d878d0fce08ec11793df20120d7413881bb036e16cc10341a9a09e0f3c01e842d009e019c10c8085010202240b480f50a021e0c41a87e707c6417c4c99009039602e424d878d27be09c40d440b9809e10b401e82190f06210c4268085011212f426c8d3d01722ed20d4c06704321f441008fa5062a06d48224067810a0204044902b11e208e412090091fe2417c0e580670352096c82a81d1209e0794236905d0916412c33983cf07d220fc41b87ef10864f94a38827109364f7c3c641e5a0aa09040d482391fe20204044808511e2402482e821901024dd47e281e502ba05ac0b18fa520b253847b741e581ea00ec026878323ce17ec25941d180ce0204061902b04720904033905d20be07442458bba83a340ac1208067035208e47f8803b0102022404288f12012013412d905501ea086424c878f0fbe12f4a8282d9005e13fc2de90590a8a09540f2837b23fe074224cc15d02d6058c7d290592a923dba12dc067011212f424c41a9a0be12f421a843120aa515c8254067a05608e47f8803b0102022404288f120120134120905f1dde019c12d81b9036606ec7d28fc51e5606a421a8437086210ac82a90592096413c2a284b0835303b410c8081011212f43c1844d088a479c82a846d2aae126c26e41a59dde06a490b81a5013e40ea12dc15d02d6058c28a8fa480cf3bbc11c8ff100760204044808511e240240e58241043241140338f2b04b606dc7d2425b84320204044808511e2)) (q (ReplayFast.packedGroup 6 0x25044ac407b87f6068a032c06511aa06cc032c07b0b86008448b807b09f204c40328777072a10e203dc13100ca245c038806f00e601d40ec81ed09be07dc0f08923127224a403d893a83ef16bc49a41ed8b7613540f681d7126907b648b807100de01cc03a81e1127224a449d84211249078616e891683b301c448b813100de01cc03a877721ca0942098c065122e078409883750bea0764a3b924683b3245c01084f90b220762098c07100de008c03a81e5026204dc2c8858d09c90796498891700de008403980bd057e2474157820a83c301940388023026a0e440f0413183c2245c01084f90e8a04c20f0c9170d6e0ed424394b680cb245c037802100e601940f0802f075a0af405e81cb06be082c1c785c30ef200220f0c065073201c4037807300ea24ec49886970976141c46e886123722472032c3b103021d9c4988065123d077602b80531fb63f4c29b8f9283b724844968927124a247c0ff892883b315d420a41d18d2e0a72009c0130b7d072e4a08947054e25620cac713254506061d781d882ff404418c906a8103014402985af037a0ecc0ee4047912e011c4e1897d126216b41d981db133d011e02b81d10396225c0238023004202bc26190b70102238c49689230812101c493819512523f64490818102fe07f41ab408180ae42dc028808100de01cc2d683b3000a0af4004895521790776032895283b725640ee897083b313444bb836c83a30144040805700a659dc7db41cb80a2020402b8055202e127480d41b58eb222a4326406580de01cc13882ab00c906c634c9580835f0c940a141a9914a2a620d2c2a71409066e1558a1882db025c169823282bf091c1bb83f1067d05261b580d081670e34059414794fa51b453b4143958e00bc513413f8d2e19fc15782470eb20da409788a90add049e5688ac729ee2aba04ec351157501f604e807c819f136c22084e312ce033c14841138a2227ba068c2b70011031634b839f082245ba061c10f09e2054a05bc6d904dd028e342812a81030204799807100e60ce2040c05500a63c5c22980a3010202dc78a81470f7e1ecc00780c303423ad2061c07100de030a05bc06f016e01c4061c07500e6439205bc0571e763ad42ba80b7006e028c02a805308a63c8c10f8f1702be001c0d791a90f86052205bc42508523ce428f8f3e8103009403982d9010207b478e408185b20202051c0531e2e015c79d85371e7e14d403880750afe17047a0408180e2008c8834065857a0022020c2fb2a5100ce026925e803305e456040158a6a15da004c0a313de0054795851d002a3cac05b905501fa020477780ed006e00243e591df003241640198fa502ba012c25e810d0122066419d818308da1b54827842928de1f0c8d481bb09561fc416d90452bf211041cd905f2096019406882211ede3fc40209008816f020400491df003241640198fa5002a3cac05b8fc5198e0aa429a853729f2413a040c01920b2030c00a8f2b018a006482c80331f4a14dc82784bd01021b52062c0151e564c5400c905900663e9405b8fc50552020482a40b7802a0c3a004c0151e564fb405b8eef01da1efc3ea80331f4a057400a8f2b001206940e481b103763f1482282db017202441cd93430d3e066c3e64019802a3cac0dd80331f4a06c47e2810d02ba00643df81430b6600249d94019802a3cac9f680c523be0054795801920aa06c425e846b198d03163e587b323be00cc7d280151e56006482a81b11f8a04342ae8f6f05e24f3c15a870105b20314777809112921f6c92a8184818b005479581bb208a0efc81581790012525c5ee4019802a3cac004801902f202de129801503763caa019c509002b00cc7e280b720ba4da47b780a3097a031429a953d03663e944578c610f7e0b643d9801509fa102a062c0b700663f140628ceb1f4903160198fc5016e12f40d9857700663f1405b905d26d23dbc09f80a3001213f402f93b30b6502de0198fc503660b6c0198fc520ba02dc82a90311dde06cc82281ad1f4a028c25e8253013e3dbc0ec84fd2cb212042c940b7816e4162061d055016f12f424640a3897a1442019c4bd0a2202dc0e88fa50146030c138809501ce002406287cd0f9e1f043d58357017247e40da849b0a6a0024191831913064024180820f1fe200cc9d08423080a06a2062c0b705b207447d2810d02ba03141cc80a3012a039c0248491030605b40e481cb29d64d042a5871b09da1ea416481132056260c1e283290602049c7f841cb83a23e9408680950306028c00481b501861a9c05b82d903a23e9408680c50732028c19183c513060c04340880504920c641ad91be82db030c0e88fa5021a02540c18249016e057406283990146039c02487d30fb2479c3de91f906ae02e435382c902da1c6c353902b06420bec0e5803b1fe102de06180b70d4e03140e88fa50732028c00481db076249ec81581e10f9a1f0405c832502da2f320f0c0a3018a07447d2802f03c2030c05b810d0732025424881830492002493d902b0d4e0f140f2914d0ffe45dc40f9649237e22e45e441e5801249ec815802f0632079445c8a1a83cb20948c09649146505b605c82c901960f148a692052c5d02de06281d11f4a00bc086815d0732028c0618271012a039c02494eb2682152c16a84ed0f521e9c8f3871b0f821f2c3e981830392) (q (ReplayFast.packedGroup 6 0x19fc157871303a2131c261818713de062450c819d14fe29540f98a62833b292447e80c4832723dc0628a4483131d54138811d8ef60342059c02502961a5c2dd80b3143204748dc8a7d0d2e0e9438995e111ba200414180eb0ff209a421a81bf0442013427687132bc2236c433853b09fd02ce059811b831227bc3aa811b070d0626059824f13de0eb434b8a3f14fe568c1d18370830f009441590cf2326064a074c68f03950096012814b0c4a03a45348419151d03a60a088dd10c2238441888d90f0a207c44a87f902961d543058611018a2934a2c838701d206a2012c0251432061c0f489ee830f19fc15781b122be2bd2012c9ef004a02ce34b8a4d0a5e28f2012c14b0c4a1d540128a8f0e2228f41c38a7d0746415c55c4025875a061c39092912c1e105c1068025031202cc0ce4193abe228ca0a5c67f055e1af445490cf0283464c51e411d9152433c50c95e10e260472094c771153504768c98a3282370e3c94940e1953600bc59340cf802e535a040c1af147901c6070812300e2020401792d52622046c8a4408180e2566404083b1152e286415582b7023a282c5208a29064a0deca85408180e2566496a82b714320ccc040819b025102065128a052b5a28ea038c659071e00bc03883b1153501c60a581932a6a061c0a08081071e00bc38285af0d62169c984833300021d143a1852d0a5201c409a80cf130243242f74193871e00bc1c3414b871e00bc50c819b056e0ccc094ca3d074206bc8104123824600bc0ce41238eaa0476988811b0ef50386070811d0246046c094412381c2052c08e812314de0e3c9498bad074a0adc5b682a7070206cc816414b823a038467981fb025302bc0e18a6e82470384580411d81c207dc53740e181c204740fd81d908da222a08eca71005e048c57f811d08da076208ec68d0e0600bc070827702520adc08e800903ca1dc42c9412982964c22070c1b501c229cc0178b0481c306d40e98333025203840c981bc81c3432409e80e10ef601e41f790dd227d06f60da812319d2074c346870300121dec03c81bd03cb00bc13b9655041506d609180e919d1046e98885c5023503a61c780e92c4d048e0da8cf7024602bc2f4877103f607941d791c900f20ccc094863919da41fa0f2c77103c907ee3b895f50762104a0e5c461077506d667186790bb22dbc0e58455036a0e3c5819293175e2e54a8390d683ef00bc58041ed83da070c52641edab1e02ba068c2af01a10786057828914e107660e58c7f03b229c40178b0502520ccc01785110ee2598436c81e1230e079608e80d083c3338c0c783ff1f9107660e58c7f03b229c20eec5ad13dd07660ec85110ee233da0ecc097251214420e5c1cb03b1076e4ff88f9018a291a0ecc123015d072e63f858f037a1a44626813f16dd06f62c78691136a29c40178b0283270abc0c941b5828653dc615419393fe00bc5544181ac6e17520b6c6970369033606680d082971dc428841318d921b0c1b4940a81d30e3c3b985c521f10046008816c819f004406740bd80220982059c0110691022e00884cc81030044074407580220c6a039c0112c0501c6008827480df004445f406580221a8202bc0111a010156008875e80a70044481405180222402023c0112359010e00888fe806b00441ee402780220aea012c0110069008e008808a80431cb438f834b0b29007e0be867b2566231c8ce90f10681004649a801f0b5e01c40d9806500a6010c00880230042009401380470102205200fc01f00e201941db401f926a01c4021801f002201bc02b805500a201cc1d985b1057e17da038c065016624d2032c07300de019415c805303960022032c9350086007c02a818106e616c2029c05300861dea029c761126a245c017801f008602bc008807100de008c010802700a2014c03980752b8625bc0c0835909f602f415c81cb00ca144c28683890b7a3712032c011122e036c149932e8087245c0218065005e0b741ba81b302961714afa406591aa010e2dd801f122e24d401782dd06ea25b4021401f926a168403240118022007c037807509c616ac0894011803e172c008806f00ae014c03a85c70b3a1b74256401f8262007c0118021031a0792098c5c300cb144448b401f80ca007c059c07100de0144029807300ea25bc0de401f922e019400880b3005e007c3bd95f4816700bc2dd81212bea17440a5401f926a169c03780750b5e138a008c01f016604c40ec81dd0022225c2d181da8023007c059813103ba076448f85cb00ca015402880110325077649c867b00e201bc03980750b3e167449d892922f624920ecc131127202cc00f807100de01cc03a892903b2167c2ce893b17d624920ecc1310042245c011806500a2015414c82a5031a24a400f85c70b86249c0c981dd030205f4491419380e201cc0378075026224ec4938713016624e433d84bb03a104c60f0801e8167007c48b82dd1261007e038806f00e601d4059801f126225bc098401f8166007c0118021032604c60329600803f01bc03a84e3016604c403284bb122e01c402a805100e624e449d89230cf61a5c1bc8343003e1b5c48f4131922e16bc2d489311272248c49489270cf6124c89d93fc816701bc03a84e30976245c09881810b5e24c449c891f01662472098c06f00ca015402880730ef20afc14c80090022) (ReplayFast.packedGroup 6 0x1eec022842300d610bc2168431084a39947308e6d1cbe0124711804d1b4a015407e81011b0a3594443955704e209e424d82171c1901363de804c80ab00ec6e085df0bb605dc02b89931c860814706404d807637040a994df001e0b6419293551c85012602284251cbe10c4736842d1cc210bc7328423106e479c73485cd134a4f1c174849b1aca555c6c24045906e1ef401d8dc1009a39940228da502ee012407180f301ea05640518e231cc238346ed80bd0196390a024c0451b4a00f4414804d1cca00ec6e0804b00d201b40248e230452087411582231c8638347368df311d60bec99a4049807637040258069105200f40368219009a39940228da502ee20d40378e610092361443b844b1cda05941138e0d1be60a2c40d4049809a39940228da502ee20ec3cf8837108600f402a8e5f009203fc6b287db1bb64da473440558bba176c07d4045807a20a40268e65106a1f5441b87bd108600ec6e0804b00d2177c2ee85db02121dfc04688af0a6a018c03680f701ba3614711808f1aca03fc0228e43017a0154730843d1cbe03ee24e840c808b00ec6e08225043e01146f98e0d1472395a031c8290f7620fc3f2803b1b82018c07980ed01ea388c6b28e6102a602f40078e4305b239a40c9848705e637ca07bc03b1b8222bc29a94df0f76012c034806d01ba388c07b8e570622376c15a93cf09de0b6419384fd0b76053472140f781f600ec6e094df02120b4418e8e431c1a0a2c475881b1cda089c6f940dd9a9a08a410e822b0446390c7068e6d1be64d540e785f92ade185c17680270465013641487bb007637040268da50212140c1eb8153019f033c73040c38a6e07d2051c0ed23063592026c03d106e20a40268ddb01463594734809b09f201e42468e60814739a403c8829007a20dc0268ddb10761e7c8f382b11b0a555c24d80af0b7a39840e1850508da136a026c7bd0076370402580690bbe17741ab810d0a6a14dc3bf8e5f011a02540488d851aca12d407c936101ba06ec72b84671c1a0a2c8908e231cda03cc115806c809320a441f803b1b82012c03485db0bb210f41e1821900da03ac07b8d851c4636841478e6c807700ec72d803d0bbe177402680a31b4a06dc0dc81ad1b0a395c6ed804901ce025408581972c961e043d3839d1d6d028e026803b1cb635342ee85db0bb2043ca1d85350a9206dc0dc81ad09e615442aa8e651b0a395c6ed8e5f085e039c04a830d108a20cc41a87a907d63adc20e952b09fa09c47118e0d0be604e410940678ba639c2026d2d71b4a019c73293ad0099019e03392d71b4a00ec72d8069085e140c0b18835105221b43dd8565279e14d48ca8dda80cf4b5c6d2803b1cb6176c0338e6102a6028c732842f0a06058c41b882910861eec9e783d71bb6041c8ca81570a6a0c3472f40a3a5ae36940338e6102a616ec01d8e5b00d217640b98447225a4b1c2a681071cbe0a5c05140678b7a1c94732403b8076030c96b8da5009b09346ed403b81864b5c6d280390076388c0da8e6101ee01a493593ad232a390c73285350b7a08a421981a910e621c43f288390e1a46a40c981891cbe01346f98e6d00ce38320dece291cd106d606192d71b4a054c4f740c38076388c0dc80c2835f0f2472140c38782395a01dc03b018616ec7348481139101de11e8076835301a42b441a180f239a20a9c1a1032e35946ed90311cd100ee01d8152833b148c73441539cc23994067c5bd018739a4023c079015d00ee1468e431cc201a42ef85dd02e6110c01d8e6d047e36840238d8501fe01246b28037011e152467581532876041c6d286b7019e13f42be403b82e603d403485df0bba08b421a803b1be608dc011887701fe36146b28049006e4f6404780c30c0e1dfa01dc22d0076030c675943b1bb636940c987b90e6101de220810300ed064e2ef85d905c2079a0c4c5db0bb208b421b863282c717742ec850307d5030e2a68e5f009e01a4061842b1195056607a80f31cc2388c118806e818717742ed85350a9a397c215840e80d305746e081631b4a043c0b48e4302d6399403481591a9a17742ed85d92876030c97f853509fa147c72f95151cb5037e0568f012111031e28780df095612140634187804a28220a5c11d006729a40198699142221844ad8a06828300944ff411d81a22a6a08dc36514d2114434c80d1153604a49388a7d15161c9c50385d9055e046c526838f0286179451e82451122097c38e9458823757cc411825881a3009450340b3940200945404033897e29a2012c02511b20502012c89b004a29dc0c380b32be2237446c87f910c2207c0c4811b0066246c0628a4e806702bc33f82af0e26074426395f111ba1fe443088d9103e0474261819311b6219c25d89ef0066052c06891ff01ae0dfc87a81da806702bc33f82af0e26074426395f111ba1fe443088d9103e047446d886710821a5c9d8803303b60e7c1b4824702624e741b7834e82971a4439584610cfe0d943a2896b015a09acb34824314321acc12e403391de0094057867f055e1c4c0e884c72be223743fc886111b2207c08e84c303261184276917711b6219c265814b086a12ec3aa93b103b643cc2bd88a70b0a0714201810d08be26a40c18a190f9a00cc0df411d948623cc062411b81661d5408d811c831302cc05795f111b2207c46e88610ff2)))) (q (q (ReplayFast.packedGroup 6 0x40ec08189a5007e44148474055800e3ebc253811500a901660e1804480ab126c253955714ca423a024c049009b01e484a404980aa3f3402680492126001c7d79095015e48a43078efd00ae14d40f0405786ae1efc8ef833b08da164a02ac04d1f8227bc0d983ec809b01347e0906b00aa01e413190dd0792002202ac04d2926025c84a8053930e1652026c04908724254307909500f21382024c0490b824252024c5771cee151c1d54047800e3ebcab7912102fd00a607a8029212100f628b9094807703b401d8efc8057173484a402981da039c0148efd1e6a135498a40299cee03cc07680e720763bf479a931527be11f42448286801b4f1c14a4007800e0034304908b02e20f04a59903a801b00a40234007807a001c29a85490aaa423c0158049009a014c77e8045212610a4027816b1cee16ec91490951306031c02a8f3508da1204282908d2b9e1e7c41d800c80ab41ac7bd803921260c140819097045a4bec4e895ce80a70124835802b1ef600e42a490930aaa423c214804f0a6a00f400380450b7648a49cb90951e6a121c8188fcd02160f2481d8305212e43dc0b387a92b9e4d0424d89bc809b00a4024c02b1ef615248498555211e10a429a803d000e011c0d681b91f9a422c054810b078248a481d80772b9e059a023c00713dd01160239094805739dc015804502aa149484a4045821e15442ab8e77007a001c29a8549212615548478429005604e427e81b91376422c91490950782149481d8233020601cc1779496807b03d407680e721223bf49cb8f34805705bc087814f005306e41f640079cee011496b94cd00b606b40dc81b707be025c96a8439000e3cd4849837501ce05ac84a85230052144c846803d009200ac2ab887105ea08cc8d48ff905de08948354049a87601161ea80d3035a0baa021d0f90b3500fe84685ff0096425c846853702c210ac02e803f207610ac01b81f506c2182c30686290936404497d944301ca3cd201fc42b006e03bc11592fa8077039c016d3ed1e6900ae84a8535212601e401485690c1e48a2014c42308664f1c8484023aaae3cd200cd0970c2e073c2fc82351cee041c1818faf004600a411989a726aa506c30590930032423a014c1cf212e08d401181f10bd2185c73b85f906063ebc159802907c21bc427a80432ade028484995cf0bfe423a011ce770c2e0acc7bd85f906063ebc0ad81070052073c1f082d905da0bf427a80432ade028484995cf211e0fdc09685372231005e43a8566801b0f3c21283e68017068401d8dc1007e369408480171cca013405587bf001a396c00584410bb6008c24d80591cbe0124a2a8d64804717742ef803b1b8200fc6d281090046012c3c0800d1cb6002c22089bd1aca023c7348d8509021f8a00bc017001600b40158d85001a396c08284811cd100b6005802b09563612015c5dd0bbe00ec6e0803f1b4a0424011804b005a359404787810f7e1e9c3bf80531cbe002c0348045115e537c4438535080a09c4250821903f23834107881b005637cc06e82251c4602f472140458076370401f8da50212008c025802d008a3592029c00d1cb606f400540498076370401f8da50212008c005804b093612a46c2804581ca023c024402d801a396c029800d1cb6002c2dc802d001600343ca8e5a807f002c0068e5b008a39a4240803e809b14d4005800d1cb600ec0268dc08047003472d80391b4a0674011404d8a6e12c472f4023801a396c00580391b4a00dc6b280231cca120c2ed89c5007637041fe830b1cbe156c29b89a08047040422081770a3e22dc011400b801a396c6a685db019e3994221800b007227146d281770a3e0eac390857c8017033c732800b002f1704734400b802e033c732800d1cb639a428b93691b4a15dc0678e651cc200ec6e085350a8a002c72f40179cc200ec6e08ddb021a005c6c280950099005e6ed8017011a02446b280f9001a015c72d401780763704086800d1cb6012c2ef85dd0da21e043bf80170f7e1e6c3e780b900aa359407c809900af55c4734405583320cec9f48183066e0612029c5171cd1002e2ee85db00150136075800d1cb600ec6e0804b00d2177c2ee878100921efc24d849d028a397c29a928c8093177c2ee8810808b00340ce8e5a801b01140068e650bb2177421783eb1cd213f41f4846d007f01e42c94019a8de4f2c061400d809a3984033800d1b4a01347308153088e00ec6e0803f0032390a01fce69009a39840228d4d0bba1764024846d090a11ec1f484311cda0f241df8e231cae00fc0454049809a39841e480491c4501362ee85d9008a10b41f484731aca00346d28ccb1cd213f401e846d00763704084804b00d2177c2ee93151b0a013405f9375011a376c3c081970faa1e9c23c404da556173c738400d808a17742ec8177001a39b421883e907d611b427e804d1cc211cc4868d6480931564738400d82ee00340248e610bb2177402283eb09fa013621f8e708093012472f85d90bba011400683eb09fa0fa4236817708e635949bc8ddb262a3614533956c809317642ee8045001a0fac27e81771a9a4e2c1d5400d80d610b42128e611cbe05dc0298e23001a36144dc81ae801b05dc0298e23089600ec6e0804900ae264c721800d1c1901262ef85db020235941958e0d04f204941014045907e20dc41487ef23ce) (ReplayFast.packedGroup 6 0xe9c164871510b1003e016833d0b2228d44f78a2f001e00c42d58a7680631c4c2768b99118e1ce432286492a6100b62c88961146a0cf40078092805300b4128802d000200a2016c6910ea200041a6802d21ba460c99a8252805b0004247402b88da000401595c5005a094200ac70500021cac1e88015088202da016c001221601fc042910908da00b401792ad092d00b6000951d005a0b04052402d800254b41c583b4805754b4014c38b2bb100560008135027a00c427a83f8800319640148001002a58841c781188053000400a9621071e491c157802880030004b10838f06ea0052014c18f001209b41284015a48e2974b1080010cb2046c2d289ee800300541cc9621071e491c00083b90a22297432c814b0b5629dc05991eb230224bc54d4023803e0ecc4f7401f856e00a40044015a48e007c01191bd04da571400a8a1308d6132200ac0232192007cb10924704da0944ae28111026e13f40bd800106ca0e3c00a84c51926325c4b48c42802b005400f4023800258841c78023003e025c3a5865b2c420e3c92380c104a257144df8d98805328640cd81a480470ea4853401fac42491c1c780970e960004011865913de16ac00f40238cb202bc4f7801f05422efc8de800912f2066a00fc14b1346429a000c001022500562dd85108003588492385af015e136c5df80010cb1003e0078014803b0de400f4019872601f200bc5af15a100565158a3f06ee27da007c00f06f22d32007cb43071a304a006d0a70a164202005c44908e9001e01d800b008a48a400e908f087600340078f35008a16ec0059093000e3ebc00b8f7b0212012c73a801500f600641eb805f0a6a158484a87b10f6e4a3420d964308ee479c3d0883d211a0f341948efd2aae0f9c1f5808f08e2221c05a8b97105e4aea00ec0450b76002c84980071f5e14dc00a8019802e3dec0038faf00f62a2200ac4bb0016424c00b8f7b09fa573c28190950902010c200400d801e3cd40059093000e3ebc00b8f7b0936003425380bb211d0036022800b2126005c7bd80071f5e15842b1800d1511003e022800b001e423c914800b2126001c7d7853701fa12ac2dd800b002e3dec0038faf00f6425454495cf090211fa007c0450b76002c00b8f7b000e3ebc25a800f002a48a407e843b09ba425424095cf1511005600784b50b76002c84980071f5e005c7bd810902b614d42af94f9211a04ac3db883d245203f421d938309ba0f3423680d4801f002c914801700f500360059093002e10cc03d90908017001c7d780171ef604240ad8e75001600342dd8029002a00648f781c909fa1f4c3ea87bd0f6622bca6f800f0a6a13a438082c3064e1e5c83588072ade0b9c11390968033003400b8018802b003400b8015003301e40d14015801a00a42dd80071f5e005c7bd815b0072012c27f80150056424200ac00d005216ec0038faf002e3dec084815b084e10d4216908f212e42341e9801523de072427e87d30f7a22bca6f8535008d005600b82732832068a006c00d002a005c7bd80071f5e02bc0e18a8900be14d419484e720d5003600e8015001a42440038faf002e3dec084815b00960064213842d211e42342a2803d0aed007600680f52121006628894d8802b13f400680071f5e005c7bd8019010e022421e844b211e007400a88ae803b425c84880071f5e005c7bd815b00721efc3e187b3003a135c835851123a2003a00ec0f101d600b477e40198a2213f400c8fcd13de42540d980530b2a422c00e81790fad006600b8f7b032e003484880071f5e04240ad80390aee14d40a28c610f860b642a2908f0e1a0cb4af1400d80323f342239095278e3bf400680071f5e005c7bd810902b600fc27e812b0f5e1ec423691e7004500fe22380191f9a001c7d79095278e3bf400a8056801b3f3400b8f7b001a067a00cc01700f60062011c4471632136c1088efd0936008a00cc0190a6a00fc22380171ef6001c7d7858102f241aca478c60807f005c7bd800715263eba00cc01700f6111c4f781b32116006427e82550fad006684580071f5e005c7bd805f062e41ac05e82da802f012400b83db2125005e0248017211a148c84a40178aba00ec00b804909fa001c7d7815d085e006481d80ff007e0134835817500821254032908f245214dc1e78d270f8a3f3423693748083425c11382211ff20104808404d802e03fc73b822d044a087c84b8ff92022073c30983c722350066079803f04520064835403f8aba005c02680071f5e057402594f50f8602bc914909520623f349e3810d087651bc84740198456088c10e8ff920220bec00c925c802f013402480071f5e05740258efd01da425428d8523212642342178045245200fc7e68439021a024400b805500120f24835817500b2423ca3787bf0f86477ca7a82ad016901660048527094e10ec02c822b043a425c30c901080b3001c7d7815d00961114236832f09b9015600b8049212a146c02292292126148c846842f1dfa03b402684fd000e3ebc0ae804b0206015429b908f094e10ec4d2841b00e6137484b83cd20d611b41168a7480ab005c01f843914ed005e01f8fcd000e3ebc02490950a36424c291908d085e13f40ae853506ae005c3e3403f8092425428d80452452148c84690931dfa013427e80071f5e0ac479a805500b227bc0d9908b0782)) (q (ReplayFast.packedGroup 6 0x1c4c3aa8535003e00ac2af90f30062004c20183e513f900de0178021004624bc8c084ed0b06117c22e8653032a27bc389875b11b621a44328a4d02f613b400080af262201c40a1855f0af61c04341853d021a215c163964a805f00bc01140318e26481c098834e805f00049c8402b8082003c52e40218042008e54d8767004500a6000947703dd006e12383690e521a6426182af237219fc455881f0fea0cd4953833f2aa6114422b845b059a0b2cad2833a802b0e6459083bf29664202003d1bd0011000e3bd800180020fcc01b40018cb200040018031000d00060008037000603342cf9187000a168c36c801b0b4e062c9dd9289009a011c00a401b806e000c00080cd03f600bc0c5945f2bbd000603c8029000600dc000802f003500a6014807900060004015802f15d900a6001963d0b1e00bc01d9675000647fc2c780288077000c8ff858f2c7a00bc0148998800f0e4409d8006806f00dc0708045006e00ea026c0030b1a02c42ea404986f6050a023c177030101060a08a6e806f000c018c079000100b6530802513f5000e32c80310b8a00dc001801d19ee1c140168071025200bc1c785d7008d00b601b8003003a33dc32c8c6b005a4ec45c68ca5055e348c1a28128805b196401880370b7616840168128806f00dc0208375008b034432c40418062196201bc659006e0104018838f005e009201bc037008219645a8838f008a281a01bc6590b8a010401b8049073e0d945bd846322b223648bb881f09720342024c39f0e860d9434b82470eb211bc09f835526be1fcc45489891046031201bc39f00821d0c1b286590d2e17140268049048e04bc0b6875908de57fc09f935f006e1fcc4c48c9b07964874317863102d203b440c404980922dea026c0490cb20abc5bd404980820d9432c8049055e01345a540498cb201041b2829b0e8617142dd804916960d94026c96902fa0342024c39f0d2e091c097816d0eb211bc09f935f281a00dc454898919360f2c22c91b90c5e18c407681908083196406880410cb216940184047808e00ba020c65900824b6404b8045805e00c2020c6590062171432c8041005e01142698047a5260adc1b58b1c808b2d4462584b71889010634b833d008211bc5b2828116f500f63ba801d0ef900e60898031807a2c940228aef0d2200e42e2801b164e2abc09f8ae1136a00c40a1404580362c9c25188dd10c21fe44f7867d08da00e401e8b250b8a006c5938697155e11940228381055e2c6c13283072a8d011643087f913de0114236801b164e1a5c557846507020abc8b7826520ce17b4325404580362c9c023884e807b00e400d959a807300e40a1801b164e1a5c0228b2513de0e1458783f5012600f45844047a19e128a022c9ef000258f4557858d15de104c587826715c100e616c801b00722c9a00dc9ef161e006c592867b05ad006e00d89ef161e01140a180012c7a05245578aef0316069c0f64045803627bc1be800705b20524557839103160ebc9388ad123922c6c3838890807f4cc401f401d8cb2006e022801b0b8a1dc4998801d187a2e2c1cd9207048e19fc15788230ff209ac0568a99072a2c7406f849f16490076022804707360124503801d16f501261cd82c902bd011e2d38ad0808b169c570801b8b4e17143b3801b008a0c8c1a882cf181e0142022cb0f0b3e2c243b8801b0b46167c02287610e5a025c08f87650b461d9c3b8818d0ae20e4c1b2867715f2217c592404582f61964605834728be1164064942f230223440a182e50101006e024804700361d9c2e285a70eca014c127914f054608c4026888d0089013602487670eca014c8a790c90b4e011c3b380490eca014c8a7801b0b8a43740264053808e1d9c2e28051856e0362024c0470092168c8e9807f1b52169c00d85c5009b27bc88583ee8093011c00d85c50b4e36a4022404780360cca01acb370545006e01a85a7009a0b3c3b380970b8a1dc439685bb0b92172c2d187610b3e1d9408f8047225245cc0c681e3262e026c27e804900a226fc15190c904620afc041841b00364cac399401b823e063404d809f00363cc483e90791f563bdc83a907708e60182028c2b713de146406d809f204d012696b81510e65011e3b0835900a2011a01ac767009a169c01a85c500920d4c0539371022201d49959183102d012689482f7009100d63b3824f0d6217c40f595130602167c04b85c50b921d841ac81e3006a14ac2fe836c809b169c3b392d50b8a0b3c60782b713de146465190e880930adc28c9026808f1dc43aa8256808b02744f740438b2e003c2ca4041988a30640998b58807f0e54003403d8b3a2be201dc02f0073049c32c4031a9ee2b42016c41f0241008653d80251401003e53e8021001e2a6a010c02d067a00e44f480310b161644010877d003e4afc607836502f600ec463919d028d00ee9918a06807300c42c883970706162c3be80068063164454c402d8b222a640078a9b149a00b4503868906ee077453b885f14d100b600789ef0b5e2a6a007ca3d140e00b40078a19231a237446c88610f0a4a7c54592410c4a15cc32c400f805a1a2400783a314fa29348bd84690dee29a40748a8a805b164454a8591030d003e2c8800f14fe28240168031126e236440f9399147d00c62c8800f061100b62c89300801f0cf42c8800f2662) (q (ReplayFast.packedGroup 5 0x1e000801d001214642d3800180022d2c00c8a3d00220e3400388c7233a30d4b2480171845002e00281488003002c288800080171d8438f8511001615dc00d400b8ec21dac38f86e50016303c01084e719d60032005c5110ec21dac38e871f0dca002c1b181d5003e4072005c7610ed61c7438f802109ce4f0c675800a80431d8400c871d0e3e02dc9dd911f287609ea00fc6e30db250ec00f857712ae2a0a00fd3bb0037078486140198032075c38f8b08803316ec38f851114ed002e10a800a802b005485340018002010a009c00105b900460008c3c801f00e432c4007a6462d2a002c0010079000e01f8001800214445038003000a2a6a001c003141d00160128658800700140018001015e196453e8a0709da19fc15789ef0b5e29a40d88459115645dc906858902f601c44ea4005800628f41d18a9a800729f40098535000e000c00d8659000202bc002801f03c2281c00782af20821c1425293b10d22000439582b70d6207bca8d8d5d09561d8410481cb0032009c0088390803f00040578a07055e40fc00f8049210e044c3a285af1aba07ba00fc001015e0adcad781130b5e357401490990e8a130c8438a4506d227f200dc00314ba196400080330b5e044a001c003000f0004057801b003e157c00391ff008229ca003ca5d0036004c00080af23d646044978a971416131c1578007213d007e009801b0002007c29a80af0b6216d406b8f370046008450582af001200ac01691bd098e427a015c6b309361cac236869126de00642c340218046004c00d8001003e14d42d885b501ae3cdc359849b0e5624bc34b80252302045c0d591eb08063c0c010802c8047004c00d8001003e14d42d885b501ae3cdc359849b09da1cac54b8713125e460443491eb0a724dbc52d84031e060086142837e8037006c0098a4d2bea2304040871680370004057865912222454503801b007216bc5344013940e008c01084ed000202bc497918123d61c4c3ad802b005e27bc46c881f10d200c43aa802514b61a440e083650a7600ec2af92e521e615ec90688a70026071c086865708ba117c01b8427067a0eb44da84cf2c9628640a18a3b03be07e416381cc807700ac00080230eaa0084497918123d6009452d869103820d94389875b13de236440f803b006e0d3409140378cae009401b8a4a8077008c3aa8001004224bc8c091eb004a296c015869103820d944f787130eb6236440f942f02f601c45258247006f46fc51d402f91da0094485402b80461c4c3ad88d9103e0084276892f10d246048f58865005e00dc2c196490cae113c3278965005500c6027804b0a7d00ae00080af09da) (ReplayFast.packedGroup 2 0x10a22004c00740018cb2000c08e800b000200148c34003800a000a000c76b0002168c00e86e5000e303c2d3800905c655d412786b10e3a00d48a740098002001c2d386e5181e093c35885a30e3a4cac8e99575287a0a8a003c00100f2007400393030029)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34626 : (runProg 6 (evenMask 217) (s34626,get4 s34626 0) p34626).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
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
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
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
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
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
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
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
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h16 h32 h46 h60 h64 h78 h86 h91 h96 h109 h111 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s34626 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3540,(R Z7566 u64 64),(R u1 Z4 1)⟩,⟨Z938,(R (R (R Z4760 u78 78) u86 86) u109 109),Z938,Z938⟩,⟨Z1764,(R (R Z5405 u60 60) u124 124),Z1764,Z1764⟩,⟨Z2607,Z6382,Z2607,Z2607⟩⟩,⟨⟨(R u68 Z169 68),Z3741,(R (R Z7729 u46 46) u64 64),(R u68 Z169 68)⟩,⟨Z1151,(R (R Z4882 u78 78) u109 109),Z1151,Z1151⟩,⟨Z1961,Z5671,Z1961,Z1961⟩,⟨(R u53 Z2758 53),Z6606,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4025 u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1331,(R (R Z5017 u15 15) u120 120),Z1331,Z1331⟩,⟨Z2145,(R (R Z5799 u60 60) u124 124),Z2145,Z2145⟩,⟨(R u57 Z2956 57),(R Z6852 u46 46),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z619,Z4414,Z619,Z619⟩,⟨(R u32 Z1514 32),(R (R (R Z5180 u60 60) u86 86) u124 124),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R Z2294 u124 124),Z6054,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3319,(R Z7151 u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3593,Z7634,(R u65 Z24 65)⟩,⟨(R u4 Z980 4),(R Z4789 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1816,(R (R Z5460 u91 91) u120 120),Z1816,Z1816⟩,⟨Z2663,Z6450,Z2663,Z2663⟩⟩,⟨⟨(R u65 Z212 65),Z3803,(R Z7787 u46 46),(R u65 Z212 65)⟩,⟨Z1180,(R (R Z4905 u15 15) u86 86),Z1180,Z1180⟩,⟨Z2000,(R (R (R Z5702 u60 60) u120 120) u124 124),Z2000,Z2000⟩,⟨(R u53 Z2819 53),(R Z6672 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z436,(R (R Z4064 u15 15) u91 91),Z436,Z436⟩,⟨Z1363,(R (R (R (R Z5051 u15 15) u60 60) u120 120) u124 124),Z1363,Z1363⟩,⟨Z2178,(R (R (R Z5835 u60 60) u109 109) u124 124),Z2178,Z2178⟩,⟨(R u121 Z3039 121),Z6965,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u16 Z663 16),(R (R Z4609 u60 60) u124 124),(R u16 Z663 16),(R u16 Z663 16)⟩,⟨(R u32 Z1558 32),(R Z5254 u120 120),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u111 Z2434 111),Z6122,(R u111 Z2434 111),(R u111 Z2434 111)⟩,⟨Z3376,Z7228,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3641,(R Z7656 u46 46),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1016 68),(R (R Z4812 u78 78) u91 91),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1857 68),(R Z5508 u91 91),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R (R Z2717 u120 120) u124 124),(R Z6492 u64 64),(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z3861,(R Z7842 u64 64),(R (R Z279 u78 78) u86 86)⟩,⟨Z1235,(R Z4945 u15 15),Z1235,Z1235⟩,⟨Z2035,(R Z5731 u109 109),Z2035,Z2035⟩,⟨(R Z2883 u64 64),Z6740,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z509,(R Z4124 u86 86),Z509,Z509⟩,⟨Z1470,(R Z5087 u86 86),Z1470,Z1470⟩,⟨(R u111 Z2216 111),(R (R Z5867 u60 60) u124 124),(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨Z3198,(R (R Z7033 u46 46) u64 64),Z3198,Z3198⟩⟩,⟨⟨(R u32 (R u16 Z772 16) 32),Z4690,(R u32 (R u16 Z772 16) 32),(R u32 (R u16 Z772 16) 32)⟩,⟨(R u32 (R u16 Z1614 16) 32),(R Z5309 u120 120),(R u32 (R u16 Z1614 16) 32),(R u32 (R u16 Z1614 16) 32)⟩,⟨(R u111 Z2481 111),Z6193,(R u111 Z2481 111),(R u111 Z2481 111)⟩,⟨Z3425,Z7333,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3710,Z7688,(R u4 Z152 4)⟩,⟨Z1093,(R Z4848 u78 78),Z1093,Z1093⟩,⟨(R u117 Z1900 117),Z5576,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2740 117),Z6545,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z333,Z3886,Z333,Z333⟩,⟨Z1302,(R (R (R Z4976 u15 15) u60 60) u124 124),Z1302,Z1302⟩,⟨(R Z2080 u120 120),(R (R Z5764 u109 109) u120 120),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z2936 121),(R Z6805 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4254 u91 91),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1498,(R (R Z5140 u86 86) u109 109),Z1498,Z1498⟩,⟨Z2247,Z5985,Z2247,Z2247⟩,⟨(R u111 Z3243 111),Z7108,(R u111 Z3243 111),(R u111 Z3243 111)⟩⟩,⟨⟨Z882,(R (R Z4741 u15 15) u78 78),Z882,Z882⟩,⟨Z1712,(R (R Z5370 u60 60) u124 124),Z1712,Z1712⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6266,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3491,(R Z7397 u64 64),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3564,(R Z7577 u64 64),(R u1 Z11 1)⟩,⟨Z944,(R (R Z4766 u78 78) u86 86),Z944,Z944⟩,⟨Z1782,(R Z5414 u120 120),Z1782,Z1782⟩,⟨Z2611,Z6402,Z2611,Z2611⟩⟩,⟨⟨(R u68 Z173 68),Z3762,(R Z7737 u46 46),(R u68 Z173 68)⟩,⟨Z1160,(R Z4887 u78 78),Z1160,Z1160⟩,⟨Z1966,Z5679,Z1966,Z1966⟩,⟨(R u53 Z2762 53),(R Z6626 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4032 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1337,(R (R (R Z5026 u15 15) u60 60) u124 124),Z1337,Z1337⟩,⟨(R Z2159 u46 46),(R (R (R Z5811 u60 60) u120 120) u124 124),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2980 121),(R Z6870 u46 46),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z639,(R (R Z4503 u60 60) u124 124),Z639,Z639⟩,⟨Z1518,(R (R Z5189 u86 86) u120 120),Z1518,Z1518⟩,⟨(R Z2320 u46 46),Z6074,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3337,(R Z7168 u46 46),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3613,Z7641,(R u65 Z28 65)⟩,⟨(R u4 Z987 4),(R Z4798 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1827 4),(R Z5466 u91 91),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2670,Z6456,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z219 65),Z3826,Z7801,(R u65 Z219 65)⟩,⟨Z1186,(R (R Z4911 u15 15) u86 86),Z1186,Z1186⟩,⟨Z2010,(R Z5713 u120 120),Z2010,Z2010⟩,⟨(R u117 Z2843 117),(R Z6694 u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z461,(R (R Z4092 u15 15) u109 109),Z461,Z461⟩,⟨(R u32 Z1399 32),(R Z5056 u15 15),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2183,(R (R Z5844 u60 60) u124 124),Z2183,Z2183⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6978 u46 46),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z742,(R Z4658 u120 120),Z742,Z742⟩,⟨Z1568,(R (R Z5265 u60 60) u124 124),Z1568,Z1568⟩,⟨(R u111 Z2444 111),Z6138,(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨Z3385,Z7242,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3647,Z7665,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1038 53),(R (R Z4818 u78 78) u109 109),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1863 68),(R Z5538 u120 120),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2724 53),Z6502,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z303 u15 15),Z3874,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u57 Z1248 57),(R Z4951 u15 15),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2047,Z5742,Z2047,Z2047⟩,⟨(R u57 Z2918 57),Z6746,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z518 u15 15),(R (R (R Z4178 u60 60) u86 86) u124 124),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1474,(R (R (R Z5094 u86 86) u91 91) u109 109),Z1474,Z1474⟩,⟨(R u111 Z2222 111),(R Z5871 u120 120),(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨Z3204,Z7056,Z3204,Z3204⟩⟩,⟨⟨(R u16 (R Z780 u15 15) 16),(R (R Z4699 u60 60) u124 124),(R u16 (R Z780 u15 15) 16),(R u16 (R Z780 u15 15) 16)⟩,⟨(R u32 (R u16 Z1623 16) 32),(R Z5318 u91 91),(R u32 (R u16 Z1623 16) 32),(R u32 (R u16 Z1623 16) 32)⟩,⟨(R u111 Z2486 111),Z6214,(R u111 Z2486 111),(R u111 Z2486 111)⟩,⟨Z3441,(R Z7352 u64 64),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3722,(R Z7693 u46 46),(R u4 Z156 4)⟩,⟨Z1099,(R (R (R Z4856 u60 60) u78 78) u124 124),Z1099,Z1099⟩,⟨(R u117 Z1913 117),(R (R Z5584 u60 60) u124 124),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2744 117),(R Z6553 u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z3958 u120 120),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1311,(R (R Z4994 u15 15) u109 109),Z1311,Z1311⟩,⟨(R u57 Z2086 57),(R (R Z5776 u60 60) u124 124),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2940 121),Z6823,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u16 (R u4 Z563 4) 16),Z4306,(R u16 (R u4 Z563 4) 16),(R u16 (R u4 Z563 4) 16)⟩,⟨(R u32 Z1502 32),(R Z5147 u86 86),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R Z2267 u60 60),Z5998,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u111 Z3254 111),Z7113,(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩,⟨⟨Z894,(R (R Z4745 u15 15) u78 78),Z894,Z894⟩,⟨Z1735,(R (R Z5379 u60 60) u124 124),Z1735,Z1735⟩,⟨Z2560,Z6286,Z2560,Z2560⟩,⟨Z3500,Z7504,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3574,(R Z7596 u64 64),(R u1 Z15 1)⟩,⟨Z966,(R Z4775 u78 78),Z966,Z966⟩,⟨Z1790,(R (R (R Z5428 u60 60) u91 91) u124 124),Z1790,Z1790⟩,⟨Z2639,Z6418,Z2639,Z2639⟩⟩,⟨⟨(R u1 Z180 1),Z3780,(R Z7758 u64 64),(R u1 Z180 1)⟩,⟨Z1164,(R Z4897 u78 78),Z1164,Z1164⟩,⟨Z1972,Z5687,Z1972,Z1972⟩,⟨(R u117 Z2787 117),(R Z6638 u46 46),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4037 u60 60) u78 78) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1343,(R (R Z5035 u15 15) u109 109),Z1343,Z1343⟩,⟨Z2166,(R (R Z5815 u60 60) u124 124),Z2166,Z2166⟩,⟨(R u57 Z3010 57),(R Z6883 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z4540 u120 120),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R (R (R Z1547 u78 78) u86 86) u96 96),(R (R Z5205 u60 60) u124 124),(R (R (R Z1547 u78 78) u86 86) u96 96),(R (R (R Z1547 u78 78) u86 86) u96 96)⟩,⟨Z2391,(R Z6086 u46 46),Z2391,Z2391⟩,⟨Z3352,Z7178,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3619,Z7645,(R u65 Z32 65)⟩,⟨(R u68 Z1002 68),(R (R Z4803 u78 78) u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1834 4),(R Z5479 u91 91),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2679,Z6469,Z2679,Z2679⟩⟩,⟨⟨Z242,Z3831,(R (R Z7814 u46 46) u64 64),Z242⟩,⟨(R u32 Z1200 32),(R (R Z4920 u15 15) u86 86),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u111 Z2018 111),(R Z5717 u109 109),(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R u117 Z2847 117),Z6719,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z476,(R (R Z4108 u15 15) u120 120),Z476,Z476⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5063 u86 86),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2187,(R (R Z5854 u60 60) u124 124),Z2187,Z2187⟩,⟨Z3158,(R Z6988 u46 46),Z3158,Z3158⟩⟩,⟨⟨(R u111 Z746 111),(R (R Z4664 u60 60) u124 124),(R u111 Z746 111),(R u111 Z746 111)⟩,⟨Z1595,Z5283,Z1595,Z1595⟩,⟨(R u111 (R Z2448 u109 109) 111),Z6150,(R u111 (R Z2448 u109 109) 111),(R u111 (R Z2448 u109 109) 111)⟩,⟨Z3412,Z7259,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3674,(R Z7674 u46 46),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1065 117),(R Z4825 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u53 Z1874 53),(R Z5555 u120 120),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2729 53),(R Z6518 u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z315,Z3878,Z315,Z315⟩,⟨(R u121 Z1270 121),(R (R (R (R Z4963 u15 15) u60 60) u91 91) u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2055,(R Z5749 u120 120),Z2055,Z2055⟩,⟨(R u57 Z2926 57),Z6767,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z541,Z4210,Z541,Z541⟩,⟨Z1479,(R (R (R Z5112 u60 60) u86 86) u124 124),Z1479,Z1479⟩,⟨(R u111 Z2228 111),Z5947,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨Z3208,(R Z7064 u46 46),Z3208,Z3208⟩⟩,⟨⟨(R u65 Z843 65),(R Z4714 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1680,Z5352,Z1680,Z1680⟩,⟨Z2494,(R Z6232 u64 64),Z2494,Z2494⟩,⟨Z3451,(R Z7376 u64 64),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3729,Z7703,(R u68 Z161 68)⟩,⟨Z1129,(R (R (R Z4865 u60 60) u78 78) u124 124),Z1129,Z1129⟩,⟨Z1931,Z5654,Z1931,Z1931⟩,⟨(R u117 Z2749 117),(R Z6565 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4002 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1319,(R Z5001 u15 15),Z1319,Z1319⟩,⟨(R u121 Z2112 121),(R (R (R Z5783 u60 60) u120 120) u124 124),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2944 121),Z6829,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4356 u91 91) u120 120),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1506,(R Z5156 u86 86),Z1506,Z1506⟩,⟨Z2272,(R Z6014 u46 46),Z2272,Z2272⟩,⟨Z3293,Z7118,Z3293,Z3293⟩⟩,⟨⟨Z914,(R (R Z4749 u15 15) u78 78),Z914,Z914⟩,⟨Z1744,(R (R Z5387 u60 60) u124 124),Z1744,Z1744⟩,⟨Z2582,Z6358,Z2582,Z2582⟩,⟨Z3506,(R Z7511 u64 64),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3585,Z7621,(R u65 Z20 65)⟩,⟨Z970,(R (R (R Z4781 u60 60) u78 78) u124 124),Z970,Z970⟩,⟨Z1808,(R (R (R Z5451 u60 60) u91 91) u124 124),Z1808,Z1808⟩,⟨Z2649,Z6430,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z202 65),Z3797,Z7782,(R u65 Z202 65)⟩,⟨Z1176,(R (R (R Z4901 u60 60) u78 78) u124 124),Z1176,Z1176⟩,⟨Z1976,(R Z5694 u120 120),Z1976,Z1976⟩,⟨(R u53 Z2809 53),(R Z6658 u46 46),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4041 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1349,(R Z5042 u15 15),Z1349,Z1349⟩,⟨Z2174,(R (R (R Z5825 u60 60) u109 109) u124 124),Z2174,Z2174⟩,⟨(R u57 Z3014 57),(R Z6931 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u16 Z654 16),(R (R Z4578 u60 60) u124 124),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨Z1553,(R (R Z5232 u60 60) u124 124),Z1553,Z1553⟩,⟨(R (R Z2399 u78 78) u109 109),Z6102,(R (R Z2399 u78 78) u109 109),(R (R Z2399 u78 78) u109 109)⟩,⟨Z3359,Z7215,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3633,Z7650,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1010 68),(R (R Z4808 u78 78) u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1848 68),(R (R (R Z5496 u60 60) u91 91) u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R (R Z2713 u120 120) u124 124),Z6486,(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩⟩,⟨⟨Z251,Z3839,(R (R Z7829 u46 46) u64 64),Z251⟩,⟨(R (R Z1231 u86 86) u120 120),(R (R Z4933 u15 15) u120 120),(R (R Z1231 u86 86) u120 120),(R (R Z1231 u86 86) u120 120)⟩,⟨Z2026,Z5723,Z2026,Z2026⟩,⟨Z2878,Z6734,Z2878,Z2878⟩⟩,⟨⟨Z490,(R Z4116 u15 15),Z490,Z490⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R Z5074 u86 86),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R Z2210 u47 47),(R (R Z5860 u60 60) u124 124),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7015 u64 64),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u111 Z750 111),(R (R Z4681 u60 60) u124 124),(R u111 Z750 111),(R u111 Z750 111)⟩,⟨(R (R Z1602 u91 91) u96 96),(R (R Z5295 u60 60) u124 124),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u111 (R Z2453 u109 109) 111),Z6170,(R u111 (R Z2453 u109 109) 111),(R u111 (R Z2453 u109 109) 111)⟩,⟨Z3418,(R Z7279 u46 46),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3684,(R Z7681 u64 64),(R u4 Z144 4)⟩,⟨Z1082,(R Z4843 u78 78),Z1082,Z1082⟩,⟨(R u53 Z1885 53),(R (R Z5562 u109 109) u120 120),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2736 53),Z6534,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z328,Z3882,Z328,Z328⟩,⟨Z1288,(R Z4969 u15 15),Z1288,Z1288⟩,⟨Z2065,(R Z5753 u109 109),Z2065,Z2065⟩,⟨(R u121 Z2930 121),(R Z6775 u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z546,(R Z4240 u120 120),Z546,Z546⟩,⟨Z1490,(R (R (R Z5135 u60 60) u86 86) u124 124),Z1490,Z1490⟩,⟨Z2235,Z5966,Z2235,Z2235⟩,⟨(R Z3233 u64 64),(R Z7091 u46 46),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z859,(R (R Z4735 u15 15) u78 78),Z859,Z859⟩,⟨(R u65 Z1698 65),Z5364,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6250,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3472,(R Z7387 u64 64),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3735,(R Z7719 u46 46),(R u68 Z165 68)⟩,⟨Z1135,(R Z4874 u78 78),Z1135,Z1135⟩,⟨(R Z1949 u46 46),(R (R Z5660 u60 60) u124 124),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2754 53),Z6570,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4011 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1326,(R (R (R Z5009 u15 15) u60 60) u124 124),Z1326,Z1326⟩,⟨(R u121 Z2125 121),(R (R Z5792 u109 109) u120 120),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2952 57),(R Z6838 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4378,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1510,(R (R (R Z5168 u86 86) u109 109) u120 120),Z1510,Z1510⟩,⟨Z2290,Z6034,Z2290,Z2290⟩,⟨(R (R Z3314 u96 96) u120 120),(R Z7133 u46 46),(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩,⟨⟨Z922,(R (R Z4754 u78 78) u86 86),Z922,Z922⟩,⟨Z1760,(R (R Z5393 u109 109) u120 120),Z1760,Z1760⟩,⟨Z2601,Z6374,Z2601,Z2601⟩,⟨Z3531,(R Z7530 u64 64),Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3543,Z7567,(R u1 Z7 1)⟩,⟨Z940,(R (R Z4763 u78 78) u86 86),Z940,Z940⟩,⟨Z1765,Z5407,Z1765,Z1765⟩,⟨Z2608,(R Z6386 u46 46),Z2608,Z2608⟩⟩,⟨⟨(R u68 Z170 68),Z3756,(R Z7732 u64 64),(R u68 Z170 68)⟩,⟨Z1153,(R Z4883 u78 78),Z1153,Z1153⟩,⟨Z1963,(R Z5672 u109 109),Z1963,Z1963⟩,⟨(R u53 Z2759 53),Z6610,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4027 u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1334,(R (R (R Z5018 u15 15) u60 60) u124 124),Z1334,Z1334⟩,⟨Z2151,(R (R Z5804 u60 60) u124 124),Z2151,Z2151⟩,⟨(R u121 Z2977 121),(R Z6855 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z620 u15 15),Z4478,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u32 Z1515 32),(R Z5182 u86 86),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R (R Z2316 u46 46) u47 47),Z6058,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3323,(R Z7157 u64 64),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3594,Z7635,(R u65 Z25 65)⟩,⟨(R u4 Z982 4),(R Z4793 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1818,(R (R (R Z5461 u60 60) u91 91) u124 124),Z1818,Z1818⟩,⟨Z2665,Z6453,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z213 65),Z3806,(R Z7790 u64 64),(R u65 Z213 65)⟩,⟨Z1181,(R (R (R Z4906 u15 15) u86 86) u91 91),Z1181,Z1181⟩,⟨(R Z2001 u47 47),(R Z5704 u120 120),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2820 53),(R Z6674 u46 46),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z440,(R Z4068 u15 15),Z440,Z440⟩,⟨Z1394,(R (R Z5053 u15 15) u120 120),Z1394,Z1394⟩,⟨Z2180,(R (R (R Z5836 u60 60) u109 109) u124 124),Z2180,Z2180⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6970 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u16 Z664 16),(R (R Z4610 u60 60) u124 124),(R u16 Z664 16),(R u16 Z664 16)⟩,⟨(R u32 Z1560 32),Z5259,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u111 Z2435 111),Z6126,(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3380,Z7230,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3642,Z7658,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1023,(R Z4814 u78 78),Z1023,Z1023⟩,⟨(R u68 Z1859 68),Z5525,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R (R Z2718 u120 120) u124 124),Z6493,(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z3866,(R (R Z7845 u46 46) u64 64),(R (R Z280 u78 78) u86 86)⟩,⟨(R u57 Z1239 57),(R Z4946 u15 15),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2038,Z5732,Z2038,Z2038⟩,⟨(R u57 Z2914 57),Z6741,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4126 u86 86),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1471,(R (R Z5088 u86 86) u91 91),Z1471,Z1471⟩,⟨Z2219,Z5868,Z2219,Z2219⟩,⟨Z3199,(R Z7036 u64 64),Z3199,Z3199⟩⟩,⟨⟨(R u32 (R u16 Z774 16) 32),(R Z4696 u120 120),(R u32 (R u16 Z774 16) 32),(R u32 (R u16 Z774 16) 32)⟩,⟨(R u32 Z1617 32),(R (R Z5310 u60 60) u124 124),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u111 Z2482 111),Z6202,(R u111 Z2482 111),(R u111 Z2482 111)⟩,⟨Z3427,(R Z7339 u46 46),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3712,Z7689,(R u4 Z153 4)⟩,⟨Z1095,(R (R Z4851 u78 78) u109 109),Z1095,Z1095⟩,⟨(R u117 Z1903 117),(R (R Z5578 u60 60) u124 124),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2741 117),Z6546,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z334,(R Z3898 u15 15),Z334,Z334⟩,⟨Z1305,(R Z4978 u15 15),Z1305,Z1305⟩,⟨(R Z2081 u120 120),(R (R (R Z5765 u60 60) u109 109) u124 124),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z2937 121),Z6818,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u16 (R u4 Z557 4) 16),(R Z4298 u120 120),(R u16 (R u4 Z557 4) 16),(R u16 (R u4 Z557 4) 16)⟩,⟨Z1499,(R (R Z5144 u86 86) u120 120),Z1499,Z1499⟩,⟨Z2253,Z5986,Z2253,Z2253⟩,⟨Z3244,Z7109,Z3244,Z3244⟩⟩,⟨⟨Z885,(R (R Z4742 u15 15) u78 78),Z885,Z885⟩,⟨Z1724,Z5371,Z1724,Z1724⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6270,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3493,Z7495,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3566,Z7582,(R u1 Z12 1)⟩,⟨Z950,(R (R Z4767 u78 78) u86 86),Z950,Z950⟩,⟨Z1787,(R (R Z5415 u60 60) u124 124),Z1787,Z1787⟩,⟨Z2613,Z6406,Z2613,Z2613⟩⟩,⟨⟨(R u68 Z174 68),Z3763,(R Z7740 u64 64),(R u68 Z174 68)⟩,⟨Z1161,(R (R (R Z4891 u60 60) u78 78) u124 124),Z1161,Z1161⟩,⟨Z1968,(R (R Z5683 u109 109) u120 120),Z1968,Z1968⟩,⟨(R u53 Z2763 53),(R Z6628 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4033 u78 78) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1338,(R (R Z5030 u15 15) u109 109),Z1338,Z1338⟩,⟨(R Z2161 u46 46),(R Z5812 u120 120),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2981 121),(R Z6873 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z646 u78 78),Z4506,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1519,(R (R (R Z5190 u60 60) u86 86) u124 124),Z1519,Z1519⟩,⟨Z2385,Z6077,Z2385,Z2385⟩,⟨Z3339,(R (R Z7169 u46 46) u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3614,(R Z7642 u64 64),(R u65 Z29 65)⟩,⟨(R u4 Z989 4),(R (R Z4799 u78 78) u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1828 4),(R (R (R Z5470 u60 60) u91 91) u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2672,Z6458,Z2672,Z2672⟩⟩,⟨⟨Z225,Z3827,(R Z7802 u64 64),Z225⟩,⟨(R u32 Z1191 32),(R (R (R Z4913 u15 15) u86 86) u109 109),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u111 Z2012 111),(R (R Z5714 u60 60) u124 124),(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u117 Z2844 117),(R (R Z6698 u46 46) u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z462,(R Z4095 u15 15),Z462,Z462⟩,⟨(R u32 Z1400 32),(R Z5057 u86 86),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2184,(R (R (R Z5847 u60 60) u120 120) u124 124),Z2184,Z2184⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6981 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z743,(R (R Z4661 u60 60) u124 124),Z743,Z743⟩,⟨Z1571,Z5266,Z1571,Z1571⟩,⟨(R u111 Z2445 111),Z6140,(R u111 Z2445 111),(R u111 Z2445 111)⟩,⟨Z3386,(R Z7244 u46 46),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3649,(R Z7666 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1041 53),(R (R Z4822 u78 78) u120 120),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1864 68),(R (R Z5539 u60 60) u124 124),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2725 53),Z6506,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z304,Z3875,Z304,Z304⟩,⟨(R u57 Z1253 57),(R (R Z4954 u15 15) u91 91),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2050,(R (R Z5744 u60 60) u124 124),Z2050,Z2050⟩,⟨(R u57 Z2920 57),(R Z6747 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z520,(R Z4186 u86 86),Z520,Z520⟩,⟨Z1475,(R (R (R (R Z5099 u60 60) u86 86) u91 91) u124 124),Z1475,Z1475⟩,⟨Z2223,(R (R Z5872 u60 60) u124 124),Z2223,Z2223⟩,⟨Z3205,Z7057,Z3205,Z3205⟩⟩,⟨⟨(R u1 Z814 1),Z4702,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5326 u91 91),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u111 Z2488 111),(R Z6218 u46 46),(R u111 Z2488 111),(R u111 Z2488 111)⟩,⟨Z3443,(R Z7358 u46 46),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3725,(R Z7696 u64 64),(R u4 Z157 4)⟩,⟨Z1100,(R Z4862 u78 78),Z1100,Z1100⟩,⟨(R Z1919 u109 109),(R (R Z5585 u60 60) u124 124),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2745 117),(R Z6554 u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z3963 u60 60) u124 124),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1315,(R Z4995 u15 15),Z1315,Z1315⟩,⟨(R u57 Z2089 57),Z5778,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2941 121),Z6824,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u16 (R u4 Z564 4) 16),Z4310,(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,⟨(R u32 Z1503 32),(R (R Z5149 u86 86) u109 109),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R Z2268 u60 60),Z6002,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u111 Z3256 111),(R Z7114 u46 46),(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨Z899,(R (R Z4746 u15 15) u78 78),Z899,Z899⟩,⟨Z1736,Z5381,Z1736,Z1736⟩,⟨Z2575,(R Z6290 u64 64),Z2575,Z2575⟩,⟨Z3501,Z7506,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3577,Z7599,(R u1 Z16 1)⟩,⟨(R Z967 u91 91),(R (R Z4776 u78 78) u109 109),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1799,(R Z5429 u91 91),Z1799,Z1799⟩,⟨Z2646,Z6422,Z2646,Z2646⟩⟩,⟨⟨(R u1 Z182 1),Z3786,(R Z7762 u64 64),(R u1 Z182 1)⟩,⟨Z1165,(R (R (R (R Z4898 u60 60) u78 78) u120 120) u124 124),Z1165,Z1165⟩,⟨Z1973,(R Z5689 u120 120),Z1973,Z1973⟩,⟨(R (R Z2805 u86 86) u120 120),Z6646,(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4038 u60 60) u78 78) u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1344,(R (R (R Z5039 u15 15) u60 60) u124 124),Z1344,Z1344⟩,⟨Z2169,Z5816,Z2169,Z2169⟩,⟨(R u57 Z3011 57),Z6895,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4542 u60 60) u124 124),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R (R Z1549 u78 78) u96 96),Z5207,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R (R Z2396 u78 78) u109 109),Z6094,(R (R Z2396 u78 78) u109 109),(R (R Z2396 u78 78) u109 109)⟩,⟨Z3353,(R Z7184 u46 46),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3620,Z7646,(R u65 Z33 65)⟩,⟨(R u68 Z1004 68),(R (R Z4804 u78 78) u91 91),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1836 4),(R Z5480 u91 91),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2690 u60 60),Z6470,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨Z248,Z3833,(R Z7817 u64 64),Z248⟩,⟨Z1205,(R (R Z4922 u15 15) u91 91),Z1205,Z1205⟩,⟨(R u111 Z2020 111),Z5718,(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R u117 Z2848 117),Z6725,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z482,(R (R (R Z4110 u15 15) u60 60) u124 124),Z482,Z482⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R Z5065 u86 86) u109 109),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨Z2188,Z5856,Z2188,Z2188⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z6991 u64 64),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u111 Z747 111),Z4676,(R u111 Z747 111),(R u111 Z747 111)⟩,⟨Z1599,(R (R Z5288 u109 109) u120 120),Z1599,Z1599⟩,⟨(R u111 (R Z2449 u109 109) 111),(R Z6154 u46 46),(R u111 (R Z2449 u109 109) 111),(R u111 (R Z2449 u109 109) 111)⟩,⟨Z3413,(R Z7264 u64 64),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3675,Z7676,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1067 117),(R Z4838 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u53 Z1877 53),(R (R Z5556 u60 60) u124 124),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2731 53),Z6526,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z321,Z3879,Z321,Z321⟩,⟨(R u121 Z1271 121),(R (R Z4964 u15 15) u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2056,(R (R Z5750 u60 60) u124 124),Z2056,Z2056⟩,⟨(R u57 Z2927 57),Z6768,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z543 u91 91),Z4212,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1481,(R Z5114 u86 86),Z1481,Z1481⟩,⟨Z2230,Z5954,Z2230,Z2230⟩,⟨Z3209,Z7066,Z3209,Z3209⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4722 u60 60) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1689 65),Z5354,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2497,Z6238,Z2497,Z2497⟩,⟨Z3469,(R Z7379 u46 46),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3730,(R Z7704 u64 64),(R u68 Z162 68)⟩,⟨Z1130,(R Z4867 u78 78),Z1130,Z1130⟩,⟨Z1937,(R Z5655 u109 109),Z1937,Z1937⟩,⟨(R u117 Z2751 117),(R Z6566 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u16 (R u4 Z351 4) 16),(R Z4003 u78 78),(R u16 (R u4 Z351 4) 16),(R u16 (R u4 Z351 4) 16)⟩,⟨Z1320,(R Z5002 u15 15),Z1320,Z1320⟩,⟨(R u121 Z2117 121),(R Z5785 u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2945 121),Z6830,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z581 68),(R (R (R Z4358 u60 60) u91 91) u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1507,(R (R Z5157 u86 86) u109 109),Z1507,Z1507⟩,⟨Z2275,Z6022,Z2275,Z2275⟩,⟨(R (R Z3311 u120 120) u124 124),Z7119,(R (R Z3311 u120 120) u124 124),(R (R Z3311 u120 120) u124 124)⟩⟩,⟨⟨(R Z915 u86 86),(R (R Z4750 u15 15) u78 78),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1746,Z5388,Z1746,Z1746⟩,⟨Z2585,Z6361,Z2585,Z2585⟩,⟨Z3527,Z7512,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3586,(R Z7622 u64 64),(R u65 Z21 65)⟩,⟨(R u4 Z973 4),(R (R Z4784 u78 78) u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1813,(R Z5453 u91 91),Z1813,Z1813⟩,⟨Z2659,(R Z6434 u46 46),Z2659,Z2659⟩⟩,⟨⟨(R u65 Z206 65),Z3799,(R Z7783 u46 46),(R u65 Z206 65)⟩,⟨Z1177,(R (R (R Z4902 u60 60) u78 78) u124 124),Z1177,Z1177⟩,⟨Z1977,(R (R Z5695 u60 60) u124 124),Z1977,Z1977⟩,⟨(R u53 Z2810 53),Z6666,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4043 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1350,(R (R (R Z5044 u15 15) u60 60) u124 124),Z1350,Z1350⟩,⟨Z2175,(R Z5827 u109 109),Z2175,Z2175⟩,⟨(R u57 Z3015 57),Z6953,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u16 Z655 16),(R (R Z4579 u60 60) u124 124),(R u16 Z655 16),(R u16 Z655 16)⟩,⟨(R u32 Z1554 32),Z5234,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R Z2400 u78 78),Z6106,(R Z2400 u78 78),(R Z2400 u78 78)⟩,⟨Z3372,Z7220,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3635,(R Z7651 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1012 68),(R (R (R Z4809 u78 78) u91 91) u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1851 68),(R (R (R (R Z5503 u60 60) u91 91) u120 120) u124 124),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R (R Z2714 u120 120) u124 124),(R Z6489 u64 64),(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩⟩,⟨⟨Z254,Z3840,(R Z7832 u64 64),Z254⟩,⟨(R (R (R Z1232 u86 86) u96 96) u120 120),(R Z4936 u15 15),(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120)⟩,⟨Z2030,Z5724,Z2030,Z2030⟩,⟨(R Z2880 u64 64),Z6736,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z491 u78 78),(R Z4118 u15 15),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5076 u86 86),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R Z2212 u47 47),(R (R Z5861 u60 60) u124 124),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R Z3183 u46 46),(R Z7021 u64 64),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u111 Z751 111),(R (R Z4682 u60 60) u124 124),(R u111 Z751 111),(R u111 Z751 111)⟩,⟨(R (R Z1604 u91 91) u96 96),(R (R Z5300 u60 60) u124 124),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2454,Z6178,Z2454,Z2454⟩,⟨Z3420,(R Z7282 u64 64),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3689,(R Z7683 u46 46),(R u4 Z145 4)⟩,⟨Z1087,(R (R Z4845 u78 78) u120 120),Z1087,Z1087⟩,⟨(R u53 Z1887 53),(R (R (R Z5563 u60 60) u109 109) u124 124),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2737 117),Z6537,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z329,Z3883,Z329,Z329⟩,⟨Z1296,(R (R Z4971 u15 15) u109 109),Z1296,Z1296⟩,⟨(R Z2077 u120 120),(R (R Z5758 u60 60) u124 124),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z2932 121),Z6777,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4242 u60 60) u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1495,(R Z5137 u86 86),Z1495,Z1495⟩,⟨Z2239,Z5974,Z2239,Z2239⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7094 u64 64),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z864,(R (R (R Z4736 u15 15) u78 78) u91 91),Z864,Z864⟩,⟨(R u65 Z1700 65),(R Z5365 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6253,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3475,(R Z7388 u46 46),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3737,(R Z7722 u64 64),(R u68 Z166 68)⟩,⟨Z1137,(R (R (R Z4879 u78 78) u109 109) u120 120),Z1137,Z1137⟩,⟨Z1952,Z5661,Z1952,Z1952⟩,⟨(R u53 Z2755 53),(R Z6586 u46 46),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4016 u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1328,(R Z5012 u15 15),Z1328,Z1328⟩,⟨(R Z2131 u109 109),(R (R (R Z5793 u60 60) u109 109) u124 124),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u57 Z2953 57),(R Z6844 u46 46),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z599,(R Z4406 u120 120),Z599,Z599⟩,⟨(R u32 Z1511 32),(R (R (R (R Z5169 u60 60) u86 86) u109 109) u124 124),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R Z2291 u124 124),Z6038,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨(R (R (R Z3315 u96 96) u120 120) u124 124),(R Z7136 u64 64),(R (R (R Z3315 u96 96) u120 120) u124 124),(R (R (R Z3315 u96 96) u120 120) u124 124)⟩⟩,⟨⟨Z928,(R (R Z4756 u78 78) u86 86),Z928,Z928⟩,⟨Z1761,(R (R (R Z5394 u60 60) u109 109) u124 124),Z1761,Z1761⟩,⟨Z2602,Z6377,Z2602,Z2602⟩,⟨Z3533,Z7533,Z3533,Z3533⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3550,Z7568,(R u1 Z8 1)⟩,⟨Z941,(R (R (R Z4764 u78 78) u86 86) u120 120),Z941,Z941⟩,⟨Z1770,Z5411,Z1770,Z1770⟩,⟨Z2609,Z6394,Z2609,Z2609⟩⟩,⟨⟨(R u68 Z171 68),Z3758,Z7735,(R u68 Z171 68)⟩,⟨Z1157,(R (R Z4885 u78 78) u120 120),Z1157,Z1157⟩,⟨Z1964,(R (R Z5677 u60 60) u124 124),Z1964,Z1964⟩,⟨(R u53 Z2760 53),(R Z6614 u46 46),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z384 u80 80),(R Z4028 u78 78),(R Z384 u80 80),(R Z384 u80 80)⟩,⟨Z1335,(R Z5020 u15 15),Z1335,Z1335⟩,⟨Z2152,Z5806,Z2152,Z2152⟩,⟨(R u121 Z2978 121),(R Z6862 u64 64),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z621 u15 15),(R Z4482 u109 109),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u32 Z1516 32),(R Z5186 u86 86),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R (R Z2318 u46 46) u47 47),Z6061,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3331,(R Z7159 u46 46),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3595,Z7637,(R u65 Z26 65)⟩,⟨(R u4 Z984 4),(R (R Z4795 u78 78) u120 120),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1822 4),(R Z5462 u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2666,Z6454,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z214 65),Z3809,(R Z7792 u46 46),(R u65 Z214 65)⟩,⟨Z1182,(R (R Z4907 u15 15) u86 86),Z1182,Z1182⟩,⟨(R u111 Z2005 111),(R (R Z5706 u60 60) u124 124),(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u53 Z2821 53),Z6682,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z453,(R Z4080 u15 15),Z453,Z453⟩,⟨(R u32 Z1395 32),(R (R (R Z5054 u15 15) u60 60) u124 124),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2181,(R Z5837 u109 109),Z2181,Z2181⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6972,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u16 Z666 16),(R (R Z4611 u60 60) u124 124),(R u16 Z666 16),(R u16 Z666 16)⟩,⟨(R u32 Z1562 32),(R Z5260 u109 109),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u111 Z2436 111),Z6129,(R u111 Z2436 111),(R u111 Z2436 111)⟩,⟨Z3382,(R Z7237 u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3644,(R Z7659 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1027 53),(R Z4815 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1860 68),(R (R Z5529 u60 60) u124 124),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2721 53),Z6494,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z281,Z3868,(R (R Z7851 u46 46) u64 64),Z281⟩,⟨(R u57 Z1242 57),(R (R Z4948 u15 15) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2042,(R (R Z5735 u60 60) u124 124),Z2042,Z2042⟩,⟨(R u57 Z2916 57),Z6742,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4146 u86 86),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1472,(R (R Z5090 u86 86) u91 91),Z1472,Z1472⟩,⟨(R u111 Z2220 111),(R (R (R Z5869 u60 60) u120 120) u124 124),(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨Z3200,Z7042,Z3200,Z3200⟩⟩,⟨⟨(R u32 (R u16 Z777 16) 32),(R (R Z4697 u60 60) u124 124),(R u32 (R u16 Z777 16) 32),(R u32 (R u16 Z777 16) 32)⟩,⟨(R u32 (R u16 Z1618 16) 32),(R (R Z5311 u60 60) u124 124),(R u32 (R u16 Z1618 16) 32),(R u32 (R u16 Z1618 16) 32)⟩,⟨(R u111 Z2483 111),Z6206,(R u111 Z2483 111),(R u111 Z2483 111)⟩,⟨Z3428,(R Z7342 u64 64),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3713,Z7691,(R u4 Z154 4)⟩,⟨Z1097,(R Z4852 u78 78),Z1097,Z1097⟩,⟨(R u117 Z1907 117),(R (R (R Z5581 u60 60) u120 120) u124 124),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2742 117),Z6549,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3930,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1308,(R Z4991 u15 15),Z1308,Z1308⟩,⟨(R Z2082 u120 120),(R Z5767 u109 109),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z2938 121),Z6819,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4302 u60 60) u124 124),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1500,(R (R (R Z5145 u60 60) u86 86) u124 124),Z1500,Z1500⟩,⟨Z2264,Z5989,Z2264,Z2264⟩,⟨(R u111 Z3245 111),Z7110,(R u111 Z3245 111),(R u111 Z3245 111)⟩⟩,⟨⟨Z887,(R (R (R Z4743 u15 15) u78 78) u109 109),Z887,Z887⟩,⟨Z1729,Z5372,Z1729,Z1729⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6274,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3495,Z7501,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3568,Z7586,(R u1 Z13 1)⟩,⟨Z956,(R Z4772 u78 78),Z956,Z956⟩,⟨Z1788,(R (R Z5416 u60 60) u124 124),Z1788,Z1788⟩,⟨Z2623,Z6409,Z2623,Z2623⟩⟩,⟨⟨Z175,Z3776,(R Z7747 u64 64),Z175⟩,⟨Z1162,(R Z4893 u78 78),Z1162,Z1162⟩,⟨Z1970,(R (R (R Z5684 u60 60) u109 109) u124 124),Z1970,Z1970⟩,⟨(R u117 Z2784 117),Z6630,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4034 u78 78) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1339,(R (R (R Z5032 u15 15) u109 109) u120 120),Z1339,Z1339⟩,⟨Z2163,(R Z5813 u120 120),Z2163,Z2163⟩,⟨(R u121 Z2982 121),(R Z6879 u46 46),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z4520,(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1520,(R (R (R Z5191 u60 60) u86 86) u124 124),Z1520,Z1520⟩,⟨Z2386,Z6078,Z2386,Z2386⟩,⟨Z3341,(R Z7172 u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3615,Z7643,(R u65 Z30 65)⟩,⟨(R u4 Z990 4),(R (R Z4801 u78 78) u91 91),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1831 4),(R (R Z5473 u91 91) u109 109),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2673,Z6462,Z2673,Z2673⟩⟩,⟨⟨Z228,Z3829,Z7806,Z228⟩,⟨(R u32 Z1193 32),(R (R (R Z4917 u15 15) u86 86) u120 120),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2013,Z5715,Z2013,Z2013⟩,⟨(R u117 Z2845 117),(R (R Z6700 u46 46) u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z464,(R Z4104 u15 15),Z464,Z464⟩,⟨(R u32 Z1405 32),(R (R Z5058 u86 86) u91 91),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2185,(R (R Z5850 u60 60) u124 124),Z2185,Z2185⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6982,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u111 Z744 111),(R (R Z4662 u60 60) u124 124),(R u111 Z744 111),(R u111 Z744 111)⟩,⟨Z1593,(R Z5273 u120 120),Z1593,Z1593⟩,⟨(R u111 Z2446 111),Z6142,(R u111 Z2446 111),(R u111 Z2446 111)⟩,⟨Z3388,(R Z7247 u64 64),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3651,(R Z7669 u46 46),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1062 117),(R (R (R Z4823 u60 60) u78 78) u124 124),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1865,(R (R Z5548 u60 60) u124 124),Z1865,Z1865⟩,⟨(R u53 Z2726 53),Z6510,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z306 u15 15),Z3876,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R u57 Z1254 57),(R (R Z4956 u15 15) u91 91),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2052,(R (R (R Z5747 u60 60) u120 120) u124 124),Z2052,Z2052⟩,⟨(R u57 Z2921 57),Z6752,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z523,(R Z4188 u86 86),Z523,Z523⟩,⟨Z1476,(R (R Z5100 u86 86) u91 91),Z1476,Z1476⟩,⟨Z2224,Z5914,Z2224,Z2224⟩,⟨Z3206,Z7058,Z3206,Z3206⟩⟩,⟨⟨Z833,Z4706,Z833,Z833⟩,⟨Z1659,(R (R Z5337 u60 60) u124 124),Z1659,Z1659⟩,⟨Z2491,Z6226,Z2491,Z2491⟩,⟨Z3445,(R Z7361 u64 64),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3726,Z7699,(R u4 Z158 4)⟩,⟨Z1101,(R Z4863 u78 78),Z1101,Z1101⟩,⟨Z1924,Z5586,Z1924,Z1924⟩,⟨(R u117 Z2747 117),Z6561,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u16 (R u4 Z345 4) 16),(R (R Z3977 u78 78) u86 86),(R u16 (R u4 Z345 4) 16),(R u16 (R u4 Z345 4) 16)⟩,⟨Z1316,(R (R Z4998 u15 15) u120 120),Z1316,Z1316⟩,⟨(R u57 Z2095 57),(R (R Z5780 u60 60) u124 124),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2942 121),(R Z6825 u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4326 u91 91),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1504 32),(R (R Z5153 u86 86) u120 120),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2269,Z6006,Z2269,Z2269⟩,⟨(R u111 Z3257 111),Z7116,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨(R Z911 u86 86),(R (R (R Z4747 u15 15) u78 78) u120 120),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1738,(R Z5382 u109 109),Z1738,Z1738⟩,⟨Z2576,Z6350,Z2576,Z2576⟩,⟨Z3503,(R Z7508 u46 46),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3579,(R Z7604 u64 64),(R u1 Z17 1)⟩,⟨(R Z968 u91 91),(R Z4777 u78 78),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1802,(R Z5430 u91 91),Z1802,Z1802⟩,⟨Z2647,Z6425,Z2647,Z2647⟩⟩,⟨⟨(R u1 Z186 1),Z3789,(R (R Z7765 u46 46) u64 64),(R u1 Z186 1)⟩,⟨Z1167,(R (R Z4899 u78 78) u120 120),Z1167,Z1167⟩,⟨Z1974,(R (R Z5690 u60 60) u124 124),Z1974,Z1974⟩,⟨(R u53 Z2807 53),(R Z6650 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4039 u60 60) u78 78) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1346,(R Z5040 u15 15),Z1346,Z1346⟩,⟨Z2171,(R (R (R Z5820 u60 60) u109 109) u124 124),Z2171,Z2171⟩,⟨(R u57 Z3012 57),(R Z6900 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z651 u109 109),Z4549,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R (R (R Z1550 u78 78) u86 86) u96 96),(R Z5212 u91 91),(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R (R Z1550 u78 78) u86 86) u96 96)⟩,⟨(R (R Z2397 u78 78) u109 109),(R Z6098 u64 64),(R (R Z2397 u78 78) u109 109),(R (R Z2397 u78 78) u109 109)⟩,⟨Z3355,(R Z7187 u64 64),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3625,Z7647,(R u65 Z34 65)⟩,⟨(R u68 Z1006 68),(R (R (R Z4805 u78 78) u91 91) u109 109),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1837 4),(R (R (R (R Z5485 u60 60) u91 91) u109 109) u124 124),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2691 u60 60),Z6474,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨Z249,Z3835,Z7821,Z249⟩,⟨(R (R Z1229 u86 86) u96 96),(R Z4925 u15 15),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨(R u111 Z2021 111),(R Z5721 u120 120),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨Z2869,(R Z6730 u64 64),Z2869,Z2869⟩⟩,⟨⟨(R Z487 u78 78),(R (R (R Z4112 u15 15) u60 60) u124 124),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z5070 u60 60) u86 86) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2189,(R (R (R Z5857 u60 60) u120 120) u124 124),Z2189,Z2189⟩,⟨(R Z3180 u64 64),(R Z7000 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z748,(R Z4678 u120 120),Z748,Z748⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R (R Z5289 u60 60) u109 109) u124 124),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u111 (R Z2450 u109 109) 111),Z6162,(R u111 (R Z2450 u109 109) 111),(R u111 (R Z2450 u109 109) 111)⟩,⟨Z3415,(R Z7271 u64 64),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3677,(R Z7677 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1069 117),(R (R Z4841 u78 78) u109 109),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 Z1879 53),Z5557,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2732 53),(R Z6530 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z323,Z3880,Z323,Z323⟩,⟨(R u121 Z1279 121),(R (R Z4965 u15 15) u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2058,(R (R Z5751 u60 60) u124 124),Z2058,Z2058⟩,⟨(R u57 Z2928 57),Z6769,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z544 u91 91),Z4220,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1485,(R Z5127 u86 86),Z1485,Z1485⟩,⟨(R u111 Z2233 111),Z5958,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3211,(R Z7067 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4726 u60 60) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1692 65),Z5362,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2506 u80 80),Z6242,(R Z2506 u80 80),(R Z2506 u80 80)⟩,⟨Z3470,(R Z7382 u64 64),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3732,(R Z7708 u46 46),(R u68 Z163 68)⟩,⟨Z1132,(R Z4870 u78 78),Z1132,Z1132⟩,⟨(R Z1945 u46 46),Z5657,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2752 117),(R Z6567 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u16 (R u4 Z352 4) 16),(R Z4006 u78 78),(R u16 (R u4 Z352 4) 16),(R u16 (R u4 Z352 4) 16)⟩,⟨Z1322,(R Z5003 u15 15),Z1322,Z1322⟩,⟨(R u121 Z2119 121),(R (R Z5786 u60 60) u124 124),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2946,Z6831,Z2946,Z2946⟩⟩,⟨⟨(R u68 Z586 68),(R Z4362 u91 91),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1508,(R (R (R Z5162 u60 60) u86 86) u124 124),Z1508,Z1508⟩,⟨Z2279,(R Z6026 u64 64),Z2279,Z2279⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),(R Z7124 u46 46),(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R Z916 u86 86),(R (R Z4752 u78 78) u86 86),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1749,Z5389,Z1749,Z1749⟩,⟨Z2598,Z6362,Z2598,Z2598⟩,⟨Z3528,Z7514,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3589,(R (R Z7629 u46 46) u64 64),(R u65 Z22 65)⟩,⟨(R u4 Z976 4),(R Z4785 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1814,(R Z5455 u91 91),Z1814,Z1814⟩,⟨Z2660,Z6442,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z207 65),Z3800,Z7785,(R u65 Z207 65)⟩,⟨Z1178,(R Z4903 u78 78),Z1178,Z1178⟩,⟨Z1984,(R Z5698 u120 120),Z1984,Z1984⟩,⟨(R u53 Z2817 53),(R Z6669 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4052 u15 15) u86 86),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1358,(R Z5046 u15 15),Z1358,Z1358⟩,⟨Z2176,(R (R (R Z5829 u60 60) u109 109) u124 124),Z2176,Z2176⟩,⟨(R u121 Z3036 121),(R Z6958 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z657,Z4604,Z657,Z657⟩,⟨(R u32 Z1555 32),Z5247,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u111 Z2432 111),Z6114,(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨Z3373,Z7221,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3637,Z7654,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1013 68),(R (R (R (R Z4810 u60 60) u78 78) u91 91) u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1853 68),(R (R (R Z5506 u60 60) u91 91) u124 124),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2715 u120 120),(R Z6490 u64 64),(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z3841,(R Z7836 u64 64),(R (R Z275 u78 78) u86 86)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z4940 u15 15),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2032,(R (R Z5728 u109 109) u120 120),Z2032,Z2032⟩,⟨(R Z2881 u64 64),Z6737,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z492 u78 78),(R Z4120 u15 15),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1447,(R Z5079 u86 86),Z1447,Z1447⟩,⟨Z2213,Z5862,Z2213,Z2213⟩,⟨Z3196,(R Z7026 u64 64),Z3196,Z3196⟩⟩,⟨⟨(R Z752 u80 80),(R (R Z4683 u60 60) u124 124),(R Z752 u80 80),(R Z752 u80 80)⟩,⟨(R u32 (R u16 Z1609 16) 32),Z5302,(R u32 (R u16 Z1609 16) 32),(R u32 (R u16 Z1609 16) 32)⟩,⟨(R u16 Z2472 16),Z6182,(R u16 Z2472 16),(R u16 Z2472 16)⟩,⟨Z3422,(R (R Z7289 u46 46) u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3691,(R (R Z7684 u46 46) u64 64),(R u4 Z146 4)⟩,⟨Z1088,(R (R (R Z4846 u60 60) u78 78) u124 124),Z1088,Z1088⟩,⟨(R u53 Z1888 53),(R (R Z5569 u60 60) u124 124),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2738 117),Z6538,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z330,Z3884,Z330,Z330⟩,⟨Z1299,(R Z4973 u15 15),Z1299,Z1299⟩,⟨Z2078,Z5759,Z2078,Z2078⟩,⟨(R u121 Z2933 121),(R Z6778 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u16 (R u4 Z551 4) 16),Z4246,(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,⟨Z1496,(R Z5138 u86 86),Z1496,Z1496⟩,⟨Z2242,Z5978,Z2242,Z2242⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7106 u64 64),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z869,(R (R Z4739 u15 15) u78 78),Z869,Z869⟩,⟨(R u65 Z1703 65),Z5368,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6254,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3479,(R Z7393 u46 46),Z3479,Z3479⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3738,(R Z7723 u46 46),(R u68 Z167 68)⟩,⟨Z1143,(R (R (R (R Z4880 u60 60) u78 78) u109 109) u124 124),Z1143,Z1143⟩,⟨Z1954,Z5662,Z1954,Z1954⟩,⟨(R u53 Z2756 53),Z6594,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4019 u78 78) u109 109),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1329,(R (R Z5013 u15 15) u109 109),Z1329,Z1329⟩,⟨Z2136,(R Z5794 u109 109),Z2136,Z2136⟩,⟨(R u57 Z2954 57),(R Z6847 u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z609,(R Z4408 u120 120),Z609,Z609⟩,⟨(R u32 Z1512 32),(R (R Z5171 u86 86) u109 109),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R Z2292 u124 124),Z6046,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨(R (R (R Z3316 u96 96) u120 120) u124 124),Z7139,(R (R (R Z3316 u96 96) u120 120) u124 124),(R (R (R Z3316 u96 96) u120 120) u124 124)⟩⟩,⟨⟨Z932,(R (R Z4757 u78 78) u86 86),Z932,Z932⟩,⟨Z1762,(R Z5396 u109 109),Z1762,Z1762⟩,⟨Z2605,Z6378,Z2605,Z2605⟩,⟨Z3534,(R Z7556 u64 64),Z3534,Z3534⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3563,Z7576,(R u1 Z9 1)⟩,⟨Z942,(R (R (R (R Z4765 u60 60) u78 78) u86 86) u124 124),Z942,Z942⟩,⟨Z1777,(R (R (R Z5412 u60 60) u120 120) u124 124),Z1777,Z1777⟩,⟨Z2610,(R Z6398 u64 64),Z2610,Z2610⟩⟩,⟨⟨(R u68 Z172 68),Z3759,Z7736,(R u68 Z172 68)⟩,⟨Z1158,(R (R (R Z4886 u60 60) u78 78) u124 124),Z1158,Z1158⟩,⟨Z1965,Z5678,Z1965,Z1965⟩,⟨(R u53 Z2761 53),Z6622,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z387,(R Z4031 u78 78),Z387,Z387⟩,⟨Z1336,(R Z5022 u15 15),Z1336,Z1336⟩,⟨(R Z2157 u46 46),(R (R Z5808 u60 60) u124 124),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2979 121),(R Z6868 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z637,(R (R Z4502 u60 60) u124 124),Z637,Z637⟩,⟨Z1517,(R (R (R (R Z5187 u60 60) u86 86) u120 120) u124 124),Z1517,Z1517⟩,⟨(R (R Z2319 u46 46) u47 47),Z6070,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3333,(R Z7162 u64 64),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3596,(R Z7639 u46 46),(R u65 Z27 65)⟩,⟨(R u4 Z986 4),(R (R (R Z4796 u60 60) u78 78) u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1825 4),(R Z5463 u91 91),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2667,Z6455,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z218 65),Z3823,(R (R Z7793 u46 46) u64 64),(R u65 Z218 65)⟩,⟨(R u32 Z1184 32),(R (R Z4909 u15 15) u86 86),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u111 Z2008 111),Z5708,(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u53 Z2822 53),(R Z6686 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z459,(R Z4088 u15 15),Z459,Z459⟩,⟨Z1396,(R (R (R Z5055 u15 15) u60 60) u124 124),Z1396,Z1396⟩,⟨Z2182,(R (R Z5840 u60 60) u124 124),Z2182,Z2182⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6976,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z677 u46 46),(R (R (R Z4638 u60 60) u109 109) u124 124),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1566,Z5261,Z1566,Z1566⟩,⟨(R u111 Z2437 111),Z6130,(R u111 Z2437 111),(R u111 Z2437 111)⟩,⟨Z3384,Z7238,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z88,Z3645,(R Z7663 u46 46),Z88⟩,⟨(R u53 Z1032 53),(R Z4816 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1862 68),Z5533,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2722 53),Z6498,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z302 u15 15),Z3873,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u57 Z1244 57),(R (R (R Z4949 u15 15) u60 60) u124 124),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2044,(R (R Z5740 u60 60) u124 124),Z2044,Z2044⟩,⟨(R u57 Z2917 57),(R Z6744 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z517,(R (R Z4176 u86 86) u120 120),Z517,Z517⟩,⟨Z1473,(R (R Z5093 u86 86) u91 91),Z1473,Z1473⟩,⟨(R u111 Z2221 111),(R (R (R Z5870 u60 60) u120 120) u124 124),(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨Z3203,(R Z7052 u64 64),Z3203,Z3203⟩⟩,⟨⟨(R u32 (R u16 Z778 16) 32),(R (R Z4698 u60 60) u124 124),(R u32 (R u16 Z778 16) 32),(R u32 (R u16 Z778 16) 32)⟩,⟨(R u32 (R u16 Z1620 16) 32),Z5312,(R u32 (R u16 Z1620 16) 32),(R u32 (R u16 Z1620 16) 32)⟩,⟨(R u111 Z2485 111),Z6210,(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3430,(R Z7349 u46 46),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3719,Z7692,(R u4 Z155 4)⟩,⟨Z1098,(R (R Z4855 u78 78) u120 120),Z1098,Z1098⟩,⟨(R u117 Z1909 117),(R Z5583 u120 120),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2743 117),Z6550,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u16 (R u4 Z339 4) 16),Z3954,(R u16 (R u4 Z339 4) 16),(R u16 (R u4 Z339 4) 16)⟩,⟨Z1310,(R Z4992 u15 15),Z1310,Z1310⟩,⟨Z2083,(R (R Z5771 u60 60) u124 124),Z2083,Z2083⟩,⟨(R u121 Z2939 121),Z6821,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4303 u60 60) u124 124),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1501 32),(R Z5146 u86 86),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R Z2266 u60 60),Z5990,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u111 Z3247 111),Z7112,(R u111 Z3247 111),(R u111 Z3247 111)⟩⟩,⟨⟨Z888,(R (R Z4744 u15 15) u78 78),Z888,Z888⟩,⟨Z1734,(R Z5374 u109 109),Z1734,Z1734⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6278 u46 46),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3498,Z7502,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3570,(R Z7587 u64 64),(R u1 Z14 1)⟩,⟨(R Z964 u91 91),(R Z4773 u78 78),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1789,Z5417,Z1789,Z1789⟩,⟨Z2634,Z6414,Z2634,Z2634⟩⟩,⟨⟨(R u1 Z176 1),Z3778,(R Z7753 u64 64),(R u1 Z176 1)⟩,⟨Z1163,(R (R (R Z4895 u60 60) u78 78) u124 124),Z1163,Z1163⟩,⟨Z1971,(R Z5686 u109 109),Z1971,Z1971⟩,⟨(R u117 Z2785 117),Z6634,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4035 u78 78) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1340,(R (R (R (R Z5033 u15 15) u60 60) u109 109) u124 124),Z1340,Z1340⟩,⟨Z2164,(R (R Z5814 u60 60) u124 124),Z2164,Z2164⟩,⟨Z2999,(R (R Z6880 u46 46) u64 64),Z2999,Z2999⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z4538 u120 120),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1533,(R Z5192 u86 86),Z1533,Z1533⟩,⟨Z2388,Z6082,Z2388,Z2388⟩,⟨Z3351,Z7176,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3617,Z7644,(R u65 Z31 65)⟩,⟨(R u68 Z999 68),(R (R Z4802 u78 78) u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1833 4),(R (R (R Z5478 u60 60) u91 91) u124 124),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2678,Z6466,Z2678,Z2678⟩⟩,⟨⟨Z236,Z3830,(R Z7807 u64 64),Z236⟩,⟨(R u32 Z1197 32),(R (R (R (R Z4918 u15 15) u60 60) u86 86) u124 124),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u111 Z2014 111),Z5716,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u117 Z2846 117),(R Z6710 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z466,(R (R Z4106 u15 15) u120 120),Z466,Z466⟩,⟨(R Z1418 u60 60),(R Z5062 u86 86),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2186,(R (R Z5851 u60 60) u124 124),Z2186,Z2186⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6986,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z745,(R (R Z4663 u60 60) u124 124),Z745,Z745⟩,⟨Z1594,(R (R Z5274 u60 60) u124 124),Z1594,Z1594⟩,⟨(R u111 Z2447 111),Z6146,(R u111 Z2447 111),(R u111 Z2447 111)⟩,⟨Z3390,(R Z7256 u64 64),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3671,(R Z7672 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1064 117),(R Z4824 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1871,(R Z5551 u109 109),Z1871,Z1871⟩,⟨(R u53 Z2728 53),Z6514,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z310,Z3877,Z310,Z310⟩,⟨(R u121 Z1268 121),(R (R (R Z4958 u15 15) u91 91) u109 109),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2053,(R Z5748 u120 120),Z2053,Z2053⟩,⟨(R u57 Z2922 57),(R Z6763 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z540 u91 91),Z4190,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1478,(R (R Z5101 u86 86) u91 91),Z1478,Z1478⟩,⟨Z2225,Z5923,Z2225,Z2225⟩,⟨Z3207,Z7062,Z3207,Z3207⟩⟩,⟨⟨(R u65 Z840 65),Z4708,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1663 1),Z5339,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2492,(R Z6230 u64 64),Z2492,Z2492⟩,⟨Z3446,(R Z7369 u64 64),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3727,(R Z7701 u46 46),(R u68 Z160 68)⟩,⟨Z1102,(R (R Z4864 u78 78) u120 120),Z1102,Z1102⟩,⟨Z1928,Z5653,Z1928,Z1928⟩,⟨(R u117 Z2748 117),Z6562,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z3993 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1317,(R (R (R Z4999 u15 15) u60 60) u124 124),Z1317,Z1317⟩,⟨(R u57 Z2097 57),Z5782,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2943 121),(R Z6828 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4334 u91 91),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1505,(R (R (R Z5154 u60 60) u86 86) u124 124),Z1505,Z1505⟩,⟨Z2270,Z6010,Z2270,Z2270⟩,⟨Z3259,(R Z7117 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R Z913 u86 86),(R (R (R (R Z4748 u15 15) u60 60) u78 78) u124 124),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1743,(R Z5386 u120 120),Z1743,Z1743⟩,⟨Z2581,Z6354,Z2581,Z2581⟩,⟨Z3505,Z7510,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3581,(R Z7617 u64 64),(R u1 Z18 1)⟩,⟨(R Z969 u91 91),(R Z4779 u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1805,(R Z5447 u91 91),Z1805,Z1805⟩,⟨Z2648,Z6426,Z2648,Z2648⟩⟩,⟨⟨(R u1 Z193 1),Z3792,(R Z7768 u64 64),(R u1 Z193 1)⟩,⟨Z1172,(R (R Z4900 u78 78) u120 120),Z1172,Z1172⟩,⟨Z1975,Z5692,Z1975,Z1975⟩,⟨(R u53 Z2808 53),Z6654,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4040 u60 60) u78 78) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1347,(R Z5041 u15 15),Z1347,Z1347⟩,⟨Z2173,(R Z5823 u109 109),Z2173,Z2173⟩,⟨(R u57 Z3013 57),(R Z6916 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u16 Z653 16),Z4551,(R u16 Z653 16),(R u16 Z653 16)⟩,⟨(R (R (R Z1552 u78 78) u86 86) u96 96),(R (R (R Z5219 u60 60) u91 91) u124 124),(R (R (R Z1552 u78 78) u86 86) u96 96),(R (R (R Z1552 u78 78) u86 86) u96 96)⟩,⟨(R (R Z2398 u78 78) u109 109),(R Z6100 u64 64),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨Z3357,(R Z7214 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3632,(R Z7648 u46 46),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1008 68),(R (R Z4806 u78 78) u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1838 4),(R (R (R Z5491 u60 60) u91 91) u124 124),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2696,(R Z6478 u46 46),Z2696,Z2696⟩⟩,⟨⟨Z250,Z3837,(R Z7822 u64 64),Z250⟩,⟨(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R Z4929 u15 15) u109 109),(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R (R Z1230 u86 86) u96 96) u120 120)⟩,⟨(R u111 Z2023 111),(R (R Z5722 u60 60) u124 124),(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨Z2871,Z6732,Z2871,Z2871⟩⟩,⟨⟨(R Z488 u78 78),(R Z4114 u15 15),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5072 u86 86),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2198,(R Z5859 u120 120),Z2198,Z2198⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7008 u64 64),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u111 Z749 111),(R Z4680 u120 120),(R u111 Z749 111),(R u111 Z749 111)⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5294 u120 120),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u111 (R Z2451 u109 109) 111),(R Z6166 u64 64),(R u111 (R Z2451 u109 109) 111),(R u111 (R Z2451 u109 109) 111)⟩,⟨Z3417,(R Z7277 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3683,(R Z7678 u46 46),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1081,(R Z4842 u78 78),Z1081,Z1081⟩,⟨(R u53 Z1883 53),Z5558,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u53 Z2735 53),Z6533,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z327,Z3881,Z327,Z327⟩,⟨(R u121 Z1280 121),(R Z4967 u15 15),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2060,Z5752,Z2060,Z2060⟩,⟨(R u57 Z2929 57),Z6773,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4238 u120 120),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1487,(R (R Z5130 u86 86) u109 109),Z1487,Z1487⟩,⟨(R u111 Z2234 111),Z5962,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7085,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4733 u15 15) u78 78) u86 86),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1694 65),Z5363,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2507,Z6246,Z2507,Z2507⟩,⟨Z3471,(R Z7384 u46 46),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3733,(R Z7714 u46 46),(R u68 Z164 68)⟩,⟨Z1134,(R (R (R Z4873 u60 60) u78 78) u124 124),Z1134,Z1134⟩,⟨(R Z1948 u46 46),(R Z5659 u120 120),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2753,(R Z6568 u64 64),Z2753,Z2753⟩⟩,⟨⟨(R u4 Z353 4),(R Z4007 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1325,(R Z5005 u15 15),Z1325,Z1325⟩,⟨(R u121 Z2123 121),(R (R Z5787 u60 60) u124 124),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2951 57),(R Z6835 u46 46),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4368 u91 91),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1509,(R Z5164 u86 86),Z1509,Z1509⟩,⟨(R Z2289 u124 124),Z6030,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨(R (R Z3313 u96 96) u124 124),(R Z7127 u64 64),(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩,⟨⟨Z917,(R (R (R Z4753 u78 78) u86 86) u91 91),Z917,Z917⟩,⟨Z1755,(R Z5391 u109 109),Z1755,Z1755⟩,⟨Z2600,Z6370,Z2600,Z2600⟩,⟨Z3530,Z7520,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3591,Z7633,(R u65 Z23 65)⟩,⟨(R u4 Z978 4),(R Z4787 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1815,(R (R Z5456 u91 91) u109 109),Z1815,Z1815⟩,⟨Z2661,(R Z6446 u64 64),Z2661,Z2661⟩⟩,⟨⟨(R u65 Z208 65),Z3801,(R Z7786 u64 64),(R u65 Z208 65)⟩,⟨Z1179,(R (R Z4904 u15 15) u86 86),Z1179,Z1179⟩,⟨(R Z1998 u47 47),(R (R Z5699 u60 60) u124 124),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2818 53),(R Z6670 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4056 u15 15),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1361,(R (R (R Z5048 u15 15) u60 60) u124 124),Z1361,Z1361⟩,⟨Z2177,(R (R (R (R Z5832 u60 60) u109 109) u120 120) u124 124),Z2177,Z2177⟩,⟨(R u121 Z3037 121),Z6964,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z658,(R Z4608 u120 120),Z658,Z658⟩,⟨(R u32 Z1557 32),Z5251,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u111 Z2433 111),Z6118,(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨Z3375,(R Z7226 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3639,Z7655,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1015 68),(R (R Z4811 u78 78) u91 91),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1854 68),(R (R (R Z5507 u60 60) u91 91) u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2716 u124 124),(R Z6491 u64 64),(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R Z277 u86 86),Z3854,(R (R Z7839 u46 46) u64 64),(R Z277 u86 86)⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R Z4944 u15 15) u109 109),(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨Z2033,(R (R (R Z5729 u60 60) u109 109) u124 124),Z2033,Z2033⟩,⟨Z2882,Z6738,Z2882,Z2882⟩⟩,⟨⟨Z493,(R Z4122 u86 86),Z493,Z493⟩,⟨Z1469,(R (R Z5080 u86 86) u109 109),Z1469,Z1469⟩,⟨(R Z2215 u47 47),(R (R Z5866 u60 60) u124 124),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3197,(R Z7030 u64 64),Z3197,Z3197⟩⟩,⟨⟨(R u32 (R u16 Z770 16) 32),Z4686,(R u32 (R u16 Z770 16) 32),(R u32 (R u16 Z770 16) 32)⟩,⟨(R u32 (R u16 Z1612 16) 32),(R (R (R Z5307 u60 60) u120 120) u124 124),(R u32 (R u16 Z1612 16) 32),(R u32 (R u16 Z1612 16) 32)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6190,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3424,(R Z7292 u64 64),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3696,(R Z7687 u64 64),(R u4 Z147 4)⟩,⟨Z1090,(R Z4847 u78 78),Z1090,Z1090⟩,⟨(R u53 Z1891 53),(R (R Z5574 u60 60) u124 124),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2739 117),Z6541,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z332,Z3885,Z332,Z332⟩,⟨Z1300,(R (R Z4975 u15 15) u120 120),Z1300,Z1300⟩,⟨(R Z2079 u120 120),Z5760,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z2934 121),Z6798,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4252,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1497,(R Z5139 u86 86),Z1497,Z1497⟩,⟨Z2243,Z5982,Z2243,Z2243⟩,⟨(R Z3237 u47 47),Z7107,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z875,(R (R Z4740 u15 15) u78 78),Z875,Z875⟩,⟨Z1706,(R Z5369 u120 120),Z1706,Z1706⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6262,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3489,(R (R Z7394 u46 46) u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3739,(R Z7728 u46 46),(R u68 Z168 68)⟩,⟨Z1146,(R (R Z4881 u78 78) u109 109),Z1146,Z1146⟩,⟨Z1959,(R (R Z5669 u60 60) u124 124),Z1959,Z1959⟩,⟨(R u53 Z2757 53),Z6602,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4023 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1330,(R Z5015 u15 15),Z1330,Z1330⟩,⟨Z2140,(R Z5795 u109 109),Z2140,Z2140⟩,⟨(R u57 Z2955 57),Z6850,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z618,(R (R Z4410 u60 60) u124 124),Z618,Z618⟩,⟨(R u32 Z1513 32),(R (R (R Z5175 u60 60) u86 86) u124 124),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R Z2293 u124 124),Z6050,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3317,(R Z7141 u46 46),Z3317,Z3317⟩⟩,⟨⟨Z935,(R (R Z4758 u78 78) u86 86),Z935,Z935⟩,⟨Z1763,(R (R Z5400 u60 60) u124 124),Z1763,Z1763⟩,⟨Z2606,Z6379,Z2606,Z2606⟩,⟨Z3538,(R Z7560 u64 64),Z3538,Z3538⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34626 ok34626)
