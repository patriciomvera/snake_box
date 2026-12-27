import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s38687 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522875) (lf 1153042460952985622) (lf 90117)) (node (lf 3288670245) (lf 117656670437462) (lf 3288670245) (lf 3288670245)) (node (lf 98531217785703672605851654) (lf 9150503897146556252218) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 107598382910851810972958756) (lf 140752723607612) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 10403045515) (lf 3375473) (lf 1153022670682914852) (lf 10403045515)) (node (lf 25841409253391) (lf 783713200876404766) (lf 25841409253391) (lf 25841409253391)) (node (lf 1062963875027697860) (lf 1026932871938179148) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1958059) (lf 990876586591076364) (lf 1958059) (lf 1958059))) (node (node (lf 10256777031044749778950) (lf 86870344990750) (lf 7674701319752812838968) (lf 10256777031044749778950)) (node (lf 93091568025198314593222676) (lf 94565516607532) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1761491) (lf 124804502028300) (lf 1761491) (lf 1761491)) (node (lf 2056371) (lf 7674539167076483022862) (lf 2056371) (lf 2056371))) (node (node (lf 6375596047) (lf 102261024309253) (lf 1153043564356943952) (lf 6375596047)) (node (lf 139100906021037) (lf 95665028595758) (lf 139100906021037) (lf 139100906021037)) (node (lf 1558296054108602394) (lf 1130506870898262042) (lf 1558296054108602394) (lf 1558296054108602394)) (node (lf 141304291885304) (lf 7010555462912068419604) (lf 141304291885304) (lf 141304291885304)))) (node (node (node (lf 1335431) (lf 3260743) (lf 6936804518712649908250) (lf 1335431)) (node (lf 15637881001) (lf 126452763508832) (lf 15637881001) (lf 15637881001)) (node (lf 7047028807) (lf 1026932871938015296) (lf 7047028807) (lf 7047028807)) (node (lf 1071984270166999238) (lf 1022435875957178438) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 113810124972175) (lf 3449251) (lf 6789194543922755797030) (lf 113810124972175)) (node (lf 7010555477762724118670) (lf 837756399626174494) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 122609573945547) (lf 1035941170838765646) (lf 122609573945547) (lf 122609573945547)) (node (lf 8389500973) (lf 990888681219162124) (lf 8389500973) (lf 8389500973))) (node (node (lf 729113) (lf 1026915281966759980) (lf 1153029269363392572) (lf 729113)) (node (lf 1515577) (lf 918828888426643500) (lf 1515577) (lf 1515577)) (node (lf 120960776290452) (lf 124809334456332) (lf 120960776290452) (lf 120960776290452)) (node (lf 7986798679) (lf 1153022669206519822) (lf 7986798679) (lf 7986798679))) (node (node (lf 999903581552459926) (lf 117653516058631) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 69823216705567) (lf 113254932676660) (lf 69823216705567) (lf 69823216705567)) (node (lf 6510338135) (lf 1022413883442593828) (lf 6510338135) (lf 6510338135)) (node (lf 3293449) (lf 8117423157731438084116) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1105927) (lf 3227993) (lf 8560145018799807512602) (lf 1105927)) (node (lf 12550758539) (lf 139647037456480) (lf 12550758539) (lf 12550758539)) (node (lf 15638143177) (lf 1035945568885194816) (lf 15638143177) (lf 15638143177)) (node (lf 66527500738633) (lf 140752723837016) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 3288473613) (lf 3506559) (lf 8560118009296671146032) (lf 3288473613)) (node (lf 62126769446929) (lf 927828392173748254) (lf 62126769446929) (lf 62126769446929)) (node (lf 8191291231262545068174) (lf 1117010363385905238) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7449927727) (lf 936853181466918924) (lf 7449927727) (lf 7449927727))) (node (node (lf 102815008776331) (lf 1026916381612605486) (lf 8560280146579838173246) (lf 102815008776331)) (node (lf 105016045559963) (lf 1035922479812231212) (lf 105016045559963) (lf 105016045559963)) (node (lf 119311441748119) (lf 140752723230734) (lf 119311441748119) (lf 119311441748119)) (node (lf 2089211) (lf 1153035863346249742) (lf 2089211) (lf 2089211))) (node (node (lf 11476967587) (lf 138547391594560) (lf 11476967587) (lf 11476967587)) (node (lf 4362592317) (lf 1144027563506122804) (lf 4362592317) (lf 4362592317)) (node (lf 69825364418591) (lf 936839988602601510) (lf 69825364418591) (lf 69825364418591)) (node (lf 3195173) (lf 6493947550754970746902) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1384583) (lf 3391845) (lf 1153043560733065242) (lf 1384583)) (node (lf 130304007577765) (lf 1135033558995271782) (lf 130304007577765) (lf 130304007577765)) (node (lf 51132727140421) (lf 126451354222656) (lf 51132727140421) (lf 51132727140421)) (node (lf 893003) (lf 828743699054886924) (lf 893003) (lf 893003))) (node (node (lf 14161191059) (lf 86870344597534) (lf 7674737344151785357360) (lf 14161191059)) (node (lf 1532083) (lf 9150620975343705309214) (lf 1532083) (lf 1532083)) (node (lf 62128917192721) (lf 1144040757645852768) (lf 62128917192721) (lf 62128917192721)) (node (lf 13577312605488510795824) (lf 140753058463756) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 761877) (lf 8926265396) (lf 8117504250012521594950) (lf 761877)) (node (lf 33539064504365) (lf 1135002771931004974) (lf 33539064504365) (lf 33539064504365)) (node (lf 12691792317210438467608) (lf 1022439171136667668) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2089087) (lf 6936669407425293664276) (lf 2089087) (lf 2089087))) (node (node (lf 1368103) (lf 963883578881130574) (lf 1368103) (lf 1368103)) (node (lf 8338874188302428700867) (lf 1144040757645852724) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6510321753) (lf 140749300326448) (lf 6510321753) (lf 6510321753)) (node (lf 3244337) (lf 1153022669743390742) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 155659) (lf 3375425) (lf 8191093043734633545754) (lf 155659)) (node (lf 7046832169) (lf 1035945570965700694) (lf 7046832169) (lf 7046832169)) (node (lf 127007486173379) (lf 963872582355566650) (lf 127007486173379) (lf 127007486173379)) (node (lf 1062977070778040484) (lf 1044959920871243838) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 13624369291) (lf 3482023) (lf 7231979450987862016036) (lf 13624369291)) (node (lf 91277957943850287122169870) (lf 8486285987109820284958) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1695823) (lf 1135019264605683788) (lf 1695823) (lf 1695823)) (node (lf 2056363) (lf 792723697592205324) (lf 2056363) (lf 2056363))) (node (node (lf 14429642899) (lf 1134993976442454046) (lf 1153029269094957112) (lf 14429642899)) (node (lf 12819308711) (lf 837764096207568940) (lf 12819308711) (lf 12819308711)) (node (lf 14430134419) (lf 124805575901196) (lf 14430134419) (lf 14430134419)) (node (lf 137454121795762) (lf 1153006176531857422) (lf 137454121795762) (lf 137454121795762))) (node (node (lf 87421577519247) (lf 1026922978548154426) (lf 1153043564893814872) (lf 87421577519247)) (node (lf 138551150198956) (lf 1035923579323858990) (lf 138551150198956) (lf 138551150198956)) (node (lf 8389402717) (lf 1022431474957811738) (lf 8389402717) (lf 8389402717)) (node (lf 17249059064) (lf 1153018271562596372) (lf 17249059064) (lf 17249059064)))) (node (node (node (lf 1335443) (lf 3440973) (lf 8191183115727181119514) (lf 1335443)) (node (lf 3959791659) (lf 8926396512) (lf 3959791659) (lf 3959791659)) (node (lf 5973352521) (lf 1135019264605519936) (lf 5973352521) (lf 5973352521)) (node (lf 1908841) (lf 140752723689542) (lf 1908841) (lf 1908841))) (node (node (lf 113811198828687) (lf 3375485) (lf 8560118003799113007142) (lf 113811198828687)) (node (lf 8781505959783715618958) (lf 963857187447767070) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912858267791) (lf 1144027563506270286) (lf 114912858267791) (lf 114912858267791)) (node (lf 15906676909) (lf 846777889042399244) (lf 15906676909) (lf 15906676909))) (node (node (lf 14563877015) (lf 1144008872278605868) (lf 1153035866433257532) (lf 14563877015)) (node (lf 11511308769138242289688) (lf 9371873825534146887724) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 1761367) (lf 17181728780) (lf 1761367) (lf 1761367)) (node (lf 13872496543863466164280) (lf 8191201123528620867598) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 532511) (lf 6442975239) (lf 532511) (lf 532511)) (node (lf 12819325087) (lf 126450682822708) (lf 12819325087) (lf 12819325087)) (node (lf 53332690001999) (lf 1022424878559035428) (lf 53332690001999) (lf 53332690001999)) (node (lf 3244303) (lf 1153029266679037972) (lf 3244303) (lf 3244303)))) (node (node (node (lf 581639) (lf 3391835) (lf 8560181047596826542106) (lf 581639)) (node (lf 26941055082509) (lf 125353386180708) (lf 26941055082509) (lf 26941055082509)) (node (lf 647243) (lf 1144031961552699456) (lf 647243) (lf 647243)) (node (lf 136904835916005) (lf 140754334482524) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 5436219409) (lf 125353386082309) (lf 8191201142220318539824) (lf 5436219409)) (node (lf 97318524526761) (lf 963857188119035934) (lf 97318524526761) (lf 97318524526761)) (node (lf 8781650092016033906830) (lf 9371972927815693402198) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17114718439) (lf 999906875724562444) (lf 17114718439) (lf 17114718439))) (node (node (lf 102265185853578) (lf 1116988374025961518) (lf 7674737355146901635140) (lf 102265185853578)) (node (lf 105015911276699) (lf 95661807009838) (lf 105015911276699) (lf 105015911276699)) (node (lf 122609976631495) (lf 1130488178797658132) (lf 122609976631495) (lf 122609976631495)) (node (lf 1711436585663037500) (lf 8560280120191559106574) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 1351717) (lf 139646432968711) (lf 1351717) (lf 1351717)) (node (lf 35738222010417) (lf 1135024762163740724) (lf 35738222010417) (lf 35738222010417)) (node (lf 140202699579551) (lf 1022418282294476848) (lf 140202699579551) (lf 140202699579551)) (node (lf 3309863) (lf 8117261029244364079126) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1384581) (lf 3539301) (lf 6789194542823244169252) (lf 1384581)) (node (lf 8707709976289488486564) (lf 139646903238768) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344827939109294114947140) (lf 136347495825472) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 811083) (lf 936830091722391564) (lf 811083) (lf 811083))) (node (node (lf 12013756563) (lf 918821194462494750) (lf 8117504237917893689392) (lf 12013756563)) (node (lf 12550824083) (lf 1144001175227334686) (lf 12550824083) (lf 12550824083)) (node (lf 101553901350691461164236816) (lf 1135043453861691488) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 958563) (lf 1153002877996924942) (lf 958563) (lf 958563))) (node (node (lf 4093812749) (lf 8926396468) (lf 8191345269503022563398) (lf 4093812749)) (node (lf 68723570860077) (lf 918829989012013102) (lf 68723570860077) (lf 68723570860077)) (node (lf 12691900407449987383320) (lf 1022407285433204758) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 1720444884563509310) (lf 8191048004439824875540) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 11745435815) (lf 113256140750855) (lf 11745435815) (lf 11745435815)) (node (lf 13758931139) (lf 927843783054721082) (lf 13758931139) (lf 13758931139)) (node (lf 1859683) (lf 936849884207251512) (lf 1859683) (lf 1859683)) (node (lf 3391797) (lf 1153024868766679062) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 548883) (lf 3547567) (lf 6789194537325686030362) (lf 548883)) (node (lf 11879653543) (lf 1135024762768031830) (lf 11879653543) (lf 11879653543)) (node (lf 8486430125394151096454) (lf 1116994970223116346) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892455) (lf 1022431477776384068) (lf 1892455) (lf 1892455))) (node (node (lf 81000834017446539126980612) (lf 3391859) (lf 8191291207615796346916) (lf 81000834017446539126980612)) (node (lf 105015240155303) (lf 927828389891833886) (lf 105015240155303) (lf 105015240155303)) (node (lf 44535523106831) (lf 9371981929517390020684) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584194661) (lf 999889283538255884) (lf 7584194661) (lf 7584194661))) (node (node (lf 1677910037) (lf 783720902088310828) (lf 1153040264211398712) (lf 1677910037)) (node (lf 12819259543) (lf 963864884029161516) (lf 12819259543) (lf 12819259543)) (node (lf 14832787653) (lf 124806918242316) (lf 14832787653) (lf 14832787653)) (node (lf 8389566565) (lf 7305658328797149446158) (lf 8389566565) (lf 8389566565))) (node (node (lf 122606218076303) (lf 1135009369605242938) (lf 1153049062854688862) (lf 122606218076303)) (node (lf 35738356244527) (lf 1144009971320356910) (lf 35738356244527) (lf 35738356244527)) (node (lf 1024093) (lf 1022438072027676698) (lf 1024093) (lf 1024093)) (node (lf 3416479) (lf 1153022669609173012) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1089541) (lf 3408207) (lf 7231970438291049119770) (lf 1089541)) (node (lf 11745468587) (lf 136348368306272) (lf 11745468587) (lf 11745468587)) (node (lf 14027399367) (lf 1026933971449659456) (lf 14027399367) (lf 14027399367)) (node (lf 57731273498665) (lf 1022439175163199568) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 7600842271574581174406) (lf 3473789) (lf 8560226090190170095654) (lf 7600842271574581174406)) (node (lf 62125695688749) (lf 86868935311390) (lf 62125695688749) (lf 62125695688749)) (node (lf 122609439695047) (lf 9150621001731984375886) (lf 122609439695047) (lf 122609439695047)) (node (lf 1135037413527748780) (lf 140749836845068) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1269787) (lf 95666437619758) (lf 8191345264005464424508) (lf 1269787)) (node (lf 1531963) (lf 9371909854331165917228) (lf 1531963) (lf 1531963)) (node (lf 65427317923927) (lf 1022424877082640398) (lf 65427317923927) (lf 65427317923927)) (node (lf 141303956054201) (lf 8191210130727875624974) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 532505) (lf 125353386082368) (lf 532505) (lf 532505)) (node (lf 140200551866527) (lf 139646432968756) (lf 140200551866527) (lf 140200551866527)) (node (lf 69825498701855) (lf 1022435873675477028) (lf 69825498701855) (lf 69825498701855)) (node (lf 3227927) (lf 8191291198819703324692) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1630343) (lf 3539291) (lf 1153035864151556122) (lf 1630343)) (node (lf 90673421238059478307651620) (lf 1135032459349426276) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13758980291) (lf 136347495694400) (lf 13758980291) (lf 13758980291)) (node (lf 1117020816129425608) (lf 140753059471464) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 114361021636750) (lf 774706006386376734) (lf 8117423173124600873008) (lf 114361021636750)) (node (lf 797232803100295312) (lf 1035914782559698974) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 53331750412361) (lf 1035953265466703968) (lf 53331750412361) (lf 53331750412361)) (node (lf 17114718383) (lf 990906273405468684) (lf 17114718383) (lf 17114718383))) (node (node (lf 221197) (lf 1135002772669693998) (lf 8191291225207982391364) (lf 221197)) (node (lf 9224227824150619963546) (lf 837765195719196718) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 999917878962176198) (lf 1022420479438716948) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 141304224653533) (lf 5682272796012252938260) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 88255274378863047984037892) (lf 112159112298572) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11806208975238779568176) (lf 7516979252) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 139652943757470) (lf 1022421580829409328) (lf 139652943757470) (lf 139652943757470)) (node (lf 3440941) (lf 7674584207470803320854) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1646737) (lf 3457383) (lf 8117360116132747804708) (lf 1646737)) (node (lf 1062952877965025444) (lf 1144050653250650119) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 100344827939109294114897932) (lf 1144050653250650176) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1958125) (lf 140747420631052) (lf 1958125) (lf 1958125))) (node (node (lf 3556941843) (lf 963857190736281630) (lf 8117540266714912718896) (lf 3556941843)) (node (lf 33538930286613) (lf 7895990184446622285868) (lf 33538930286613) (lf 33538930286613)) (node (lf 941365585509941392) (lf 9298194966416557129828) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 974931) (lf 6936651389728249266190) (lf 974931) (lf 974931))) (node (node (lf 2080595991) (lf 139646903238708) (lf 1153049061244076102) (lf 2080595991)) (node (lf 68723839311925) (lf 927837188266770478) (lf 68723839311925) (lf 68723839311925)) (node (lf 136903762043081) (lf 1022435872735952918) (lf 136903762043081) (lf 136903762043081)) (node (lf 141304358887615) (lf 7674584206371291693076) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 15503515811) (lf 1035941170838618119) (lf 15503515811) (lf 15503515811)) (node (lf 15369576645) (lf 1035930175722225722) (lf 15369576645) (lf 15369576645)) (node (lf 1892579) (lf 140752723574840) (lf 1892579) (lf 1892579)) (node (lf 3277113) (lf 1153029266813255702) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1335429) (lf 3342661) (lf 8117360110635189665818) (lf 1335429)) (node (lf 12416524453) (lf 125353251864672) (lf 12416524453) (lf 12416524453)) (node (lf 1646665) (lf 9372080998813587701818) (lf 1646665) (lf 1646665)) (node (lf 108203214782563297027211302) (lf 1044959921273897028) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 81605370651179753903570950) (lf 3252619) (lf 8191345250811324891172) (lf 81605370651179753903570950)) (node (lf 131404458762415) (lf 1134993975837884446) (lf 131404458762415) (lf 131404458762415)) (node (lf 100949364644900102929465414) (lf 963883577471844430) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8389501029) (lf 846773490995822604) (lf 8389501029) (lf 8389501029))) (node (node (lf 204821) (lf 927836090164428844) (lf 1153049060304551992) (lf 204821)) (node (lf 104465954128022) (lf 94565516705836) (lf 104465954128022) (lf 104465954128022)) (node (lf 14832836757) (lf 124807723646988) (lf 14832836757) (lf 14832836757)) (node (lf 8121147495) (lf 7674638246268285353998) (lf 8121147495) (lf 8121147495))) (node (node (lf 122608365592727) (lf 113258623778880) (lf 122608365592727) (lf 122608365592727)) (node (lf 69823350956079) (lf 1026922976333217844) (lf 69823350956079) (lf 69823350956079)) (node (lf 8389369933) (lf 1044959918455324698) (lf 8389369933) (lf 8389369933)) (node (lf 3178761) (lf 8191201126827155750932) (lf 3178761) (lf 3178761)))) (node (node (node (lf 565253) (lf 3342673) (lf 8191201130125690634266) (lf 565253)) (node (lf 11745452195) (lf 138547525812320) (lf 11745452195) (lf 11745452195)) (node (lf 14564270277) (lf 1135020364117164096) (lf 14564270277) (lf 14564270277)) (node (lf 66527500754985) (lf 140754334384208) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 139279) (lf 3383707) (lf 1153049059096592422) (lf 139279)) (node (lf 62125695672361) (lf 7600977379558972555294) (lf 62125695672361) (lf 62125695672361)) (node (lf 122609439662223) (lf 1144027563506401358) (lf 122609439662223) (lf 122609439662223)) (node (lf 7584211023) (lf 990895278289027084) (lf 7584211023) (lf 7584211023))) (node (node (lf 221195) (lf 963865986695086126) (lf 1153049060572987452) (lf 221195)) (node (lf 11584825526706189451290) (lf 1116987273641721900) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 103367511432038939215151174) (lf 1022438071222370318) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140754200232120) (lf 8191237152325639897102) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 794689) (lf 9060614208) (lf 794689) (lf 794689)) (node (lf 140200551768223) (lf 113256140750900) (lf 140200551768223) (lf 140200551768223)) (node (lf 8523604047) (lf 140752723410980) (lf 8523604047) (lf 8523604047)) (node (lf 3490077) (lf 8560280123490093989908) (lf 3490077) (lf 3490077)))) (node (node (node (lf 598041) (lf 3473761) (lf 8191345245313766752282) (lf 598041)) (node (lf 97318390292645) (lf 126452763590758) (lf 97318390292645) (lf 97318390292645)) (node (lf 927853687049044106) (lf 125351842578496) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1117020816129196200) (lf 990869989521211404) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 3422740499) (lf 86870478716958) (lf 7674728336952530599984) (lf 3422740499)) (node (lf 1466419) (lf 1144001175227203614) (lf 1466419) (lf 1466419)) (node (lf 62127843418185) (lf 1144039658134208608) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129454063665) (lf 999920069864292364) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 6241345557) (lf 9060220980) (lf 8191345268403510935620) (lf 6241345557)) (node (lf 35738222026805) (lf 963865983540789294) (lf 35738222026805) (lf 35738222026805)) (node (lf 999917328870719638) (lf 936830092997951508) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1153060609606910172) (lf 8117243013746342936596) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 8412490009117514285188) (lf 112159112429644) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13624713411) (lf 1117018059967332404) (lf 13624713411) (lf 13624713411)) (node (lf 53332690018385) (lf 1022435874480783408) (lf 53332690018385) (lf 53332690018385)) (node (lf 3408175) (lf 7010555464011580047382) (lf 3408175) (lf 3408175)))) (node (node (node (lf 7379454317793767374980) (lf 3391851) (lf 7231952429390097743908) (lf 7379454317793767374980)) (node (lf 26941189349391) (lf 774706003769131038) (lf 26941189349391) (lf 26941189349391)) (node (lf 130306155323589) (lf 9150512914241415659596) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941675) (lf 828746997589819404) (lf 1941675) (lf 1941675))) (node (node (lf 1237015) (lf 86870479077406) (lf 1153042462697816112) (lf 1237015)) (node (lf 93089501971846011145191444) (lf 9371729710346070769708) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1728595) (lf 1144040757645934694) (lf 1728595) (lf 1728595)) (node (lf 679987) (lf 1153003977508569102) (lf 679987) (lf 679987))) (node (node (lf 2080563215) (lf 102263641604154) (lf 8191345275000580702288) (lf 2080563215)) (node (lf 4094074925) (lf 963865985285799982) (lf 4094074925) (lf 4094074925)) (node (lf 1117012018962432152) (lf 792718203456716826) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1153061709118554302) (lf 6789149498030877360148) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 2751782949) (lf 1135020364721520718) (lf 2751782949) (lf 2751782949)) (node (lf 56630151028807) (lf 1144016568389730362) (lf 56630151028807) (lf 56630151028807)) (node (lf 57731139018789) (lf 1130524465366270012) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391803) (lf 1153035863883120662) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 155653) (lf 3244351) (lf 8560289131788860375062) (lf 155653)) (node (lf 3825541157) (lf 117654187327495) (lf 3825541157) (lf 3825541157)) (node (lf 98531217821735768226848774) (lf 927843784262795322) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 107598678076771388835266596) (lf 140754334220348) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 11476787339) (lf 3408241) (lf 7674692301558441803812) (lf 11476787339)) (node (lf 34637770743823) (lf 7527055295275178770462) (lf 34637770743823) (lf 34637770743823)) (node (lf 1062970472298815690) (lf 1035940071327137868) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1859787) (lf 999883785980035084) (lf 1859787) (lf 1859787))) (node (node (lf 10671562903) (lf 86870479208478) (lf 8191210153817619808312) (lf 10671562903)) (node (lf 12819308723) (lf 1135001672419278892) (lf 12819308723) (lf 12819308723)) (node (lf 1728707) (lf 124804636262412) (lf 1728707) (lf 1728707)) (node (lf 1859795) (lf 8117261024846317568014) (lf 1859795) (lf 1859795))) (node (node (lf 6375858207) (lf 102263507648570) (lf 1153049061915164752) (lf 6375858207)) (node (lf 12685099180) (lf 1116988373153349678) (lf 12685099180) (lf 12685099180)) (node (lf 1558297153620230170) (lf 1022421579353014298) (lf 1558297153620230170) (lf 1558297153620230170)) (node (lf 141304291885304) (lf 7674638249566820237332) (lf 141304291885304) (lf 141304291885304)))) (node (node (node (lf 1204363) (lf 3342663) (lf 7231952423892539605018) (lf 1204363)) (node (lf 8560118009301034123428) (lf 126450683084807) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5436416069) (lf 1035940071326974016) (lf 5436416069) (lf 5436416069)) (node (lf 1071984270166999206) (lf 1022438074980466758) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 96217938911371) (lf 3473785) (lf 8117360117232259432486) (lf 96217938911371)) (node (lf 8781505959783715651750) (lf 9297996769550045495326) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912858300559) (lf 113257214640206) (lf 114912858300559) (lf 114912858300559)) (node (lf 7315497005) (lf 999895880608120844) (lf 7315497005) (lf 7315497005))) (node (node (lf 5973155865) (lf 94566926385196) (lf 1153030368875036732) (lf 5973155865)) (node (lf 66524816023605) (lf 9371864818334892130348) (lf 66524816023605) (lf 66524816023605)) (node (lf 118761350267028) (lf 124809468690444) (lf 118761350267028) (lf 118761350267028)) (node (lf 2039929) (lf 7231970431693979353102) (lf 2039929) (lf 2039929))) (node (node (lf 999903581552459918) (lf 117656804573248) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 69823216607263) (lf 117653516058676) (lf 69823216607263) (lf 69823216607263)) (node (lf 6510338127) (lf 1022418281489170468) (lf 6510338127) (lf 6510338127)) (node (lf 3326217) (lf 8560145015501272629268) (lf 3326217) (lf 3326217)))) (node (node (node (lf 122887) (lf 3277145) (lf 1153025968546758682) (lf 122887)) (node (lf 1417261) (lf 1035953267547095140) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 117655261069376) (lf 1663051) (lf 1663051)) (node (lf 66527500738601) (lf 1022439175968505948) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 5435957261) (lf 3539327) (lf 1153022671488221232) (lf 5435957261)) (node (lf 91880723694654925561987088) (lf 9150512888952648220702) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 8781587041621250719886) (lf 1135024762163822678) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8523735119) (lf 990896377800671244) (lf 8523735119) (lf 8523735119))) (node (node (lf 837756402512576650) (lf 1035923580733145134) (lf 1153042463637340222) (lf 837756402512576650)) (node (lf 103916399648939) (lf 9371981911925203976236) (lf 103916399648939) (lf 103916399648939)) (node (lf 122610110881991) (lf 140754333843470) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056379) (lf 8191327224318187470862) (lf 2056379) (lf 2056379))) (node (node (lf 12013838499) (lf 138546787123207) (lf 12013838499) (lf 12013838499)) (node (lf 35738356228145) (lf 117654187327540) (lf 35738356228145) (lf 35738356228145)) (node (lf 69825364353055) (lf 1022431475763118118) (lf 69825364353055) (lf 69825364353055)) (node (lf 3162407) (lf 6936669408524805292054) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1646727) (lf 3424613) (lf 1153049058291286042) (lf 1646727)) (node (lf 130304812916909) (lf 1144040758115811430) (lf 130304812916909) (lf 130304812916909)) (node (lf 44535388872717) (lf 1117019159478976576) (lf 44535388872717) (lf 44535388872717)) (node (lf 892971) (lf 846758097832804364) (lf 892971) (lf 892971))) (node (node (lf 10403111059) (lf 86865713807367) (lf 8117459201921619902512) (lf 10403111059)) (node (lf 1466531) (lf 9298194927933650157598) (lf 1466531) (lf 1466531)) (node (lf 101553310987325458780586000) (lf 136347495825504) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 13577312605488242360368) (lf 5682263785514463297550) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 499725) (lf 125353251864628) (lf 8191291226307494019142) (lf 499725)) (node (lf 4094124085) (lf 1144009971319963694) (lf 4094124085) (lf 4094124085)) (node (lf 12691900407449987498008) (lf 1044959918052671508) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 69826975096895) (lf 7010456383720266088468) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 56628003282983) (lf 963883579015348302) (lf 56628003282983) (lf 56628003282983)) (node (lf 1613893) (lf 138546787516468) (lf 1613893) (lf 1613893)) (node (lf 6510321745) (lf 140752723509296) (lf 6510321745) (lf 6510321745)) (node (lf 3260721) (lf 7010609507207108591638) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 286731) (lf 3408193) (lf 6789149501329412243482) (lf 286731)) (node (lf 7046897705) (lf 1035945571099918422) (lf 7046897705) (lf 7046897705)) (node (lf 127008023044291) (lf 1026922976333529146) (lf 127008023044291) (lf 127008023044291)) (node (lf 8707908163813707907236) (lf 140752723623998) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 909820593553129611) (lf 3506545) (lf 7674701308757696561188) (lf 909820593553129611)) (node (lf 91277957943849737030778894) (lf 783713204097630238) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 52232238784587) (lf 1144026463994642508) (lf 52232238784587) (lf 52232238784587)) (node (lf 1663147) (lf 846766893925957644) (lf 1663147) (lf 1663147))) (node (node (lf 14429708439) (lf 1134993976576671774) (lf 8560226100085774745656) (lf 14429708439)) (node (lf 12819308695) (lf 9297996777246626889772) (lf 12819308695) (lf 12819308695)) (node (lf 14832836819) (lf 124805710135308) (lf 14832836819) (lf 14832836819)) (node (lf 8389599349) (lf 6493992582353198022670) (lf 8389599349) (lf 8389599349))) (node (node (lf 105014032031895) (lf 1026922978682372154) (lf 8560289170271767347292) (lf 105014032031895)) (node (lf 138551150198956) (lf 9298194936729743179822) (lf 138551150198956) (lf 138551150198956)) (node (lf 794717) (lf 1130517866014703642) (lf 794717) (lf 794717)) (node (lf 17249042680) (lf 6936804515414115024916) (lf 17249042680) (lf 17249042680)))) (node (node (node (lf 1597587) (lf 3457357) (lf 8560117997202043240474) (lf 1597587)) (node (lf 3959808043) (lf 7516979207) (lf 3959808043) (lf 3959808043)) (node (lf 7047094345) (lf 1144026463994478656) (lf 7047094345) (lf 7047094345)) (node (lf 62129454243941) (lf 1022435876628267088) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 6420178585566483398790) (lf 3391869) (lf 1153025969352065062) (lf 6420178585566483398790)) (node (lf 8781505959233624260750) (lf 86867861569566) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 131406606508239) (lf 8486529207877977800782) (lf 131406606508239) (lf 131406606508239)) (node (lf 16980484301) (lf 855785088431357964) (lf 16980484301) (lf 16980484301))) (node (node (lf 12416393365) (lf 95666437521454) (lf 8117540273311982485564) (lf 12416393365)) (node (lf 16711622825) (lf 963864884700430380) (lf 16711622825) (lf 16711622825)) (node (lf 52232775721043) (lf 17181925388) (lf 52232775721043) (lf 52232775721043)) (node (lf 13872496543863466033208) (lf 1153024868229808142) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 794655) (lf 9060483136) (lf 794655) (lf 794655)) (node (lf 17114325179) (lf 7516717108) (lf 17114325179) (lf 17114325179)) (node (lf 69825498701911) (lf 1022425978070679588) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260687) (lf 7674737328758622568468) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1171591) (lf 3440987) (lf 8117504225823265783834) (lf 1171591)) (node (lf 33538393350157) (lf 1117018060839911524) (lf 33538393350157) (lf 33538393350157)) (node (lf 614467) (lf 125351037239360) (lf 614467) (lf 614467)) (node (lf 136904835915945) (lf 1044959923018727518) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 11879456911) (lf 126452897726469) (lf 8560136023695180660784) (lf 11879456911)) (node (lf 97318524526737) (lf 963857189192777758) (lf 97318524526737) (lf 97318524526737)) (node (lf 1712209) (lf 9298194958719975735382) (lf 1712209) (lf 1712209)) (node (lf 16040911055) (lf 140750642249740) (lf 16040911055) (lf 16040911055))) (node (node (lf 102264984453258) (lf 1116988373152940039) (lf 8191246189211708604484) (lf 102264984453258)) (node (lf 102816351084699) (lf 95663954493486) (lf 102816351084699) (lf 102816351084699)) (node (lf 122609976631447) (lf 1022407285298987028) (lf 122609976631447) (lf 122609976631447)) (node (lf 1711436585662906428) (lf 1153042460416114702) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 55528894308389) (lf 139647037456448) (lf 55528894308389) (lf 55528894308389)) (node (lf 4362575929) (lf 1144031961552699444) (lf 4362575929) (lf 4362575929)) (node (lf 140202699514015) (lf 846773493613166640) (lf 140202699514015) (lf 140202699514015)) (node (lf 3457321) (lf 8191048005539336503318) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1646725) (lf 3359079) (lf 6936768495413189017636) (lf 1646725)) (node (lf 1062946280693907620) (lf 1135043454465704056) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 100344237589254090412032012) (lf 138546787516480) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 811051) (lf 990873288056143884) (lf 811051) (lf 811051))) (node (node (lf 14161240211) (lf 927828393583034398) (lf 8191291214212866113584) (lf 14161240211)) (node (lf 31339638579237) (lf 9372062969021915398174) (lf 31339638579237) (lf 31339638579237)) (node (lf 114912858316945) (lf 1144050653250650208) (lf 114912858316945) (lf 114912858316945)) (node (lf 958547) (lf 5682272792713718054926) (lf 958547) (lf 958547))) (node (node (lf 6241296397) (lf 136348368306228) (lf 8560280150977884684358) (lf 6241296397)) (node (lf 8389107771) (lf 9150503890549486485550) (lf 8389107771) (lf 8389107771)) (node (lf 14564384969) (lf 1022424877619511318) (lf 14564384969) (lf 14564384969)) (node (lf 1720444884026638398) (lf 8559982885914686996500) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 15503532199) (lf 113258758144078) (lf 15503532199) (lf 15503532199)) (node (lf 125907840311491) (lf 963872580610555962) (lf 125907840311491) (lf 125907840311491)) (node (lf 827491) (lf 1022431476971077688) (lf 827491) (lf 827491)) (node (lf 3424565) (lf 8117423158830949711894) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195205) (lf 6936768489915630878746) (lf 77978150488493595035746308)) (node (lf 12416524455) (lf 1144031962022789206) (lf 12416524455) (lf 12416524455)) (node (lf 8486466154191170060422) (lf 1135009369001033786) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 57731273252903) (lf 1022435875822960708) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1171471) (lf 3424627) (lf 8560226089090658467876) (lf 1171471)) (node (lf 97318524477583) (lf 86867861471262) (lf 97318524477583) (lf 97318524477583)) (node (lf 52232238784527) (lf 1144026463994773580) (lf 52232238784527) (lf 52232238784527)) (node (lf 8389533805) (lf 1044925280483049484) (lf 8389533805) (lf 8389533805))) (node (node (lf 204823) (lf 94566925893676) (lf 8191345261806441168952) (lf 204823)) (node (lf 12013854871) (lf 94564442964012) (lf 12013854871) (lf 12013854871)) (node (lf 14832787605) (lf 124807186710540) (lf 14832787605) (lf 14832787605)) (node (lf 8389566517) (lf 7674593210272011567118) (lf 8389566517) (lf 8389566517))) (node (node (lf 122608365592731) (lf 112155286831109) (lf 122608365592731) (lf 122608365592731)) (node (lf 35738356244511) (lf 9372080992216517935150) (lf 35738356244511) (lf 35738356244511)) (node (lf 68725987057741) (lf 1130524463084568602) (lf 68725987057741) (lf 68725987057741)) (node (lf 3514795) (lf 7010609506107596963860) (lf 3514795) (lf 3514795)))) (node (node (node (lf 106501) (lf 3440975) (lf 7674692296060883664922) (lf 106501)) (node (lf 11611234467) (lf 136347495694343) (lf 11611234467) (lf 11611234467)) (node (lf 14564270279) (lf 1035941170838618176) (lf 14564270279) (lf 14564270279)) (node (lf 66528037642343) (lf 1044959922079203408) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7600842271574514024582) (lf 3506557) (lf 1153035864956862502) (lf 7600842271574514024582)) (node (lf 35737416622121) (lf 1116979577060065310) (lf 35737416622121) (lf 35737416622121)) (node (lf 113813078204559) (lf 9298194954321929224270) (lf 113813078204559) (lf 113813078204559)) (node (lf 1957999) (lf 855787287454646284) (lf 1957999) (lf 1957999))) (node (node (lf 3959676955) (lf 95661806960647) (lf 8560280145480326545468) (lf 3959676955)) (node (lf 11584834534455804051498) (lf 1026915279752134700) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 52232775720983) (lf 1022425976594284558) (lf 52232775720983) (lf 52232775720983)) (node (lf 136904835801273) (lf 1153025967741452302) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 794649) (lf 126450682822661) (lf 794649) (lf 794649)) (node (lf 12819226783) (lf 927853678659469364) (lf 12819226783) (lf 12819226783)) (node (lf 6376054863) (lf 1022438072698765348) (lf 6376054863) (lf 6376054863)) (node (lf 3277079) (lf 8560226080294565445652) (lf 3277079) (lf 3277079)))) (node (node (node (lf 204807) (lf 3318163) (lf 8117540254620284813338) (lf 204807)) (node (lf 90673421238059478307651596) (lf 1135032459483644004) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13758980235) (lf 138546787385408) (lf 13758980235) (lf 13758980235)) (node (lf 1117020816129425576) (lf 140754334580840) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 1204243) (lf 783713205506916382) (lf 8191210149419573297200) (lf 1204243)) (node (lf 97318457409680) (lf 86868935573534) (lf 97318457409680) (lf 97318457409680)) (node (lf 62127843434569) (lf 125351842578528) (lf 62127843434569) (lf 62127843434569)) (node (lf 16040714415) (lf 999913472794427404) (lf 16040714415) (lf 16040714415))) (node (node (lf 499739) (lf 102263507337268) (lf 8560226106682844512324) (lf 499739)) (node (lf 9224218816401005428890) (lf 9371783754641110941742) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 999917878962176150) (lf 1022421578950361108) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 141304224653501) (lf 6789077440436839301140) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 125905692565667) (lf 112159246516300) (lf 125905692565667) (lf 125905692565667)) (node (lf 4765294659) (lf 136347495694388) (lf 4765294659) (lf 4765294659)) (node (lf 139652943691934) (lf 1022424879364341808) (lf 139652943691934) (lf 139652943691934)) (node (lf 3457325) (lf 1153011674626949142) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1384601) (lf 3506535) (lf 8191147092427720228900) (lf 1384601)) (node (lf 1433647) (lf 1144052852743716988) (lf 1433647) (lf 1433647)) (node (lf 114912724082885) (lf 1144052852273938496) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941731) (lf 990874387567788044) (lf 1941731) (lf 1941731))) (node (node (lf 3556974613) (lf 86867861291013) (lf 8191327243009885143088) (lf 3556974613)) (node (lf 31339638464533) (lf 783720899605282860) (lf 31339638464533) (lf 31339638464533)) (node (lf 114912791199888) (lf 9371981942711529554020) (lf 114912791199888) (lf 114912791199888)) (node (lf 974899) (lf 7010438366023221690382) (lf 974899) (lf 974899))) (node (node (lf 2080595983) (lf 102258876825605) (lf 8117540284307098763344) (lf 2080595983)) (node (lf 4362575917) (lf 9371873826633658515502) (lf 4362575917) (lf 4362575917)) (node (lf 136903762043033) (lf 1022438071759241238) (lf 136903762043033) (lf 136903762043033)) (node (lf 141304358756543) (lf 8191093040436098662420) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 15503581351) (lf 113258624057422) (lf 15503581351) (lf 15503581351)) (node (lf 15369609413) (lf 102262098100282) (lf 15369609413) (lf 15369609413)) (node (lf 1859779) (lf 140754334187576) (lf 1859779) (lf 1859779)) (node (lf 3309881) (lf 8191246163922941165590) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 1597573) (lf 3162439) (lf 8191147086930162090010) (lf 1597573)) (node (lf 15637749925) (lf 125351037239303) (lf 15637749925) (lf 15637749925)) (node (lf 4899528773) (lf 927853678659469376) (lf 4899528773) (lf 4899528773)) (node (lf 131407277777095) (lf 140752723673156) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 81605370723237347941498886) (lf 3375481) (lf 8560280132286187012132) (lf 81605370723237347941498886)) (node (lf 131403519221903) (lf 837756396404949022) (lf 131403519221903) (lf 131403519221903)) (node (lf 100949364581849158054887438) (lf 9298122896727891165262) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7315693645) (lf 855780690384781324) (lf 7315693645) (lf 7315693645))) (node (node (lf 3825410069) (lf 963864887183458348) (lf 7674701321951836094524) (lf 3825410069)) (node (lf 101167016493206) (lf 1116987273641459756) (lf 101167016493206) (lf 101167016493206)) (node (lf 14564237461) (lf 124807857881100) (lf 14564237461) (lf 14564237461)) (node (lf 8121147479) (lf 8191147080333092323342) (lf 8121147479) (lf 8121147479))) (node (node (lf 122608365592719) (lf 113258757996608) (lf 122608365592719) (lf 122608365592719)) (node (lf 69823350956063) (lf 102262098051124) (lf 69823350956063) (lf 69823350956063)) (node (lf 16980353229) (lf 140752723329050) (lf 16980353229) (lf 16980353229)) (node (lf 3211529) (lf 8560136008302017871892) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1220741) (lf 3424599) (lf 1153024869035114522) (lf 1220741)) (node (lf 12550791339) (lf 139646433230853) (lf 12550791339) (lf 12550791339)) (node (lf 15638012101) (lf 1144027563506122816) (lf 15638012101) (lf 15638012101)) (node (lf 66528037642341) (lf 1022438076188426328) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 3288473615) (lf 3408255) (lf 6936804530807277813808) (lf 3288473615)) (node (lf 62126769446957) (lf 918821191845249054) (lf 62126769446957) (lf 62126769446957)) (node (lf 131405532684431) (lf 1026938369496318038) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584210991) (lf 999902477677985804) (lf 7584210991) (lf 7584210991))) (node (node (lf 483355) (lf 95666437881902) (lf 8117504245614475083838) (lf 483355)) (node (lf 11584834533905444192282) (lf 1135001672419639340) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 103367511432038939215151126) (lf 1022439170734014478) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136904768684216) (lf 1153029266276384782) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 10625756967207314849808) (lf 136347495432197) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 1144019321196232862) (lf 1026933971449659444) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 6375989279) (lf 140754334023716) (lf 6375989279) (lf 6375989279)) (node (lf 3522845) (lf 1153042460818767892) (lf 3522845) (lf 3522845)))) (node (node (node (lf 79791760605869320014184452) (lf 3490145) (lf 8560280126788628873242) (lf 79791760605869320014184452)) (node (lf 103915728511147) (lf 1117019160351539302) (lf 103915728511147) (lf 103915728511147)) (node (lf 1679437) (lf 1117018059967332416) (lf 1679437) (lf 1679437)) (node (lf 1117020815994978472) (lf 140747017928716) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 10134659219) (lf 837756401035460638) (lf 8117450194722365145136) (lf 10134659219)) (node (lf 3959857203) (lf 8486529181489698734110) (lf 3959857203) (lf 3959857203)) (node (lf 62128917192781) (lf 126451354222688) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577312605488510992464) (lf 1044956066809085964) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 4093861901) (lf 112159112134708) (lf 1153042464039993412) (lf 4093861901)) (node (lf 35738222026797) (lf 95663954591790) (lf 35738222026797) (lf 35738222026797)) (node (lf 1777753) (lf 1022431474555158548) (lf 1777753) (lf 1777753)) (node (lf 1153060609606910140) (lf 1153003977911222292) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 1026913085091496068) (lf 1117004866700378188) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 13624729795) (lf 1144039658134208564) (lf 13624729795) (lf 13624729795)) (node (lf 6510338137) (lf 1022438073504071728) (lf 6510338137) (lf 6510338137)) (node (lf 3457327) (lf 7674638250666331865110) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1138699) (lf 3457387) (lf 7674674287159932289060) (lf 1138699)) (node (lf 34637904994343) (lf 774706004842872862) (lf 34637904994343) (lf 34637904994343)) (node (lf 130306960662733) (lf 9371873843126332932172) (lf 130306960662733) (lf 130306960662733)) (node (lf 1958115) (lf 846761396367736844) (lf 1958115) (lf 1958115))) (node (node (lf 10256524826167014998022) (lf 1026907585385365534) (lf 1153043562209460272) (lf 10256524826167014998022)) (node (lf 93091568025198314593337380) (lf 837764092583641132) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 712787) (lf 9298276032309361573990) (lf 712787) (lf 712787)) (node (lf 13651122103079349665842) (lf 6493947546356924235790) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 4228112407) (lf 918836587491065914) (lf 8560280156475442823248) (lf 4228112407)) (node (lf 68723570810925) (lf 9371909855430677545006) (lf 68723570810925) (lf 68723570810925)) (node (lf 1558297154291384394) (lf 1022413882771505178) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 1153061709118423230) (lf 7674593213570546450452) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 3288670247) (lf 1144027563976278094) (lf 3288670247) (lf 3288670247)) (node (lf 56630687899719) (lf 7600977394952135344186) (lf 56630687899719) (lf 56630687899719)) (node (lf 59930162274341) (lf 1022439173821022268) (lf 59930162274341) (lf 59930162274341)) (node (lf 3440955) (lf 1153040261929697302) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 548869) (lf 3277119) (lf 1153043560464629782) (lf 548869)) (node (lf 7046766629) (lf 117656804655190) (lf 7046766629) (lf 7046766629)) (node (lf 118211393167559) (lf 927843785336537146) (lf 118211393167559) (lf 118211393167559)) (node (lf 128108474179749) (lf 1022424880303865918) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 13624270987) (lf 3441009) (lf 8191201135623248773156) (lf 13624270987)) (node (lf 34637770711055) (lf 7600842271570151194654) (lf 34637770711055) (lf 34637770711055)) (node (lf 1062970472097464516) (lf 112157703012428) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1859755) (lf 1044919782924828684) (lf 1859755) (lf 1859755))) (node (node (lf 14429659287) (lf 1116979577932939294) (lf 1153025970560024632) (lf 14429659287)) (node (lf 12416606375) (lf 837764092986343468) (lf 12416606375) (lf 12416606375)) (node (lf 1728659) (lf 124804904730636) (lf 1728659) (lf 1728659)) (node (lf 1859763) (lf 8191048001141289992206) (lf 1859763) (lf 1859763))) (node (node (lf 17044242358287) (lf 102261024309255) (lf 8191345279398627213400) (lf 17044242358287)) (node (lf 138551150198956) (lf 1135002771931267118) (lf 138551150198956) (lf 138551150198956)) (node (lf 1810525) (lf 1022424877887946778) (lf 1810525) (lf 1810525)) (node (lf 141304291885304) (lf 8117360107336654782484) (lf 141304291885304) (lf 141304291885304)))) (node (node (node (lf 1335435) (lf 3375437) (lf 7674674281662374150170) (lf 1335435)) (node (lf 1400875) (lf 126452897726560) (lf 1400875) (lf 1400875)) (node (lf 5973286981) (lf 112157702848576) (lf 5973286981) (lf 5973286981)) (node (lf 1044962122311188646) (lf 1022439174492110918) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 113810124955787) (lf 3187075) (lf 8560081975002093977638) (lf 113810124955787)) (node (lf 8781442908838841073806) (lf 918821190502973470) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 122609573945543) (lf 1117005965339394126) (lf 122609573945543) (lf 122609573945543)) (node (lf 16980484325) (lf 1044931877552914444) (lf 16980484325) (lf 16980484325))) (node (node (lf 10268893333) (lf 1116987274514333740) (lf 8117504244514963456060) (lf 10268893333)) (node (lf 11511056563710483300376) (lf 927836087681400876) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 120960373522580) (lf 138003608223756) (lf 120960373522580) (lf 120960373522580)) (node (lf 66527500640313) (lf 7305757407988951777294) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 999903581552427150) (lf 6442975237) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 11732696719620923834398) (lf 6442975284) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 8523620447) (lf 1022420480512458788) (lf 8523620447) (lf 8523620447)) (node (lf 3195149) (lf 1153025968144105492) (lf 3195149) (lf 3195149)))) (node (node (node (lf 188423) (lf 3342681) (lf 7674728324857902694426) (lf 188423)) (node (lf 24741897609229) (lf 1035953267681312868) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302231115) (lf 1117010363385823296) (lf 5302231115) (lf 5302231115)) (node (lf 66528037642281) (lf 1044959922884509788) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 401425) (lf 8926003207) (lf 7010609521500759752752) (lf 401425)) (node (lf 91882494649641645491159056) (lf 9298086841542593069086) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 8781650092566125297806) (lf 1144031961552781398) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8523735087) (lf 140750239547404) (lf 8523735087) (lf 8523735087))) (node (node (lf 86871821664394) (lf 95666438012974) (lf 1153043563148984382) (lf 86871821664394)) (node (lf 103916399648923) (lf 1135001672419770412) (lf 103916399648923) (lf 103916399648923)) (node (lf 122610110881943) (lf 1022399588717477908) (lf 122610110881943) (lf 122610110881943)) (node (lf 2072701) (lf 1153040261392826382) (lf 2072701) (lf 2072701))) (node (node (lf 12013854883) (lf 139646432968709) (lf 12013854883) (lf 12013854883)) (node (lf 4362592313) (lf 1035945568885194804) (lf 4362592313) (lf 4362592313)) (node (lf 140202699579599) (lf 1022438072832983078) (lf 140202699579599) (lf 140202699579599)) (node (lf 3227943) (lf 7010456384819777716246) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1187973) (lf 3457381) (lf 7674593222366639472676) (lf 1187973)) (node (lf 130304812884133) (lf 138547391594608) (lf 130304812884133) (lf 130304812884133)) (node (lf 51132727140365) (lf 1135033558256894016) (lf 51132727140365) (lf 51132727140365)) (node (lf 909387) (lf 855765297221763084) (lf 909387) (lf 909387))) (node (node (lf 12013723795) (lf 86870478815262) (lf 8191246178216592326704) (lf 12013723795)) (node (lf 1466515) (lf 9371981904228622581790) (lf 1466515) (lf 1466515)) (node (lf 101553901283135817486237712) (lf 138546787516512) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 13577312604388730732592) (lf 7674512145478718750734) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 761869) (lf 125351036878855) (lf 1153035867104346182) (lf 761869)) (node (lf 68723570860085) (lf 7600977388355065577518) (lf 68723570860085) (lf 68723570860085)) (node (lf 12691900403601495359512) (lf 140752723279892) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1720444884563640414) (lf 7674539170375017906196) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10846892702916925472774) (lf 113256140750853) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 11953832472922519257092) (lf 1144050653250650164) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 6510288977) (lf 1022420481854636088) (lf 6510288977) (lf 6510288977)) (node (lf 3309873) (lf 8117414151631694954518) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 548875) (lf 3473729) (lf 7674593216869081333786) (lf 548875)) (node (lf 89464347826477860678582308) (lf 117656670568534) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 127008023109831) (lf 1035930175722487866) (lf 127008023109831) (lf 127008023109831)) (node (lf 1044961022799544484) (lf 140754334236734) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 3020038157) (lf 3539313) (lf 7674728330355460833316) (lf 3020038157)) (node (lf 105015240155307) (lf 9371729702649489375262) (lf 105015240155307) (lf 105015240155307)) (node (lf 44535523139599) (lf 9298185946023162839116) (lf 44535523139599) (lf 44535523139599)) (node (lf 9224444023323630321834) (lf 936838887815544844) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 7895918115861830975622) (lf 1144001175697211422) (lf 1153035866164822072) (lf 7895918115861830975622)) (node (lf 12416508055) (lf 918828887084367916) (lf 12416508055) (lf 12416508055)) (node (lf 14564352197) (lf 96763667415052) (lf 14564352197) (lf 14564352197)) (node (lf 8121131109) (lf 7674584203072756809742) (lf 8121131109) (lf 8121131109))) (node (node (lf 122606218076311) (lf 102263507779642) (lf 1153043565162250332) (lf 122606218076311)) (node (lf 16912982188) (lf 9371981913024715604014) (lf 16912982188) (lf 16912982188)) (node (lf 8389369933) (lf 1022435873004388378) (lf 8389369933) (lf 8389369933)) (node (lf 3293443) (lf 7674674278363839266836) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597603) (lf 3490125) (lf 1153022670011826202) (lf 1597603)) (node (lf 3959775267) (lf 9060614240) (lf 3959775267) (lf 3959775267)) (node (lf 7047159881) (lf 963883575726948416) (lf 7047159881) (lf 7047159881)) (node (lf 66527500755045) (lf 1022438075651555408) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7600770206283894702214) (lf 3416479) (lf 7674728331454972461094) (lf 7600770206283894702214)) (node (lf 1450033) (lf 1026907583170478110) (lf 1450033) (lf 1450033)) (node (lf 122609573945487) (lf 9150611994532729618510) (lf 122609573945487) (lf 122609573945487)) (node (lf 16980484269) (lf 936849882931986444) (lf 16980484269) (lf 16980484269))) (node (node (lf 14563877013) (lf 837765197128482862) (lf 8191327249606954909756) (lf 14563877013)) (node (lf 16711622809) (lf 8486466138791496826924) (lf 16711622809) (lf 16711622809)) (node (lf 48934106587207) (lf 1022398488803180558) (lf 48934106587207) (lf 48934106587207)) (node (lf 141303956185305) (lf 7674701296663068655630) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 6509813785) (lf 125351036977157) (lf 6509813785) (lf 6509813785)) (node (lf 105015911243935) (lf 136347495432244) (lf 105015911243935) (lf 105015911243935)) (node (lf 69825498701903) (lf 936838889090973732) (lf 69825498701903) (lf 69825498701903)) (node (lf 3326223) (lf 1153030366190682132) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1237127) (lf 3473755) (lf 8191291202118238208026) (lf 1237127)) (node (lf 33538124849165) (lf 1117018059967332359) (lf 33538124849165) (lf 33538124849165)) (node (lf 614411) (lf 126450683084864) (lf 614411) (lf 614411)) (node (lf 136904835899593) (lf 140752723886174) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 14026940559) (lf 136348368306183) (lf 1153024870511509552) (lf 14026940559)) (node (lf 797232803100295312) (lf 9371909846634584522782) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 53331750412365) (lf 9371981935014948159574) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040911023) (lf 936857579513495564) (lf 16040911023) (lf 16040911023))) (node (node (lf 837756402512576650) (lf 1116988374160179246) (lf 8560181070686570725444) (lf 837756402512576650)) (node (lf 9224227824150620029098) (lf 837765192497971246) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 118211661586583) (lf 1022413882368851988) (lf 118211661586583) (lf 118211661586583)) (node (lf 1711436585126035516) (lf 1153043559927758862) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 55528894341157) (lf 927853682350473292) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362575921) (lf 125351037239348) (lf 4362575921) (lf 4362575921)) (node (lf 139652943757518) (lf 1022420481317765168) (lf 139652943757518) (lf 139652943757518)) (node (lf 3375405) (lf 8559982887014198624278) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1253521) (lf 3408231) (lf 7231916400593078714404) (lf 1253521)) (node (lf 1062952877965025450) (lf 1135043454599921784) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 100344827939109294114947084) (lf 139646433361984) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 614443) (lf 999880487445102604) (lf 614443) (lf 614443))) (node (node (lf 7748434236364146507923) (lf 927828393717252126) (lf 8560226095687728234544) (lf 7748434236364146507923)) (node (lf 29140480991253) (lf 9372080983420424912926) (lf 29140480991253) (lf 29140480991253)) (node (lf 114912791199944) (lf 1144052852273938528) (lf 114912791199944) (lf 114912791199944)) (node (lf 958515) (lf 6124994650483552600078) (lf 958515) (lf 958515))) (node (node (lf 10478164998019837231116) (lf 136347495333895) (lf 1153042464174211142) (lf 10478164998019837231116)) (node (lf 35738221977645) (lf 927837187193028654) (lf 35738221977645) (lf 35738221977645)) (node (lf 16711885015) (lf 1022425977131155478) (lf 16711885015) (lf 16711885015)) (node (lf 14093884494345342271550) (lf 1153006176934510612) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 11745419427) (lf 1026933973664432206) (lf 11745419427) (lf 11745419427)) (node (lf 15369543875) (lf 102261024358458) (lf 15369543875) (lf 15369543875)) (node (lf 843875) (lf 1022438074040942648) (lf 843875) (lf 843875)) (node (lf 3473717) (lf 8191210135125922136086) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1138821) (lf 3227973) (lf 7010555466210603302938) (lf 1138821)) (node (lf 15637749927) (lf 1144031962157006934) (lf 15637749927) (lf 15637749927)) (node (lf 8486466157489772093574) (lf 1144016568389992506) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 108203214782563847118798918) (lf 1022438074846249028) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 43433863667727) (lf 3473779) (lf 1153035864822644772) (lf 43433863667727)) (node (lf 131403519221927) (lf 1035914782559338526) (lf 131403519221927) (lf 131403519221927)) (node (lf 43435743043599) (lf 963883576398102606) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584194637) (lf 936839987327189004) (lf 7584194637) (lf 7584194637))) (node (node (lf 3825410071) (lf 94566925991980) (lf 8560280143281303289912) (lf 3825410071)) (node (lf 12819161239) (lf 1026915279751872556) (lf 12819161239) (lf 12819161239)) (node (lf 14161584277) (lf 138001326243852) (lf 14161584277) (lf 14161584277)) (node (lf 7852564533) (lf 1153012773601722382) (lf 7852564533) (lf 7852564533))) (node (node (lf 105014031999119) (lf 112159112134720) (lf 105014031999119) (lf 105014031999119)) (node (lf 69823350956091) (lf 102258876825652) (lf 69823350956091) (lf 69823350956091)) (node (lf 6510321741) (lf 1022439171539320858) (lf 6510321741) (lf 6510321741)) (node (lf 3547567) (lf 7674692292762348781588) (lf 3547567) (lf 3547567)))) (node (node (node (lf 172037) (lf 3457359) (lf 7969840201240773361690) (lf 172037)) (node (lf 12550774955) (lf 136348502524000) (lf 12550774955) (lf 12550774955)) (node (lf 15638012103) (lf 113257214492736) (lf 15638012103) (lf 15638012103)) (node (lf 62129454243913) (lf 140751447810128) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1187857) (lf 3539325) (lf 1153040263003439142) (lf 1187857)) (node (lf 62126769446959) (lf 1134993975837982750) (lf 62126769446959) (lf 62126769446959)) (node (lf 122609439694991) (lf 9371981930616901648462) (lf 122609439694991) (lf 122609439694991)) (node (lf 7584211047) (lf 936852081955274764) (lf 7584211047) (lf 7584211047))) (node (node (lf 253979) (lf 918829990421299246) (lf 1153042463503122492) (lf 253979)) (node (lf 11584834534455804051482) (lf 1035922479141093420) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 48934106488855) (lf 936826794463068174) (lf 48934106488855) (lf 48934106488855)) (node (lf 140754200363224) (lf 7305793436785970806798) (lf 140754200363224) (lf 140754200363224))) (node (node (lf 532497) (lf 7516717061) (lf 532497) (lf 532497)) (node (lf 17114325167) (lf 112156629106740) (lf 17114325167) (lf 17114325167)) (node (lf 8523604055) (lf 1022439172210409508) (lf 8523604055) (lf 8523604055)) (node (lf 3293463) (lf 1153035863748902932) (lf 3293463) (lf 3293463)))) (node (node (node (lf 335879) (lf 3375457) (lf 8191327230915257237530) (lf 335879)) (node (lf 90673421238057828838834188) (lf 1144039658604183652) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13893198019) (lf 139646433230912) (lf 13893198019) (lf 13893198019)) (node (lf 1049465172316979368) (lf 792711602964119564) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1543675923) (lf 783713205641134110) (lf 8560145030894435418160) (lf 1543675923)) (node (lf 97318457376912) (lf 1116979577060327454) (lf 97318457376912) (lf 97318457376912)) (node (lf 62128917192783) (lf 1117018059967332448) (lf 62128917192783) (lf 62128917192783)) (node (lf 1144045712428351662) (lf 140751447654412) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 761883) (lf 4295393285) (lf 1153035866970128452) (lf 761883)) (node (lf 9224227823600260169882) (lf 918829986595995694) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 972895731106496662) (lf 1022424877485293588) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 141304224522429) (lf 6936651393026784149524) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 125905692598437) (lf 1026932874152804428) (lf 125905692598437) (lf 125905692598437)) (node (lf 5033746499) (lf 138546787385396) (lf 5033746499) (lf 5033746499)) (node (lf 53332690051161) (lf 936845486160740400) (lf 53332690051161) (lf 53332690051161)) (node (lf 3506477) (lf 1153012774138593302) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1646745) (lf 3342697) (lf 8560081973902582349860) (lf 1646745)) (node (lf 26941189349415) (lf 774706001621647390) (lf 26941189349415) (lf 26941189349415)) (node (lf 121510062301387) (lf 927853679867445324) (lf 121510062301387) (lf 121510062301387)) (node (lf 2056429) (lf 140747554865164) (lf 2056429) (lf 2056429))) (node (node (lf 10268876947) (lf 86870344859678) (lf 1153040263674527792) (lf 10268876947)) (node (lf 33538661720085) (lf 9150368781461153497132) (lf 33538661720085) (lf 33538661720085)) (node (lf 114912791167120) (lf 9298276031209849946212) (lf 114912791167120) (lf 114912791167120)) (node (lf 811091) (lf 8117243010447808053262) (lf 811091) (lf 811091))) (node (node (lf 4228112411) (lf 102263507386426) (lf 8191327260602071187536) (lf 4228112411)) (node (lf 68723839311917) (lf 963865984212058158) (lf 68723839311917) (lf 68723839311917)) (node (lf 16711885001) (lf 1022439171270885398) (lf 16711885001) (lf 16711885001)) (node (lf 140203773386943) (lf 8560027921910960783380) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 8486285992611741450374) (lf 113258758275150) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8412634141899923931268) (lf 1116994970222854202) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1859747) (lf 1022424880169648188) (lf 1859747) (lf 1859747)) (node (lf 3326265) (lf 8117504223624242528278) (lf 3326265) (lf 3326265))))) (node (node (node (node (lf 1138823) (lf 3211591) (lf 8560081968405024210970) (lf 1138823)) (node (lf 12416589993) (lf 125353386082400) (lf 12416589993) (lf 12416589993)) (node (lf 5436416071) (lf 963882476215304256) (lf 5436416071) (lf 5436416071)) (node (lf 128108608413863) (lf 140754334285892) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 87420906365067) (lf 3408249) (lf 1153043561404153892) (lf 87420906365067)) (node (lf 96218744414351) (lf 7600896314765679738910) (lf 96218744414351) (lf 96218744414351)) (node (lf 100949364644900102929465358) (lf 9371909873022863589454) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7315693613) (lf 882802288551657484) (lf 7315693613) (lf 7315693613))) (node (node (lf 5972893717) (lf 94566926254124) (lf 1153025970828460092) (lf 5972893717)) (node (lf 104465954029718) (lf 1135001672419377196) (lf 104465954029718) (lf 104465954029718)) (node (lf 14832672917) (lf 124808529051660) (lf 14832672917) (lf 14832672917)) (node (lf 8523800679) (lf 8560081961807954444302) (lf 8523800679) (lf 8523800679))) (node (node (lf 855771350710796430) (lf 117653516058629) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 34638576082975) (lf 1135009369000722484) (lf 34638576082975) (lf 34638576082975)) (node (lf 16913244364) (lf 140754333941786) (lf 16913244364) (lf 16913244364)) (node (lf 3227913) (lf 1153024868632461332) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1351813) (lf 3473751) (lf 8117423161029972967450) (lf 1351813)) (node (lf 11745452171) (lf 139646903238752) (lf 11745452171) (lf 11745452171)) (node (lf 14564335817) (lf 117654187327552) (lf 14564335817) (lf 14564335817)) (node (lf 62129454227529) (lf 1022439175700070488) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 5435957263) (lf 3441023) (lf 7674674293757002055728) (lf 5435957263)) (node (lf 62125695672337) (lf 927828391100006430) (lf 62125695672337) (lf 62125695672337)) (node (lf 131406606491791) (lf 1035945568885276758) (lf 131406606491791) (lf 131406606491791)) (node (lf 8523735143) (lf 1044938474622779404) (lf 8523735143) (lf 8523735143))) (node (node (lf 3959676955) (lf 95666572099630) (lf 8560226103384309628990) (lf 3959676955)) (node (lf 105016045559987) (lf 1144008871808598060) (lf 105016045559987) (lf 105016045559987)) (node (lf 103367511432038389123694614) (lf 1130525561790906382) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1153058409375531192) (lf 1153030365788028942) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 2617548835) (lf 136348368306240) (lf 2617548835) (lf 2617548835)) (node (lf 35738356260921) (lf 113257214492724) (lf 35738356260921) (lf 35738356260921)) (node (lf 8523603999) (lf 1022424878693253158) (lf 8523603999) (lf 8523603999)) (node (lf 3277089) (lf 1153043560330412052) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1187975) (lf 3514795) (lf 1153042461221421082) (lf 1187975)) (node (lf 103915460059301) (lf 1117019160485757030) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535388921869) (lf 1135032458745249856) (lf 44535388921869) (lf 44535388921869)) (node (lf 909421) (lf 693635708220506124) (lf 909421) (lf 909421))) (node (node (lf 10403094675) (lf 837756401169678366) (lf 8560172052492199690288) (lf 10403094675)) (node (lf 3557187619) (lf 9150611968144450551838) (lf 3557187619) (lf 3557187619)) (node (lf 62127843418129) (lf 1117019159478976608) (lf 62127843418129) (lf 62127843418129)) (node (lf 13577312605488510992432) (lf 140752253059084) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 172045) (lf 113258623778868) (lf 1153043563551637572) (lf 172045)) (node (lf 4362575931) (lf 1035923578652459054) (lf 4362575931) (lf 4362575931)) (node (lf 66526963769431) (lf 1022435872601735188) (lf 66526963769431) (lf 66526963769431)) (node (lf 1153060609606779068) (lf 6493947549655459119124) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1026915284114751620) (lf 1135019265209892940) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14161600707) (lf 126451354222644) (lf 14161600707) (lf 14161600707)) (node (lf 6510338129) (lf 999895880944042032) (lf 6510338129) (lf 6510338129)) (node (lf 3522863) (lf 8191147084731138834454) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1006739467) (lf 3539307) (lf 8117396144929766834212) (lf 1006739467)) (node (lf 26941189316623) (lf 9371720695450234617886) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707854109071898132676) (lf 963882476886474828) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056431) (lf 936833390257324044) (lf 2056431) (lf 2056431))) (node (node (lf 84023517438318590189256710) (lf 1026907585519583262) (lf 7674692312553558081592) (lf 84023517438318590189256710)) (node (lf 93091568025198314593337364) (lf 94562295382060) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 680003) (lf 9372063008604333998182) (lf 680003) (lf 680003)) (node (lf 2056419) (lf 6789095451536813932558) (lf 2056419) (lf 2056419))) (node (node (lf 6375596055) (lf 927843786745823290) (lf 1153042464845299792) (lf 6375596055)) (node (lf 8389107765) (lf 1026916379263762478) (lf 8389107765) (lf 8389107765)) (node (lf 1558297154291384346) (lf 1022418280818081818) (lf 1558297154291384346) (lf 1558297154291384346)) (node (lf 1148555359906676926) (lf 1153012774004375572) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 3825541159) (lf 1144027564110495822) (lf 3825541159) (lf 3825541159)) (node (lf 56630687948871) (lf 918836585008037946) (lf 56630687948871) (lf 56630687948871)) (node (lf 107598678076773038304280644) (lf 1044959920737026108) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3473723) (lf 8191345243114743496726) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 90119) (lf 3350935) (lf 1153049058022850582) (lf 90119)) (node (lf 3825606697) (lf 1026938371710943318) (lf 3825606697) (lf 3825606697)) (node (lf 118211393151171) (lf 963872581281824826) (lf 118211393151171) (lf 118211393151171)) (node (lf 1062977070778040516) (lf 936853182742134846) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 11476885643) (lf 3457393) (lf 1153024869706203172) (lf 11476885643)) (node (lf 91277957943850287122169894) (lf 783713203023888414) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1062970472298815684) (lf 1117004865827766348) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 2056395) (lf 140747823333388) (lf 2056395) (lf 2056395))) (node (node (lf 10671546515) (lf 1116979578067157022) (lf 7674728341350577111096) (lf 10671546515)) (node (lf 12416606359) (lf 837764095133827116) (lf 12416606359) (lf 12416606359)) (node (lf 14430134467) (lf 137999044263948) (lf 14430134467) (lf 14430134467)) (node (lf 1728691) (lf 8559982882616152113166) (lf 1728691) (lf 1728691))) (node (node (lf 52228882882575) (lf 102263641866298) (lf 1153042465382170712) (lf 52228882882575)) (node (lf 16912982202) (lf 1144009971320225838) (lf 16912982202) (lf 16912982202)) (node (lf 6510321741) (lf 1022425977399590938) (lf 6510321741) (lf 6510321741)) (node (lf 17249059068) (lf 8560081965106489327636) (lf 17249059068) (lf 17249059068)))) (node (node (node (lf 1597579) (lf 3391821) (lf 8117396139432208695322) (lf 1597579)) (node (lf 3154485291) (lf 7516979205) (lf 3154485291) (lf 3154485291)) (node (lf 7047028805) (lf 1117004865827602496) (lf 7047028805) (lf 7047028805)) (node (lf 1071983720075411622) (lf 1044959921408114758) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 113811198697611) (lf 3219847) (lf 1153018272770555942) (lf 113811198697611)) (node (lf 8781505959783715651726) (lf 927828389891932190) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 131405666967751) (lf 1135020364117311566) (lf 131405666967751) (lf 131405666967751)) (node (lf 15906676941) (lf 140749299908620) (lf 15906676941) (lf 15906676941))) (node (node (lf 12416393367) (lf 1135001673023848492) (lf 8560226102284798001212) (lf 12416393367)) (node (lf 11511308765289616048152) (lf 927836088755142700) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 120960776175764) (lf 127558583386124) (lf 120960776175764) (lf 120960776175764)) (node (lf 13872496543863466164312) (lf 8117414147233648443406) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 8191210140077751713934) (lf 8926265408) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819325103) (lf 125351036977204) (lf 12819325103) (lf 12819325103)) (node (lf 6510338079) (lf 1022421580024102948) (lf 6510338079) (lf 6510338079)) (node (lf 3162383) (lf 7674728321559367811092) (lf 3162383) (lf 3162383)))) (node (node (node (lf 319495) (lf 3359067) (lf 7674737332057157451802) (lf 319495)) (node (lf 33538393350181) (lf 125353251962980) (lf 33538393350181) (lf 33538393350181)) (node (lf 630859) (lf 1135024762163740736) (lf 630859) (lf 630859)) (node (lf 108807751456828358694338600) (lf 140752723869788) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 663569) (lf 8926265351) (lf 8117414165925346115632) (lf 663569)) (node (lf 91882494649641645356941328) (lf 9371873817837565493278) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 8781650092566125265038) (lf 8486529212276024311894) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7449731119) (lf 990899676335603724) (lf 7449731119) (lf 7449731119))) (node (node (lf 102265185853586) (lf 95666572230702) (lf 1153049060707205182) (lf 102265185853586)) (node (lf 103916399583387) (lf 1144008871808729132) (lf 103916399583387) (lf 103916399583387)) (node (lf 119311441649815) (lf 1022401787740766228) (lf 119311441649815) (lf 119311441649815)) (node (lf 1711436585663037532) (lf 8191345238716696985614) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 8338730055520019054755) (lf 139646903238720) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4362592305) (lf 117655261069364) (lf 4362592305) (lf 4362592305)) (node (lf 122609976598687) (lf 1044959919260631078) (lf 122609976598687) (lf 122609976598687)) (node (lf 3260711) (lf 7674539171474529533974) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1253509) (lf 3506533) (lf 1153012775078117412) (lf 1253509)) (node (lf 846773498580123812) (lf 138547525812336) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 51132458639373) (lf 1144040757645852736) (lf 51132458639373) (lf 51132458639373)) (node (lf 909355) (lf 882786895388639244) (lf 909355) (lf 909355))) (node (node (lf 14161207443) (lf 918821194328277022) (lf 1153030368069730352) (lf 14161207443)) (node (lf 12550824099) (lf 1134993975838375966) (lf 12550824099) (lf 12550824099)) (node (lf 101553901350691461298454544) (lf 139646433362016) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 974965) (lf 8117234003248553295886) (lf 974965) (lf 974965))) (node (node (lf 761917) (lf 126452763508788) (lf 8191327255104513048646) (lf 761917)) (node (lf 4094124077) (lf 918829987938271278) (lf 4094124077) (lf 4094124077)) (node (lf 103972048137830297584074776) (lf 1022401787874983958) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1720444884563640382) (lf 8117261028144852451348) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 88859811084653856798556166) (lf 113258623926350) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681079912863791333380) (lf 918836583665762362) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 12986944728738600517712) (lf 1022424879901212728) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3375413) (lf 8191201127926667378710) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 286739) (lf 3522881) (lf 1153012774407028762) (lf 286739)) (node (lf 11342766245) (lf 1117010364258517078) (lf 11342766245) (lf 11342766245)) (node (lf 7896134315035445444742) (lf 102262098362426) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1062975421309026468) (lf 1022425980218163268) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 5167751181) (lf 3359091) (lf 7674737337554715590692) (lf 5167751181)) (node (lf 97318524510351) (lf 86865713987614) (lf 97318524510351) (lf 97318524510351)) (node (lf 52232238784583) (lf 9150621000632472748108) (lf 52232238784583) (lf 52232238784583)) (node (lf 1941613) (lf 990882084149297164) (lf 1941613) (lf 1941613))) (node (node (lf 1253401) (lf 1144001175831429150) (lf 8191327247407931654200) (lf 1253401)) (node (lf 12819259559) (lf 927836086473326636) (lf 12819259559) (lf 12819259559)) (node (lf 14564352149) (lf 124806381305868) (lf 14564352149) (lf 14564352149)) (node (lf 8121131061) (lf 1153011674090078222) (lf 8121131061) (lf 8121131061))) (node (node (lf 105014032031887) (lf 1116994971095728186) (lf 1153049062720471132) (lf 105014032031887)) (node (lf 1564735) (lf 1135002771931398190) (lf 1564735) (lf 1564735)) (node (lf 761933) (lf 1130522264061280282) (lf 761933) (lf 761933)) (node (lf 3326211) (lf 8560117993903508357140) (lf 3326211) (lf 3326211)))) (node (node (node (lf 7158066364012550996100) (lf 3359055) (lf 7010609509406131847194) (lf 7158066364012550996100)) (node (lf 3959775243) (lf 136347495694341) (lf 3959775243) (lf 3959775243)) (node (lf 13490512069) (lf 113256140750912) (lf 13490512069) (lf 13490512069)) (node (lf 57731273498697) (lf 999913473130086480) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 7600842263877932630150) (lf 3441021) (lf 8191291208715307974694) (lf 7600842263877932630150)) (node (lf 35737416622125) (lf 1035914782559436830) (lf 35737416622125) (lf 35737416622125)) (node (lf 131405666967695) (lf 1035941171509903438) (lf 131405666967695) (lf 131405666967695)) (node (lf 15906480301) (lf 990893079265738764) (lf 15906480301) (lf 15906480301))) (node (node (lf 14564139161) (lf 95661806960645) (lf 1153040264479834172) (lf 14564139161)) (node (lf 136351858360472) (lf 963864885774172204) (lf 136351858360472) (lf 136351858360472)) (node (lf 52232775721031) (lf 1130488178395004942) (lf 52232775721031) (lf 52232775721031)) (node (lf 141303956185273) (lf 8117423154432903200782) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 6510092319) (lf 125353251864640) (lf 6510092319) (lf 6510092319)) (node (lf 140200551866543) (lf 138546787123252) (lf 140200551866543) (lf 140200551866543)) (node (lf 53332689936415) (lf 1022431475628900388) (lf 53332689936415) (lf 53332689936415)) (node (lf 3162391) (lf 8117504222524730900500) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1368199) (lf 3490139) (lf 8560226083593100328986) (lf 1368199)) (node (lf 90671650296583557193433100) (lf 1117018060974129252) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 13893214411) (lf 7516979264) (lf 13893214411) (lf 13893214411)) (node (lf 136904835899561) (lf 140754334498910) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 14027202705) (lf 138547391594503) (lf 7674701315354766327856) (lf 14027202705)) (node (lf 97318457409704) (lf 1026907583170740254) (lf 97318457409704) (lf 97318457409704)) (node (lf 62127843434573) (lf 1135024762163953750) (lf 62127843434573) (lf 62127843434573)) (node (lf 17114718415) (lf 140750776483852) (lf 17114718415) (lf 17114718415))) (node (node (lf 221205) (lf 1135002772535476270) (lf 1153030369411907652) (lf 221205)) (node (lf 9224227824150620029082) (lf 837765194645454894) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 122609976533143) (lf 1022418280415428628) (lf 122609976533143) (lf 122609976533143)) (node (lf 14020088509751603462204) (lf 1153049057485979662) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 88253503491431971867082756) (lf 963882479369502796) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4362543153) (lf 126450683084852) (lf 4362543153) (lf 4362543153)) (node (lf 122609909481630) (lf 855780692867924016) (lf 122609909481630) (lf 122609909481630)) (node (lf 3391789) (lf 1153006177068728342) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1384593) (lf 3424615) (lf 7674638258362913259556) (lf 1384593)) (node (lf 1062952877763674276) (lf 1144050653720461432) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100344827939107644646129676) (lf 1135043453861691456) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13355938164704931299370) (lf 1044916484389896204) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 1220629) (lf 963857190602063902) (lf 1153035865627951152) (lf 1220629)) (node (lf 33538930286629) (lf 7527055302971760164908) (lf 33538930286629) (lf 33538930286629)) (node (lf 941365585509941392) (lf 9150621013826612281444) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 974947) (lf 6493929531958414721038) (lf 974947) (lf 974947))) (node (node (lf 1302559) (lf 138547391594548) (lf 1153043563685855302) (lf 1302559)) (node (lf 4362575925) (lf 8486430111093989425198) (lf 4362575925) (lf 4362575925)) (node (lf 14564384921) (lf 1022431474689376278) (lf 14564384921) (lf 14564384921)) (node (lf 141304358887647) (lf 6789140490831622602772) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 127005338427555) (lf 1035941172919189582) (lf 127005338427555) (lf 127005338427555)) (node (lf 125907840344261) (lf 1026922976333267002) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876195) (lf 1044959920468590648) (lf 1876195) (lf 1876195)) (node (lf 3522869) (lf 1153025968278323222) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1204357) (lf 3260741) (lf 7674638252865355120666) (lf 1204357)) (node (lf 11879653541) (lf 125351037239301) (lf 11879653541) (lf 11879653541)) (node (lf 8486466157489704943750) (lf 1135009369001164858) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108203214782563847118798886) (lf 1022439174357893188) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 81604190059559036492267526) (lf 3506547) (lf 8191327236412815376420) (lf 81604190059559036492267526)) (node (lf 105015240155279) (lf 86868935213086) (lf 105015240155279) (lf 105015240155279)) (node (lf 52232104501263) (lf 8486466157483194499150) (lf 52232104501263) (lf 52232104501263)) (node (lf 7584194605) (lf 828759092217905164) (lf 7584194605) (lf 7584194605))) (node (node (lf 5972893719) (lf 918828890909671468) (lf 1153043562746331192) (lf 5972893719)) (node (lf 104465954128038) (lf 1035922479140831276) (lf 104465954128038) (lf 104465954128038)) (node (lf 14832836805) (lf 124807320944652) (lf 14832836805) (lf 14832836805)) (node (lf 8523817079) (lf 7010555459613533536270) (lf 8523817079) (lf 8523817079))) (node (node (lf 122606218043535) (lf 113254932676613) (lf 122606218043535) (lf 122606218043535)) (node (lf 35738356146207) (lf 102261024309300) (lf 35738356146207) (lf 35738356146207)) (node (lf 8389402717) (lf 1130525562596212762) (lf 8389402717) (lf 8389402717)) (node (lf 3383707) (lf 8117414150532183326740) (lf 3383707) (lf 3383707)))) (node (node (node (lf 303109) (lf 3244369) (lf 8117414153830718210074) (lf 303109)) (node (lf 11611234443) (lf 138547391594592) (lf 11611234443) (lf 11611234443)) (node (lf 14027399365) (lf 1117005965339246656) (lf 14027399365) (lf 14027399365)) (node (lf 62129454243881) (lf 140752723771472) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1140973581) (lf 3359103) (lf 8560280133385698639910) (lf 1140973581)) (node (lf 35737416605737) (lf 1144001175226941470) (lf 35737416605737) (lf 35737416605737)) (node (lf 131406606491847) (lf 1135020364117442638) (lf 131406606491847) (lf 131406606491847)) (node (lf 8523751535) (lf 972880879511109644) (lf 8523751535) (lf 8523751535))) (node (node (lf 221203) (lf 927837189676056622) (lf 1153043563014766652) (lf 221203)) (node (lf 11584834534455803985946) (lf 94565516967980) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 52232641372183) (lf 1022431474152505358) (lf 52232641372183) (lf 52232641372183)) (node (lf 140754200363192) (lf 7674728318260832927758) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 794641) (lf 8926396480) (lf 794641) (lf 794641)) (node (lf 17114325151) (lf 112157702848564) (lf 17114325151) (lf 17114325151)) (node (lf 6376054815) (lf 1044959919126413348) (lf 6376054815) (lf 6376054815)) (node (lf 3326231) (lf 8191345242015231868948) (lf 3326231) (lf 3326231)))) (node (node (node (lf 598023) (lf 3408225) (lf 1153040262198132762) (lf 598023)) (node (lf 90673421238059478307602444) (lf 1144039658738401380) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13893197963) (lf 1035953265466703936) (lf 13893197963) (lf 13893197963)) (node (lf 9150634525732254580904) (lf 936826793187459084) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1812127763) (lf 86870344499230) (lf 1153025970023153712) (lf 1812127763)) (node (lf 97318323159184) (lf 1134993975838244894) (lf 97318323159184) (lf 97318323159184)) (node (lf 62127843434513) (lf 1135032458745249888) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129722695761) (lf 999917870841004044) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1812111373) (lf 8926003252) (lf 8191327254005001420868) (lf 1812111373)) (node (lf 1548349) (lf 927837185984954414) (lf 1548349) (lf 1548349)) (node (lf 999917878962077846) (lf 1022425976996937748) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 139104127525053) (lf 7674521155976508391444) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 774711505958748292) (lf 1035940073407561804) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 13356277955) (lf 139646433230900) (lf 13356277955) (lf 13356277955)) (node (lf 6510338141) (lf 1022431476434206768) (lf 6510338141) (lf 6510338141)) (node (lf 3522861) (lf 6936768487716607623190) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1646761) (lf 3359083) (lf 1153018272636338212) (lf 1646761)) (node (lf 34637904994347) (lf 7895981169550786134046) (lf 34637904994347) (lf 34637904994347)) (node (lf 121510062301381) (lf 8412643151291691417676) (lf 121510062301381) (lf 121510062301381)) (node (lf 1941707) (lf 792718200033984524) (lf 1941707) (lf 1941707))) (node (node (lf 83572884127876) (lf 86867861291015) (lf 8191345257408394657840) (lf 83572884127876)) (node (lf 64324987297813) (lf 9297942734051098345516) (lf 64324987297813) (lf 64324987297813)) (node (lf 114912656949392) (lf 9372063007504822370404) (lf 114912656949392) (lf 114912656949392)) (node (lf 811059) (lf 8191029986742780477454) (lf 811059) (lf 811059))) (node (node (lf 6375596059) (lf 102258876825607) (lf 1153040265822011472) (lf 6375596059)) (node (lf 8389140541) (lf 8486466139891008454702) (lf 8389140541) (lf 8389140541)) (node (lf 16711884953) (lf 140752723296278) (lf 16711884953) (lf 16711884953)) (node (lf 1153061709118554334) (lf 1153011674492731412) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 1384489) (lf 1117005966212005966) (lf 1384489) (lf 1384489)) (node (lf 1630279) (lf 1135009369000771642) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 1022431477239513148) (lf 1876069) (lf 1876069)) (node (lf 3359035) (lf 8191291199919214952470) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204359) (lf 3227975) (lf 1153018271965249562) (lf 1204359)) (node (lf 15637815465) (lf 126450683084805) (lf 15637815465) (lf 15637815465)) (node (lf 5973286983) (lf 112156629106752) (lf 5973286983) (lf 5973286983)) (node (lf 131407143297191) (lf 1022431477910601798) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 113809185431691) (lf 3424633) (lf 1153049058962374692) (lf 113809185431691)) (node (lf 131403384938639) (lf 837756398552432670) (lf 131403384938639) (lf 131403384938639)) (node (lf 100949364644899552838074382) (lf 1026933971449806926) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8389501005) (lf 936845484885409804) (lf 8389501005) (lf 8389501005))) (node (node (lf 466969) (lf 94567060471852) (lf 7674728343549600366652) (lf 466969)) (node (lf 104465551376534) (lf 1144008871808335916) (lf 104465551376534) (lf 104465551376534)) (node (lf 120960776290500) (lf 124809065988108) (lf 120960776290500) (lf 120960776290500)) (node (lf 8523800663) (lf 1153018271159943182) (lf 8523800663) (lf 8523800663))) (node (node (lf 999886538786652302) (lf 117656670355520) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 69823216705583) (lf 112155286831156) (lf 69823216705583) (lf 69823216705583)) (node (lf 1826911) (lf 1022408385884373028) (lf 1826911) (lf 1826911)) (node (lf 3260681) (lf 7674701299961603538964) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1613957) (lf 3178841) (lf 8191210137324945391642) (lf 1613957)) (node (lf 12550758563) (lf 139646433230855) (lf 12550758563) (lf 12550758563)) (node (lf 15638077641) (lf 1026938369496236096) (lf 15638077641) (lf 15638077641)) (node (lf 62129454227497) (lf 1044959922616074328) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 139277) (lf 3473791) (lf 8191183127821809025072) (lf 139277)) (node (lf 62126769446953) (lf 8486430102297896402974) (lf 62126769446953) (lf 62126769446953)) (node (lf 8781650092566125297862) (lf 117655261151318) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7449927759) (lf 140750105313292) (lf 7449927759) (lf 7449927759))) (node (node (lf 102815008776339) (lf 1026916381478387758) (lf 8191345265104976052286) (lf 102815008776339)) (node (lf 105016045559979) (lf 9371972904725949218860) (lf 105016045559979) (lf 105016045559979)) (node (lf 122610110882003) (lf 1044959917650018318) (lf 122610110882003) (lf 122610110882003)) (node (lf 2072827) (lf 8117504219226196017166) (lf 2072827) (lf 2072827))) (node (node (lf 11208532131) (lf 138546787123205) (lf 11208532131) (lf 11208532131)) (node (lf 35738356260913) (lf 1135020364117164084) (lf 35738356260913) (lf 35738356260913)) (node (lf 69825364418639) (lf 1022425978204897318) (lf 69825364418639) (lf 69825364418639)) (node (lf 3178789) (lf 1153049057888632852) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1253511) (lf 3375461) (lf 8560289133987883630618) (lf 1253511)) (node (lf 103915728511141) (lf 1135033558861054054) (lf 103915728511141) (lf 103915728511141)) (node (lf 42336231399437) (lf 1144039658134208576) (lf 42336231399437) (lf 42336231399437)) (node (lf 893027) (lf 792714901499052044) (lf 893027) (lf 893027))) (node (node (lf 12013707411) (lf 86865713807365) (lf 1153029268558086192) (lf 12013707411)) (node (lf 3557187603) (lf 9298185920734395400222) (lf 3557187603) (lf 3557187603)) (node (lf 62128917192777) (lf 1135033558256894048) (lf 62128917192777) (lf 62128917192777)) (node (lf 111225344864161882050265136) (lf 140752387293196) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 499733) (lf 117656670355508) (lf 1153049061109858372) (lf 499733)) (node (lf 68723839311931) (lf 95665028333614) (lf 68723839311931) (lf 68723839311931)) (node (lf 12691900407449987498056) (lf 1022438071625023508) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 1139548160517701820) (lf 6789095454835348815892) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1026915284316102788) (lf 1144026464464650316) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 14161633475) (lf 1135033558256894004) (lf 14161633475) (lf 14161633475)) (node (lf 53332555800657) (lf 1044959919931719728) (lf 53332555800657) (lf 53332555800657)) (node (lf 3211569) (lf 1153018271696814102) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1812062219) (lf 3285391) (lf 8560118002699601379364) (lf 1812062219)) (node (lf 34637904994319) (lf 6862972508620426952734) (lf 34637904994319) (lf 34637904994319)) (node (lf 990906280989769924) (lf 9150548943038434689100) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1958091) (lf 972862187813158924) (lf 1958091) (lf 1958091))) (node (node (lf 10256777027746147745798) (lf 1035914784774340638) (lf 1153024871048380472) (lf 10256777027746147745798)) (node (lf 93091568025196665124454420) (lf 94564442865708) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 679955) (lf 124804099325964) (lf 679955) (lf 679955)) (node (lf 2056403) (lf 7010456380421731205134) (lf 2056403) (lf 2056403))) (node (node (lf 4228112399) (lf 963872583764852794) (lf 8560289163674697580624) (lf 4228112399)) (node (lf 8389107757) (lf 1035923578652721198) (lf 8389107757) (lf 8389107757)) (node (lf 1558297154291318810) (lf 1022420479841370138) (lf 1558297154291318810) (lf 1558297154291318810)) (node (lf 141304359002361) (lf 6936768486617095995412) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 7046766631) (lf 117654187327493) (lf 7046766631) (lf 7046766631)) (node (lf 98530627489893313900199942) (lf 918836586081779770) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 107598678076773038304280612) (lf 140750105632828) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3506491) (lf 8560280124589605617686) (lf 3506491) (lf 3506491)))))))
set_option maxRecDepth 524288 in
private def p38687 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf42984c12f00f14c1e2b68552909f1c7c2da84fb0afa213c42e87ff11820cdc0a4c6670ed9051e0a48023028d48ae362871f2455326e2dc8c9aa60b0cdc97d8582a6070c7c18b80e3024e0432980c3dd07ae147a97fc6a106ea1d3297ec2e905ce49b2940c7410da24a0297dc8011022214297cc7410d921de28ebc39523ae0cd241dc8a1107542768ae85f92139468635b85b50e3e468297bc0cf00f1479e09d858f23cd4bd64088800a5e719d4338877690e3222443852f1855e0a22977c2d90e1122de45b87f725db1d9c975c6f306654ba68ed88a8a5cf1b7415682a2a5cb19d433883b70ef94b761c9813d25ba0cd48f2c66d23c94b8e27d85a10af54b8609e85a70afd4b7e03b82d6a5bb0e4c8cf52db915a215a417c8a9117220ba919c5ed24654b6638e86bd0ec94b5e06580aca5ab0ff430a526190b64982969c62b0db947662ca86a3011e4762968c15502c23d8a967c21d065d4b3621d8078a5971e7c02d52c9843619623f9c8530fe54b1e27d853a8f2f1e5c3e652c5a57a1d92961c6b70ec921ee43d866e8f231e4445552c1899e1b8295fc2e124794af62c888b711761e5c3c888a91092489e91392bb8cc21d32926c4470d3e493295cc79711521d2295bc23b0d194ad605484c4a5670fcc23e52a990b64aa4930528fa51e20ea958c23524594abe2808552a55b1c1c29052ab8e860ebc368877ca553211c3b287970dce22a43a352a79172211a930c57f0afa199493052a5881a465a951c6c30ed547363a191cc90b722dc45d87970f2222a442492a28f271e4c42d51b18e8646c2951c57f0afa1984950c6eb0e8d4a7e0718144a53b09040a0925d8752497294dc59d231948b63a182e124594a663a182e107520d3a8d1c39923454a5e35092830ec94a562818505005d0b4e3a183b10ef90b3e169806f059d4a4e3a183ab0ef94a46085831ea51f228445e528d88ae1154017528ba4764a2638e86bd0ecd18662f68618a50f17c4365840d0c4d4a1622791fea50748ec3a65281875e1de293fc3b50ef149f62f885f503e946868d0876490ef1e5c43b866ea4f719bc45488b910ed49e6416885d0fa949de3c9884ea4eb16e4939874711521e5c42388b7239149ce2dc84490d861b9c375876524e313cc2bd526f915a2122936c45308a200ba279c4f3109149ae015814487bf02241ef80eb005d49a61c086ad04d1499e14882d4a4cb18ac30b5263a46e22f2930c6f10ec9497e2f985f5005d49763a182e106a9496e38f85bf0ec920ae444882aa4b31a5c2678445011e11b292bc6dd24ab22ac4568882a4a7466444052518a0215528ffc6af23fd493e223924d91761e4442488b70f2e22a42c687470dd615ea925c6b70ecd492615d86e0a48f1a9c34652458bde1a943044ec59f4a05747625243815208ec1d682a6a48308ec153523f8bde1aa48ff523d82160c6291dd219116d48e62d983fd21c91f7638385588f2b1e543ee5237914221ba91ac22705620a1a43cc8790cdd48ce1fe8618907b21c4444883ca463132c370522f8cde2134444887aa45b0ea41a6522b84560e7c09d91d3a3a61db2914c13b23a9489e2c8857b244b1bac3a552238cc619b43708279093948862bd846d243f211c45c8824a43b04bc197521b908e486645c88a88fb722243ed52178fb6222445f52158652016c3f8879f90fe1e7a909c2e50e12039c18c521187ae1042070c03d041e06fc0ed40df81c2037c384520f80760b9407b520d807604ac03c520b8be2187c3465209837e075a903c1bf03b1481625084eea40717bc2f983f4a4031a9c32a5195a32a480420a8413094a0f5c23e5201885e10c423e5195896246528ffc743046a1a328fec12f088247e28fdc6cb089e1a328fcc04f042601e28fbc0dd01ed47d606e812b01ed15262a48708a3e710c425284f4a3e303ac0a251ef8be247b63a087088f83229c3e04007801a001c000805b07fe1e6440dc8a5103547ae8f4857f066a211c376879711521d3a8f4c7f70ffe1e5c3c988a9109e15f42bf86eb0cc21d3a8f3c33923cb1be42c051e38e7e1a943ad51e1887e01e232fc65f0e9e22a43cb87f7111e0ccc33586fa8cbf197c33186fb0666224c45087faa3bf1b4c26451dd8ae215428edc8b90fed470e8e185e689e71e4445d44ed89da01c427941a78216069a8ecc4cd088a11b28ebc6f30ecd46d635191b4a3ab0e7c362822b0ed6474e8dd8336a35f17ac38a869d235d47460dc8c60a39f140408585528c0f17bc30351cd86a219e43af51cb8f6222643d451c98d8611243b286f10af5203e3ca880ea38f04f419d51c585c21c228e1d19910a947062f783f30c1d46fe38986a106f61d228dec74305c20d328dbc7550f0d1fe68db8797115246b43fc879111761da43b586e70cba1d228d6c3350dda46b28ddc8bb237322b43fc51b78fee22dc19a86f30ed146d60478254a3670b6c19951b185c208ec1a651af839a180a8d6c3370cc61d228d5c43b0cb146a642388490f2e1e4445488bb0e8e469e32e8764a34b04f4115857d0df20cea8d1c76911761e4442484470d46468c37a857aa3471b141138767234319bc45d8879915a21e28cfc13d066d467615786c507320f443b3919b9012466645c88b6a32f17c436681f30c4d46561ed8416a32716a422283fd0931194e036807305ad194632880770ca5) (ReplayFast.packedGroup 6 0x479e02593aca39317bc9c7519585ca4dda41ec5ed1079464e22391e691734c9498148ad807a4822453c72125a92296349924e914301448ca489f8b72472244cc6bf2325225e23a9204912b17b49cf488f86ea4cba444c74124fd221e0b0938090ff057c9ad487d808a4cb243dc5ed267d21ae027933a90c31aec91a45fd8bd617f230ac5ed0c29074601b81d087cf00e41f343e580720f92048c033012103fe02280fe81fb011407e4101808a040207dc04501f5025e02180968137010c04d4099808602620f3c04703cd079602381e48803012420043ff80920ffa201c0490805185e2f686168f9f22b43e74827915a209a42ec8ad10c11e8645c87a0904322e4435481790fe205a3e3c87f0f8d1f8e43f87e28f5721fc3d5481f90fe208240ac89910291f1644c87c48f6322643d848119132207a3f7c8110fdd1f5e40887d68f7720443dd482d90ba20b23dcc85d0f7121d6444887a841b222410648639112221a429c8a1113d1fae45087ea903322844314807900e2062422c80710e920e640388449047201c41c4813900e208a3f2c8530fc91f2642987c88f97229c40947c3914a1f0a37dc8970df51e8e44a86fa8f43223c37d466f90fa19ba106c7cb0419016e3d1805a8f371e8402d47998f36016a3c7c79900b5004e3c780128f1b1e3400951d3873e1b1409d822b23a5499635a85ed24c94ebe2de83a1027a0cd437c83370cda1bcc333876d109322ec45688490b0517fe2f585fe8c0317ac30046038bd6180a9cec05127394e6e025939aa5af012c96b521180a24842934c23524d1490e3699242a4b71b0c92d5207841e481a8fac03b23e947de01d91f683eb013c0fa441380a2104a20bc051082d10460288410881f0144207441580a210523bdc7410ef51de63a087788eef1d043bb477d8e821df20ecc03d03b10d563a183548ebb1cfc3ae41c78bea071a1f0c5f307c103de01d80f6815f012c05740b3809602ca313c5f10c4d0436026810c8163012c05840ab809602aa056c04b015918262f786088c1b17bc30646258be21892311c5f10c4518862f8862083af00f40eb41df807a077a0edc03d03b5077601e81dc87eb00fc1fa434d8e860d321a7c743069d0d463a1835086a71d0c1a9460b8bde182a307c5ef0c1d1d7e39f875e8eb71cfc3ad47598e7e1d629b7c03d26dd49f6027927ca40700fc90153ad8156020c9d5c0850d19403e80781731e292bde9d58af716c20ac458e4af7856a0aec57b53ab98d62e3c1578b44a753104c2f983dd0e114e9e2838509005d4e9689485e5225d4e8e34286830116497a98fd31f062d4e8687f83cf21994e7e35e8616a73b0f6c208539b810a02b29ccc69d039a09429cbc2e107524a429cac0510aad4e4e36093918e3a1db29c7c5f50d0a076c13550ab9e6609f48555375865a4dd29c6c32d020a0c6a9bcc10526f14e2e1e79389a03e054475353878ada1ce25c5c6c50d7a2e2a9c2c5010a454e0e761815d1f414e060a7815d1d014dfe09481270e714df62b98554a6f7144438453798ae6155a9bbd3250052038c0fa831ea6eb0cac03c537398ca0ff46235371a6e205840b28e6ca6e33edc0ae8ed8a6df018401081daa6db007400f8144a6d74dac55a81ab18a54dae0d481b915ad4d662ba873482070cb40818318900320044089358a6d34b649b3d19910bd1fde115839f0fed4b6e19082fa91574b6c45547f78d8a22da08dc11b24291e5e3cb87f6a6cb17ac42f87e70bfe0bec31483210e6d4d8e38886990e914d869ad8f608fa722243e95087a10e3e7417990fea3670ff4712500b845646ca7bcd00b029e3de29afc25b0d19486627d85b50af922de3a49219116d20d64448834a6bb16d43b2535b829e057473d52b9a5721fda9abc48513294a2e94587489aa707349ab4d178076354c0ae8d16a6b3230c944486585f61fb643288890fd94d5e38a85eb0d3a0abc113836d0bfe09443e8c86311421f429a4c2af26914d563838522a6a71f6c3fe4dc783f2371a9a8c06500d20b329a7c68104d54d368ed8808a69700ec01f85230a4a156c2c285e6a693089c1434847908e22e442a85e690df21bc4508832a68f0b8418b53458ada15429a1c88910c94a5e2c485a5252d4d063a08743052e0eea99fc6bd0c291e7644c879d00b5139e273930fa61e016a3e0ca81073e2a6a0e7c05b0f82073a99ec863114222ba99dc29103e94ce62a1854703494cde41f87af914a1eba99ac8711099224645688910df54cce2c49274a6634cbc582836515f94cbe1b4837b17294cb606a80fc993b4cb42d085a30b4a3272996d32d195216cc662532d8b6a16e464a532b98aa16d461e532999da16d4661532787f648525c9cb93073e0e545b04b9397260e446395325809a013c18f4b0386de0dcc58153218e2a224e45088930df51fa645687e89083226442047a7914a1e9a64dd32119354c8e38e86bd0aaa154c2cf83f70eda498c30a53218b5616fc653483d8e4214e441e86148f4b229c3d2531f83320c6a70ec04d009e0c6a6ddc03d007e394c6dd85f91c394c7621e873497330dc41af8b98a63715dc39c4a1d9432287403c531980b607443e0c7c10f354c5e43887eca62b15a43cfc05b0f3e210a989d20d0a454c3e987879ca6232104987c899106d4c3602582aa94af295452b8078a617033403c519ba336)) (q (ReplayFast.packedGroup 6 0x1d22aa8c3f30a49553e92986daaa9b474466d554b876e0432aa4c4ed09ee033426455478e660c3431140e581ce03943845545889e1b4ca9147ad90261eb2aa1c6cd054555060948547021954fe338867f0901121e313865488ff121c33b847eaa7b0b9c11f8352aa771aa430455398cf21a2c2415537887e13da3dbc72f065d131e40987b68983130426347bf8d921df231ac88905a907460238037037a18d40f387c30f7e1e3c31e81d0aa6b1964a99c0730af154c61db877aaa5f033c27b552d80da15e2a64c073299154ae07d800f03c954a644482ceaa4f10d420a55258ce219fc24155238d5e522298cc6d9232118d601b86350c564c62a90c07700de13d2a8fc62b07cd495e3499256aa3b10843ce551b819e13d403b82d4aa331a4c38983710e911f7608587dd2521545e36681f30c455456356875eaa271434384551181d21c22a87c1c303b55436302865a860f0c1c384550b86261c22a84c0870289541e03684eeaa0b0b94017409b80fa026a976d4eb0f51202e8cc91db25d9202640588092372466497655038e0a0c6aa80d50110ea1ff445f92ecaa031bbc37b94ff8ece53f68dd8332a9f7085c0ed5257a4ae1d1aa6cd28d29b153e60bc811300fe035c3d487b101f94b3601f92cca9ef4b2c02d87b3102603fc00883fea9eb214c394543d8b6a50f2a79c71b0aba168429c54f18e1a1c5c39488a311364d0c8cc85fd0cba1d9aa77d33d0bf953b6095832e80ff01fc04c54eb8f6203eaa74c4291c65539e38e928924c621eaa72c22b0511493e217924ea9c7214c45e533186c60de41b78b04999333242d28cba911f4cc4447835f06e22beaa70c6850e1147163a191c4a9bf08d41a854c785c2531aa6ed23b0e95536e36581f10c4d5366365868ca9af02040a254d58d8a1db2a69c2e106315336a53875529995346385874aa94f0b841d594a72951533e1a886810ef1533617083ab069d532e16d83590669532603682d4a98f0e9ca62c23b06a9530e223846ea9774b2ca5d54c1a66e1592a5fc6c517014f8e9f1875aa97b1c5c3b4519586320c7c1099194a977210c2b254b98d5a0e043ad54b78e3e1da2a5ac1f3063d52be1cd94aea967038c0865195a32a07d40128144a9631bc4332857aa95f2304459876b0ed21974a56c6e70e8d2ffe60284cd17fd52ae2e786cf29530eac3bc54a78d020d52a52c1a92909528e356875aa937214493b92f51182526aa50c6cb081a1882a4fc4410cb552760e687150bfd526e1d0876b0ed2199c379833aa92f0e8ca4b549986ca402aa4bc6c50ed55256a2a875a91131b4444454938e32224aa48c2e303e9523e1ce822b238d52363318338a8d751ac19c548b84620a9aa44c2310d19521e09e8338a90b06ac6274bb7976e13345de548388921b1c24f5481868a1c22947d28f258d51fe3898592a8631b2ca18547d8cd215eaa3dc69f190951e6350874697131b145c454778276213aa05c713281551d61b591e9275d51ce350837f04a151c634f93daa8df1c4ca36d1a924c151ae336857ea4ff1b1c93f54698c52188aa33c37d0e261d2aa32c0950d8e0a22a31c7a1115151863ce87a8a8bf4bec2bf545d8e16164aa2dc68b04d9305e22480950d8e12725f1d45b17c60d8c60b545b86fa0dac5cd5459889e173aa2bc6290c1151563388778a8a71b443bc4b45a8a60df41bc8b44a8a72f8c1bf8b00a8a31404290544f87d2147aa26c06d09ed512e0998334a8930d040a3544784ca1a32a22c6a90c1d510e16d8338a8830d6c1148336a87f1b4c346530f846a0d32272c42b04164c3c272543d8e2e1c2ca14543b8d321c443a340b3810602caa1cc355286f08fca1ac241252950ce2c7857ea863103425f542f8c924f1aa16c6c90eed50ae35083750e9150a68d4857b0cc219943a3923b0ec9509e8cc857b0cca1d92a12c62907ee1882a11d2770af950862ad8726a83f48ec3a4541d8386075aa0dc3d7081d50663a492e90669505e19180951e415056364843308821882a09c6c90c4e188410a865aa8230f8ca07c5010a3d50360b88feea8170df43a754098d4a1d62a03c433086a1cd2a02d1e70985500e45387272803208444d53ff8c521c9a1f7c6a707de181a9fec23b05554fee93b86faa7f31a9430353f7810202aa9fac5750e714fce3c8889ca7e3088432a53ef844219629f6c53927d720ec42547e58fca1e6a9f4c12b01ed4f9e11d834ca7cb0b6c19a53e38ce61c22904c1cd24114f8604080b2a7bf17bc1f9852327bb037c07b42c58f361f941625117a22e46429edd21b0e9d4f6610581fd11294f5e1f9851ea7ab15cc39c52b38d4e4aca9e9c6ab0eb14f4604092d6a79f020405653cd8b0e111c97153cb8b0e4eb22c9c59327931a7c3a353c78d4e0fcc30353c5a4361d2a44cc4cd11314ef611593bca7871c2c9e0c69f0b1a4ec49dfd21b0e8d4ef61b5874f27774ba419b53b9906a21329dbc55d23114ed6355859b0eb14ece2a18578a76313ec2c693ad888e15ea9cfc17b1df14e3e10b81dea703087c32a5377889215ea163c79b0fca0b1a9b2c6990e9d4cfe2ae8726a67708ac19d532f843e1962996c6cf0eed20ce4199303907614e296ac0cb016149fe1138874898319fc2605117a22e1c948c4524f87ae104a91ac87910d9488e93b857aa4131c549b252058d8e488a8d2c39d2349) (q (ReplayFast.packedGroup 6 0x17bc2f887370caa0ace39c873701e21ab43ac858506ae087c6ba8ba50a32359416d814f066a4e1c3ff8c3d24ee4862078c38117da03c415982df0e6e4fd46b3821f1aeb37c41e78de29acf17bc2f8865485bf0e3c16f43f99c4a38f429a8d7485bf17bc60585f1181a1c0c607862b1ca23934a73873327e20fdc72091dd0a5e301a159c3810d5a17bc60585f1181a1a0c1598c0f0c5639449f8843f087638dc2408e1b1a52118c5fe42b38e0a17bc2f8873727ea0c5c106c2150ca903c61c095e5153e2fb40788e0b056622fc438867b0d0a1c141cc8b4f041a0c7c0cb82aa8567167c2f892d9181908362f88c0d0e3a17bc60581e124ca303a078c59f07021ab4af28a9f0be2303435e871d130a26045cb85ef18162fb41ab87050bea0e3c0cc81930eda22fc43881b1036a0ecc5a782b3041a1e3c3d780f106420f3c98f8de3042207d2078c8bd0fd617bc6058b970e2a03c407d82de841b21c438e863103c6072c9ec820c85671c74317887b07f20fec60185c7180d0836159820c85bf17bc6058b970e2a1d642c28d67029e4eb46a240f181e20b7c17e53ad917649bc45e87eb172e03bc17e93b50df24eb45fe55e583522fb26a0c5e9070219ec6a08bed182a1dfc3bc83b723af06a454f4d41827617a433d8d4123ae1dfc3bc87770326366a8ebc5e90e0617bc2f886ad18aa338466c91d70eb2339c31595e30e5e1cb4af095e523ee35f428f83cf08764e046bd55e58e061482af1ce4502ca349aaf0c5ef0be2576e03a80730ca9475e3aa8d9b0eaa2f5c16d8c550bd20d5c8eb94cb078a37c48fa95479a5205746b251d78b0a17bc66c8bd70e2a1fec3f591d705fa0c8439c94c18a3235928ebc7ff24ee1ff441585ef19b21c0c077815d276a322c34d844708de16041f184fb0a4615b46624d419a823c3e62a8d4383522b626a0c5e907021dfc0a38d9a949b214497a83348bd317a4671496d889215fa4b2c5bf236517a62f885ef0ca2337466a862b070230446288bd306ae04ec6cc81470bd233044b285c9032633ac1ca8e0892cb17c466e85ef19aa18ac3288d990d6a1c0c4b6923712ca38240c5855907ee185438e83b719d525b62f88cdd0d6a19ec3fd88bd23ae29322f4c2db0bde335438a85f119ba19ec2f484fb0e4225b4449859f0b6a1fec526cceb29960e3c3be496d8be2337439084fb0c561ad434885eb0d5a224c3d18885268617fc0e48a4d0702304409d896c949b1a14356956d04d125b642587fb0b0615f4336858506720d5c3af4965871e0e441ca8b8319d6252e368877c8feb10fc3cfc0cf09e9184636785cb0ef9153635b87170ecd0c4e2da85a5180d07ae1978723298203fa029c04500a63be202bc79f0ac101563388679054d014e02480471e7a3c542a6861d0c3e014c39a95470e6d014e6a08d43008e3c540248f3d0a9a18744b280531e8a0c4c0f595130c0e183435488ac80a725942fb80471e2a0c3479080491e7a153430e8f4f0c22014c02b80550e4a191c42287f5062a0ca479992f9129525960238f15061a3c846a08d4300923cf42a680e50c3a3d3c0708f0f12ca3d14392896d2bb60bcc07b8ee892cb011c78a80e11e1e35046a180491e7a153430e8f4f06261c24a89850f1e762594774454d808e3c540248f3d009a350c6a08313061a15340248f3d249e3c840238f151a864ea403b8433086a4fd47a28a4d2bbf038445695dd8d52181a526cf4f1e763c3c3068a4c94e3036c07b4a4d8e4a17e45264817902e210a4b2c2f30bf225924a5c0471e2a012479e861d03e63d3c3928a710732252a2a6c54d0e11576e09281271dd20bcc79046258422087c31254f389f653caaecc1db01c2086c31155d785ce08fc1a655d58c1e086c3034b6589b613545b255d38d5e09baae8c12d23ed557e386955ea10b3aec84282492191573e0678480ab9b15b439a55cb8432077aae4c5010e11570e38f84fb2b85571e2c192771182496aa38d3b10b1a51c2ae2d41f0ec9570627d95c0ab871624a1448a78bda229aae0c5892b7f1d1c90d937685a71b3c2e582d2ab7b50ac92a9586a7e71d1c9f98726ab770eac1aa55b989aa112435c86930b121d1c45888a9106a4a9c24e81730afd56de30a872707ee156c2a841d1840a0742a01c6b90bda18cca0155b58d9e1df2410c821115156ce45888630db556c62068550a6bb1c7c9ae55af8f221d22ad6c445093156ae26595a98c521b6aad3c63b0e4d569617785feab471aacad0c59b0ebd567e2f8959d8a0247128fdc5f123f5566e8cc92d8ab334bd44618766ab2f07d418b55958c56564e35a95868fbf1e943ef55918e4e500430a558f8e5256364298884ab1719b4330958985760942ac3c69705761b72448c8770f99219e19182db11222274394482d905a219aac2c21b03bd560e9f48738ab031adc1ca9500aaff192439d557d906a1262abdc58926ee55e693b88b30e9955de90d857ca69b4d341e855758392183aab9c3b70ef955c61148332aadf1cb49e3556d855a1b72ab5c629278d55a635b87170c76553c3b354358e0e54f4a1a8352aacf0fa41f05565aaaa22faab1c5910d261d34a3383771691217642e8882a9eb53d445e555d8c7617fcaae8728aac314042bc555f8c7617f2aaec85d1139556e3538484aab3165c1b5874caaaf18ac2fe555590c61b72aa9c71306ca) (ReplayFast.packedGroup 6 0x26c2901c7030a3d47768ee82df240557960709502a3bb4774901843d0d5a57aca7342c7818a0b1a98dc049008a35b2989c3cf058d480e8ee80f1240601dc21f84372635480e35691dd2bd603c4391870313624c4caf987252bf6480c28f94e78b3613da901c6850d5a480c2cd94e72bc957eeaf987250e461c0c98d92030b361484a7695e4a6371c8c381851f0a461d54a76931aa62703c439189b1262638faaf9d5f32bef1d5472855f38bc23912af2c5e11bd94c7638185f10be615542a984a508214c6e7288e410e4a37c28eec0f123ba1c8c2f885ef0ca24c4c72851dd81e21c8c3aa89b123ba4c4e98985ef0be206e4630862d18b14c4e2f785f10c6618ec0dc8c56a3bb39142f18e329c3b02842624d838e0a17c42fa81f5076a0c624d8c5ef0be219424acc7730f1117a62f485e50bc638ea2f4ce2d0bc238aa078c0f10bd21d548ee89b1263a38741c08959007657ca4acc5e90eaa477470e8d831362579498987390a323594afd95f712b24c6c03c55fb8d5a26c4afc8685043e09aaafcc5ef0bea086c0ed55f78bde17c432a821b1b720bcc6f855f5843609aa989c7030e664c4c00f805f01ee148a989c2210e661c0c98949b18d5a47742f487551b061a1439b8735136201dc03080692bcd57ce4ba8017002a052c09d95f19a8e057468255ef8b4257b627d857c9363477470e8d830bd21d542f785f503b61cd42ba87370bde57946dc8e1b1ca217e44d889af26e957969da92029b0701c407885e90eaa1ab4af593f51c6e177472694070a3235948ee83810cf61a0c0a78d9b1b06051c0c884c32bc957ae032806f019e472298ed31d08824fd2a60c5ef0be24fc49c08d74a80f17c42f9854308254fd672085e51c6d4f6623b843707e947762f487550bde17c43288e1d18c6316c63491b38c56394270ec1b901e1360e33d87790eee357e0c981469a831c1470e48018e0a17c42fa831906360ecc0fa45e981e217a40dc88009a2f172c2e4843d2a5a13d2400c5f10bde19446318c5b18d218acaf145e98d5a1d642f480f0844707a4111463d917646e419a45e98bd21cbc3968d168c5f17bc2f8806300c219522f4c2df0e76162c690815d02a2357c8fa8d9082b30e7c400900a81e30e042f785f10d5a17a46a080f10eaa18bc0ac8c4b189a313c31586852bc61cbc8d9826b04364722317c5ef0be201ac03486550c5d05660ac863d1b0646ce38185ef0be20b7c39d93810876147a704ce091a4205746af4e0982c205946804d8394461cb45118d17abc21c0c2f785f10a42147c07b80db0876195410a9502944737bc1e78dde8c7b18a416f873a8c6337b41e78dda85bf0b7c690815d02a2357cae88d9085bf05940aa81611a0a5744680415986ae1cbc39895e305be0e540ac462f8d0617bc2f8803f1442286451484850c5627447228d2708ce386216fc5ef0be23034605862b181d056651182df064217c431e8a27181e2f4466d82db0e2a06c40da92890c5e18c496588bd1176210c3f591b90ad20bf4a6581591c75288e2f785f118162f346688a1ba51222ec8dc813b299518f62f8862b0c7a18fc50f81b1036a4b2c42185691c7605540b08d8d23ea357216fc5ef0be2286c511862b14550ace3f282c281e303c415982df0d5a1d641c085ef0be2345c038807727ea501c98e91c905aa4f646258c4d189e18ac6c187351a4e14640ae8d629b0717bc62585f1189a18ac34886bd0e3a0ab433d86830d0a1ccc21d8481183e38246c182ab098607846178895099e48dc44286de9b071c141498d83063d38262f88c4d0cf61a0c3818551097e30f48ee91b3185d360e0cb8aab028e04cc1d08d829a2f0acc07887050d5a345c70493252981382616f85ef0be201bc8e4938127b2312c6268c4f16b618ac1cf8e08a983345c07882b305be1a1438285f10bea1ab4a6095e72b2e1cdc15987052bd3085418b55e7825e01e4a73c21d2bd5530616f93750e714f661ca8e0a9a2f0acc07887050d5a4f6499282df1a2d4f6633d86850bde09ac9acc0e10545345e2f785f105964dd49c0873685bf269c1ca8d1685671a142f785f10bea1ab49ac82df0566076c13593810e6e0ecc9ec89ab035223e216fd5e726b20b7c2cf80f10ec20e041ab867b0d0617c42f986ad077657a40cd85c70656530420991c90986033ca739374abcf0b7c3b085d30766579a159c38f0d0a1ab415982c92bd7086413555e78be24d642f9841105be1d841c0870307760664af385550b99530651094c1127557a616f83810ec20eec0cc838f0e0a17c42fa82b303ea0c6aaf3c2df0ec257962b685cca9cf289449e94c18e3a474a9acd35927ea0c2c98e940705be1d8433d86830e061ccc2aa94c10986066c2e854c18ec2173216fc67b0d060b7c9fa830b29ce501c98e84bf29814c7621f931ca9cf1c0c2b88552a983477472647c38f861e3a4b2c67b0d061c0c2f8804d009601445128559099228144b289eaa7b317bc2fa832b03b64f641659375134e06a447a53d98d0a09aa9d6c21903b50b7e16f838f0d5a1d642f785f127e21cd4a6080f10d5a1d642c283570be24eb45e7814f251222ec93791b923cb0cd48f28336a75b03c41ab86ad05b64eb416d80ef0eb2161438185ef0be217cc0a78335276a1ffc1fa92772432148c2b68cbca75b053c4008334a3bb1d8464e42df871e)))) (q (q (ReplayFast.packedGroup 6 0x1abc242570b8b7a164409a9260aa7b5bd4a9e5709a9ea1532ab2c6b70d22153431d9564ae030d6434897010f2e55c2b83c36d055e5c161139398ae071a6c2f581cd044e0de443b87cd23695c060e682292b114b9e366951703e618a497356df9152199cb6f56ff846a46f2b7ec5bd027a1dac3b486670cca1bc498256fba32e545cb7cc435081d4b4e15a92d2adef0b841a954fb8d5e574ca7d826cadeb0094014814491230ac4113889104a5563eac786dcade7023c1bc8e8aade30dec11382b1237e5bbe9cc87d71169507ea0f8766addb554c9749498a8970b6c1b1944aaae30b6c1b09570ab330d74acc54d98be2536207fc04501fd4c8e2f69322ad73087cb5c4817884a205ab46c42f2d1958860309620ac630124b18557b8b4655eaa01c72128054ea602893a8a443111c91056bf885a5afaa15c69328555ab634996aca5db0614976564186b65902b3fd27d2cfd5a4e38b969284e3035c1385535888254d2adcc5af2b71472633991c8ac730304b1c5657817a595ab16c0cb2c595b1621a96c48c0b086c30256eb88a6459ab37c1252cdd543610d950cacb310ecb2c555f8d22557ab0fc6732c3d229e35f88a6813702dc04d48958e3a225243ec11110f921ee38e887a90d70844435562f819658ba029c04300a55ba61db8610a83710bca0d5211885e4842903c03d240d5b9e36980a905555b963248788a69b0d6415a934cadc70eac8de4f8b82ba3e2a9a6c391269a591260bc5bb182d5b8697a88b50e955b7e8ed8332adbb04ec2bf5599872a04ecacc8336adb74bec19c56d989e61db2b6bc65d0cc653fa984c5c90f7d158e10e93088abf087c32d40598abe01642b156d58862129420a56d38a2a1c22a7bc189279d03fea7b9631000603fab68c07700e20b52b67c045022e1e72b66c60703b15b2e06580af2c5e4eaab64c5c70aad5b1e11e829f27555b1630e8410ad8706449e756c18da6130a302c60503b55afe10581230f395af606593f6ad771a0434584c8ad7354bc8e0865a8fc7504c32842698ce21a0413447bd8fc61ef28f0c21f23c15ade04480870d195ad60448458902f205c1f256b38da20ee43bc56b18196479aa15c2bb28565abe92a86e0ad5b0ad436e56538be617c4381855108621042976d65301ae4bb2a96c7a70f5e026400480fa855301c4a9642a185521a0415056ab8d760a22b54c6ef0cdd5a9e2f686b510ed5a963249516ad472af42e48c94ad431a943af569f91861daab4ed25f07ae1c24173802ead3722c49a18602aaaf1a44aab56998a6a448ab4bc36306695a563499552ad271c2cae25167846e022a64dcc9b19d93d0e7a191750922459ab48c1cd20d55a3e1fe862d10795a362a4941aad17153c0864567a596210c2b3568985ca03b2a88c40f2cbe104a075c0eb2a21470635391c081ff1ecc07f5687884e4b2a0dec1bd03c95a1601c842325955a0e219807884e300cc063811302e2011496587b301f5099e133867904e15a0625484f4acff0b943844817902e1582b3ec435082559ee2208578acf3075caee81da8fe71714ada47b58fe61ed2b3bc07d2ceb02dc04c567386221c22b38c433081d59be06d8195021959b61818708acd7243c4868078acd310f42bc551d80925472b33c017003e01e2b32c015003a01e2b2dc18d2cb5598e03680712ac158d60729634acc30f641fa565f8d96188ab2ec0eb0295596e2a2964aacb318141fa5657892659560c08098915b083c4565653830a01fab28c0e50219593e0c793f6ac9b098c167564b825252cab24c5010ab1128e25184af0d19591e21e84f6903b106c1e983ff07ca1f2c40e564586b20e4480556438e161d22b20c3950452202ab1fc5c5265958f625984bb0d190a6e147829b0d1958ee0c694b2ac730924048425780e601d430e8658849f093c3318256ac6f10d430e939caa1b10eca8656358252151408640e78a96039c086539b896a4e6ab19c5010ada148ab18c81f259600141ff562f81060a3c05751e1819e4782b16c29303ea00940574eab80721094965487f90fe39740a98e629bcb37941e583c51d65379675483c11d5537266e48dcd079e3792b15cc4b0c5631326e4c3cb079a3722b14ce3f0bb6392ab13c08124bd53e605c94f8ac3f1a14b0f5625892230bab11c29705260c5ab10c04b00ba0aac16a4d519aa2368c6f282f51a9d34de05c8d36ac3f09bcb0a826cac3b1c0c1f18522ac3317bc2f88c5b18b2371e3198c569b3f367c6e38db6ac2f585c6bf81511a2503c607886850d5a5864137821704d9586635680f12c31586e01e826eac331a142f785f503b609bab0bc16302a63412b0ac5ef0bea53eab09c59b07e93546b098d5105de352ab09c2f105e63692193d2cb0fe20c9a6cfc20503fe367ab08c039006e36a20e7c1bd039d583e05f80c71a395836065829705a9582eb058d1302ba3542b05c15f02c63402a03c433280d38f671e8e2b0bb638c271ec5e50bba38f2b04cd5d0bca356ab03c7b301f935166ab85351a895816037806d065d580e03a8077065d580671686d91bb557ae72181551b2955a63489568a66f03f499b8560a3bb18ac6314a71824a29c2078d1dd01e257ecaf555ff8bde17d49d655f39bda1c9471d55ebabd657caafdc5ef2bf657f6316863319a557ee2f785f119a218ec66d55f3abee578aaf5c0f10e46) (q (ReplayFast.packedGroup 6 0xb6c38b94ff873e1b1411594feb0cf1a5c34a8b208cd304f4a47833b0ff619a42c15865847a0aaac31c8a719bd6186363844510ed51862249460b0bf1de43bd86cf0b9d4c0e98188bcb0bb1a0413643ebaeaa0fac1f046198d7a1862c2dc5b5159161664599466a7774eec3a5585785b6554e115833899a318ec6684b3b86ca2ceaa31c2db28c6554ab9cc69110e95cd60eb97352e7158b6108962cb0ab0e74b7658539912329c2678ce4b09f613c5da585183861c22a82c2e32a091fe61ca87f8b09f2f442678bb8b09b59043e6519d86461c5c8ce584b8f161deac24d1990f99611e3d58096ae270494b895845873260da78bcfd902f23c5ac21c7890eb9069e1d981a6b08302a4150583faffa2d9ac1ecb37055e2e02c1dc35d172d60e61bb836f17a9492634b9248b06f1b143b3583586ee1d2a8cec36d233960ce1cc8b4e8aaf155c2de85bb195160c635b9692adc306940d08081015d2ceeb70900a86eb0dd45ea836d16750dd61b8837515fd5376362839906ee53743b3455795b216e455e45078aa6155c2838410b05f0e541c88b86859b0844166582d8e821b4495b582b9f76057476e58298b921deac13c3b70ef15f96bf28354b04b5e145435823868e1a32c10d2a70af9607e23a868cb03b5a8c55e85c515915a8e0b785cb2d45606e2278480b0330edc2e4877c95e70aec15a8af2b02f0e04b7f5815833a1dcc0cf5813889e5ba48f384c8b0230ee4308580fad6e5e82ba1d6b72e85603617083ab261f0e04987580baef660263eb885090cb0c8c43258078d921882a44c6ad01e25222badc2b52eb560163aa90c4afeb1b44bfa580390c62162c00c6a50c1d5ffe1dc85cb0f7d5fee15a97faaffb0c8c9a657f58b925fd2bfdc6bb0dc15fe601f803d0c1d21961b68864afef1b44bfac3b90ef95fce1db810b0b9206921ecc3d92e6d5fc62f686bf089221d2a49c5ed29251fbe3f788b4afdf0f3c81057ed85c20ea492e8141264a04fc92f57eb824e4b3abf4c227055e5dea761c08f1d720d0476157e7a4ba4a64bf2c23507195f8e33586f706655f8629e861901f2078418f57df8c525f7a1a8c38d06a15f7e190873aafbb1a9c24057db88561e72becc23b075a0d42bebc44510e95186363887480ff01fc08f9460afab08a415d944102a25cc2be9c6292a2d5f4602780510c4d5f0e345826a8f8f5f0c49f41e583ca1f1c3d957cf856a1aecbda817329c95dae35a976aaf9b01dc0fa57cb915e1d2abe4ca7b055e2a2abe3c6b50c661c6430b57c58472071abe1c6a90c155f0631987190e515efe353860aab7708d417095baa98b0b84a6257bd871e1fcab99c3ab2e655eee11a96e2a8c310aca3057998bda5e623c6c7c90f195c461719710af7304ecbda57b7876652d2bdac39104560cdabd9c871114d5ec61ae82292ef60f1ca2057af8216067abd6c5ed0d7e21d2bd5c02d07d65ca2bd4c38f2e315e9e3368336af4b19b419c57a3810a1162bd0c0eb0295557603a80730cb5219634b81cd0c7655742ff86f310c95e7e348863b0db55e7626786da90bb557c42e86daaf3708a41ad944105761ff43e981652e6151a62c086698cd2224a430c6bb0fb6218c43094692b0d5e663908892af2f1f6c43182870dba51a60f09468af2b0784b7357938d92188a19dc84b10a2224c97a866b06755e462248580af1f1314bc6c6770d1609babc5c44926095e2601e8266af0f1efc32857858da20ed43be578388ba1b82bc0c1811e2d323634a869119195dfe2278482aefb0d5c8d8577b811e1a8c12957798d8e433c144849321a55dde7cb815d1d715dd674c815d1efd5dce3518874aee308741664f2987b21162778cf291fce06047784f2982fa05e47944a9986de2a62bb7c4490b054b0635c92c0aedb0604777576b8c661b72bb4c69724fd5d9e1b6832321755d96367929299f718ec67d54c587560d543409292a04f0ebca625025a04a05447564eafa04e0544757555d8d225572bb1c15f02c639babb0c4470b015bde11a96f6aebf0e04958575d8ce219fc23e4b91a98e0b3a5a3cb4702c22e42badc6bb0db93c9e79381791fc946c61d391b0a4d7009c935575982c6397ababc05b1046138a9c1d38302c205947324b9182aa3d725a3cf85029e406257ccb9115f22d1abaac051081600bab48c36d2d215d4e10981f4aea348bc2c0574f8d2e089c3199720ae9b1a44315959510ba5272a02c6810d0a1a2ca02554383e6550aba5c21f05ad2e4615d82af17215d263198cf2ae8f1b340f781c72b0a188aba2c08909055d0e0758144ae83013402581a4ae7f033c16b4af9856a2be2b9ec107005d4b5e15192d705555cee17396f506a95ce632c8608ae6f575432c8606ae6b5ca403b843b03ae1822b99d1bd0d021df2a00c7190d6a18cc30b94010e515cc634b8252ae5f11fc241803f24d946ae30491ab0c1d57a6354825f0c12183c21d932ea7df1824307843b23564fbcaf4572d8cc21602b95c6332b1d5ca630795d503ad4ad636992b4ae4f08ec1d68354ae4b0e6c2de8768a327111c337887525ea21348c95271a6ba13ec2da9270ae4749dc2bf5721ab0e5c7e43b8880ae3b4d0c43185ff048e1b72b8dc12702195c660f99517062e18a41908728ae2f18a436e5715856a5592b89c0db02195c4611c81ed038d5c3e34c87110bfd5ab635d96acae1b) (ReplayFast.packedGroup 6 0x338c1678697329a172466092751672338c34b84490d8e0b8411391c5287221343e9886324fe51841288cd50bda0724a2b92f919b9515e3a994570db950e627d8449146a28c42c181312871653622494c51bba04c4a3091c5109a13e42c1594b97a631441cb8ad5073233acb748ca505c20e3c93a8b390b3e16cc3df92e51982337467193972e9a22b49f78cd4b2931c7cae2542989f616d438f9428b28f085418e5275a4ea33a41c0823518a248b4ca15275a4ea651656a81a918a116662cc869f281549d65e9837d0e261d1411a87430752497462881310b221d2c45492a72332651467587852432227c6608ca524ea63b45c152758b221d2c45492a70e8a53741cc86f12e5a49d2ca2d6e9309632942cf896caf3b164409a979d0afe15f422484fb194a1fcc660594383522b52945d70f2dd2329293acce90b2249d4652928b228633742ce86af23f5622e8cc924aaf3b167c2dd95b519495b7e8d88b828c3321c430c56d78df21bc4375835f072a5b5cc4596df0e915a3e0d08081034930661ae8377183138762758e1ca7e7481c31393f30c45523e03896e0898f14e49638401098e03eaa43c6bf2d1d4ffe9ff9806a67718ec3168c609e433c840bc8fe0911b223436e41cf808e073a60bc13d290e1be42be44d18b7613422d7c5eb30fe2204bce44d1827a1124c9687fd109a0a2ca4741ad8b5e06bc1ce813d089206b43fe884d26750a2e37c8582835b06b404a86c708920e7411585eb0fb620d4c96927f28ca0a2c60b869103f61344163533b8b061be499d55918e360ff435f9590a67f1c6c99f579d8d725e72ca0c435082149fe2f5927eab6f1c64adb593fa1be17e483b593d99c206e4633593b8c520fdcc03593986be0e54a0f55918c5a56421e1c6b70e2e22c445788a910c6214c8cc86dd0e520f0c2a6586d8d8a61b2bcec63b2f39030612a80c104a164de2c2970ea84f4a9ca13527f8d3a49faad3c71730fa538cad359358b2e04ec2d29260b26748ec3b55931873a0cdaa6dc40d312a50c4a6d810925194bae3b587690cce4baac97c68b09660aaabf0c6bf07fa1c84bf0592d84565182c95c5a70b6e330219dc33b0b0550661b58133283e1bcca0c4ae18c562b82c94c6b70ed5649e31588a6b21b64349e459258d3256fac91c3b725f1648626a97faaf675ecc42652e986be5ed49749642b06b486cc1a591f82166252bd4d7a90ed14fce21a821b0cb51fc638c86930c664fca192d2cb0fe20c92c8ec6c30b721d92b6cc5b52db24862c83c449320d53d638b94f530f9646e45888632d59646692a936299eb18cc3158cf4b22f61f426d91c2b22b1b3c25f5913897e64462198412b21f12ac34653bf8d3e161c37886e7277e4f2aadcc7132b71643692a97fab2173d340bc9004b207163cc81590986461c3c39459078d8649c2c82c6b724e1640e351808f244164063bf932cb1ff172c99658fd85764b02c7dc5ab31f31c7c96148ab89aa1a4c2f388ab0e8d63de1db984ab1eb1644b8758f38e2e1d92c78c589287563be21b9548b1db042c2e398eb81520ecc0d258e983924912606d19930892fc660681b917e1639ea9285172a7d63961ab95a2a60f140498358e3804a00a40a5552b897e130c05485d0839f07e40e747c58f621f14a9558e181960b52c6fc439007e012c0658562b1bb0e04a8a58db888e1a8c047846d0846530a882c3c722094fee9e684fb27f5636611d943eae1f13ec2d99376a67b5c3c99e943ab1af04ecc6ac58b0b4625b2a61c58f2985634e0778524b1a3218c3fe5871888e21d29d7c3a1275d5fb62f79870afd30dccbf457ab8d4e5eaab9dc23f2e755c561cc9714ab871694ae146198e3a1862a44c73f2911527634297ec991b1a4c64653ad8d3a52720f5c1c32759045e08b81eaad3b0144b4e58cf888e161c23655d983865762c66d6e101960692c65c36306ba2ec2c64c0851e5119ae425885111264bd43358338b18f1a94bfc58c58c7662fac61c0a923bd5636348863b2b4e5634c5f58c190ae179ac5fc6b909aa1b6ac5ec6b50db562ee1f1862927f162e61158332a5831a54960579f8d721354bcf58b78b4a30bac5ac3d707e962ce26a86e0b163136c34a86e0b15f1adc36d47df8fbe0b0aad6c4cd2b5955a62a688bd10a655a42ef95a6a66f045c99b58ad89ae1262409c81308015a5e09d9696afaf1a7cbeb58ab8cfe1212c54c6c5045621d2c53c2290d2e21d2ad3c70d2b4d31de26a84db18ed2ece26d8bb2b1131cfcc4458998da66262c52c6d329155bf62ae85e6a75f4ebc8dd96fcb1474bd446187ff24ee13ec2da876d314319942c1589fa422148ac4ec5a52795626e31988a6b13302a4152589782765d862c79760a8d304eca345895881a15622d6c5ad09aa179ac49cf9d02c639c2130d39b0d19096612c82610d1962461fb849887d74e9c93683eb005d623e1bc988d844e0ac4bbd588badae507ac44c6d32911621e3198ad090bb18ec42e54d78322535ac42c6930e8d620e35b86c319456206026804b0339509622286db284a1262a3ec8af1152224c953947cb0ff08acc305773888a5dcac3ec717258561ee90c84f389e64d72c3cc6b726b961deb5b814ab0eb038418e5873a3761532c38c5f10ca239423e8c7d1273161be1cf854c8fdb0734a4e87ed05fd61b61d18766b0d70d8c1b38afeb0d3))) (q (ReplayFast.packedGroup 6 0x13ec0569277059a304409e992b0b0519be3378c508f2b13ec2d9813b0b0519be33786610cca1124652943f059a30441ad8229251633a467196e90f2a2b5466e919f0ffa1f4c43195892b0e5654a7e479599c61b3ca1f82cd18220d6c11496e915aa467c3fe886310c2561cbe98b828cdf0b34608835b04864a2c674944b2d2a2b54aa18ce30ffa0edcb74866f0bd617b4bf18cd519ba0e449848b83005b5bec8cb802d07ae5ca2337c2bb0d2e0b3460882290cde5064b90879519aa18a43158cdd0d92545c3118b8303c20e441435695859a30441ad8229251633a41c9919f0ffa550e43187d3059a30441ad822919c61a5cc5395892b0e17aca7ec1c90c52491466a544b99c6512cca1541984520d6ca0c544b8d721aec35a8ca517065ffc66e541990ee5c843e6862931d25622975d1c108a61a0c0e9926d252a037c292528b8b224a2a93dc5eb0d3249ec9b1528ba5d62b543fb8745251633042e498f6a5d70b346088c5106be02b493b813d0b224b7497a88b50e961d34375972ca5734ae419c465f8dea1ba437786f70cbd4a2e0569277251511c6115993088d711c4330846a916f5914c68975a911717c42f786568cd313ec33447f799c633ac1668c110d261adc3fb8b3904520da4628839510e722dc43986ed29f921ce3b386e7116d1fde6758693059a30445e9969506ca1c4c45888a90fee218c8cc8b830462314435b8693059a30441ca9289283221cc66e40ad815a33a44598ce3059a3044b4a8bd2815b4bac67188c111161ffc1668c11015a33ac35b8c51072a0d749448333066a62e466e82250cc604cc5c18873a5ce0ecc56a40ada5d6338c44588730ffe0b346088c5117a60d64b228b832a86321c355944b15aa5fd41dc8cc12e6a50fc65297850d72167c09d8339044a198c11492e71672337405696c6ae6b4bac3ff82cd2d2e3042aa1cbd318a21ffc1668c112a862b54a25c3932895550e3ff8c51059a30445e9964517065e142cf83b519c61b4444596e92fea329466098fd25822ce415686ad0462550c151826b015a0382b63c8a70c563352a30c2cd06ba3042975c2cd18220b6c5e9432785b61aec15a975b2ff60f44a728287085607fc05e811f064d49fe3498748a4670b34608839524fd20f693b88c110a24bd41ca92ea87b3189c31183db2df102b63a08cdd0bde28d451886d1076a5e14118868d107a0a8c15582cb096a02140568197063e0c74a82960307b120f636885ef0e8208c434681ed03c21d0427d87210bde28d45189461252a1c241729505251a0fb465286070d7e0ff49198629107a21b42ad926f326e147aa30ca31146a07b4a3081f303d222241da8bd32d8e5cd4352878aad8f008c2f786d10e820b346088a3514621aa4b63868d2d6e522cb75928d19c613b462895e9190e32942678359027640caa30c5ef0e8219e4118823d252a1c24b9483ed2a0950fe1668c11072649d6b748ad4a4c310fc32c4dcf843607626d3c2e7047e0d52166c2cd1b4e531a166d945075249d459c8c5117060abc6d382cd1b9e5814bb8901502a23a6a6e7cbd31706373c67586c524c249d459c8c51055e089cca28da7059a28d451882e124ba48f4120823f19821c7cc2288bf0fa61f6cb83977b050e335464381e12f565cf418e4dcfb28a0ec45c1926124ea2ce462882af044e0b34a1f83212c0a5ba4bb88ca51b9e0f4440694610d2e338aa1fd94507622e0c93a8b3918a20abc1138da7059a0b8491e96e9298a330465283170b3e13ec22486c703c20a1c3ec926f2e1e4bfe0aa8582a4c349d459c837318a13b0e7f481791e55369e628926119d6369c1d899429b4f4bfc6748c5124c233ac166927516721d0c67182bb1d8616142c78c871b4e568c0758345068e50fc16797eb303b05847c057eba3ea5e765388318a87f1b4495594d72f3a0a9a761d2751672314467182bb059a3b0ca1f90d12f3b194c8fb9382a87f4bfc2cd8ce89d8749d459c8c5125fe33a49308ceb19c60aec1b982cd190e3b0c0478eb31d361d5494082cea5ff31449308ceb026249d459c87450b22612c2cf92ff11524a9c2be979d0afe13ec224981ca4c328d451892610b7a16d456a8cc1027e050492f959c9d870b3493a8b391d86321a6d3cbd3059a49d459c85f50bde077466a81cd1b4d49863b092610b22163ca1f8ce8a4c30b3493f88bb24de1d8409892610afe33a4223943f990e4fbe3c493b4a4ff4a8c3b5876925b23294362871f19ba2e0c9528cc08c335bd40ee42cda4fe49d41c682cd170631449f78ceb07362b54518949d298e04c411d838f0e861864660871f09f616d4a1f92771182647496c8ca519ba5dd60f996e6a87f160cbb084430892321c65286ab287d18661668b8305c231449f78ceb07362b54a638141071e28d4518810b272e48f4c7694b503c207a40f68ca519ba0cbc9d386c30b721c7409787650aaa22fc1fb8618adbf466495384fb0b6a62849ae53ef859a2e0c368888905c249fc11d8c51071e49d41c6875327de0c5c18f97eb05454fbe6718bd3167222b40f993ef19ba5d3466a54398d7e48ca93fd6df059b31441c79275167209cc1cb8399055e2b5467582e117a60db493f834f2e66063418c831f2c0a47d41669774a4ff49d41c6994b24ea2ce46288bd306da0e5c56a839919d65ba46528a31293a0abc1138273071e) (q (ReplayFast.packedGroup 6 0x33f40f48885246e1cb4314867b0d061a142618b43164638f457c8199054d2d0e6628ce1114e32a2152c5ef0be201c41524b3f97821e0c34285ef0be210fc32a82152a4262640d78a7c964737642f08dda83d317c42f786510e5a18a46a097a70e061c1459f869119222d0cbad8b23007e10ec2908655042a0c6c06d925f19e633845c698bf03d2029c65a4cf3967e1a4434186730d6a1b6c2658482967f17bc2f88b3f2b2633ca5a1c6830ce617c43488c91164611f426586db0dca1ad415d8b4299231a446488ce11686136c15d86e499231a4435a95950db6136c59e4b23992256545914cfd8f0617bc2f886510e5a1c0c28f97a70bde317c2f887830ca21e1c62a80f1163e271c3968bc10c52350438187050876148432a82150636036c92f8cfd110a20649d68bb099fb17c463386b50bde317c34886dd317e0ac461d8b63014e07a267bd2cd0a3d2f6e2f885f332812f062f885ef0f06194410f938100e2110416b873901e21e1a3c1d7a717b61e0c3c44b298bde17c462f862b18cd288e5b182b1163d1e0ec5087830e761c8c38286fd0be215d42b693a919fa33dc6f78db71c4e00dc1018b291aca377c0248def0be2288c08f80c518ce4c9c6244b2999fa33dcc508db70f062ca458f81cd17612ca6bd387830e761c142b686fd0be215d49d48cfd19ee2ca433d8683178213d42648a2305ae084498f85d09783033c5114b299a7e389c33d86830be2130c7198491196a30ec594974d17813596b1182ce99fb17bc62f81b919b133debd385f10c5664f25edc5f10e6e39445ed863b0c5633f25edc5ef0be25d2467b4aeb8db2378a3c1c0f12fd617c407887832f4e3944c5097ff17b635946a08d75021606a45754d7581b600ec6f89713078a382cb37818b2745359638285f10bea0c64a81886b1ae92f6e2f785f11ca236e46f88d6505e62f6ac50d7a70bde17d4b0a81dd01e25fac3c18d752fff1e0c2f785f118be319c31597ecafd71e1c39b56238e0a588abf2c5ef0bea097cbf1c21703b15806b008e44afa71d7c3c357a798da06e4673577188721482bb7cd1902a23612b13c0e32c4d5cf639c973988821952b9ac5ef0be20a96037865483d319ec34281e905492f9621e84f497c317bcace4bdb97ca2f6c3168be095d72bac574863315c95cb60aa81651d0d5c867d28f8904fe3ba2b84c16102ca39c2b80c4470892306a985c43d26155b1e3d98100ad2f0e6415a90d6ad2b45f42ee918cad07461c2f2917cac87084ca4e959cab1343bc84a82491da9523ebf2834ea57f0ea495f810b05a65fd498485c930521cc4a478506a72f0e348d842138752019c01d803f272e4afc1099633065d55561d49397257e084c93e959caa871aa43248608a2ef178c2f09176a9fb0abc15d8944981b303444d548d8ada140409581272c661554b098407242151961af874ca87b13eca1e5169a2f23d1c2489168a8c33d04a25c49722c91fc638587f0a2df46048b784911e99510e367844f099150fe2c498c124de1e44a1cd3cb0dd6321aa19d76910994bc676a905102ae3ed2975c6c331e54a2e36497d0878710cc21e84be877f4ad450d98c2877b1c2c34986b70e2e0f0c94583bd077e563a945c3c30e161a4c35b87170a9a5c2445f83c92aa90f0e349870b0786590a93ac6cd03e60f64a444ead86fa49fa74ace951d820c2475652338b6a169465f51eb844e4bc2798c04d00a215624fac9f513e600ba759c2e30e1133ae0289682858f081c1634ce98f121d62671c2db2d2d31a605681b918d1030645d91b9117a1fac45f87d326861a7411482db06c255c438a81cd275a094417d80c105fe0e5430184270412046a3cbd6450f2e5c1a66ed7a723d5335622394329027204c02d48738d8a21ca660c71f31453296a46940a990f16349e44c51862e062c18d4c1182ba3aca5e9c71327812e0e0b98f30967313ecbb74ad5a3760ce250dc43108250c9e15682a0859b1c84a1c40ad859a30441938ceb18a20e5409d8bd329964bd44618a1b19ba02b46608b390b3e16f42dc8ad5194a1404c8f4b3998a20c9c9198cea94372f4c628832719d60b346088395143528d622b80a5099102b61938ceb015a49dc1668c1118a221861ca85b50e3e13ec1ae813b0b06628cbd347d986c61e5609d9442864f4a2c67482cd182202b493b83270d56321c3ca866f19811e563ca8ca50fe60e3c1668c11251633a419386a519aa338c3568b3918a25c045e94795a51633a419386ab190e111c3528cd50bd60b3460886ad167208a4671868f0d7221e4441879519821f6456a969518a11f66bfa8b8305624b023cac327251633a43558c87059a304405692770cdf13ecc4b4327815a49dc1668c1124ea32942248327170619bc56a97f50f2a3302337c66f16724a2c674832717061b44a4487d908a6114493a8ca5089203c439f8a35146221842808a33aa0a1c22517c5bb0afd1f661938b8324ea329462880ad24ee321c2c7970f19825fd4ca1432799c649d46528c51059a304415a8327190e4b0444191b92c8a2f4a193cc51059a30441c8822b19c649d465286b9089228cc517946125d633542f5869126a621e43fe880d0fb2220c19398b8a5d719bc59c928b19d21cfc51a8a310b360fcc9758484a6a717acb9c519f845651949a9919ea4eb31440d49274a8330edcc1448619982) (ReplayFast.packedGroup 6 0x1012301ce131a7e35542f88e190e7610b46f792cb1086159429496d51c1e14d45388d6a83d307a430145df9c3618bc34186730bbe480c240859c8bbf18bc7098e110bfa026c3bf81e9015a177c70a462f8bfa026c3178e1b0efe07a405687a78b1638522fec5ef0be21c8c3288e1b0e4638642fe8e1503d21e2a317cd3f1aaa1a0c33985191c2a11f42a745fd8b1657ea04dce1b01361c8c3c4454f8b22162c2c78c888137026c3c48e1a8137153c70d878701e218bc70c85fd1ad603c40da87a71ba6159c59f8da9040a584416782730e6208747098d4105ae5b3c3d4809a8f4f1c0c1e683cf1bea379c3aa8b288c5f36dc3978dd3079e379a2a7c54f0c5e38642f785f10e761e9c70a858b189631343158c4e8f0734fc6aa87830a3238523c1c5ef0be2162c2c88cdf19ae18ac672462f9c3634fc6aa91f51b0a05540a98e15236e37d22fecd3f14e235522a7ce1b0c5e19ec34185ef0be21cb43978e131bce048c2028e110852153c6e99381086a383c2f285fd1a62130cb1245fd9c22031c6de8d3f1aaa36e42fe8d85242a054c1018df52fca36a22a7ce1100b217c42f9820701921e0c69885fd242a01240228e0f0a9e35aa3c1ce110192081c02192150bfb57e4b08440582465784152862f00b234fc6aa803b0bde17c421f91f323c238fc27a86551c1e374c256821b0092107c6989611017648520f4cd1902c638a46fa40599a3201640b28e1480b334fc6aa851900b2385c2ed8e12824b012c6dc40598f4e384c0f48e171a7e355401d87030bde17d42fe85290aa63cc4b298551024a036c254840524be34c4021805901e2166c68c8033016e49f40ec96651b52033cb9a81211ba63864100878300ad49f668c80b70066010c03781f70242015c3c195371c3101663d387031c2e07a42fe85512ca612a46988f311a7e355401d855301b6497c03d84890a52384c68c80b700b21ea4b2a40599082016439186038f16386a2fece130b0a17bc50d8e0f0a5e32ec93e8cc30c062cac2fe81c91a8517f62f78cbb0d321c442f88cbd0d0a19cc13783570e9e22c49a185fd0c5632fa301c5ef19761a64388947911624d0c30181cd178549f6078859b1be2346250dc5f10be6286a6f8cb2b011e31f23d3cd3f0a3235520f4d76f261a384470b8d3f1aaa00ec06e85191c2604840f48df1107e1e9c3d7927d009a589c92f8d3100f6595a93ece130242385c93e81011ad54c367088e171a7e35542ec85191c2537c67088e171a7e355421485611be207a406d8d6a83d3385c69f8d55007619ec34185f10be614a46f8852f1ad6383c0269713082e07a492f527d9a7e355401d817d030235ac698804d2c4d36f602380431a6236f48d9c211052649f271fc5ef0be207dc1058e19087e1952715c26b070538a63aa8e1a9c4f0a5cb274d3f82ba346204dc5f10be601c406580cf1a62384468c809b0912124469f454f8972153c20b4df18a5217c42f985330a6e384cc888e0e9bdf011c0228dbd061a35aa3c1c4191a8210843c18e0e9bc704549764dd98c5a18ac6344dcf8096013c1554dc38dba495493f4cfd99fa013c33d8685075a4c3467ec70519f936e601d85f50be6020406e802e9b6f0a94ba54db182ba342257ccd6102ba348a511caf9144631b26d1ccd90c56339a6bbcd77085a10ac7154d77a9d238fa6bac5ef0be64f626b2ce330c26370a6a1c6990e225a6ca1d4d41884e10b47094d3f8822383a67ecc192e4d33de10e973e99e717e46d84c919ca2386c2fc8db8983304fc0a0925e978330645fc836b18e52d0e0ae81511a8d2cfe2f785f52fc52ca6398851e964708540fa4819a75a206445791be945f2adc0dc8ad89393080c1038da090d7112451747838be217cc2a384128acf1c142f885f5063221aca81430b8e42185a0f4c0a50989072e6818d6f08c635aa0cac1952f4e17bc0e587870f1203c4aff872f03d2317c5948b1f0f062ec20f4c1cb0f0e03c4bd385ef0be206e466c8ce117ae5d3459e41cb832a17bc2f889c90ca24fc4399843f27ea06542f885ef13921944aff93f10876584421a84190e461ccc31481e92f4e336451f8ce117ae1a4435a8e411b7238a4ba681cb167a03c467695191162218c36e82c102420f1c2b38e0b0a6a0c2c6bb49c983d25e9c2f785f1037233648d98ce08f0707346db41e9832a5e9c5948e5118aa17bc2f8865127e21ccc21f93f4832b1a142f786730be21e0c3288bc1032a1ce42208655043653041358b1f1b72378c1248d28832b17c42f787830ca21cb45e087230c525e9c2fa878701e2373c0ca8c5f18ce27244e28b1f17621a4435a81cd275a368c6d08db11032048c15e8207110a485421486da832b1e1c0ca8755178237220cac7830be217bc328872d054a57846a0870319ee1e0c5e085f10bde19443c386730ebe03c467e81e911061f3c8dc872d2f4e1c1410a8317071e06541d38b4316460aec59f85e896870d5c0788b3d2faa30520cac1950f062f043c380f10be217bc3288cfd0e5a2be45918d42832b1e0c5e0878701e217c42f7865119fa07a444292370e5a18a46a0867b0e0a17cc0ca865500d2085418b831b263e0ecc083810b15f2497cb3e8b23146a2d0a0cacd410e0a17c42fa806b00ee2004083925f192206540519596992301dc400810b0f0610d421f8bc10be217bc328878701e2))))) (q (q (q (ReplayFast.packedGroup 6 0x1f7403c88230b3e5e1448685a71479208e2de85a511e91f762cf97850096014441187dd13fa477c41c83b32cd6169c52047dd80a2167cbc28823009e16ecb3583b30fba16cc50a483f809e0134383831e9073013c025868b0cfe0aaa411c823107216e42da89e28b87170c47885bf11d9170e2e085c313c520e6028804f009a167c2ac8707063e0ecc41bc5bd0b7223b2411c051009e012c026859f0da65aec15583b32c9216f42da88f08f7b085421a861d0ca906ee3de81ba8fbf10bcc5a4083815e009c0128083010a482cbe684108f4f04fc17497268c8f10c4b40463985260844c704631852658f4b16861f2d9517a613e82c2858b1b6421582c48ad315945b1839316a515961d0839b169913a639f8743070d138e2878708886f18ec35b86990e2e4b0c45f969329ea4d0cad2440388064544248914a8807125c2499148841b007c07b41e58e0607942aa41e9800a0f8c90141e588624c720e8d61d000903ee682814f1a01016e1e983fe80b3079407d400580b2001428b851b1c11001602c8005087617c42f7938100b20834002843b0bde17cc28e96130d0a19ccb058d67043607a2002c437000a17a410285650412016cb0597e51b62352a02dd5ff1b4101060658e26800b0164106851d000a347c002815d1ab9001600285e500b208346ba8639000a01641068d750a3a5822002c56500b208346ba8d770c62010409083210bde17cc002845b07ea147403a87a70806015c294805b1aae34046a2852f1ac258ec5a1405b80820484190840300ae01d40a785292be2057468d85350a5e340cb1d8d22800b01641068d752c1e083402c8d751aee15942f48631000a0104090832109c6100c0e8805b10460544274851d1aad13a66ba851d0912356c6a384e90922123c36c8d2d1ac235342b0c0cb2d85074602081210642100c02d8823107221140e844e3841a01646ba8d770aca17a431880050082048401a805b104620e4422815d03a3048402c8d750b0a17c468e8d1b09d2124436c8cff1a1e032c10e82d723660b542b095fb048603c4685827307fa07443238d4319bd100e01b8033119101066b8830d2635001609080591aea00fc2f784030f4e1f7c2718837104621042b48041000a14746ab8035029e016c6c380432636589c69940059022547400284010c5a285a3efc52900b235d470f852f0a6a38c46b781272c7636240a7851d1ab51e9e02c8d752c1d100e0908561107e206c3d380c7018a34dc70f8dd7080646cc6b247a78ac2210c6c296311c3d18c602c820d1aea17bc2f885f3242210bc927848907ea14a428e845b0f4e583c31847a7841a016428e8d750bca582431cc15d1a3918c60908d851a3a05746ad45e9841a17a469345658aca349c2b28d110aca1cec68f820d00b235d439280ad0bca34722b2c20d0aca17a602c815d0a3a358a2b2c20d00b215940ae851d1a9d15962b2873b00b208340ae8b290a3a35722b2c059041a35d421b815d2c1110de02c851d041b1c0c29084371afa05940a88d9123ea083421b81b3036e06ac38180590a4217c4019816502a238ec7228ded1b2210b4392820b024a34e4021807d2d7e016c3d488392cea1594244921114e234c221bc7030a4218e401980bf02ca054471d8d91024204948fa8d391bda010c1068e45085a1c941059314841b059438180590bd210dc29081511b22049469c807d23ea37b405f85ef0be60fd422d87a7041a57e46ed86311b8a27246d9827d04921f7cb1c46398e0601642f484370a4234840aa8d0523ea18e46b3864380e647da31ccd111a3e349c39d8b28841b10dc2f785f1041917a62f48e3b02ca347a2f4c639018e01642f785f30ce61a0c24183f5085e106403a8d190bd2048432185611086232c530816502aa47dc6824a619a42388c01981510092364496591f5041637b2465c0590bde17cc339868309060fd421d95e28c8718e402c85ef0be619cc341848307ea10bc21d841900ee01d468c95e30c86082c10288c9119605946f648cbabfe367c6d58535061a35a2464cd092bfe3442321c8c90bde17d432181db1ad9232602488c88c87048406385e92596210c2b487230c8653b46b54643824a190c464ce2302ca346a321c5290ce61a0c24185e90a6a14bc321963b1a0605946b946438d0619ec2618d3b14c2180c72146399c5a059468e4041808217bc321862d0c72232402d4643808217bc2f88a451196190c02d4d6b9ad60554af947ed8e2a1fb26c2c42909c64c442b047bd8f7a0b0a6becd1f0bc234826b8c049008e36fa698cd311c4535b601b80331a1134de0638d369ad736346cc87251af935563aa878a9a83035c99b4d3f84424832658d5fb01592176348885c995b32c46ec8cac9a6338ec29a8d729a331c0c2f785f32ee20fd2575ce5115d638da644c6bd2b892cfe2c58591194d2ca639280ac8bfb17f4530ce31092238921fcc3f914c214bc2998d6c94c3388429b8d708f4f17bc2f893808f071d542ce462f80da13d2301c58f18e917f624984971c3d177e2b0883f0f5e0402202ca250b1229820f4c26b0719026e096966880b3386c2fe809b03d202b43bf805924061cb43c18e1883d31e9c0f480598bbe346405f80331a7e355428c8e13024217f402c84051c321cec30195ff040a36a2202c09b1c3601643b98e050bbe17f43978de7078a) (ReplayFast.packedGroup 6 0x545c521484181b21d84422878501b2211401e91c1108218a4421892914a218b44efd51714bd24a606c8841108600f48e08929143218ec514492981b22104421803d238224a406c862913be1a6431693332a2e27ba4efc0d913da346c9994929908618a401e91c10b1250f44948a07148e52843198a42925318a431d862d141a5284aa648438c52211401e91c1015a292c53587111086376452d94a12b86283a421c84514d600f48e08a4b0d3202b499989f6908300f4034806b2382196c01d82ed9f7e057477040d9807a01a403580d905da210c4ef91c10cb627ec5378845007a470452a870d00d201ac32d8a6914de29cc4f0803b007a1e047df909f07aa1614c4288af10a621044b8484580ce00ec01f806b1089210e06c82ed14de210cc638a5500d201ac32d8a6913c200f45098a57125207340478e9294af0364534806905da01ac42198c70cb629bc4f08a132a2e298c35a89fb14aa1c3434a803d04621ab413589c7055a0c8cac74a1381b225c24fdc0d905da29bc38c951714c5210e06c8a6905da29bc539870b13c2111c2c68c87115e22a442992a7108527860338065007a00fc034806b0c5218ec3068a56908703641768a6f0e16019c032803b007e01a403581a70af613e4378884287ab019c01d803f00d60f52422c59b07ab149cab0852485db036401f803b2c66284c033806500d201ac51e897113c2277c9e6927711660bb452b98c728fe29ca176c0d913c2277c51e8a6909b61a54032806b09ee00fc01d963314264f344269343109625c41ea83b309f6006c2fb8715108a17fc9d6892904620bb4bba96fa85db00ec034806b14c61954bcc82ed1f65278606c803d238229544e48a730d3228f42c489710e2a0f541d9803f007658cc50985a1032a01ac422933d2b8207344fd89290da602a4118954529160aac3c38dbb03e64e024e4c065007e01ac2cd86ab08fe24364e484848c8317ac99044c7849641ca1eac0d9147a24340d789c681b32d4c06c98111a0103665308067007600f401f806b19fe342c26385010af2149c2c280d9141e27dcb879277116650ec52591c10b39036667f8d0b0e1600ec01f806714c201ac26385010af2149c2c28b53007a0f544f389e10b424f0c4e691c101b10f565a983d50b3e5fdc2d188f487ab33fc685870b007600fc0338a6100d6131c28085790a4e161401e864114020f549e191c113a1190667f8d0b098e13e4280803b007e019c530806b0af2149c2c2870b16a600f406c860f0d1e56fa263ccff1a1629845a98067007600fc03585230a4a156c2bc85852fea241447588f50e16168c455890087ab28044f38a1909f6649206ccd192fee167cbfa80d913da281c2ae88ab148d03662f5943b115e22a441d8853254e34b44f0855d0e3613ec99f94f325c614ec44986410c5a0f5408980d9098d34b6a1d88b110c61a64c628d2c9a33241447588f511f6162434c943b1162218cc62890099ff2d4c68098c714c21b443a080670076005c00a801b007e01acbfa83b90af2103c29385230b0a166c27c87070e061164b5997f729121d543a8859f28264f9c346814b044a3464698897d123204ec1b38cfe9a6311249bb86b9109a4a9c9a988551432292c5038c772df9346600b80150032006c5148c6913ea28345238a590aba521a685ca6116a6019c01d803f00d6242451b89f914d65fd42bc8a110a4e157438d85a90b0a299401e803f09aa56342f38a5110b2183430788630c521a3cc5f4a61807600fcb198d0307725accc0897f70efe167c530803d007e267c4cc89a7136e270427d85890d265c3cadf884d0e22218c4d798bf0c521832530ca61037228da530cd1d0b3e00fc01d963314c2346411d83771a15347634786990d265fe45234d0b802e005400c801b1a3a1c4c6858a2913ea34b6ae08a0c9a17298468c87132a3222a445992a70f26342c50089e109aa55ec27c934a9a17019403584f5007e13eca388d0b08fe16142bd857d088604c424086af06a134764b0895d12be13ecabd4d19930625f44c6897f0d265704389895294c3019403584f5007a00fc1af8a611a16470423f85851a3249dc459943b28ca346e3498a469a3334444f098d71401344627d813b0af9342e4e889cd139e276427d86932af5298634f858d088e519445488b3254e1e4c9d8857b1402283427c8a609a072d4c680c8e1037223d267fc03b26c1305e349874c96a706a45a6c1ab134d2ca626d943e94c3136c9a54a4da5c219b460b4a178e0e149250aca4d0af9278e357826a908b18a4a8b88449393113c27a48cb9cc605447b0482381525aecb7347dd9312631c4c843618d321a8449041a78b3e5994b3387dd00f2208c4f180a906c2069c2cf97851426168451e43618fba01e441189e313920d8243bc0a90da60ecc15382a10d1607cc1df43618152006c2cf836103e6104c1df84c1089e13da3e8c5eb10ee1f349cc436181520ecc00d803d0b3e5e14b7382a1044a1a2c118823b055a0efc95a83132a2e5ae431496a5119628541b087d1123528562da8a069393208c4f180a90fba01e42cf96652cce069e4e481a693c71f7403c88c90fba01e42cf978513f6168c51e49c98426052a465c9710b4a2582464c5a50b72279a422ca690c56298a3e8c9290b5624721b0d3ad06c21f42421d4210a45210617987289047)) (q (ReplayFast.packedGroup 6 0x47cc748909902d63dca4efc065018201a4168803d143224fc4908589056241c2467c065112a030403482d1119e277c50c893f124216241588ea093bf2254032803f0e2218ac2fc89e11d9247cc31048cf912a1d143b08065119e1c4431585f913c218848f989de93c32884ae18a0893bf00fc3c3915c919f225435b8a19140e248438f824d252d226e11a925c912b25a438980c1128a1b144678a290b2622a48cc91db112a26344ef8a0d0e3e226a4efc0c1128a00ec01f96332c8631a4480871730d924a6b19898e922f030401d803f0e2e1c7c4a496331271233e467803b007a00fc4ec8969124647043578a470d3224a448b87170e3e31a44ebd633141924a60608945073226da48bc7130182251436296ed283e26341ab82352c3521ce1158872919f030401e894513b225a44db822723820dc48df82af2dde291a464c70b0e2625aa44dc5ab0ec922561cf9498911f4b0c91d9884908318a4c57481982160c7237dc927318e24822fbc03d007e1a9c3074333a3361daa15ec6b70db909160dc8960834f1adcac340d9807a00fca2240c1848a036401d803f0df658cc15e8a110e3e210445f88630182069c51b8333124e08c453286b70d2217dc314862b13bd17de01e86db0dba136c15689e313b90cce121838c834f0af406c803f048a00ecb198a110e3e210445f8863007a2944532860d0c1e1adc314868f0d521b7449382bb1381030615e80d9007e091401d963314221c7c42088bb237222fc43885f712de233c034806700ca01ac0d38723006200f48d8899105b62064493822901822944199860d0c1e19241c783a10c5219e452f8909114e2254bca89f8908301a4033806500d6069c06c87650d6e299240cc0d9007e091401d963314221c7c01e82312ba65e24b0d8a6513ba0ab434786b70eca22fc43186e109b628da2fbc96f06ae46c44c8835913810af615e803f048a00ecb19881911361a4c42085f706ae46c444782312c361aa45cc89ae8bef1d243a687130b12258215ec819048a00fc01d963300d2019c032806b034e005c34c884128764d8c2c283570a4e14948d887071192006c035841306ae17dc06c876100ca00f401f8069111e08c4ae9978d2c3619543c384f70ce254ac2e682bc9193545c8cb81f30e660c6c18b83b32a812106034806700ca01ac0d380d9116222a4431919925b2210446486b731f264a448d838f04624b9a464c01b2df601a4033806500d6069c06c8a0d0e3e1da44db838f072a17644c648419192036240cc245007e00ecb19806900ce019403581a701b2206442092d911932824c7c8a58908300fc122803b2c66206406c803d117e22ec4318791237e259c35e884112c6183431489692b0e255a420c6a10e224d8cbbe884090331a84122806900ce019403581a701b25a94a8b8629103222fc45d8791237e25a44b186b70e225c749b14819912620644b498f912bd224e52398f9140d1bee46485eb048a036401d803f2c66272437d89d1139e256c38a889331f62762449c4fb01b21c7c4ad88bd1176224c93782db12f6531c098858b24311bee37d803f048a00ecb198a010372267a37dc0d90df6245c35b8a28922f111c06c858f24e11bee06c871f0bd601a4033806500d6069c00b80150032006c27d84470b0e4f2c93892770d6e1b0c35e88c10ed20e3c4b489f514b21c542ec86fb05b62632464d8c7048a036401d803f2c66272450389d5088e28642c392710d6e291a463c2ad2485226e01e803f148e183c3548922908b1c442c948438b6a16945004841a37e1d241b489529047258c31d89688d37294431d8a648b83111c2c69270857b42748c8424580d201ac12285f70cb621042e089d1048a0af438680d90e2e019c032803b007e01a403581a72a2e275c31692d9117a214c393933f0ab64e144e745c1848a0af406c85c10d36156c41188c92b4e28a2411c06700d6091415e85c10d3615e42ad870d01b21c5c42187271146226c438919910464a94510482381b24b64944887b112a167c2de838f07ee078441188f4908718a431694a114411a6e38680d9007600fc2938585088e1c5c29184f90e0e140450085b524e2509c2bd86bd113649dc51088c12f51176611d94c705c24a940f996e71171170606c8245057a16942e0869b0d6e18ec26d954f30f917060dc89b6857b21044ed80d9015a0f542c285a5088e31a435b84db24e2283c280934b10ae21549379199313a0ae637892c2848b210c42080d90ec2019401e803f00d60ae40568a4b13b6631c30787810d1e1aa463484f7048a249215cc843108203643b08065006200f401f806b0e2e17644638a1913a2631c3078781146e0f5433b86a9145213dc3858585123a1adc92b9479055a0ae415e88af115256244299199099e1364393872930fa279c09180570b3e170495a88f48bb3036438b884310821d84032803d007e01ac42298c70c1e1e041ea868f0d5213dc2c2892913ba245c4ec870b28f21adc92b88af11520ab442991992b121c9c2ec987c925300f401f892913c22994122c6b709b63b5484a91551c6a1b6c22f82452e3d278638b803b007e1c2ca2e88af1152214c95387270ab6148c27c989c9253249c491945d0d6e136cad948459086210406c89d5148e1adc34a84db0db622048cc85a530f9210e01e803f0c5218345258a470c66) (q (ReplayFast.packedGroup 6 0x5ac0dc8a1c82d7224c122822b07321b14060806500d20b540b5803d0bee1ab4135868104260ad44ef869108ba22fc45d9797237259144b3445d9126084c060806500d20b54122822b07321b140b5978906ae202c44086912eb618a4bfd958113be6114c94871f091617744f38a21294228020b5c893048a084c1cc816b08ba1bec48986912c8a1ff497a886311862474bfd85dd32511176449824504560cc410982b50bee631c362869706b65904ac087cd1102110cb9897fb08ba132c22f892913a9117e01f86ab09010916060806500d20b542fb803d048a49a44644245912a0dcc1098893056a0304032806905aa00f422f906b0b62073412245b18bee0304032806905aa224c10982b508be00ec7bf803d20d60e6486298c70d8a05ac3ee896314320bcc19983a90b6223ea22fc89304260ad41cc80c100ca01a416a85f702d600ec467845f0fa21f72467c89304260ad41cc80c100ca01a416a85f70076254c3e8c7d11f123a9cb4b81570682407a3e8c03b0eaa4e0c1a08b4688bf084c34b8893044e0ad41cc80c100ca01a416a85f70d8a00f401f8d532e0e07343e8993f0f9a3a2483684430eaa1d4c8cc845f090a41c44e885d73251084e060806500d20b542fb98c711261b1401e803f148e084c4c6926912d2248c1b682270d3a354c0e694fd327e3a24836906b0fa21d543a9845f088612144ec42138426224c01d803f12d20d644ad871f13ad084e4f088cf12f6233c10989e10182019403482d50bee224c01e9269124646744b448cf84262784060806500d20b542fb98c7112605ac01e9715119e1f749348921233a258a467c21311262784b8a85f7318e5ff44b1421393c21c5c10988bf10c60304032806905aa17dcc6388930d8a00f44db89af0d2218ec36e82b1122a5e249348957119e0d5c4ad421391261b14c22986d306e23841cf897504264d744cf49e180d201ac2fb98c70cb6224c4de8c6914960e644ef8a5b13c26114c94871f141e52842dc89f693c317dcc638a4b137a0304032806905aa224c01e88bf0fa627844c79269124a5c1c4b549e1912626f445d91b92c8a25aa4efc69107321b149699253251125ee38b8893131a25a4406c36312b517de2fb80c100ca00f4034880d05aa25ec83b480d82d6299440688928bef05ac53288930bee203615a89c08bef25ec0b58a6511260304032803b007a00fc03489c105aa0e647c4896f0bee0bd4179892707a203644068a5110c61a44c9f82bc9393055c80f45f792f605ac53288930d8a0304032803f00d2090c1138697039a0b4452890df1d4e37844e485f71106277422f8878939300f401f97f90c1a1a3cb8b498988ca43624bfc2f505e63aa24bdc7610f0d256e16d94fe9253224c11386c512b625ec9cc839f10161f3248dd8c70486030401e803f26a2255c4d7869d039a1f4483590771d1241b4221875508be4d5a48bc75507a9233e449816b131e25d43ee89530e2e1c341918c0d0e5123260dc8982912b24540dc891c912703044a280c1125605ac4a798c7127e019401e80690d6e1a4448b8893039a244435688c9119e0e0416a8894919f030435698c7127e17acad1961b126a089411a919312592326060835706c6586c11a892c91270304032806905aa03040b5894f122e1adc01e889312221ab4934889584d624b411295991261224e060803d1126568cb7989349127030449880c1007a0aec83b8755139224ec8388587126921ce01e803f2f7d21163578693007a00fc133978d055a1214240858509965abcc42484386ca164a3fbc0c100ca00f403486af046a170616a826a8b270e7c439416b912a030401d803f0b261704454919902d624d44e898fb139e58cc4ed87170a9a61b41cf88e7042625ea0b5c5c11152466495388950d6e030401d803f02d624ec9ae970b140223d4b198213015a61bc4c1416b8fee05ac2e088a923322254c7d92a7007600fc2d2993530fa24a44bf47f78b8222a48cc8895122e1694961416b8b8222a48cc889531f61fdc0b585850d261adc42288430ed64aa4170838f02620d544af82352de2246a422c03d00d201ac8e0803f007658cc32d87f70e8a1d843c08c912b391fde01e91c10b8222a48cc92a7112a0304033806500d201ac50e98fb2e1664d450388fb2aaa26222e0c59302d6161444a803d310a50ec389895b2382258a2c9c5c1108a1fdc45888c90b251fde032806b112a116c27b85c109b61d143b088450f023b5401f915508be00f484a8e350d6e05ac2c287f70d26030443188750db61b8431485f90c1a292c49f82770a9921162e088950d6e05ac2c287f731f6136c34980c1007600fcb19893912be1c4cc86899e8fef136c34980c1007a00fc45f88bb10c61e4436d86e1108a1d3431482ad06ae1834bc4893f056224822e0c8950d6e1d8401d803f11261fdcb1985c11401224e060893b02d6161444a87170e1662144549199308a269a0b5c3d502d600ec01f85270ab62254b198843249a63e45948a0082d700ec01f816b13a20f54b1989cf2b861c4c4ad416b807600fc0b588432c660f520b5c03f08fe132c01e91c1112a1a4c01d83d52c66224cc57862902d5224e44a888311021e448cc98f9112663c4500416b807e00ec1ea963300ca2254035847f09ea113c24286af0ce200f48e088cf13be1c4431589e10c42) (ReplayFast.packedGroup 6 0x304032806905e6117416a89c1056a42f222ec45d00620304033806500d20b544e0832f056a03648778a510e5e17e4876445d80620304032803f00d20b544e082b521b109d6267869500ca01ac00b845b09e205ac01d803d007e1c4c13a87490e8e0f54233908d05ea3e9a1eac03b007a39a417a8e8c84f300fc79b84671cad09d626786950d8e1114032806b002e116c278845f002a0304057816b003201a445888a9106a218c37086db0c5209e424d8d3507ee6184c03827503ea3c4a13cc4cf0d2a00ec01e827f04f209f4c308dc11c0e35646d6830905e637a21b8c2b12e09005e22f816b0062030400b845d2dd212544a788d3127624c41ea83712a3222a495391db0bf61fcc49c8589279a4b7449a87f7125917ee0608495006211744988017055a00f41ea82670bef0eac1c34495802e117415a96e9169a238222ec495136d005e22e89b70bee005c0b5845d018224c4349838f2dda0eac4ba40178fe617dc22e86cf2dd21df43bc859f002e05ac3898031018200f401f89b71262267c470878b0d26615439793c112ea18344ca87f7135e5bc448a4017802e019c086816b01820c641708d1d12622384c2a89748bef117401889c088bb5ba422e8031121206bc51b445d8d9e05ac060801900d20dc424a86932a3222c445a8863101e17dc1e883212dd217ec0d7893b2dda5ab422e89828bf7546445888630d26030400c806911a65bb4b5688db08bb18a40b4845d300e07d22fbc38f0c2206e4060893b072e23d224aca292dd206bc480416b82d625c42fb96e912d203044958957056a019403482d50d7600c44b7869302d625c401d8015003600fc03580af12ba258427a84d52ff63c648778dd511061e2cb19895f081e16a487090eb092a1dcc43c8283219d17de3e888d68b8313541fe91648b630e1cbc4445d80ce005c22e448b89f6160222ec3ab25260b84b45831884270e44b76416987564d1a018c03102d2255a018c21300ca01ac018848b0eb61aac27b80c100d21ab41688169318e00f449889af136e24544ca81cd05621172109c06500620304034848b0eb61ab4168893b1452084c48e41698182019403482d5018205a4a7e848b006200f48668ea7049a41da0b4c031007a099c4918031007a099c0608911091600ec15a90cd1f1205a4753448b8062117cc6387450182019c032803d00d201ac3bf865b05aa0cbc133848b0b62249437d89111226248c19182b50c7643022d8d8c708be1dfc018803d0182019403482d504ce122ca7e85b114965a444b545b1806201a422f877f00d6631c32d80c100ca0b5401e8267091653f42d88067065e5d9c41145b1807a41d4752824d2195122e034806b0cb6030449889af12ae24544de89b70c76122a1eac0c129fa0ad448841ad82ba053c73b403187aa1d5c2fd806b0bee631c03481ad0cae117c4058067065e0d5c00b8015276a0e0c0a585c10ef21ddc1c783b70b3e19a42d8963f006222522d8c5b10cd117060608065007a01a434085c08063631c060803087ab17dc1ea48cd8eb2231635683828bf717dc48b41ad8bee245c0d645af8d2216ba0d6c45f118a58fc2fd4031835a24ec0608031127e24c449589450c760c8c88c48c588be4be41db880b0bee0d5c334845f25f20e3ca16859f002e00540a685cf119a16c62d888c4919b117cc63803f00d61aac2279413094a1202334c98312ea06bc46d45b180ce01ac2bc98c70b6228c450c896111ea280438682db0e3619a22d8c5b112d6241450789db05b604f427d8587142916c62d888e7139e04f4464c55d20ad16c611584470b0e2324c5c85b10ffe1bac91148c98df20b6c982813d11ad16c6c5c92fb27961bd422385b10b0e4b8447748c5b18e030449f893b129224ac4968939126a17ac38682db0b6117ee22f92f9076e202c03480670bee0cbc0608017002a053444a81ad126224ac49688d3064604f481641ad802e00540a680c100ca02ac0d6897512a6236ca0b897c835b019400a80c10156631c01889a712c223d44f38323027a025477e4031806223ec0d789ae806308ac01e803f0bd600c447088d711d6591419186c708921ff488490810bf621d2018c031035e2662018c031035a06bc4624895b18e03040188949119a292c4c780ad13ee06b4482480b8bee245c03480670bee0cbc22f80c1003252a417083ab0d92565a2fbc45f0efe17dc40586c92951202e2fb845f0756006403480c103ea202c22f877f318e1cfc035877b0ef2195433d87352c6a224e170831e9017117c3bf98c700d201ac1d892f90ef21954338867b0e6a1d643eec50b238917de22f877f0182019401e80691a060edc2fb47d1835625822fbc77905aa19c43408e2a8b631c6c9fd448b8182019401e806904860ac40e682d120e9117e0b58a3d0372271a201c227039a0de48da424588063cdc79c848f1e69084ec638065007a00fc03582b1143225840e68e8920da4ed427b89d108c641ba0b5c0c100ca00f403488930d8a17dc16a816b136e084c1cf897524d20912109c8930bee05ac4db86c50426091648a82270562631c4d780c100ca01a416a803d12ae073483b824506f241aa22ec4db20dd09161ab87531235084e0b588930bee269c4db80c100ca01a416a803d2f1249a44ab835712ea402c97a88c30b4a64a20b5c06500d217dcc63806700d6)))) (q (q (ReplayFast.packedGroup 6 0x3bdc0b88f050b06053427c91c48cd3012c026817f02f63bda32ac589121516c641b85b1133606bc47645fb8ba629044fe85a30b63162c028804b22d116069e693b91131099612e8265024f12f425a868c81cf049c07383068a935e140cb831e89e312242d1855687ff05c407e400d8f56207c04c800d07fd126e100827b03791256c2f85d088bf14049a2445d8aa2155408585d2888b01c4037865887ab1c6c35c83fd0c661854437849886c30c74a4883188653005432991e0862b02a436983ad27f90c2621e952e85ef108c215914c85a313ec2d985912b7d0a0e5548aa505062adc92d88bb24de163cb87428395622aa4168828315550b46554884d279a2aaa141c5a90d2a20d41418899155d0a1635c8863106a133ca12428389b620d443198bf327609e622286b90931015e064805684eb0ca43da8100848b136c9e685a1254e2154b7e416b8d2e089c158825081b304ec19c40c1802a1c0497e92b6814f07ccb739274812b3e740ae8ebe80d7009c015814a80d30f3c88240678d5e08dc1354065847a029c045403d89b6133c60140318ffe4bd493b88b52576160200dc6ad04ce09b40e081da8033005403c8563043e1cda00bc6710d0209ba00ac0310182019400a801b007a01a4035816b002e02bc22f801905aa019c31480d9129e29944fc89dd138221cc12282b514a21a6c493862b039a1e5c5358a5f1e162644c038095081e4afc48440d98032036400b89cd13b2265406089350d2605aca8c88b110c65fec26a89d081b3019c31480c1002e05ac439824506c203644918911122a2464a8c88b110c6648448e40d982d61c4c060801701b2251449b89310d7250ac26a893a81b305ac033862910e6036413a96f1135d09d6033862910e605ac06c86bb0e26005ca1596f113da135450c40d9848a019c31488730182019403482d502d600c401e89b7148e53f41c6969080cf00640b5803d00ce03644ec89b7048a248c6a991c1148d0366033801902d600c435d80d9138226543898693048a24541bd82b11b850366033801902d600c401e80d913ba09144938d5323822942122c0c100ca01a416a80310fee16c206cd91b2a31019e0608019002e05ac018894f128a24dc49a89310e261ae4ade89110fee0e1c422403f9e3a435414290a480773d3c8a382852171006600b80191332005c0608019126e27cc35d803113f21a7c0b59519056a22c443186e109b6279a00cc2750182251435c816b0062253c38984cf00322444a1589308033030413a8945099e1ae4018894f0d3e1114032806b002e116c278845f02d6006401e8069048a167c01d82f7116220d443184990db60fdc31482d1300e07d44a1861320c900ee22f816b007600f401f806900d642347d382f3220e09e4141806725f2036432a406780ce01a43db428388be00fc0b5803d211a00ec7d382f3220e00143a08017003601ac8a98283300e5e4c20783050a910a0e0608019003600fc034806b03ea10444a190ad0c26452213cc03f0ee64552122c0c104ea2514267806500d6005c22d84f108be05ac033803b007a00fc0348283048a1efc13c908d1f4e0bcc883832f0e5e0c24bc9427984f2117c12287bf018209d44a284cf0d7200c44a7869f00ca01ac00b845b09e20054057816b007a0bdc45888630db618a416897931e1a0c541db8fd1030e234a17bc69f0e261d243a3846707a90b46060803d007e18a42fc87c684f3030413a8945099e1ae4018894f0d3e05ac389806500d6005c22d84f1007600f401f91511da63ec41689090848b030413a8945099e1ae4018894f0d3e05ac389806500d6005c22d84f1002a02bc01d8019003600f401f806903ea10444a1824505ee09e424b8ed31f624244857846708b909e60608275128a133c35c8031129e1a7c0b5871300ca01ac00b845b09e20054057803b007a3c3477282791e26117617a874f0c2656ca17bc0310182253c34f8713007600f47668fab211e0b4623382f50e9e22c443180d90db617e449f4283818209d44a284cf00ca01ac00b845b09e2117c00d942d08220a0ca2591808507030400a8065002e02bc7a0427584ea126c03280c100d20a0c168806b002e116c2788015015e05ac17b82b1092a092422e8e5685ef1a8c1138065018201a414182d10d8e1114035801708b613c40b58031007600f47c1906f1baa0bdc17a88792ee6220c45886e10e92299213ac2830062248c13a89268937133c24d445d807600f47348e8d1d3e0bcc13f827d1d290a0e22e828309371334514428380621174532869f02d61c4c363806500d6005c22d84f108be005406080af00d20a0c69a8279279222c445497d730fe0b544c68f19075609dc796428388ba00c4532869f02d61c4c032806b002e116c27880951202126c13f82830bf661844548c868bf70304032806905aa375224dc03114ca1a7c032806b002e116c278845f02d600ecb76898d07623b040ae8f9e892b00c4532869f02d61c4c363806500d6005c22d84f108be005406080af007a00fc6d6908d1e1a3a3404a846712024f2445888a92fae61fc141898d0762422a22ec06500d6005c22d84f108be005406080af006200f4267827508ba36b47868095121212541db908a892b1a5413f828325826184440445d88ba00c40608065007601a416a89c1056a3e0a22ec16b0062) (q (ReplayFast.packedGroup 6 0x6f2143c5e730061b6a05ed3cd02765b6a03fc65f04561a4c35d82b50e9a22c445488b50fb6218c43a91db101e5aac14397fb2eb65ed441b83d1017a12340ff807e9053493c26147b9819e1fd41f784f48d3f03dc01481d68c03243c1f0446b8d264a0cc7d42f98f8626944dd858b136a1a7c4df873f0c0225344ce89a50f721d542cd899308d620a43f583570072001401b80350a024e1c384832105b20be44aa47b98f72478c3ad89ad0d5620b44c947b98efe27142d292d9117e20ac235859b13251a7e4a6899d134a00cc01b8039006a26d435a86931a8626b42b6869f13264f1c1f9862912ba1d3445888b310c61ee436d98bf02da265c09a85e50bba237c2e391568d3f1a4c01984471292136c412882b254e22c4c4286eb313a48844af89c48c0325344ce89a50c0226fc34f8993006e00e46a189ad0a0215b49eb469f8c0226fc223869f1292209441592a7233222c44a189c52872257e2d185a7132e237c4da87f307625fd4b538973045624ba300c9b50c02264c235882d104a26b48cc94090efe27144a1c5a525b118064da86ab0eb21dfc4e285a525b222fc9a18601128626b24a6c9a512be26b44a689610c0226d24b0c5951326161442f919912c2165c4df49618d561d644da877f31f627124a6c9ad129a264c4da882d8c0220b4235494d92c225344df86ab0eb226d43bf8601138a217c2d5959a92c300dc01c859b1a8626fa4afc9a512be26fc3528967138a1dfc3ac8585136a25849da899292c3258423549678b16259c4da98fb117e20ac2358943132511ae019803908d5259e35e859b1326258e223927092bf26944af89931292258690f93cc92bf1624353895d278e0fcc31489b50d6a1a4c3a6893f1162265c431844f0db6132c24049498d3e25224aec37d12a9255e35e935c92a7074c32b851e92a30ddc2c8874c8c031a44300494f914e498c92d494d806e00e46a14949806600e4223858d08dd251e1b584708c0300dc01c862b0c0111ae26d846a928b1be419c4943806600e41f98ec692831f4c127493f8b221d3490d970e8f87287c0dc89b2893700dc02387c3093520ce39083fd0d7e16cc22484fb1066126200ac015261524f600a8cfc9277005460c4939802a33aa49bc015146524d600a94da87d700541f54931802a5412496c015293924ae00a97548ac700542b14929802a5a72493c01523c1249600a95e692470054a1b4921802a50d248fc01529b1247600a93a6923700548e44919802a4e8a1efc01507bd245e00a9374922b005497e4913802a4a32488c01524d9243e00a9294921300548fc4905802a47f2017c015005d01e600a807892031d0c0a348998d8a226247ec8fd120243a423190da9203119c4c448fd9d423a7c2308e9c91f70d041c348f58e224d92477d3c50af923ae154964691cf64cc93f41f58da21b240fa48e1802a10f497b48db82fe4e7a46bc5a12b81208e35d88228c6346cc31848d3873a467a0e7c037039d233e386959091331c7cb6c47ed8d3a1fb2405c689101509e62678278848b161c12248958e8663622b2c3a30ac9224621f8d6687b319fc1ec48798bea3aca439c7131d5921be2278e1c90cb1b4cc9745d98b1e636a2a4c6d10a91016e20d805a80cb115c03241f9874e17620dec1f903791d3e280874e908b0d9cbea4837873a5f3a411c6971121207e11c9746901719e4a0245378d7262b20c3c71316750446387886481ab013cb10400d830e044406a8537001a581a3fbc7f7228a05fc7a647f78306060479947e5878a43fa3e8c37f06ee0df457e47c786d64eea3dac6a907e647040e481d305fe634c32bc01507e6141493684848a930b8c1db823903da152415545b18e3e1c74621959f23a103fe02580510b62130407f85d088e304cc238462da41e138a07fc0ff0c5a19560dc88e48c5b06ac07f440582e63bd20f1c13d29364b8207fc0ff0b621ed447c89d3145a012c02887970982167c35b81e30da65b0441c838f2fa2289438e876d114a140451c874f19d1078e027893d03c64a1c51241e387461a5435b84470bda4e4c45f88a5315221d451c8987044e637448f40ff8a021d3c2d8844f25661014028804b09861b2c33d86b30f2e11f41f196c10f6a13042cf848901fe23f448188ff120e4da4aaf40ff8a021d3c29480ff03c625344a0987d26ce557a0f1c5010e9e018c0308657292e22fc9a181e3148a557c52e41e3a92e22ec8dc926f117e218c43893430a021d3c025871d0c5a293c8d281e28c5b1a4431592650dba09f47a441e3aabe56744c540ff80c6018432b8051009e012c02689472a9a292463483a30c5a45ac7a4917b216e3ffca78841d017a078c08a80fe880b16c4028804b089e130c365879708fa0f8cb6087b50982167c20288f9145a24f451283a3272622fc9a1805f00ba0184031850125661d3c50e955f015910162d880510096113c26186cb2d821ed43e38655080a1c7428092b30e9e16244a88a5314ce29b41d195688f8f16c402580510f2e017c00f87590f1203dc3dbc5010ada14823dac90f035629023cbc6710cee130a2f4c1fb0fca17a23a7c051009a15b42aa469b8242047c3954669a8121cb49fc45fb8a6a3d0a2d8c5d30bf620dc2d888f913d625942248669254622ec937869b00a201340bc86fb9fe612447fb469b91f2007c00e804b009a) (ReplayFast.packedGroup 6 0x124b8c971162925d61fe957d109925c60dc8b3292df18ac9d6452d8e3648dc42994930c2a14b4393496b85d204fc1a7496982c639924b3cebf0ea23ae2155c6b704520aec1ca835b2c821bb4a8088812f0507e6366823b074e07cca6381f925ae0204155496186e63ae24afd2f92e7a1cda4aec0752899255634a84db3179253648981ed2dcd25263c3873491df0b6c32044e58aba4cfc31984e4847307cc11c4865872a1d9c8dd94ca901f15b405643c9848e0f241778afc8fab1af435b8b888f8b0544c67472b8b165b7234dc77f2c7d1396063872b0e4e1a6c27247c38d72135414342af855e0aec1588b54855f30941578b688e8f17bc384423d8e3a08f43a39643155d1d1e11e871f0e3a310211ec71f0e3a1d1cb21892d1416471411e876d9246497211ec71d0e3e1d1cb21876d047a1bc40988cbd03c7078c2d294228e8f1c743a34769844e111cbf486a30fae5aa211ec71d047a1d8e557874783722b4211ec38f0e8e605c38f871d2c862cb4620839906e608f4a638b76847b1c7438f964305c224b48e2876d253a1d8c37986e70de20e645bb876904791db62c58cbc8ed304c41c793250afa212c3f5890f2e2207b40e492db18a11d1e3b1871f0e3a1da4b218c4119960e643a38b768ed31d8c38e8ae3155e0e645448747a98e46c409883570ccb1b9c378859111dd08f611e8a9488131d343a5865d0dce4b12162c5a503c61da43b59277296108f6b218bc480b30824162400b83f61f143d480970012002c02c410182f6040211cc6cb0c4e102405483b3055608f411c8931005e041cbdb45b1873e5352246c4470b1e15ea0f1c5a511821da42d288c10ed6162c24686c30cce1c7c37985a5118252f4c948c690f861d84aa685b10ffe078c64c951703e6199456085d3238e44fc1d38c048ccb042c1d9831d0e5e450a0f1c6f10b4a19942bd848d11821f0cc94954d0d861b1438f81f9254a203c0f18c42891b169446087c33252553436186c50cce1c7c37985f10ffe2de45b8848d0b8e2a2c8e3959d101d052609d81488b6306e43a385a5118221943aa99290ffe16c458c94b917e6338c5d545b18e8e169446099290b3630943e1954d10ca0d5c4a687d50d4616c4047876d1756199c12a81c9039a3164324924490cb16142d288c132521f0caa692a30ed21dac38f86c510ca25222d8c5a5118264a43ff85b117e655c45d548658b4a1f0cc94954d25461da43b586f10e3e1994362857b0be2078c40791b12b3a2de20f1c5a5107a0d640f18864829323043ff83350df205224a6c5a5118252f4c948c688e8f16142d288c1325222cc4a6895525461da43b586e70cba1b143a38b8f196e4a9466749558b4a2304a5b494d8b4a2304a5b85a511821dac2c288c11166169432e894d295a1da24a6c5a511821f0c66585a511821f0c5c586c3196663b40d58ae2929330d462192a516bd21962f8886516e22de424685c7151521965e392a51779203e5a88c05254a30223e1c6bd2721052650a83370de60522376c2290d6e0aecc26973084270ca43768c4d04263284b7481a915a1084e19486ed189a167c66d82132f0a2dfc2d985bb197a2b44b218bf12ffa2f3a109c21306521bb42cf8cdf015a64043bf8ca12a6216ec568421386521bb410987c303523132109c59f2dd20ca43769785042616cc6504213997a2dfc66d96430d262fc46268213179d1f0e1948ad10ddb167c36495730dda21943e185b7101e2aaa4a1c13b0b221f1a3e1c6c9252655cc2f89785091a2b245ba8c07187a04f43e148658dda167c36495730be25e144328aab0b6e123461e48658352219248ec50102112196376859f0d924a4cab99785153e2a1c56b9901128520de48e8ad28ddb21942cf942d0d9255cc376883725265e1454f8a8715ae1dfc4a1cad3126b02b448ed7fd152521962cf942d0d9255cc376883725265e142dd8ca718062db43bf8ca3015a5ff45dc4837906e2aaa376c59f0d9255cc3768aab0dda20de2dd8c2e8ddb167c3df838f0d924a4cbc288370b76300c5b686c90dda328a41bc59f101f1b2494995732f0a2a7c543813b0f87164441646ed84560d7c35d82b50d265e5c3fe88b131721bb493f43298b3e169c2d183292f0a1f0c364942d2ae64a4c4078a85154e2a7441b8ac50b1204ec4164837af0a2a143bf8ac115865ff4548480f8b3e1b24ab985f12f0a169c2d0848d03722aa23e1c59f0652168c2d385a10f865ba40dc8aae8f871f0cbc28c9716de2afc4f88c33076e55ccb21867b17e232bc41b880f196520de1c8858906be01fa194c3290b4a64f2194c3290b4a168c0dc8c3a905b0d7cbda92f5006222d4912480f8e7e042cb21968f2f420682194c3290b3e16940ca8273091a16840dc8c488f1b5a3c498465fa39659da246c6cb2fa24a1c20694a103e2085424681090dfe247422b9431099210fc066807923ce54dc9bc86a70cb50426a509287042a07c420686cb2fa224d42a89895021204a4489801509911236085878c8653168c2d385a50b42167c246865f0d965f441948b7b151a4a1c206810b03e21e3651a891d0ab10ca636597d12a2e465c0f992a508122b341d9887701525b9c43284c504620ca232fc5a30b4e169464e8ac713fa2dcc1d9810b232e07cc36694b5081624c40519864891b2e346668ae531da32d20dec0470f1a))) (q (ReplayFast.packedGroup 6 0x11467e4d4183023baa69cc6590ca2086cc004d378d9e131469ac4c108aa104a699d04d02fa3f1a698d51109821162608c0c5182134b6030893085370a6c1674d1d9f8205dc7ee4d1b82e205ec0be903e9a331fcc3df8d18990f04646434d19a4221562681c74104030cf438441ff8412080410381ff20fd16362c68c529997340c6654d0183fe34024eac9d503ba342e2fa870883ff07dcaef81fe9a07108c21590dc9a03080c105907487b70f6c2074cff87960bbc5d3862b175133f602380431dd9081683e8205222909c6215827099df585410b98512cf133ae027821100f133466688f8f040a3dba668c20304163dd2667cf1f02f23f7a666c1711fbd30362f290f291b7236c79981791fdd232e465855497ff2ffc5e2cc0d015917a65e287730bd11916322863f0c6e33ba4fbc04b13ed332e876842721b129be396878a94db29b4537817f02f63baa65bcf5f078a3d8a26ec6110f0d135e27084dd09ae31d255cc4db09aa2ae205fc0bf018e02e472b4cb5a17a0f1486740ed921e14940768a5696f3299c5bc4a8d951a1ea2659c17902fa3c6a64bc1611e7d321e08f81131ea5306660c90f70bba43a260cc5e30bae43aa2f4ca670bd104363a0810d1366484a608c0b9018e3c62606c63319a12ffe539863b18ed2fee05f80b91ca90a0e1418aa697973e1c0a7901c978b29b42f446e5956618ec55646e38dca1974371458d8b1a307a21dc43b07ae1f7c3248410921b243427b4b998cea1a1c2414b8fa6c61c44a774b8d9eae05e47724b8b855a0f349d04b898d9a5f425bdcc530f8630e25bccee302f23d425bbc4cf185d27065b289c116cd0abe1578b0d099e2c3a157c2b1055e133c5ab4b738cb24a2c03c4b7189b2137c60f49b38e820394aa54249849226ca5b7c7310f152da65798b2c96a7506c20783dd0a492d36bfb80ae9677012c05797c5121d2cce80381791e9d2cc60c0817920052cb658982b116b52ca6704878b0f0e1cec2bb87b7162b1d04b284ac39f5e175c7d84ac187ae00ba4e6cac31581271e4e689c695c710cc2a381290af12b363808318958b5a14b634ac38e7e1d043c34ac19c7217747274abf8e82174254ec6730d06120254ac72d24892a463d6805a83ff2a440ff820903f642a20ffca91214207fc8604a9183fa082c10390a4951b082cbed4a8988f62572465c18d0aa121fe465816310fd29ce63484db09aa31e2465d35b119529be7e281791dfd29b60ba817302e23bca005c27d001529ae2a0967294d305440a78e7094cf05cc0b881771ded299655e81a9185d284e509906094c7298c0d481b91525298e54781ab1749298653c81b914e9106e7d58fa708363dea24bd045201a106c823400d892e003252fca5f14c23b742308eca94c3118c232915a94bf455476a846722f9124e1f08930891f45bc249848f1e7929760378360879343bc84a910d079244a252dcf911dd23db46f18f5a939327247534a598b461574423c8472e1d295e1f4802e90eb1a8411384490d8e295c43a884d11624ddc375947894af1bd437495be905f135435c84490b121264417988494ab1c2c4554a5389f651f2528c4fb27da5c3a527c6332b6d292e49e889494931a54431882b08d262ec36d4a47922247fa522c4fb0b6e15f2521c231102b17bc354868c81831c14060481188921ae493d44018d9a522205bcab3037202b200ac04b0029003605b800c87a70f4c40888152a3e100251ed7850f1107060e081d6885310a46a04a378e0e147a51ac67d0d0e130a519c6830cf6130a518caa90b6a2ada514c081010e0a9a000c0452a5a0264000878e944b10fc27a486985265b2a3f6c0e32e3510261bb94271152102234ec83d10c114ee08981210a7517a677d81791f810956369952a82af08a416d869d039a17a43f693ad23b621a419c87d702ae0952510c6b71325287e09d833925f6486250ecfa1029e40f250cc17102f23c0a509c5dd20a1284609d8aa0941f40a47b482f3201128360aa8a0b829e3eda4e8c761140227424fcc4fb13f128262da8b74940f08ac05e49d989b62762500c5a50b422cc24fec19d034202a42e649fb89b6640a4fcc13b2db6625a4dec4db137927de065807893eb3db40a88e7093e704d409d8a9e9313265c4c48ad90b6e33124f8d1110bca44324f7c229017927b62b6850114e24f7498385550b8e2f6a4f5c44f0d96130a4f3c04d009e0c724f1d1bb32512786027821500f1277e0a78fbc93bb169439588bb25b1259e047896693b71464ac1414982760d8cb9181488f8b20ac93787c493b313ecc8149d7a38664a24eac1c303b927462da8b2a939f58cc3ef845e939b16942da8bc2938f2f5c2d08bca931316f4c2d44c7a10a131c123824d1d45131e2638e9092d326240af896893832e042678b6c937b133c59249b79d7605747cc49b5849a26ce2fc8970935f00f45ff8c0e807b00f45fe84d517f526b680f90510db2418a4d3c0a900a9267e2f586b7128b0d9c4a249998d6e258a4cbc5a70b4a168456649958cf219c46e74993827661ea2f4c69d2411106e20d85e893235994b33814a931f3f2c0bc8f04928b08a435191928e5746e4937813b0e5615f43368944931b163cc3d498b8b0a61ea4c4cc111f251f16223869509b61f142bf498787561dea4c1c22b073e0cda4bec4470b0525ee384851f07c6) (q (ReplayFast.packedGroup 6 0x1d040588a710ace4f72058c0b11b7b028c3b8877f1b534a4c1c34bbb81d60d04c3b40b181461cb4131825b01622eea594cb29195b35dc1c34bbb8efa1b44a8d95250d660ab43bf872d0ab62eec646cda11f72057476d4bbb991a4dc4109862b18ee2ffc37088830f222eeca8c81b919ad2eee5e685a31775028e05195150f15327e1578579087257725ecc5ef15e90bbe5e482ef17b22f241778bc50b2e22ac6564c7798ee327c63b84cf19012d96339868504d92d4e1d8814496775eec0a34a85950a3af40b38eda950b058c0b291328bd319dca2d43db8ce26172149c29302c6057c0b38e6a85275ddc0b081651cc5028e3a080a3025a03dc06f80f10f1509765a38db11b5502c6a0a83da8147382405882a917ca1dbc3a0878b31ba1ab45428b3104ba50549458b53300e504c05185e92a1a23f212ec0b10ede38243c598dd0d5a2cc454287412a6a0a4c9fc9245278e097434685cf31926052149c0b10ede38243c598dd0d5a2cc454282a917ca1d0405185e90872544c2bc80732a1e0a4cc0a85ce8bd31ab4704876f0e8211fc29285030b9e60542f482938d5a35cc1359489046e02ba051c0b10f1663743568a8504be173c6df876f1c122cc41548773302a0a4c0518b3b31be0c7259dca1716761492598c741301d2a160948ae32cb60abc2bc9807087200d45428c5b1b552a166d589b383722f1247ec6a9119f183c135951307da1d8e11b89308bd30974bd1868c882b10cc20a45af84ba511a179d51308fd043609489b281631e2c078874115ea5e143c580f10d5a0aa41798763119e04345988be531ba02c42d7825d0bd2505494583db124a543423f88fd0506221c5bc45e9855203c4356810d166202c45f287410ab654d45b293f9278e1434b3685e9168e0a0e1418a8517970f3c8124b6594c617a46b380b716ca1c3c5648a6528062b422d7d8dd01e21ab4154810d16621dc45f287411ae609ac6d68237046616bca0a928b16a6243c313830f0e1116be15480b117ca54d492285e91ace16ba598c7710e8260541dc80af046e4eaa467c7630ee20bcc3c582a917ca1ab407887410ab6097c12d8dbd1b7e1a341dc829105920f648d595351ace2cc45b280b71592299456888cf159d1d8e3c580f10e821d8c57ac12d27b91d8e3c587bf2a6a0bcc1548be501e2370408681a115ea5e140588a6d016e2f2c319876297972f2c5b283c71555043609485792c0600a46d4810c9b83252c6dfd4c92da215e26dec1290af24b3cb6897f702190bce3c582f302871ab407898dd0e821dc4b5b80eb076e050a179c78b1b7a0aa4c6e97852dc2051a0e7c2f3039d36f6094964b0af21804bc280292da236a26ddd7f72dc136e66d6806b07e936de11880b29b670edc0a343db8e825e4cc0383db241536c662d86d91b5f0f3c1e391009b5b1abc2414dab910e36847dc4da9aae64b949a74da182c205947374d9f82ba058472c4d998db23a125ecc7110e262f626c4c3cf078a434a6b2d6b51e5235926c3cd452f0d20461148369102135f683590bb05e63dfa6bbc3ab29a535ce33b97c28837106c7724d658a061492663d083224e17e488f4cab974213545d24c5d8d261a4462e4c5797e218ac5f74c31af0a0edc1b04a7394e602b25ffcc57187e20cc61846018252580c085857885f3180401742ef978a2f2431d86330d261c2c66388d719550abe396967a8543359488083c121f900de01c803705f241e41e29088807f0a8401f8c111ae60bbc5708c5a807f0a845ff89c1007e0abc5b44029825259ec2bc80770872350cb3c80292a9635d60e183169ae743b486790bd19f70f1462d4cf58e5a35aa678cf83029e405a177d10b227a424c85890ed023e126a023c2ef008e3e54179908285df011c17882ef1ee12f7e34995b31ae52f2667a8cfb19e12efe5df8bdf10662f2267fc5f11aa22ecc6d78df71bd633fc7194d738e2649fa023d07b1f1a0bd487e40438092011c0218f109ae3097c6b7d41d0e1135b612f82ce9ad711049644035a7f2110469c4033806a00e40198e669ad35cdc0e985252516243a685d6792a1e342a6b3cc5b178a06bc56d4d65878a0f2c88d4d638a860aa48f94d6191d617142764d5d9aba05d40b88fd89abb40540bd8fc09ab72ae455d4d59b02a29b456d4bb3b09e13545d94d458882196c3f180730839316e6a28dc718b5353ea90973e9a03194c6a745af96ca16ba0ffc65103fd1916209991483ff07fc32290c103fe34026abc43d0a4a598c4864d4f85524b7c2bc4b659a9e45fc2eb917a855f2d9415a82ae9aa72a041588a7491fb11fc47e8c19183e2ed45fe983f01592cc6598817102ee400a598cfcd02fa417a2f4ca670bd22cc436c8d329a9f17742f1918a9a9b10f44864d37898210cc69b4d0f800a099c6878dcd1bbe26d46d04d4b8102131257acaf515dd325e30786710ef92bd657a86d91f3e058489d4af59f4605848a04aefb03a4342570cb69056a0aec5778af1048a2bd256ec4d509b6306a56dcae115ba18cc56d441d88664eca17bc41d05ed2b7e56f8ace840b0814101820b21352b7e56f8add15b616243f84ae18c762b825c6cb8d192e05e40c08ff68b5f02b455d8a9f150e2af42d78ace9a8f0edc0d24d458c764772598cb311e0d34ce699817102ee3fda6a1c8ad2bba0382542c283056a2a142678a8299fb) (ReplayFast.packedGroup 6 0x2d0c0dc91d696872a6c0d58bec83875d8c75e815d1f3503560af81631cd1005e00b80850f16035415181c30a2e2b0caee801b2f0a36fa00bccb7010a145c56180d50a32142c3a0961f19de005cbc68b42996f021406a8b798a321d045b285e907b62d0e5a186af23fe603c43f4b43919e02120e1c1c315871cb4a9a41c383861dbc06a80850a2e142c56186af0e82587c67787092f1a574c24095232b9e08dcb6a82d507c234b2561c1c301aa02143b785170a161d04677978d119e1e2ca448dbe919f1dfc2ce41c381aa021428b850b0e82099c67a95dd0386342c151c0772a65070e3bf8741010a142c06a8b650e12099c28b8cf52bba070c2f4936f05461abc24094fb2daa124e11b84928547167404240d5810a145c3aa80d505461e2c2ba87830bee1df4ada879f2a7d0a8e46782a3010929be0a781511cdd0a8e35787550a2e29bc5b78387046a09ac6a1816881ab02143aa80d50aea1e2a06ac76f0ee602143aa85170e820a8c2ce844f0d5e12042758ac304b603542b1878b0d1a15dc3828ceb062d2b0e15180850eaa167428b87730ede1abc5378b6f070e08d4942826b0e0a350c18b42a38ede02143aa82a32a4213b43cf8475070e246c8ff42a38ede1dcc04287550a2e142c3a088cf0d5e12042e7868b0d061c2415180d51ba50a8e28586830e12114c34586af0a2e09ac67a8d4303865774151967926de01bc48880af01ca03ac0ce48cf8f06021207dcb4301f51f8e0b281551cf519162f986830c890a463549736816f087c4fb4085810a1b3c3f180b7025a0a442bc83c30d06104e3a08af48523021405b851b171a1f8c2ba874115ea09c62f985f10d06104c47e40e181c2054c0a1c1631d0103868928eb9206e09c47f240b78fc6021436787411c12038415480b7089e1abcaa283c3090a1a342bc850d07e60fa411b823300e6017c32d802f2cfe5e4c9279812821b39cc0ae8f58816f038470487e3010a1d04ada878b193e050c0868291088259ec039805f0cb635a44678dbf07720a5cc6e888714c62de405b8dd7064606e44f98f5e919f382435688ce93f3307c5f689f918790a463f180852b6a03843c5814331ba23ac5618dbf05220a5cb2f8d369587327c5614bcb88ae24c2594cb471b561b645e58d331bae2aca561cb471b561b648128887079e2b0c7b2813b17d9038670480850d9e1dfc0709285070e0a4a184c3cf1d5103862bb85750e5a38243f180850d9e1d045948cb71a620c246c387df142e4ea4b2f821101c227dcbc74d87b22a1304bc6821713ed34c63a082670bd223f43ef8a1727520384b2f48fd8d9e23f265bc6cf0efa15dc2ba872d0e825774a9d81d507da544c65b830904b227dc22b830f1a6132de3a0872d2bba544c1f686cf0efa15d42f4830f2a2223f2594c7e30efe02143678da891fb5524c8a47e3965202142e587730e821e2c07886ad2c6a327c57a88fd089e36b4aa28485087a358c1f985790fc6601c0398360993f04bcb01857891fb2ca404285cb0f161d04078963531ba051c356875f0ee6327c220967b1b0e017c6b488fd04b6049c53680b71bae051c0dc888713e632da6ebcaa51556091455448fd81e223f26e2caa515562aa405e8a9a9ad31ab43af80f10d9e1d04a8685af08ae35a264fcb29010a172c3c5874101e258d4c6e81470d5a1d7c3b986cf193e36fc12f825b2912491409384b114da601c56d8daa993f2ca447580850b961e2c3a080f12c6a1ab41548773193e61d46b9826b311208dc119880b00a21f7c4878524993f02143a080f10d5a1d7c59487730d9e327c304805f03a616bc9098912995b4f74519d40714652ca60428cad0a362ca45c6c44f2e192ca65948085195a2e342bb85750e820c246eb8dc527b9375e57a8217280e27dc5194cad971a32b43bf8575010a172c3b986cf0e820a4c704826304b61a3422b844f2cc2285c29291f11b812e363a08b29171a0a4a594c77f0aee1dcc3a08dd70efe1cc439680850b962ca26e3ce6902ca3eba656c5ef0e822f642bb80850b9659443bf8731195a0a4a051c0a3177f0d8c1be8bf681472efc1b58b94810b028c39680852bba143428d82930bde356a058c2b507220d74862408581621d040428b8d010a0a4a6dec2a1008e235e5ff8bbf174a2e845d1871111ad2ae6150804717fe2efc5ca836b198d0216042877301461dfc2bb87411bae028c7048ab90a1a356e3bf8ccba38a0e1a55cc0a3010a1dcc3bf8731142e32b4b2d8dc085072ae41414b8d96ca2bd2042c0a30aee021453880b10e621d049ee86850ce657941354085810a0a4a141cd5b099e2992042cdbd1995003623f84591b8602145c6828300192f2e5e58b469b872d1c36c8daa99971df40588dc307b5003666590eb1f063c6474f90e1001a3f6a6e1cdc301461dfc398838701c205a26e1c77d0ce21a0413580b181461cb43a08dc70a1e146c05882171a1502c6051877f01621dcc6e38dd91b8a028c6e385771b85376e26d8c229bb315dc3a08dd7a7ba1c146ead1f71b81371e058876f0ee6028c3bf8741052638242ba879f04c6096c34680d51b8e544cb308dd3922a0e1a6e3ca170a4a11fc28196b51b83523c1c340b1814615dc39680b11b82371c287851b0e8233ba6e7c1a9037223e26e3cdc31b8b19cc342826e9b871d049ee4dc1852602c605185770e62)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1dfc28780ed0712045212ec12d195903b61a886852389015640180ed00aa00343679293028d09063a0870923de191211fd6f526da05144898d4a81db003436780170e8220443bf825d087a23ac2bc844f2b461aac2cd805f0252382434683830686090411f80ec84bb005c408877f0546200c02a800d11ae21d422095350cb61a9447e850b0a2e097247ed6a12eca0e0a46bc6cf162a2b8c34184be90eb204443a88cf8eaa21fa43ac00d1022056c00b805510221dfc68082a30552200c43a9807127204bc59448759c12003402a88110efe0aa440197850d9e1d0469b91e7015619dc01383c3322223f2408c01710220e2443f4811801a5d9402ac055100620443bf81472c96327c6bb4811900601540a3964b16de35da02ac01700aa2044542878b0b363582408c055087a003425684a50ee62d4c3c58d610af21aac0948d5710220fcc6a24811b00e4f1c6ac8daa8ec31d846a9405596a601546aa887e84bb183ca0e91ee80ab2d4c64f800d16a61e2c4018e09162a005c68082a90ee61b3c3a0825d1a8a54d435288051022015425c8127053a189a408d1e714da2d1c5708d52900b113c959425d801a2d4c3c588031c122c5400b8d0105521dcc367825d00aa21fc25a8e090f161d4c44a838280ab015492083830ebd09763c587730d9e1d0440284b923ce601c352825c900b29b45a38dc308b2354a401d6e900191f8e3f18e5f02c63dfa400cb690b122bda0adc44f0d56120a08ac54f1bb2056c36c811482b73a84863815b2031045682d8edb02b644ca005c11500151f8e0ae815f1d311eae5a6819e8ec30aec53044599b5e32d2070c0e115e91066070862c8287050c3f18eb902a240da0a1c15302ce050a023c03f08fa1b6402343a586ba0ddc1b98b0a867f2f142cb8bc886530e940b281611cbd07fe4d98c5a835b360ca81400d801a14643a082df15e9011e53780291ed500fe65b81ad02a2397a014c15d1d090036023800d002e1d04014859b2b461aac15483831a9a2f9421c84830af2017c48a82f28053011c3c54025a19205f47eb400d808e327c0128771001a011c15188eb002e1d0443f803f0f160a4c014850b0a2e1d44a9e834903ae5ca4384949f19fd00fe3c587710e820ec4014c2932c16233a012c047193e0ca43df8ac3001a011c47580170f16009443f964b008e0ca43d540259a021efc3a08025025200a42bc924519fe106421c81ff0526142c43f81892a1600fa012c2a91b7500363c18e09008e0ca415188eb002e1d043c58d01193e0e0c3a98761162a20043b8833f067a0d0468183af0d1a544c281967108b200340129729293d20067048047162a1eae15187bf1ad11d8602382a911d6005c680878b0ea60e0c64f8e0906521d041d887bf158653141a281411aca60b4b7080292a26325c6468bc51b62306223ec47d1cd205447b2447d829e057473e43d39b3e3b9a1d2cea102ba3e12194c0470f160ca42e787510eaa142c64f876f054621fcb2d88010e821c241708b3086530a4c00b8383008e1e2c70487410ee61dbc3a983290a1a4712194ce09142e149428185cf0652369c1aa98810482243a194c3472d6a1a3217bd3dd01c319cc341847c808f011c28c851b01c215dc3a0818b81464f72074cbff0c562fc458b8c3310223192051c6730d061212023c0170e5a1cc42bb877f01c24f1c02380e9071a0bdc1d284cb2a4200540a3806b2ce2601c2ad8d47031625a467a81c317fe028cb15862b065226da1d2c04701c203a417b8147074a145ca9f9572874b051ca92957285ef011c00b877f071a5cca074c87f008e1dfc00b94c50711011e396801701c21cc43bf87730ede2d4c67793c701d20bdc6a7938f0542011c5d78ba705261f4428b8cc685ef33bc07493c70e82156c17b83a50526145c0359671300e2ae423d8b311b92354462e88d6874b07744ea80252cb90bdeaeb81dd05ee0a4a1a5c91114ae0be217bc59f0a16173c0c882f729c20d3217bc5850e0a0d2c15382f708f6607a17bc2a1008e2bf45d08baf10ea2d22074d65b1aee35f41678273278e1584b2d845b0ec20a4c28b814700d605bcb389807063225a4074814b00f633d417b84cb017e32ac1d29331100620140e187ab2c56025c26a8f2507a63c8a6bec4cb278e1d046e9847f0a1627546be4dd38a2e0a4a6bec9691afa33d46554d7d83861b64178cd7d05e25d62179ce0905e536f61508c5d1b792d4e00b8a858efe0e3443f40e19ba603842bb91f681c3374c53885190efe1cc43968b5309da153c5428eaf041603826edd61715e937662a7904b224a056c7684dd78b3a0a4a6e9c77f0b3a0a4c5a9c77f002e0e3217ac74101d62d4cc0742f19afa0bd417890689b5318ac6ed4d879d320f2c74b4d69af0a0d826adca191f9107d63988360837f06fc0fa4d1d9a3a05f40b8901a9a9b353423f4d4384c64d7a699c8871ece05447354b1582522c52698c37d06de0d8c5fb4d2d8d2624fa677c3872cb635da467c751301d021628c887e802f02144678cef002d33d66f283c1078a3e2a677c59b0f15005e0428cef0a32005c43f85f10d9216743a897bb166133be04288cf1aa932de0d68f5c96f339e40ae8f5e919f02142858017282a145c3a0872d0aee5e4c65b8b7919d633bcbc688cf0d5e573a5bcccb716f2021265bc085002e17c42858d5a9687) (ReplayFast.packedGroup 6 0x375a401c587185100ee01d8733001a0054b2d92f9328e10623e1c15d1d4d191601d8015001a064c97c96b30e66596c322821f06c1191600a803b032615dc0c887330882596c0688644823703c4075403b823600ec3a380148eeb051c2ce834927c51d1e1d581468237062c01dc03b002a00340c9865a807700540c8800d03261de433d86710b964be4b5987410e6e1d1c285851702361c2439b82d9064216743ad8357068a0c1401d803d9daa05747da403b938200f463b8bb3269a08ac01d8da913f11d1e006801503261de436cc6710eb2153cc15441ba09e3c1c2489048882b10547dd81551ed90f860a7815f20750bde1e290c2832f026c01bc51b08fd005601b80150836026c28d851908fd005601b80150b9e113c20d851b0a1e0bdc25284eb07c25c4c2bb8575001a03dc00f8023032d0bde28c851b0aee1d0417b441b883600da286c8871a6605540b28e5c883700349da94a7070e21fa20ac14f02c24172177c6af1b5a145c24041158d5e09b200ac0151a2e00dc00681150a361464bae982684d327d40a7815d1d0d04561db8037002a003497c9535278e172cb598d17276a167c6df89ad2a6a156c177814f1f7d03b6357823304d5038633898aa802b15d42e580370e82005427a80ed0a36146407040ed822a005400685770aea172c01b93b50b3e0edc27a800d2d66156c97c98810ef2533c00c8079082a18a4399864f043609a436c80ed18ba1d1c2c28c5d1b7a2dec655837f210d105648b8736822b172c00a800d006e0edcb5985770aea4ed43a092f931021de420a801900f21a0433d8115043637040218067015e067407282e3069504563bc86810aee15d4c40807900325acc9da8737043204540218067015d00562e58037001a1d04037805d002a143439982a50836066407292f90ef2257c20a91c1037e35d40eb96eb06951d1e58e8b13161e165c3e146d9a7420d74358d33106e62bea076c0ed168e32ac5b493310b1644d2286c037001a1d0439b841b03321de4338867f0cf60c1c285850d0909106e0068037083600560378577002a066c32dd8e70ef119164f0831c8c6b43bc859910d1ff23d04005c0bb0015135e5bb8c1e892f621c0564493acda1cda0c2cf4120a206147fc4487852e4b52023cb8b27420f2c8614037808e146401b887e88370edc0ce411b8e8e577430682192839011e0a18037808e00dc08d42f39d4e3b8436c8ed4808f011c006803711d60a8c1798412883322241b040299ace29bc0148f6c87db0fb4821817b1f9d0fb60ba940c808f00dc023811b85460aa408d41f780c6017c2bc404783ee00dc28b8741001a0a8c47582f307da1d5c20c85cf0d9e142c0238d452a6a183c94591ef080a11545e54419801a00dc20c99232a69106601b88eb008d0f0e1e18f8887db16740fbc03705460aa408d81f7001a00dca0488eb1a8a26b40aa83ec87873efc36c8fb4806f00dc28c83c2880b16bca0e43c3806e00343a083c287db45f487c86d9231d0f0e09693dd0ce61d642a78e468117022c78481791f9d0bce2f885ef2e722baa08dc00d0c6903b6076811a8537086ca0e408b82e605c477c4037801a00dc045427b999a407a0cbc91712621cdc4f0831a8237412c0a78fae81db05840aa8f64806f00dc0768b1501e2167470440ed832e00343a081f701e21ab43ac850b0a2e1c24076804b096a12e4249812681db1d040068575006e062c3ba819703ee1ab43ac850b0a2e03b407886ad0eb2142c38485170aea59b4187873708fa13dc25084a500de16bca22848681db1d043ba888901e21c2416c86ad2972122439183572cda0c3c39b80ed04b6097c10f868d288a12c424340ed818e33f4019803f14b603b48078f2103fa06a45b8811a81db03b415a8dc504562a6a0fbc00d0b3a07da138cd5b143210120fbc54f1f76053c82e4197806e173a0c5c00d30bd00de01b800d0117529c1c1404386a20e2201bc00d0aee15d401b804b0336065c3bc86710d02010c03c8019124a09ac10d873680870034c7f92f9082a1de433f86810ce25acc025806f0196027413581bf00861ccc1b040438e6e0c7c17281eb05c624c41f682f8806f022c0c58243076e15dc2ba89e10e660034c7f96b30e461de497c98810ce2105403c801903ee086ca5383870eb2145c01b804309da09c422c8cf1182209ec7c6811f083509ee0218119029e125c780427189ae270412082b516e25c84855811b04f63de2120c9c91f11022e0c582a50e66003402e806f076e63fc3a0877925f2257c340867f082a529c1c394090a16145c38483e1011624c20c5c00d076e045639b87410ef20674338867b294e0c1c1c3850b0eb103b654384db15050156179850b0a2e2a74384401782c2059c0aa8f60801b200c02a9713022a026c398800d1aee051a006c74100aa045404d812d087a003428c851b002e03b40c5874104e24f72076c77f0a32143c3b980ed0712050a0d6c51b025a062a08ac0552ba21d0400681150d9e015409681ad0af20f0c341867710060aa4151893909825e148f341ad80aa003408a812d0a1e15d49078240822b01544019713022a0a8c0d6425d8ce62bd20d6c74115ea53b40d641158e82015409685190a36106400b877f0e820154287877301da0e245ec800d0d62097425a81152c2e0a6a08ac01700aa14643b9812d055e)) (q (ReplayFast.packedGroup 6 0x34aa5ecce49067e394a445c88b321529762568a5c979729c443a4bbb94d61fda0d6c48908b614a49e394a11ace06b2563c5410ad1085626b83231765036ea4f82150ca100565dd80db002a2b1a5e4d4f91e9d2b1e56381ea97772b1c43a4215842a4a1a563cac7171f15b406d85f10bde19445c5cd672bc52dee498831896f32bd42864b7795ea2b0e561850c958f036c2b68b7689e313c42ab85a5158d2dde28087890e822dc657a8b6f8ad214325b2c70b24ad239e35b88e696a708449334b4d8d322e3a080c11302010aae34a82aa87ff044c1ff4b338d2662fa519ca3315b92ca635d979695c301d4a464a4d8b4e293202cc0c900b110de387843692531d0c4944a0d9952133c64549e39b3a05dc72749199faa05e478a47ab9e2e05fc0bd8eee86070e84181461182fa060477a460182aa054469045699572051a2b2c5a70aad14962b48565073a0e5c5fc4335af02434a181c9e30669036e06d83030c224fa4011856d14e247d43c496050b925ba43d5430381b61844704856d0a021e2429285c923da0c0c3008d188c23590c40841ada2e220748af418998aa16e461740db83122b8406d81ad141a18440c48ae101b624620c5c73f031528362b6878b12331cfc2b6851b0ad62bd42f88d39141a580206dcae1031206b4b2384ed00ba03342e3819f01b6151c48c8af50cfa1a1c26441ad8ada062457081ad0f1607aa33ac6750d0e12120d6c73f03592c562e48776961750243ac85252cc219c43ef84be95f7171c2608547033d2bc62c5858f16cd2b860c4850c8cbf06742a281a28c23153c7248e4715e906262b7818923ee21d217bcedd1f763d2c800865f10f901a603482f721ad06265708191031e0624040861115d715b43c44a5d819a2f92308c6112fee1efc52e80ae82371cfc1c0811a95c315b4bf9878895bb1a0c33d84c48237046c0a54ac38ada1e243c587410ee21d4c5dd4ab98e86520254ec5a3316e30ea542c1651dbd2a0e8c0931921f529be2c88cde94032cf41588b8693a327445008b3c94c3037428d80a302962bd404486750909118623091791db2118c8ac420599a205841024a5b8d2222da52bcd89217e0f1c88145f3999216d42d08cd888cf17cc2f886830cf6644a232cc8b0b6a31f2230c4651d921184769446588ca119c8a84a0d82aa05945068e7c93eb27d40aa81651d05106615a82bb15e10346068841894330b2c1648078941b366473b4017941a286400b81531ecd28660af8a0d941a005c7cb4a0d802e053c81b4a0b941628340b08f689417282c82c49f98d2660c24faced902a241624eec9dd02a6059c6c949dd9bf205546c049c9961a2c449e68b1289af2b7426b449393d6124a4d6c58b13b91db63b691c492bf1c7c4ad493988ae459a48acdc702ba058476841d583aa54ea47ec6910d2e25c2414d20f0631124e2279525105211fa209c49302e205dc80241ebae5a3b740a8905c802b143c12e400d802a00343bb81eb0cf6104a46bc441265d222e0c0817d1df118d615a8240891f123ca30916e830b061431a40e982c203a2443c1d30c1d21d6b84982a90271fdc56d4811919a0e1a3fad15f08c63b823bace7502ba3d6a101c20303fa419a3a3c0c517f51cce0b1815f1ce11b66659976d1fb919162138421229d124e7e7817d20c10bd65bc8151029e39820f5c00d002a1ddc17a874103d61dec2498385869236ca17ac015001a124c17a87770cf61d043bd83850a1620443844493801a09a220cd5f500f10e1636c877685eb0054006953084bb47140a341bf8a32062e12e875880770d9c1b5835d1639005601d95d1002902ae0e0868c807700540c5800d0076064404082a901564a040a3418b837e00ec00a800d0e820a8c0c58d45088254d444586a725f21b24b5b82f4831700ec0068015037e062ca2c8385028e49ac20c843d0af204bc9e38d632826596c24988db06820ebc6df864518b62cca249cadb05d9106636787410986644497c834900a90e160c585ce837f00541c28d5f002a0e140a3800d002a00ec4758385037e4be4a9a85cb00d65ad41e18dbf0da2522468043c385e605741e1438583160034a55418b8076327c0c541bf8a9e1674c15418b801a00540c992f92cb600ec151841881d3059c7ce403b807600342498014807703a439981bf007610f400a800d0e82172c0c984ed09ea54843bc895f054a0fcc8e080e10a1635ba074c01501d21d1c0c580e98076003439b81bf19ee005421e84cb0e82156c2e581932d6613b427a92f90ef24ed49e3805d2daa19ec07581eb05c60e141a5814103861f8c5b481b901d10e161a2838483d719eca8987090a1603820dfc00d002a00ec21e81bf0e6607ac249c74730bd07ae3a085cb032613b427a87f52a424be43bc895f276a017415283db2daa47040e980eb069605041c341bf801a1cdc2bb803b087a0054b2d81bf03d6033c10e82d52cca599c940814c83d7003400a803b087a596c0df985f03d651245b241eb801a005401d843d2cb606fcc2f874103d6124c285829283d700ec21e8015001a596c0df944930bd06fe39b85cb032613b43cf95210ef24f1c357868104d606fc0f5831e89bf135426f88128c8b4e841e68cce807700ec32280150e821dd402a88118692051a3bac03b0c8a00540068741028e0d04408875d0a161dd2408c1470682) (q (ReplayFast.packedGroup 6 0x1e2c0f5856d0f16145c0d6859c851b010c2b6878b000e01540d2828d0a8628d457a88750ada1e2c28b859d13d6235c0d6428d815e010c2b6878b2c7e001c02a81a5055a1fdc260840d11ae00541468e532322460c57a936b0bba5c245b2880e851b001c2b684c1081a235c3fb8adb092e4f1c2ce828c8507032c02594c91ada5b4416780b704c618246a141d5880e00ba02ac043034a001c2e3805517f6137406580a905aa0b3c108821f250e0a0c0ea81730b3a0a342a78bc5231d05ce22782ee80ab001c02185c7034a015406580a9008258345a982cf043e4a1c2b681d50f1605cc28c81ea82e74bc40b98a69178a418a141c0cb0096150202ac043034a23ec57d4043800e15ac2b78043090e010c02a85450ada1e2c28081a5015e236c2b4878b0506196c2e94283850638e457a92f0808701542a180070ada1e2c2b7856b0b920e2402580cb2c5e066c2b080b713ee010c10b82c90c4a098c14b438980aa05bc2a18545000e15b43c581a50a5202bc32f83890b3a153c7248af507fd0e2628098e7238a0e2413182ef0ac71a1cc0740af8a02080202ac56f0ad6001c02a80af090f012c243962f27a2158a057c0550ada1e2c05794490ef61fdc27881e79dbe2a140ae81e6815f01542b6878b015e1dec3fb84f10c2341840a7815503cf3ef428c918c815f15b43c5849100aa15b43c581a531ce1ddc0f5851903ce222c27889df20c10156003856f0a0215ac02a804b019602bc02094f7319a15ce50c91c5071102be003856f0ad601542b6878b034a02bc24842978c121b54b6540afac5e032c025829700860bbc50c8453015d0a5e0658297059e15cc05740558ada1e2c02a887517ca2bd202ad7af034a01542ce457388a60bba02ac56f09d20e1c8fb834500a908062748201070d15c655583231525158e96a83e79432010a0f3c5d314d6079c1f341198232283426a8c7a85cf0b9c01e455995b61a022a0c5710ae60062251c51b14bd12462ce81ea87ff3d2c8b6917d09220bda173c5dd05333ef40ae8ede851b5a542f185d723010696003843d0f3e54bc22783ff034a1aac14687f315d64ed2146c73f019e2d4c0ff82d5059e087412d83810c8a350c25383bb094612ac2ac870718a2067a0ffc28d05321a320d2c3ff000e10f43cf80cf09960d5c0ff87f30f0e06942a0859f0a7e297446d82e70b0a09740f54541834a001c21e879f03fe0ffc1ab8611087a1e7c3f987872a5e113c26582ad0ab6236c2a0856d11ae4f1c4098adf0dc664649b542e7855a156c173890b156a2bb456b856313ae0e54a698aa28a83103436584c8834b001c21e879f03fe0ffc2e38611034907fe003843d2a5e1e7c22781ff0f0e171432282cf25560e220ffc007087a1e7c0678b53250e0ffc244952f0a5207fc2a0856d11ae4f1ca248d670d03401c5e4906283ff001c21e879f019e2d4c94383ff2a5e171c0ff8611895259220ffc0070ada235c9e385c7033e0d040ff8a6110e907fe28c81ff05d9182e3088ffd02f23d1a2a0c297268212bcb2696b0884f1a4cb578c1687ff001c21e952f0a820ffc39f810b15ea4ed43aa8b6e87ff001c094804d11c2085c2a38625124e10f4a97879f084e1fcc3c3860b0d020ffc2b691c1158e00a2340c007087a1e7c3f98787025201342a380cf124e158ca9784770e6e06b2305c007087a1e7c21387f30f0e04a402688e10a8e1894493952f0c160ffc43a460b800e10f4a97879f089e151c2a298c3059e098c094804d11c2085c312892708ee146430582ed0ada07fa304c5631be6383472980190c1233ea213c5470a8a001c21e952f0f3e113c21382cf0c8a042c1dd874314d519163a0963f0ee2350a213c29723bd0ffe57a856d278e2f62173c6930e9a22c445988630f261b842f386b715b1005635b86b515c9001e00a80070ada3552003c015000e1464aa3411989b62832068c2e70705001e00a80070ada145c06884411a721944148838c81a30054003856f0a0204642208ab907fe167439f875701d6603c0a586810d96007404084ed01a20e0a1ffc0150b360e1a1f3c4f11c9d073e28c826882e717744ef8a1282b33d6c7f08ff11fa63f5421181ce81230574758407d95362a3c55b8aaf02b22a0202dca67131e05f46a040098012365c0c08d2e801305cc0bb8d3c800f00542b6807d00b60f9c00484ed0912591c06680b502de145c28c852901222b8c0034091802a01f402d83e7001216743ab873f09da171c2449647019a02d40b785170a3214a41ff81a506820244003400980fa005402d83e7278e05bc294810b0a321dd4004800e87cf14042b4811883cf15144f18bba8233005428c805b04d10246253980e80fb016c00a85190785016e2b68d550029001e03e80071d4e439c86f805b1e3d01f6770917122be016c7a74007806619141048091000e04647388fa91dd2016e02d807d0f5a0262003c0530f3a001c3c787a91036026402d8f3a81fb3b2c0ae8fa881233eb40ae8ece801f1f0c7c4400985da0314089804508ee00cc22d820910fa39c47d484270f361e643c787c90f4a1f2c3d780fd0012003c00880912c720f9c12182b11eee18ac90381e71ef921f6089804510fa05743d996871d950ffeb2384ed019a171c0cf40d781ae0ffa5fdd33909812e3e6768c1317aa056466f4015971e00525f2ce4902ca) (ReplayFast.packedGroup 6 0x43c22eed11323161c948c2459582c6059c76e449781d2057c7dd44318f7213b21bdc6d31485046608c8496849b2c241bd8b9a83b307cc18e41af83d2196c0d795a32a2a10c40ec8b3d097612cc4b041d98cb606bc12681d9124247120ecc1af0cb6568ca8a824d2d4210c426e813103b21adc15d836d18fa37c42c7896086db16d41b641d9ab46545409884dd190a48cc2ca858f011e076476c44dd966e2cac59086b7088e1374938436d89f65b7c9ae87cd117649bc2c1866d088e32045da836d2731165665f8c8515a61c7c27d844710925c92218cc3d18aa307c2d88c4e849b5a843af95a32a2a1a3c1268143026210c460a84bb09660d7475c4431886216546038bfd181e16c6223858f320916561ca944125ea230c2ca82ab08ca64a22caccc1197d10c65838b2b09ba0e541ae9476869b1adc2798582849b30f45f68c5518962c4c60f8c4f088e17ac11491a083c71c7c43241af8cb6165412696a10ebe568ca8a86710cee19e40d781d90b620f0421881e3146e0d341d682cf0bb617841e690f683b31d7c33c95a32d4217340ec91cd12420d4c0cd851f0a420ba43ef80f712ba1e5a218c5b10f920dcc4e841d9828204fc3af95a30b9a064c0c895d7005e243c98085210f2e25748fb41af8ebe19dc33895152b465a844cb85d12a7a16c41e087c909da078c28f892123e204c404081af099210c427b952f00de076426343c18bc617720d7c5d10b6254540d741e38fbe63ba0d7c1af0bc20f0453e8a7709f6078a3e4d185079a0f2c2f190f319ee443a126c5950cb609343af867924591ebe3d78bab24ee2304c7d424d8cb609340d58ab6849b17444cb824d03562aa2126d5152b461f24a8a85b12d42200c76c824b049a43dc9c79098900754542d896a10bc23b5c125824d21e64e3c84b45958cb606e42ca47c386b651040a886ec8b2b16545f58bf92b462f9c4018bf28b2b568ca8a8595189230ac58f8c6d0b4227622cad5152b465a843e18595187e2c4460e899f188516563af95152b461f2443e859512cd21f6612881b8b162882409c6b730f51f264098b0c8f871f0c3e4836710272c64401c58713311f2e998836715f91f261b38b108f870d9c586478d86c62e822d8c5b10f191ebe9e68b9e8f5b04646734737a2ee5a0a304c6090e6d1e9634c95c48f3b60e4629837d17490e963e88b1d06f22eba01dc3a500762c141bf8bf68f1b44ac2ed91308bbb1e342ed85dd22e5178e2eb85e28b63175c2d8479b80ea541a3ccc233005d1e368bc85e523091cde8c385db23191c36183873a8c13175c30445e38bc2178c8ba465b8cb61e1c89a81631db91b563c2913486eb0dd4629837f16251a0693995c28cbf60f4627465b82ce1e1c322c1651d7d18962248849323918262f091888b631784896457382aa40ea189c31318290d661ac837717da0d945d2435998262f541ac8c528ac3121c28c89f48a8b1724c0c810b0d9230c22a1c13b17e515062c88c528a7f2d6c5d28c5530d22fb226ec58f164112ee2c78c8a8967322c0478b3c892f324c2668cb8890f121c7b481511cd9121e0ae814f1d050ffe08583b3063904be170812f06310f9e6078c4f072a339a097c12f2c0a580c48488928713113c2558d430ca50e162c4880285eb35cc135823705f105e617a817b02f23cba17acfeb02fe3bd20c3c39d030d0bb697a969e85cf012c02884c085931dfc9404297872208ac4a1428f8f1a0c62146c3b130510a0e2cb9466843f0e541cc8a7e842b0e44c5c41ada4e61d2c45492a72332227a0d2d42710a9062e352957481b7036c1ca839f16bd036e5f9839916a102de8dd85b0815f2e3c5c240438b8e13b2014c6632815001e00380290be25f942b688d7008602bc07882cf2fea02dc3aa85ef0be22e2a05bc0f12a5102be33d85ef0be21e2c58a8d672fd9010e00283e30bde17c43c497ed192226ccb0c4029834a010c39f80b70ada140405781ad2812062c06d85c729422bd42b48028835b02dc05780430ada1cfc3c48b770fe502be00380430a0215b42b580b70e7e1d5c3aa85190a2e02bc9fc94a1035a171c2b4856d005106b62b68007008602dc39f856b0a021d5c28b80af0eaa4fe428c81a529420b9c5e282ec83174ed4280856b03162c2a05bc0430e7e06b429f80b70b922dc40d680b70b92150c29f80430e7e001c3ab87550ad22bd42b5856d0a2e02bc9fc9807005102de0d6859f00861cfc0d2855b016e15b457a878928124ed401e8a730232569c63b409181223e420d6c28d0506001c10f80430e7e085457a81ad0a0247b450b856b034a0e0412f953b2cc236e4286428d842a001c167828d12950a0e0218215000e15b446b87bf035a0a0c39f8b76851b06b4021873f042a2bd45618283a5e61d6210fc0430e7e085457a81ad0a0247b450b8f31034a0fa4355848308a624c210ac1ad008615b43c4818b10e906b6021856f0a0215b40d280070b361d5428c80b70ef647b4967838508fa29cc10a82f4816f010c28b80070e7e15ac2b685010eae02bc9fc859b0a321d540d282ad007a135c539811918ee1adc38b863b2aca1c341e286912b1d02be10f855f1ae2183a02ac6cd301d010e003856f0ad60a34025850100aa010c2b996bc8087010c003856f0ad60a3405b94a1009602bc2b6878b00aa06b425984bb05060a3c1f341ad8ada)))) (q (q (ReplayFast.packedGroup 6 0x6400d859b0a16145c28c952f08ce0b9c43f80cf090e0b3c0658942819f1cfc05482408197070c23240a38146032cae893708197028c24880188147006c00c84610aea15dc39f89430196146c9da95a30d5605cc22780a30e5a0d5c067890d15be4f1c57a8ceb07d20b641a285f3191a597c1df83130c5629dc65e88fb124d146e06584610aea006400d952f0a3654542f5875e8a3711842ba801b2a5e0b9c06589430032146c16792b5015208e469a451b88ca15d42bb98dd04be070c0358811152a0fd2065d32b08c215d400c801b0b3654bc065851b29461d6c2f5c2cf0cee4ad228dc4610aea006c00c859b2a5e0b9c23284670a2e142c4a185770e7e1d5c0e182cf0da64714c0741c386ae1a541c08a1904be0c4c493944504561aec2f985eb2325032e2cd84650a2e142c28c85850aea15dc39f87310e5a1d543a893f90386032c4e8938f06e6023c4bf89c68197250c2f9862b2a5e0b9c0988a19124e032c675965f14ee32f4219c3991131032e03780cb086608d4685826e88c315d400c801b193a158464e879f02621f949b8851b08fe118463e8c8b0f7231d23f2cc9d092314641e381e68033006c3c387e5092215dc2ba80e92656250c64e886f265200641bb81eb055a161421384cb02e5006635b8a41003121be06781eb02e616723f2c01b0f0e15dc2ba87e510de233c0ca89650031233e3c388cf136f574443a48cf8f0e14642858ccb0f3a02520b9c44f02e64ad416744c58f0e1314b2388ce90df033c0f388cf31ce21ba467c59d08ca128e25188748fcb1e1c64e81e68ceb1f9488e45bf987a31542df8c2e878f4dc43aa820195da26da0f1cb4f16962dd40f18b868037080439f801b078e0abc00d8519090d125e61e8c55183e1c7c27d8ae509190f1e10083c7276a1cfc2ba8c9d08ce2bd400d820112864cac1e393b50e7e125c28685750a1632742338240892f32740548b05007d0f1e100873f0036125c1e382af855e282a24bc01b04021cfc24b859b0cea32744a1932b1c122d1c0ee82b52a8a249a24bc01b0402327439f85750aee0f1c286862d08cf1a0c33d8467143655221e3c519119d0abeaf58af48483068cb39819e84031e1c00d80e9265608041f083772651080600d878703d6006c07485190a164cac3c3824101f60f1c1008ec481d31e1c308401b803603a4157875d294614644ea42af892e0e0cae882af0a162b6a4eac29903ba003a24bc357003603a4ae8849690ef30f462a947717d9125ea5c806b0532327443b932b160e003a074c01b01d20dd424b90cd03ba44da24bc38d01d303a411a922d01d2006cae882af0a1621d2157c3412e8224ec8e240e980360e1c15780e901ba052c043826d0b2a1abc53540e981d2125c89a42af870e006c28c82af26563274189859d06ba43347018e012a8a2c1a157d13702be3ef200dc7870036088c57d82af0a32143c3af867323890abe3c3873f0aee0abc39882930fc61d4428585170c0e275453f83ad248632742638a5716252bee3c387552ba22b6e194937103bb077499542238d5a0e0411a826c83bb274415d8942803715dc57d87870e7e0e0cc71806b00361d7c14986730c59006e3c395a30e7e15dc15787310ea2146428b87e30c0e077453f88770446327400d4a7f95b62da453f4afb8f0e1cfc07886ad01d62bec1ab875515ea0ca49b89877265632743698b078ac62c1615a892695f71ab4078873f07b661da576c16302be39b21f0d03b07c205547ce851922692b969f592c6851f5d041474563997e339c4a1856295c7327465f8ce719ca620c38f92c494ff131c59b401b8f0e5f4c285851727f2342c00d8a7e95bf1c24a89850b09092b6e4a1892705622742264c67b14361322563ca430d0a290c382835495872fb462a839f16b52a8e61e8c55131a307a53fc4c714fd158e607922b170113162ce854f231910ce260843308ce01aca8899110c3e131433b8562950b1644c3d4a7f89ba2cf253ecb8718aa0e4460a42f992260be253bcda319c129ae2a791348ceb028c28d867515e9299e51c8a05145a290495e98f894c304ec60a465b8b1e32122f1c9e716f517562f185d50cb5297e0fe8207214d297626b8c35099a3092521d1c5146f0b8451049e1886a095c4f04a35921e1482510c92306a9285e62d8c59267631a2506cc43141a31aa4bdc7050e0625ea509cc29279a311a317c0750c5d25fe731897f1d1528366128bd3175528266238beb06ca2e8a051c00507c6028a4fbd48923cd27ae521823126b1278e2ed90608cb7196c87b49df85c60c624ecc31d0f7a1cea2f0d0550bc241624ebc9d702ea2e0a4ebd03f02fe3c124cfc99f1a363f2c0c18fc4937b1a4ca3d43099b0e0f3418443cb937a404c1e59010937b0f34bf749b3a26e0f3487d499f82ea05c47f64999a28a05ec80248d79976235c64049978b222b5a4c7c90f289e00ba4bed301005d259e3ef924f03a6550a4b0c3f32ab5252e11c83be928748cc673492794122e1a490c781226d23ee38f94fe91c313ec24648d789f625f2449d8830ec9222e5ba943d1709221e59089bd166d21f62c88cec8d531aa4443447988f2643a424c2ff0fdf1fbc3a4478f8e363312001c71305b64ae2000d52d00021e3c3d4800329d5200e8c387c9a00214d48b647b989f61124ae3465b8bc243ca2f1d0f70bb6) (q (ReplayFast.packedGroup 6 0xd9c2198c7d16ea1da42c791a288671c7c27d935d117e22f445d87db107649bc963848d01f22d9c0ce8399012647aa1f4c38129bd0d9e61e8c1f042b163c4b140a1856e00642e680010b3e02842cd844f06ce0ecc10a43678ab608544fe988901f20fa41b38cbf0d3a303a1b3c6b708660d9c6034433872a64a445f88bd11761f4c41d91b9108a2cac38f92c687d3313c61e86b706cd085639f817307d1028623086b70032167c05084dd042a0e3cc9488bf11761f4c93791b90922211423742158ab600642cf84610142137421980f9000227f410a44338866125a10ac0010142118415b873f059e2da401f851907d1028623086b7056e1cfc00c859f0d5a03c4050838f325222ec93791b9092211bc23387590a160ecc1c783d325de0852233c0190b3e06642e684890aee000439883b308cd11be09d8aa288cf0e3cc9488bb24de124445f87db01e21adc39f846707a618b415a91d5190e11bca7281b5029e4bb47aa4491980e23845fe446f8eaa05ca1e9cb4f15e251dc5ba40a1856e03c423086b70e7e00642e685750aee00042cf855b31020f4c06594a308ce02840ce80f906ce301c9148b748143620425e84b50142350c03c832b00d1119e61e8bed24562d6a230ccbf181e196c1f3947688671adc1b38c7d0556301a1f4c563059e2da45a38af50c0235ea1e9c2b70aee0004078873f27ba0bde17b887e86cf1c7c947876485ef1d5428642b78f3a1e1c00083e1056e226c1c642b780021e1c111c38707c1085e1d980cb8152032a102c6b7297d07fe4de874c83c70e5431e876a821b1c7c96296df0cba22a44a840b59826301c5a78591086502c605887f9198648ac5c240b1866230f42a08ac3109d000600c85cd06ce000465f8ce7189e02c41b78bd08163313c5168489032604c42cf869d181e24ec0f180b10e7e568c2cd81fe81635b7c41287cd166e13ec6278a271456321432d99030bb261ec0d881b509ce199c15b977a80030d9c00c85cd0002331462a84fb01620dbc5eb40b198aa06440c981310b3e02c460a81e3167a1a5c15d80b50cce19b41138583170e2134921831510561f4c43182112e7e043436e815b8c522cf425d8c8b0966093c23781c90bf20f8c3068cd8816b065439f81310b3e02d40ad95a303ff1aac2278345068e1a34a8984ab2eb9078e3568235297263741c0872d0a2e09bcaeb8223042e59e2065c6d31432522a058c33118aa065439f813101962cf411482bb01620b3c36980b50d56603a05ac4bb0169056e2c2859b016b15f4c058c8a81630cc40ca873f01621b4c4d3980e8163315439f8b87305e07fc05a80b08197315452085750aee04c406582ad14322e1cc1786bb04565ed498287fd0cc2111c43186e11916132c086c59b02b5032e62a873f314a2e1cc1781ff01620ad405ac75521ad00061b38001016a30f41b78bc2816b04c435b83572b4602d406583572b462a8c1b984dd13166372065c6b7131a2ff205ac35d154500061b3873f003217342ba85772cb606440c9859f02de032c50281e3180e24ec1f48461062a28641088ceb2e7e02d400085850b1e056c63e4001987a280c24487dd02b657444568c7d05ee043448a83d30e621cb40d8820509b20002230cc3d03260b3c2338b7487d3281449d8c3d0e7e490c2308b7483c730f450286b702620e548ea876b16ea22fc45d86d30fa646e41f4884514322caa065c0190b3e064c0c885cd06ce032c38f86b70262156c3b288bf117a22ec431883b24de078c15684fb30f612342c185390b0a198422183f70dc2132c0ad825517fa6374167446787020e64ae8896883c71adc2cf871f0eca22ec9378191032604c427d987b091a16140f1924331ba2da4ae8832883c71cfc5f68bfd0d56078c5a786d3054e1a14c0741e3856a0e646e881e288c30ad41cc81e3300a435a065c3310e3e1adc39f81310eca475445f88bb10c649bc06586d307d20ab427d886130f6160c55185850cc248c40ad43e9866228a4153814b0d0a03aa1b3c13106ce32fc6738ce50b22486493b83e906fa2f421f4c8c1116633942c88ce7197e1c7c00c859f0eca19743a64367803204c42cf8367198a33b443e869309f615f493b88b328162f5a1b3c79d0d6e00642cf813104821c7c3b288bd107622fc43181930b9a0d9c0c8855b14ce204c2c2854f0a82113c4b0859119ae304c34884fb127614e41fb83e9055a1b84265849287d31d0c92181e317090d9e1b38cc519da21f41b584fb0afa49dc4598c1684831adc66183bf04810d9e35b8367077e1c7c3b288bb24de21842a043bf8b22330a1b3c6b71026330c120c6932551078e15a839903c507fe0ca8b87305e0ad40f1d0d102c22bd47c041c386ae0d9c1ae95151625032e0f18b5a81473afc0b2913480374f1c60540198032006c0068cbf0146531460740a3819633942c88c4f06ee5fdc5c08391045604ec19b80a323d2068e2d98ca280370064006801b197d033e11587c6803704c462780cb19ca0ddcbfb8b8109f6164400d80a3190a328c2d9970f23d249dcbda88b3181e23d41d88cd32ade1dea065c77f2a61028e62797f717020b4c4168c0e80375d8493b88b30b322f4200cc0190e7e006c23080a30196033c355844f02e60b3c05492b5034613240ff41738e7e03c45bc40cf8aea119c39f8b788197028c23085750aee) (ReplayFast.packedGroup 6 0xdac35b92c48253065c2cf812903cf303c6038c1331f2068645d879110e62e5a094c1970b3e04a465f8ce506d61c7c5168bd1006e1c4cb52823919a6620c3d24129832e167c1ac8129198628e45ea871f12b62e1411c85cc82531adc349859303425a9409488e72b8a0e5438f8c3c83432d2c5ba87133291065e3c38359025e00041c39137223a44bc6ff83e70342331460a8ced17ae14ac2988693032d06861ac8001070e44746ff912f226e124c189839518a61a4c1ca8c3d174a14ac0cbc71328c505ce09d8a84825f0d643c3812f0be200041968387223a380c04d93dd232e2e2411c96fb28360f74291412f8f0e000439c41298e261c445e6403799ce303c5c0895f17a100d66768d2d1951000601a800103ee00dc07cc92d0ed900de01b800d197e000401a84fb015a1c6c154855b026203e42cf965b0b96328c2248583109620ec29c83f707fa336c36486270c4224146bb40f9806a00040fb893b006e00340978cbf0e825ba417095311946138c2d983c6806b00dc00680350b96328c65f8001015a1c6c2cf855b025e13ec607813b0892160c425883b0a720ff466d83f70d92189c1548621120a4b1c07c8217056e2e043b981d8806b00dc000812f02e60034607813b076e003462780ad03421efc094953519b615e421c80352bfa41041e28c9f205505ce00080ad006e003465f871b026201acb748cbf09f6156c6519671089216cc2c1821710962e0441d8539232e05ca097c12f006e003400080ad197e339459b870b0b2251e445492a72e1e065a097c03703ce0ec4097879d001a0004056823506aa0b64c25859f197e339438d870b0b22294ca6841e7806e0edc01b800d000202b40eecc0f02760772097c1e7000200dc1d898f72cb604ba0f3c037076e079a151c5b3194d09562d98c02844716cc61741e7826200dc0068001015a077665f8ce5181e1c6c385816117a1065eb748ca282c313ec2c8836b05b605848f4947d1949058627d859f0f7e336cbcc97ca81d3271c8e940b585ee09a2058c7170f1d026e25a8a7c806f000404d80370f1207aa04dc001006e1e244db4037806e000404d82a90546146405a94b905ae275400785cd248611ba01bc001013602c41ab984301620d5c28c80b5006d02c605880b5039e07aa05ac0010f1102c6000809b0f124ed447580b50b3e17340c9819101621d6443a8797025a1072058c789276a23ac098873f0b0a145c28c8019012a3b143ab83e701d202c430340e98f120a8c056855b293e03a46458cd90c761fd2074c6b72b4e0d9c46b883d181502d63c493b511d6079c23284a326561e240568519193e271c1918090816328cca9a86cb301d026e058835701364ac41ba40b180021e0405a81eb000202b43c080b10b3e161428c8a69087902d600080ad0f0202c42cf8131087a16142a7819710e902c60008781016207ac00082a90f02026c0748c9d0546167428c844f016a4ad423d8a4a816b250c99582d50c6a249a058c001015a07dc3c0809b0e8604c449d80b1124210f40b0834509c63ef2058c001015a07dc15487810136131449d82a312864ca4385927f1162218c05880b503ba0b5c067d0f902ca3a9a05ac94326521a4c64e932b0e861e0415482a3250a551436582d5124e54d415a975b278e0cfc87c40b1800207dc49d850b0a322ae404a409b80021e041118001015a0d64067859f02be17340fb813100d610f42a0854f089e02c411c953514de64449e395fd04aa026c6d040b1816202d20afca6110fa057a21ec15f087a330c4098ce4887b1c5c385946c82bf331467694d109f655da067c0010f02033c0f58001015a12344a1932906261a4c64e932b055207dc098806b098a4ba4227894b124d033e0008781044600040af85850f0202b409884d9087a15e40f3812931d6033a26cc00102be16742278585015a4ad4067848d870e2482067d32b0626249c1c893290626249c38580ce82bf14643c08c9d053100de0af9892803345f428c803c8003156c00c859f000200342e580370efe0adeb598cbf19462e0422484fb042e0ec497c877919b619c439083fd0eb216145284217989e303c1f4813b03ff08ac1c89304806f006400085cb001a32fc6518ce5189e0ddc2c8970f24ee22cc47a8cd3109a21c401b81fe82e70ff466d4037a78e50bc31488a719b5000601b82b718aa000400c859f02e62cf410b873f032a2de210bccc50b36322c27d848d109a21443e992f52fd22e1ca638c1514c25ec20b9c037056e000400c81730aea15dc62a8cc50b3e166c2e68c8b09f6123442892f51136290460a8a6106ba5ed410b8b8689930ab49218a00897b412c0a88ed0896b2b0cc179832892f3e740a7903a89271c7c38e8cbc84470d64111446f96d2197a05bc39f016e402a01bc001056e00dc1ab80190b3e568c94c80a187d21adc05043e9981e0d7462740a186ce0d7460384f3092100de15b80190b9a00042cf80a107d2166c22786ab31ba258452582cf040a11bc01b88bf0ed61d941cc871f16e900de3e98863006e2e045e88b372e0e334a01bcaf311fa1b845a384cb006d11be1028c4f187a2d6c5968b13174a312c9ae822730924e621f4c0a1056e0064000859f07520fa2219cc7d2fd22dd21f4c3e9298e10ca233cc4f187a307c5ad8b13174a13ecc479809091910ce2ad84dd040a))) (q (ReplayFast.packedGroup 6 0x313c2a0881283430d7434e4197910646e43e7884481934d34bef88b681331a54142402d805a00040648c150626301c38f816f181e1adc3b288bf117621c493784912b460d5c04c83830b363054603873f01e25514601819701d22fc20cbd927129e55ac6054099982a1c7c35b8bed0eca22ec93788bd107622fc43187db09f626044c28b4f01360ad429d8333036a05cc33686610892113414497fb2eb62a3404c4173a5fe15ea0afc1c92381029e27d866b243100de09d8a1f0cce61ea016c037015a02c40648789276a00b46628a613196322c27d976117ae028616d870f0cd500b606480370f124ed405680a730d605cc050815f076600b2053c0c9006e1e249da80ad01621ab4a51875906ae161423086b706ce029c1ca947682e761ac26e822902e62f445da8bcf0d6e619c2f6919282e702c416d870f02e632fc32d8a1e82e71adcc33813b06721ff43fd92f510e2218c42988c326ba015a0afc00101d202861028037015a02c4064873f01421aac0af91fb044a05cc4e391d3169505ce16d895b16ea04ec56a935c82bf327444988bb24de474c0abcb7516da048e09d8b3881d3465ca8b8b89047210d4980840e81430814050839f15e203a2016c02d0192166c01b80ad016200040ab91972a2e2e2411c84352836103c64e85cd09da224c1ee9181117a613c429870f024500b6064859b006e1d443aa84dd02ae1b348cb9517171208e421a8c9d0b9a00b49f9855f098d055e064859b0b0a0814050839f01d1028601b80ad016202842b140e993262dd2050c17301d20f4a01bc0c9006e0d5c1ae95a318aa4cac05040cb90221d72053ccbf17861adc0cb4037819200dc62a8ce7198a29040008bd7014e2e1c1d9815f02ae33842f687210d6a298427d81a10c52079c05481f319b219340fe80cb03f60b9408141fd87062cf4ad18945191507ee1d98231129a62220f9c6b50d225d344778b3d110a55b4c5241e7998a13ec6548c9d0892229c99a85828343339c67086b50bda029c5c383b305b6315439d8321065a068453b8cd90d221c5447787a30f4222149a188710fce1b7436d95570bfe499417e82c1057e108c079849a8343339c52093c727f2322c25d83f1312e2514223884d167a292406587ac82af2f5c52080012d4a545c097823919b218a493a81571679057e01b80010192339c5eb80a7170e0b6c62a8cc51482057c670872114c2532c27d87fb0ffe190493b8cd92ec21a9464595a30b3647041f989530705057e1d9812f0472447493a8382814f3154b2282b5269a1ff419088630e7618a4bad86e30d2a1a442658c8b19b2166c1f9847e806f03240af93b5006e0f9c1ca86b706cd00de064800102be1ce419693b5006e0ecc39f911d1c1620441c193dd0b0a08c47d2887708c2029c35b8493029e21940d08bc282bf00dc000812f02be124c65e8c3d17861af40cbc13b10c9057e000812f032e0e545d28c4d05b64cac09d84fb12ae22ec93791b902bd065e0cb81a119c61ffc93b88608343271c34e41978e3e313c0b98ba4825f0ecca8b919703e62e24397831704720764383941b025d00de0008037197e30f45ba8bc3269a256c19084932afe1cec65d862914b500de04d871f006e492c45d926f02e621845d24173a49622ec8dc8ce282bf5e942c1412997aa1c3c1d98ced19861c7c51c80010472465c64d8ca72df6506c97583dd29c6048ea8b8629032e1ca206cc5911115032606480d9182a0ecc6738ced0d260e3c5c396ed17ad0366064838f01b2303c6038c130d6e1c7c0d0876681b303241c780d919ca330c38f924b117649bc4308c5281b3036465f817306d603645718a2d0472158a06cc36b01920e3c349859307662dd4ab1871f311622a2064c0d9015a02c40948cc5147628fc60a8ced19ce1c2c349836b0e9222c4457887110c6214c0af8ce10c661ad4c4d97c72ed65f0429686150db61c9c65481e103f60ab409182db07f60324c2083252d5a2e1a0afc12919da30541b580d9015a057c0f38129193a290411c41e7825233b406c80ad0e1630541b58ce70d261d2445491db170e2984bda8c54825304a40f38cbf19ca303c0b9d54d0d7a05ca0f3c12901b202b40f38c1317e218cc1de8bec83cf04a406c80ad0162079c6618cdf06b218cc4a78ca70b6a61f445f887110c65f1c43d81e107ee474c5c286d301525b9cc20868b055a130c26586e283ef0e7cc39898283cf04a406c80ad01621c2c349836b0e9222c4457887110c6214c0f3805793fe280c65e86332f825f1cbb5887b315e1c9c0fe8123083e015a0f3c36b0e161a4c3a488af10a622c443886b72b8a64e4626863310f614bc3934129825228b46728c0f06d6158c11c8ae282530364056812918260d6434986b706265a4a094c0d9015a04a41ac8a39016200045ea870f12b62e14a8b9197047218a421a941b081e326ca7a8503032f0c840ec812f94e2148a094c0d9015a0dac34986b72d26164c058870b327204a436597d10472249a094c6930d6e16fcb4940d981b2331460a812f17ae338439085ed19da339c349871309f6518a06cc1970b3e079c0948493032e167c06c8ce52a9a0dac35e92c481b304a40cb81f719be330c24986b700020d645ea80af05b60364314894881b3167c3b288bb237222fc438894f0c2e329c0f096e7044a03620fbc4930b3e) (q (ReplayFast.packedGroup 6 0x7c40c6831e82c31d2445492a7027616442bf857d0cda1be495c40c9805a0324056835902c20ee40e381dc84a70a8c12941c786b200b4b7497850b3e071c6618c1305522f520e3c02d2f0a5ba43858693052e071a0b0c0ad076e5ba40ee81611986304c5ea82a305531c6c27d82db0e1e04ec335825282c31c2c3498223038e058415441c797860b445dc41618e1649fc45491db02b70b6c0ad412f8d5e1202064c001005a0d641db96e901925accbfb812f0b3e071c65f8c0f19ca2f44389813b0cca05820e3c1c717862f546968bb8838f167c14b8cc31826337c65382db027613ec22487210d6a0ff4129884d038e20d4c298498852f1a4c439871311524a9c14b82a9980e0b4460142978b3e0a5cb5183bf027625b214bc69305a22cfc688415f987a24fc61740c98192303c6728bd11702313c38982968193057c0ff825505461a4c06482a885470a8c66140c98d260324111425584aa301a111cb75127e2db20ffc2231879057e0ff869302be0aa65e1893f177107fe6618c13170a314c653813b09f611240ff415f8d2621cc454815f180e24fc601415fa3b64a9c16d815702b704ecaa9407f8d761ad45bf4057872201fa01ac66b0b0500b601681f300ae00b40ad80352ebe2cf462a8ce70576050409f813117ae0dbc3558a410e8600040af85850ebe0d1c1a2898f05522cf46738697198a13ec5eb8c9d1952112435c8583109a1f4c43186dd0c524f1c66c8a7706e2207c5c3415f80ae00b40ad80352ebe2cf462a8ce705762f5c3558743276a568c2cd834702be0aa622791fb19c25d344b08cd882bf32742e690f70ca647dc1e3403580ae00d40ad8cc5005a2f5c0af97e685130b84a47415f90fa33b459e86a1281622a4953970f195204c4245866d19ce33b459e86a110fa502c45887d306fe13249cc947302be336201ac05717ae056c01680570002331411a8743006907f693b9858806b3154676837d0d5e065467386932a3200d4458954523f6218c5c38ce12d5a0ad4bb58629129202b20adc057198a00b427d81fd2ebe0a240ad8c8b088e12cc62a8b3d06e6531c62a8ce7167a0aec5c382cf1bc2208a0adcc5519ce04c40ad428983fa00b402b8c5519ce3314baf8b3d05760dcc2598c8b088e13ec25d815b02620a243aa8b911d410a2662a8ce7167a0aecbec8b87059e372c411415b967a0aec1b98c8b088e1a54bb0884d10561f4c431977b0cce056cac341fd80ae00b425d8c8b198a16740fe84b30f0e3b720fecced09f6339c34a823518aa254445492a703fa5d82142c449245e5c3a129ccc31672329a120c381245908162198b2a83fb04c492e41fb87e65ca2088d753063d015e0888bc3005a015c65f975f16560de45028001187a0aec1d482e1253a09040fd850514424ed42cd8789020607f407b8b75059e0e6457741fb965632fc61e82bb140a31f46f881fb298e04c41024241925a471210bc3230e1e5caa102c4f9121e5d84b88884d039225020fdcb2b197e30f415d8b75059e0e6474d4111805a0444919805717a25d7c59b837903f61aac10282172b450816c418205089e292a10bcb3706f248cc0f9871f0eca22ec93788bf0fa62cdc27d8a2d0e8604c449d834730f6160c3368661088611243468ca30da611bc0b2825283f713ec38f865b190a509c22387cd24e2199cc418205118e5dea088c111005a07ce1d481e785c224b49928a428223015c0f386b70e3e04c408889c7174a2bfc3b28697057613ecc3d96df117616142c7888124de2ed437085830d5607ca088c02d022246c435b802d00ae079c08895a306ce137415d837902820b3c6e68e990752023caeb91c513a6243a088c02d00ae079c0008345068204440fd93b50f1207f62cd893d028204fc8e28103107e243c07b971103da149c18b83f32b9507ee0f384dd0d6e015c1b382bb30ce0d5c09881fb0b6a13ec9ae96df06da22ec3e68881281249bca2b85830392562a0fdc1310d6e262a088c02d00ae079c2378341068a04fc09886b7000224b408886ab0b364ed43c491c5020613e407b852707e623f42da935d2dbe22ec440926f0dc2160c0f9c4cb0886120a088c02d00ae079c23782cf02621adc26e8367131607cc0568789233a0444a048b7c83e70d041a2813f020603dc19441e780ae5d7c01641c7909a212c438864119ae4f1ca17862930c504a62c8810d8e2650a202bc057021a4e5c016410d80ae0dd43c3838d059e11bc86640d986ee305a058d12f1fd214cc89b405783ce1e1cc1c802d046a00041d4925d05c224b409880d9197e330c1208bc3077e305c3498c9d0e2622c445788a910e2218c42992a7021a02b4058805729ba5c645ba410d8e86471439a84f90c525d84b568c7d2a8a2dd206cc02d046a497409883a92dfe24b417081e70f0e60e43a1871f038e07ec05681f30b0a043435b80d92a8a327459f987d117e21c4c4d92c5025229ba06cc0d903fa5a5a086cce5246604320fed4c91baa21d206cc0d9170907ee0e3802d046a497409883a92dfe24b417081e70f0e1d0c0818dd52e1207cec1c81f32a8a204c57141f3840a61ea0e3c02d046a497409881e70f0e60e4000854f0b3a071c05685b50879071e8c383a92dfe4a7449682e1046a040c8e287390e6a4c946ea8503121e149cb2c81c712ce0c343e441e7805a08d492e8131187a) (ReplayFast.packedGroup 6 0xc2c15882fa86170c2c6214313863e0c64b01890885e7023c179430d8a1a0d049c142d38c660b4a185c21518490bf65b18b5f16b216c45aa42fb963e2c4410a8b0c85d70e64c1b921726910b4e15886bb0d2e1c3c38d958f0dba221444197990f9e0bac0b542d1871a0b3c51190cc8253310c0948baa859b16441029429287a1c4c5d642c186fa0ddc5d842bf86fe24fa15bc37d06ee2e8a0eec1930ae506b62c881ad18762ec40ee8c48835b06b45d0812918590aa636682a685472fcc2d88be6834316d40d0429785622d62145c8752ba207aa117c6c3045d01fe1b1807e845f0d74117428586ba1e32140c35d0f9509563da8c3e84a7133c5244239b11e49e492c422f889216e409d81fc836b2d5c0da8b5880ff1c6c03f422d9d7e08ae0a8903a84472e4c639813b188e22645b042178cde309a102c71f0b2216d427d840881430b6c050946683ff2e2411c41fd907a0a2c0f141efadae0e5401891ad243647920dec35d2f7103264df8c651872025e1fe86bf0e4217b427d85b308920324426884b106a21c441d849f093214dc45385390a7a1b5c26986372d9e64b4bf887a9045e025a0dac4f3019106b62c881ac82af2d646169517099e2102091cc39019316cc09140a191524a9c45784fb0b2251a203fc4fb027616cc0508122805b0d8c05b401b8d5e195a000c02d2dd2055c056802d0192006c1d8800129724be444493b500fe32fc5c08ca319b62cdc32d8c850d825c3c2f682272ee6213203fc1bd09da0b3c237807f30ce378410290ef03fe2704443871b044e0a1410b4001805a006c00081738a9206d2000c02d0192006c0ab80ad02e607bcc6e83b103fa0b3c23780010e8225ec17091c5264a13e428285031442105c098822b044632fc651923919b5088e11181fe845706346bb93e9065107fe03f8cbd192a2dd40ff8b2a844701fc38d8217089216cc2c18ddd21ca21341fe8b7f2ed22cd210bcb2519422ee434b8216840b163c578860319062c840ffc4490bda5d3a0fecc4f185e30f46268b5b162601fc22485ed3136089c34b923483df0ec43aa81c3abae06d20decc4f185e30f462681ff2e02135c1ea41b5876224b4170929d238a4c944874173805a006c07cc2e10be203e48e24157805a032400d80010efe1cd4314877f07621de433887590b0a19ec359877b0b3e4be4a5c98ff0592533417091c50262063427c831f03c24ed4233857d109a212c41587d310e220ec102830b036a328464192591669006e01696e9003500d6387958e8037006c064802d076e00d465f89ff180e32f464a813b0892055c05681c3187a0d745e186330e3217b4387832305b664240b99401113a13f427f91b90fd20ce417d822f045a06f20e1c1ef1879055e603877f11121dec61e80cb17862dd42cf858528be591201ac02d0192006c1db80010386055cbc288890efe02b438d8035181e2fc40fe8c02806b13ec056871b0b3e00d409d835d09f602b438d859f044611242c1884d10e2626c0508bce844732842f68633177205ce387886682af055c6078bf1180609543908173015a07f6319989b10e2228c0fe4173889213ec3bf873502e618a4bd9415786ba04ec11180ad02ae13ec5c08ca3072208ac2d9978a82af094c5bf8b6d0b66626c99a815684a70d74bdc97fd0ffa21c45e7989b1771088e09d835d09f61dfc39a877b019618a42cf85850afa2134428887125ea5ee45bf88a716d9070e0e18889189e2fb46178c4d03fe1dfc27d813b089202b42c193353135070e6278bed185e31340ff8b5b09f601fc09d844907fa08ac2c1884d106a21c4bf884990dae229a01ac13b19462f4422483630e1e0b6c01a401b805a006c65f8c072dd200b40648c3d0d9200041db98270efe02b40f781c316e907bebfe8bc2803700b4b74802d076e006a0b9c4910af616149e940e98b3617c41ec845303de244406f8a348037032401687bf0b3e1b2400080e902e6006c0e1d6fb232e00ac1ee941b0a4629c49f481d882e70d5c1f4835d1806568c2488bfd01330264426401b8f7e167c97c877f015a13ec38d801b169e055c09d80a11695006e27d86c90f7e167c97c877f015a03a400d8323172e04ec1c8822b2f724c143fe86610892328c15a8b28803713ec00d87fd109a5ee40b98c0280371c6c0e1884b10a2214c97a97b9181e300c04c801b17f9070e27d81c302e711240b9401b803607f6c848b96803718a431d801a8387300c651934d177103a66278bed185e13ec09d84490b062134428809925ea307c2cd80e903862d6cc2b8ba483f71644c1a81f081f34a741d8928b01f107c609d859102c219842bf41dd89f616cc0fe9376838f1644c42415f8d4e07ea07cc0f9038e243a064c0c9005a0b4c0af8cbf19ca328c2c8970f109a212c438883b036b0b4c65185b309f628b41d882e1125a4a740f991c5121e071cbf08cda82bf032401682d307621d04170892d253a07cc99287090262243c2a481c700fe057c66f8cc3170a0a8c653825307fa1124426883510e2520c24c88a7059a0a0436b97ac82bf00b406483b105c24c9494e8741125a1c24487854903e6071c49196e306ae13e409882d30d2601fc111815f0b22305c0da88a9192a4a9cbc841b5856a1a4c60b8427116222a443192a72eb610ac0da81b1127e5d8465089e913ca18dcbab41c78f7e))))) (q (q (q (ReplayFast.packedGroup 6 0x635c0988beb07620a220c5c0c9188e004c00089a1133a30b43918c430b460df438985970d721354455842717be10b410481b7036652ea091d8070f2a18a433198be819306b40098001031602f40f38bbf17ee0b6c63580010b5205bc35c84d5024604ec0648449026e2144418888325ea126419c83f70cc656a4c0341e7821a213441a84490b5231ac35c84d5093203e49b941ad8002062c14188a9254e63d20c5c01318720df43898013000202f414188a9254e062c5f485a103e1062e2cb83b12bde04c414440bd817a2e8c05e8baf017a004c000859717621a045d04161873e0bb4c5c41378b161caa094c2b1084d04362c5970e817b00042c58013017a043462382b7035904360869907187102f616081ad18e5004eb7480128053162c01440b78e2e1c2c447402989f600a201bced50eaa3b42014c2db02760cfa009c0130f1202dc9da80130002079c2c582770002162c00981e7016e00a43d780bd266200dc15140bd8316000205bc001005202f405b8160817b0b44624402983fe00a400993ee805304dc01481ff002600040948251177e02f4635881b17ed04de01481ff0d5e113c009800109121d0c11a8a4b23f604dc094cc430b4a04a209bc7d508b61c7c2d58765117a230442987930b56162c112855d04a204dc2f34251859a2eba09bc71f026e1c3c4e189bf09ca3192112c2cd18dd07fe009800103fe08941de86ad0b1608f41ab825104ef310c60e85a5014e0bf2128c58b05461ebc01bc2db006d089611286ad070208f63c4875a844b0ee41df41ff802600040f3cc71189230ac1228c6c826f1c4cae1402d8cca51ba009c013005a113c1a6800118862e8c2d2812916220de409b81610d56292c5f589ad03fe31020b0cc4316221a5c5d183790b4a162c35b8c47257a1c4c95482c502c204c41c781e717d504de0098ba3069a00b462180010b4a04a458883790b160b3c5ac82b1044a04dc9148bea826f1aac0948b110d2e2e8c35b845b0912166cad1813721ee310445092d921c622fc40e934310c646bc09c8c3e844b1e1c1c690cc82532e8c22786af025262245258c4717d62824349833282532e8c0b78b590252311cbaf83d317d504a65ac86af0d6e2e8c15b869310864b145f5823d0e8608d48fd41038e8604a2009c01300020d3401680b70d56113c1b8836d02062d7c2c586c506ea61ea09cd3c72b56201209bc6ab0e7e04a62f886cb2fa20d0a05bc787074a0e3405e8c6b014a04c405b813b2fb22fda05bc2cf15ee4332052c58b1025004e000834d005a04a4baf98e5089e62242d5871f00262eac5af80b717e5004e2c5871f0b5613eca13885f01e21cfc357845b0d6e63ec409899324e222fc45e8131026e04e45ca897312ee25e42258871014a166c1118bef0e2a190416c82dd00261c24403890f046647ec5f88c572aae18541fd83e484470fcc5c6412982520d5c1118baf25622efa111c35706fa0dac9588b94825300043c3834d005a04a41c38e031c0255142c580bd04462fda094c0bd18d6040e2c58375102502f62cb846b025102a65ca836b175d00b61a680010b1600b460e8c430b4a1a5435b80a7058a4b0c96c86f10dde3104c4e81ff109a2d64431987104ee62c2053c8bf0f8a22ea016c3bd069a00043d78251005a4cc41568bf316320f1c612402d8b561c7c2c582ad17e626e42a18c2506c60b6c0169477014e02f45af838f0e2a089405486d331125b9c1538c5908aa115c1658931064a040c67542ad8b161adc4c982a284a30d3400083bd0f5e5d7c0c5c251163230941bc93cd0d46023c223884d10561f4ca6183e303162d7c9218315055a22b412781cd300231620c5c3790d8a089cb8191b503163162128c0010b161adcc7d88bf11761f4c431926f13921a5c1bc82fb057a62c431492710cda09449cc81c9248a308217dc2ad24860bea1e9c36324510f1e16d89ee877b00041a683bd077f311c60e8c430b4a22949df92c2877b00041a683b98b561ebc50698fb117649bc3c8887314250dd609881f2869b000462485a109f600a458f8c6d13f630ac1a682d12b462c7c62484fb0b4231b44fd8c2b0d561cfc22786970b162ec41bc89cb032a0e0c44a8b63059e288c11386bb0b360d0c63388a121c60dd40e488ad04a2428c3eb861311190dd68e09071039a317a1a1d1fb0686248c38442d1963e31b434b85a10b162ec41bc838d18e61e1c60b871305a222a40b092a717f257bc09897d8869b2c7c27d85a118da27ec615844f0b162ec41bc834d0d560d9c1b8ca4b06db0e0cad14367963e2ec41bc834d059e288c2cd90f6869b0e343c39136848319341f74029848200a45fc8bb105b60d8c624873f032a0004636858b09f6168409d8a150e5657bc1c78883109a214441592f50672554c33186670cda2d8c0549545314a30ac15684db08d21b7c1f186292bba317c31581ff18cd00a61208028867f19acaf743338e260582083c06b13ce052c0838b7a864b19341f895dc814b0294b75402980022f046398bf9176231242cb82db02761684af791e924ee0ce44598028848308d4120832485830b0463943258002162c11a8c7317623124636887311524a9c92e81312bdd0c7e27d834c85fb61e4c3e8c4485f70bec17e4317862e05940aa8e76862f40640a88ea085f71b1417d430b9d5e05940aa8e7885f7) (ReplayFast.packedGroup 6 0x27b4a648098814f0dbc1b18be917f22fcc5f68be7014e4a8a04cc4ed013205840ffd03302a23ad204cc0990795046608c87ac83e71cfcb0b966c83e3004c03887890ada140404d81990aaa171c3c387552b461cfcb1981d1087659b439d409b8026590c04d40bd92d658cc17b809d8ada140446581411251026e00980710f1215b43c387552b4614043a8873f0b8e042c22e809d00d602f404d91f50e765b1418e409b8a0215b422e84ed2c6625a490886cd013607c41b7816101a907c627681b902c2079e7ca815d1d6902f62b680bd301e47d45ed873a813b1cfc009850110f2042c3a7856d2b46171c0f3867f0cf61c24172809d2c664f749f4819d00da0c7414f8082813b0b94217843b24220f5cb09873b125649141958917283a02748b341e78e7e004c2808879021615b4ad185c7017a14740ce961727ba01b4196873b13b20c74307972910d2020cb1b89ea817b15b4b1981d12d1a10ec908873b060a188a054cd31017a02a20e1c0130a0217243a0801714e2376c2a941b78b4620ba0dac501313e15420c5ca7102e714642a9416194ba135c627415785021ac45ca40e981d2613a091d6332422117a038c0132dd20edc08597f50b925b841db93092dd2042c2e4807100de141c2a287312439043611a86ad07b617a434640e997662eda064d60514e204ac90783128157561410d86a7015502f61ae83771739004e00980008133054418440938342300203fc06100be0cbc4f340138372004a01bc3812b4500a697d98d68027000405e8029006e31146218013185a2e8c2c5807f0efe5acc5ac8093162208e49da8c1c812752e4a518beb06ae0b6c0c5407f802600a42e68c4900fe162c6168c4309aa168c35c80bd2b46166c8bc862f01260e045888d4f21ee0ac45ac87a701ee4dc2049d5a306ae30b42d189a317462fac1c182db02c226b40da80e9188101fe6218c2d09aa162c2d186b9183a13b434a80a71c5e227c96c884d188220d44319871240a055a01bc0010e46004c0148c2d18862e8c05e85a30b16135403f8099276a3074276809317d60ec401b9494813300a46218013017a1c8c61685a309aa162c03f800d13461cfc04c95210c5e13b419786ab2b46166c06483b1021a1efc2ee8445144904364bd876f27ba1484293892308e61a32064c3571746168c38789a317d60e0c16d98d7026e212c44187eb2f3e095204cc0291886004c05e8723185a168c26a858b00fe003435c873f01321aac2cd91790ede0324086852707c60fcc42e8c3e821b38b453880df27d235da064ce2d17d62cc409d904a813300a46218013017a1c8c61685a309aa2e8c2c5807f183a024c5f583b1038600de60e8381006e2c42049c58b0b461ae4224836331ae04dc426888304a65e7c61f407f8b9a1e248c093b509d900a600080290b5202f4049807f0b161124086884d254e20d442a80990efe5acc5a486c71756135424c83fd32462ea204ccbad175616a404c407f8126000401480bd002601fc3bf93b50efe16a409183b129721de497c8a5d0d6613ec224810d12ea0322091c58b0efe5acc52e810d109a21c40b9855b0e6a18a44539923024505ce086885125ea213441584491066048c97c942d071e064c6718be717e61a54236800d02a2415a091cbf118462d741b182db140d026626a96fc80ff024c00080290b52004c03f8a5d0246309c6348581021a026463141238aba162c2d488468193308c58b84cd320501fe03f8093000200a42d480bd2b460e040648c6916361ae426a8449021a1a5c426883510c61264c5f83f707fa18a4c038c628193024c00080290b52157438d870f02e6162c0868a5914a2212c26a83f710a64ffc630407f8126000401480bd002605bc03f8a5d0b1616a40db80c90bce15745fa8c2718d2318c10b80998d920262064c0c910ad01fe2d495a306ae06dc2c58449021a213442892a7106a218c97a885500fe1ae426a96fd09322fd463183f7024501fe5f9807f18d106de0b9855d17ea26ec04b8c6882e70ff439085a90b162942049c0010052024c07c8bb0812705bc00980bd000200a404980f902e503a62cd80f10d5a1cfc20086cd01d2603c157417397f2271416d8363021a04ec42892f50f2a554c1148b63163e49d4633809718d9056e8b085351fe9024e0148001017a004c2e6809301f3496c45d80c9a4de0432049c5a90b160434224884d106a0324615859b31ba31b41b386b909aa0eb411d8499093a45e41fe80931a9e0aa463340c9821a213441591d92ebe2c7a014c00100262e840ad8c370e361c3c0648be9050a00a2064c0bd0002004c0ad80c909f630dc5d08c35048a306c2cd95a331ba0d5c58780f902e630cc1698b5682b703240098ba1000202f43bf96b316ae13ec2d093b518364f3442892f5036e2fa4142815a836f1dfca5c8b0f13f630d2064c013187600042c58c350d6e02944c9813103e62fa201bc08f006d02f606480bd174506b6319988524aa2cca05ec0c9175e004c00081ad0b52032405e8ba907fa1afcc7a8449109a20d424c81b399562eaa05ec001035a165c06480bd31ea213493b8835116611242d4943b174e06cc5d6870b310a2eaa0d9c6491756601c35c84d5312106b600980c91741062e09d98d725f6554a064c013017a03246168001188e165c1be818b188a534445492a731aa)) (q (ReplayFast.packedGroup 6 0x35c0c980290026064c91e87072c86041c044810b0b8e1724001873f00ce1ab43ac827701220f1476240d78026590c00585c70b92019c03d81b9015a0c8c5dc8b97045e2f5a014c38302ae19d2005c00b0026171c00180672c8600a435686ab1a9e0e0c0ab8161225100a600580130052064c40c8211247a1c1cb218107010e022408585670b8e1724001873f00ce5adc3ac829504ee0d84762920b2a36117428b848101a3034401e40298026590c0338083045a0e0c00180670026002c134873f0216159c04193b501be14042e485c7030a11741fb972d0d5a06cc00996430b8e17242cf838f07660a1406b80291875035e06b8ba117d25c040a440d7a5461b0c45f88bb106a49bcad698d717cd020e0a981631d0d002e0099643001501ee03d902c80e307949fa400b80e2004c2e380030e7e019c1c180f1001601a40c9826927ba01d403693b509de4e2c151400b8026042c001807107061ab412185c70b921cfc03385290016064c0c88107247a20643a38089010e1c1c1358759041e09dc762800f0122081c041827305861f843d882ac81070d84905845d000e036c636400b8026042c0018071070603c435683570b8e172439f806704d214040c2870927ba117403a806d276a13bc005819d1032020c14f829d03b20a82005c16f03360ecc187800b050901ee0a88eb080532d8c5d88bf90052402a038c067012a004cb21800300ce478c02380130b8e01c48fb98e301961d6c9da807303b61ab45448161079101c60018067045a528c0ab400384a6004c11c800300ce0252001c0130006062c0338013050607aa001c01301ae004c2e480032c86019c009938700f5000e00996430026167428c85c9000601c435782cf0ca60ecc41440d7ac86019c062c387012902f6b21807b870e02a432286d480e3004c2ce800300ce0e1c0548e011c0602f4116400380ce004c9c380670026506400982390026590c033804700e204c403d816f015243fc8668207023e031406b8c4f18aa2fb462980ad174a07dc3498003045206ea06bc9210bae176c36a8199225d01c603d8067002601c414683870152070c0c5849680e3004c11c807b002601c403380132076125c0aa8a710a0205cc36a407b802608e4009964301ae06440c681930026019c294816f015201ac866911d1fd23cac062810104fe01fc5bd87b300f6611a06bc1ff01ae07c406b801300ce17240ff80470a02171c294816f21fe433424b83e1040e047c538912f063a11747f482751052095c89c40d780ce004c2e481ff0a5201c40cd805321fe433424b83e103ba081c08f80c501ae44bc36a87b31d56147489042a380ce44348168155002614a40b78a711fc20a8c88889f1085107c605494df042d066628c809481af06640c98fe901ae40ea04ac733012906ce0858acd0ace171c07b8af500ea06cc0f8819c855b04043ba42a987e6148a0dfc62f01ed061639f81be801727c40c285e51e8a43d47fd800b21690a8e03385191c8e0a8a153c03b04590a8e7248af508290a869ce868c831714040c542898c3a2c8a142c53f01590a0e5388281aba24aba13ac72504e909e6538930684ef01ac28c91f701ba47d422e807502960c742088087241508963a1982283ab590cc074119844a60ec5d2409985ce07542604071ac8602a2033c09900e2004c033811904f2050c5758a7103ca09dc06686472d9218bc07b85090aa909de538819f0b8e18bc27493dc83ff08e4009411980ce026403887870e7e0464be986730d560a4c0f3c95d27b9019e0f38067013201c43c397d30e7e19cc35682930ca64f720f3c067013201c400987870e7e1e242b6811905ee29c4280930712f6147c2aa85c727ba484409594c92afe1cec3de83fe8233004c03887890ada1e1c3a9873f013209e453891f50a024c1c4bd81e70a3d03464d78119072a0582033c09900e2004c033829314e2050cae891f523ee09dc280930726fa171c28f873b03fe10ea033c07100262bac13c80990026140428f83e3000a019c9f484e901bd019e13b80990026140428f83e3000a09e45388555260e171c908874f00e21cecabf843b0c962e6406f87092a1e019c3c380d10ea65cba13cc0710f1202643db801284ef01c43c4425593c2187422240679ae61abc03380ed15821202053c0a72069094e0858012813301c43c480130132042c98340558be201520c4ca9d03110946817814f1f2508e6b218386844b0dbc1b18bec82af4cc40ab4217874a1f4458141f39b02054468a41f1831a064c2e39643063a159c22e980f00d6187c20841e7831a064c2e39643063a1174c07861f242106ceb17831d0c62117206ac7df0aa902f6c71818d0326171c91e831d13ce041c909980f0e0e0a5410883611222021c905845c814f054475b40998026171c2cf80710f0e1d5404c81f10262064c0c680a70a3247d48fb85012b4625742aa80e905420fdc5d08bab174a2e7cc6a93b904f1029e0f880130326026403887890f0e1d542e381f301d213b405e81e7014e06cc06a41ffab461e1a0f9c0710f0e1d54ad141f18132004c03887870eaa171cad180e909da04360ff815302c639f2053c1b93075026e078810c813301c43c387550b0a026c0f883a9002601c41c787872b46171c2cf80a7002601c43c4856d0a02064c3c395a30e7e171c1d981f30e76) (q (ReplayFast.packedGroup 6 0x32c40dc8a168047004c3a180030046027401687510f121dbcba1409d8f1600b601680030026027404a80dd2a1246f204ec023005a004c3a18349012a014e2898708805b000c01196f500260d141a0802d0eaa014c2e985cf25f247b4940854b0117044418c40538026000c04586cf00a5022e011802d00261d54a5480030026014eace85d0805b004c1a2800300a6000c00980230b3a00b4045838d0d5e606c2888ab88117027425585d30da2546a016c78b071a008c2ce86af00260d141a3835700065bd413580a7005a014e2e9808b0b9d00b63c580230b3a1abc0988013250a606c36780532a1a0f0c01640a7868211dc04e84ab0ba6548497c92612cf1008e0098023014e1d7c3ae86790f121dcc8de40a78f16028e2ca80a28047004c3a18003068a0d04011930f018a029c3a9876f01d6022411240a786820d1498780c5014e21d2062c789281221d414591f723ea194caae93b500d2257439b8b13183e0bcc627402380260d041a380030e861e2c5e58875051603748fb91f5011235dc011408981120512011c06d00ea1e2c1c683570b3e031439b80ad00464fdc9e7837b0da6350c0348a6326d631546258437189d02fe16f897a814f47d45388d76813b11ec23a8224811714048f6407ba8b2130a016c5850006167ca528a9715ce00b45744023815a236c5698ad713f22b62009c0d100260e0cb0b80d100260e0c045887f028614640438a7102ae07ccad1851d00f61e2403e877300464f744ae80bf0219022e3c5808280f7004c1c1808a8047029c04e401381a2000c009802301e202a46bf803d82762d0a011c07b01a2004c0018143004600f428c873f14e2568c28e87890ee61dbc03e93dd00da257408680d70d5a1cfc9cd89f681af021c53680bf8bca041a045c0d1010501ee3c58022807b004c014c0d110fd008e068808300270e1c01187550d5a03c427480d100061e243b9876f005229c457a807d27ba037c036803d0a021fcc8f6940f0aaa48440098db704c1004e0018a7114da18bc036805f00e601ec00996eb131e54e4a6481c525ad01ee001830b01b612f40ec82d508b2162c555403d870e03c427480230f1200a49ee806d00be037c03e8af514e21dbc3b987550d5a034400185cf007a01ec093823123cd01ee49c807b08aa178a03dc68d098608cc4be403d80be257425684a509420e24b75834b0b5e03b2014c023070e1d54068850c804700f440880d7070e03c427480d10b36008c03e807b01b602fa011c4e9070e03c440880d70a3a1ab401182650972049c119825b01f9008e274838701e2204406b802300fa171436785130b36147401e851914e200a40808d4280fb04ac9ee402981a2000c9c4808b00f6041c1e780e915522a941228ab28047204406b85190a2629c400185d1070e008cc4484b10aa9008e40880d70a32144c53880030ba200a400183bb1022035c28c851314e21744015851d06ae0344045802300fa57a4148960300d100f606b838701e213a49da81e6804712240688003004617440458529005600f2083c00313e602b42b88abb1cf24094231902282034f7406f870905c6017c48940fda7ba037c02f82f481d331a46218c4f0a86232206dca7301b6058206bc26901a3000c0a340c589ea13dc23c970c817f3b540a89050817b3e940a79042814f05ec0ba8fc2813b3f8c0b8902e8047022c0018c6915d21c5c0114091800e0032043c0a702c6054c73f4083810608b203fcd8d02a2347a035c0750d3d019e48782a880ab1abc275977f0a3a606a029c67f1b5a1474a9f40238116008a01ec6510ab100ce0e0924703bd00ae2068554805312e42aa402380062ba45458a97101a2a82009c97b002618bc9ee40139b5a11fc6b983f324225764b69400b8b16265a001c00300ce0a2c01140038046146400980672c86042c001800b00521cfc2808269012a0e0c078811b2cda5a3a014c013004615b4014801300ce506405e40298026590c01180670a320312011c0130016473a00cd6330876117a005c0132c86006400191f50016019c1c180948033019c13480132c86002c0098067000614049f4802b003e008c00c83830e7e1d6c33989368033002c033838b054d002e0098067006600a42e485c70016000c8fa80188067004c014800b000647d40338095070e04fc04e9632805300a403380130006002c8fa9643018a03c4356873f00d65814b01819300fe171c08d81d5010e2494019821d05aa015414a8411007900ce005800323ea064c03380130b92590c06286ad0052046c0438ec50b8e09ac10c8033065d00f64658707252100ce9da879b01a100a60338003001647d404a40198ada1cd428093b52c6610ec22e400b8016019c134400b800604ac005873f01e24f72005c0132c8602a41c380030256019c7018e0127b9000e00c80130016042c06b82812c86000c39f80670a521404b2480cb0aa601ac28b828f031e00a435680f12946603c3848007094e00f405f80fd084600cc1218091012a321c0b7818f061e014c074825f001e297c98940e984062b140ac40198026002c08580d70502019ca0c9643000614049c393b50196154c0358585051e00a4a51800709da31a414c80910032062406dc32301d1035e0058067002607ac0c582688053019c04a83410705002e0098067270e019c009800b2c86) (ReplayFast.packedGroup 6 0xaec3df8ad1001e1dfc05686330e322b4c5498571006904de9558a8715a61d141b986970016036445887d310c605acb56988d03922aec8e08acf0c562b4436487bf071e04da078c00b01e1095e1ca87c284a306344c4424b888e04420aec43f00da225c3178a890956064a083c1071dd2057472d424985aa003a067c1b505a9003e12490f5019e146400742498492156c12887390025092600190fb049214a42998fdf2e26003a124c24b21f6176c0018ac90ab6033c124800f0a26154a129d8dd0195094600791f52711092e1248fdf04f6333c0be90fb02ca003a124ca71001d076637d8ef6839715942784137844e0ac45944093984e0d740498c7f0b4a072c09b88ba8127309c198809283970e543b5928925461b146478c79254a2daa0e2c13b0b1657b2092c0132309047613883411e4d041624394490401030e06f89da815f4dfc0ec409f809a4e52032c00300ca06340a340658a02122453887b72c661c8c40785290006046c4f9809f08b6166c154847706b201946c78d491a0e362c08e80c280cb140408d8723101e56c422f963307ae0f8c02681c5029e21e40e580650c5218140578b4d19b22f3456785bd141d027e08285010236117c538963307ae10bc3db8723101e0134001859d07ea1cfc0e2811f029e072c08c864f259a4e1c04f8755024a035c12842478b12293211ccc1d037231f2119c77f297106160068184846314042b687b7045b29c42aa42258efe617a110c51303210876350874884231c7c9ae85b509f64c0a107c2370f3108361018a30840f45140be8fee840716f42db8c48824f267c0c1812682531aec09441ff826a2842074c12b2071001600280e8814f00140534033800a00ca055c005015507de002822483e300142b441ef800a2ae20f4c00504b9079e0028d4283cb001420241df800a16ba0eec00515e9076e0028a4683b30014b2840e7800a039a0eac0051129074600282588397001418341c5800a24da0e1c005250906ee002982c836b0014aa241b3800a4f72075c00501d506b600295c8833b0014a9140e5800a03920cdc00523cd0666002937a81bf001406f4195800a484a0c9c0050d1906460028708831f04d4435418d800a56720c2c8892952529c1d582e10d925bd445c975316461cf20c0c3110f7e1fcc0da415782ae25a20bdd7b32e1d05de09a813b153505d62de81748187030c6c241758e2e1c2c8d4970a82e7062c9c2416581ba535a0acc8b3287652bc6308b5f2d4a3162078c13b01e101f6002807c82af060c100415384120aca0a7c0050e19050e20c8297162104ae0bb817d1f85049e4cf81771a363f12092c1250306275a092c9d702ee060477f411f800a59ca08dc0052389045e08b8a991569045e1be8377151d04462da831e821b16ac9db410b8d8a0baa07dc55b0ba903c61af81ee817f140ca27409d86b61bb203bc4e109bd015e1af8056800b001437e80be80e35b8c0a34005822e001408d80f1022201c4037ca3d059d001608d81110eaa03c408580fb021a045c00283e30ce617d404e96cd00ee01bca734111821a047a085c0fb021a045c0388e3d1962042c6fe81631a4d042e038810d022e03ec71e8cb12bee046a07dc51902210276342867304da17bc687810b013a03ec1e6897116260014b1485db19e5046e086811b023f044408b80710a3239347288e410bb632c2088d60b0222551a08dc0710f15045e0388012822301c46aa410d80e226c2085cdfb000a17bc7258d23136a36d2083c05f041904061c2858c81f7091c1258d0881a71c84644409d800a17bc6898da5049237f2038c07101a60274b0540db8006262204ec09d15f203ec038856d0cf6036c00095730b4a065206dd4490efa262204ec0fb013a01c4b2d870501b61cc418c40db813a01c42b6867b0ef2000c2e840d38a320b7a038c1d100e2034c09280db0e7604043218890820300141f186830e0619cc71e848115ba2f6c2a880012e260fe45648c9518fa17f40e5817d1a75036e0e891f501a701c40e8810b01b6585c0698755000609e41c394c51311034e0e8867b0eee000c13c898880e3074403880d30e7657848fb40d383a247d4038407f824252ea038c0710e72036cb0b87550e76074438295e10f0e1dcc6ea407183a21c14095807103d2585c3aa8dd50ee646da038c1d12c2e4fa4069800314e2001403f84250e6a0884314812b07c61c0c34287050be2040407893b507060d541d5838f032a174429481e500e24c8c08b81cb1905040639a8221020e0e1ca638100821736540a88d22820f246c1c64101854a0b5207ec27d123103b6031805d09ed03a6289966c81b718046c881651a09035e56c8a9f072a2aaa064cab31552157455540c58ec25f24558409d83265122016c70b0359008e2c585408027004c3a18023005a1c14342835506a60eac04e87850eaa02fa04ecd2902a2366a016c02d013a008c00982e1291e0d3c1c080c505ee0324bce40c5a98e0b3c00194a72712288c3b08c69156229ec54b919d1515029e28991c4813b0274538802d0026029c3c480c91aed029e011809d14e20fb4016c02312b2020c04e8023002600b40f5409d804621fc2868d5504d1014e1ed82670bd248fc0ed402d8e860cf4029402380261d0c01186850cf602fc01696e3068235543bc402d8bde17c432887891ca2)))) (q (q (ReplayFast.packedGroup 6 0x23b2005c00b001e017403184f5003e007401f85c7028a00aa01fc00b01da1aac007803f034a5d0404f8903000e5682007c1a500061954000400b834a017c02e806100c6002c00789031322013a007c00b001e007c00e814b009f00fcc40400f80ba018c27a800b001e00fc26581a500be013c0258061121659ac46e85910d261adc1b58593084e0c9c46a400f834a5ba40b085c5120600d448588dd11e21a4c0aa921b2ab1002e076805d00c613d426581a5001e0604b7486cf1206242c46a800b038604a4468400f80ba018c27a819f0f0e1d0c07681a500060e3448181b50386033c00788d4833f017c00f878701ee025201fc00326da067c01f805d00c613d407681a7070e020a0d3c05100961e1c3b99442833f017c00f80f7016900fe0d3804b009a067c26581a500be017400f806111ca03dc46c81b1007e06bc16b403f8e8600fc1c0809a8363069447289031216546434988b110c65feca6388d4807f069448188d1057600fa0d3c3a9034e0e3c0d2805f00ba0184031966b11ca069448186b70b3e132c02f801f325222fc45d88630f22492446880f711b221cc48581af85ee52e20d3c1a500ba01841d881810ee6240c46a82d5001d056e028804d02b645ca0d2c16f1b9e06ac4d54001800200d20d0c1a50bcd033e33e805d00c2018c27b80cf09e906061d781a0820f0144026880281fb17142e488ec801f013c025804d020e060400780fd11c9066e1d5819a834320e44ca81ba83370b84992407b80a2012c03d85ce829b01340258051098223b402d801f003a0cc40a641978bf6458a0c0c05d00c209cc15a824882e31ae4c59416b8b464dda0b1c77f0e7103ee07d90f10bae43ca0b0c04b00a20b9ca2180ec82ab16840e2412986fe04a209bc35729460d62093c5a5109a22fc15c857a80631bac01840f193c6073c82b40d5835201be0dc80348057004c07880d50ea21d54015806f0c0e147443f406f805603543bf818d2dca01bc01a8b4314c606e41b18aaf135a2ada037c0d50efe1cfc0d682d9031a167c0d58135023206a45a18c4f06063152015c0d50efe174c078875500de15b439f859b0a02155401587df2c6606cc57095db0e750356078859b0a021cfc09b812723c6004c2b693870186039c06a9632826f140439f8190824f063407883830b36140439f80130ada1d3c9c395cd0186148c073855507ae10ec3ef84b709621d8c40a40f18a020554a07945101e21aac352812681e30554a28813701e2174c0c6873f0eb21e2406f874f070608c425b84070962083c0c9415581e215b46748137031a231209bc1370ada03c4c214137ad42568c280940f28a2049e3ef822c81e303c4085875c81e306340788773119903c6078810b8efe004a078d4550eb103a60b88fe681af2fb49d78c54813b1dfc3bd4097a072058c741408d81d201be538887e802f004c00b9733011a005c009875507020b8403792932f0a0eac364846f2e76022c5388328811b005c032c013130d005e4f98147002600d408c801700ca29c40748755082501960a3887f028e00d400b859b00261d5499684ed08fa06a40b04017823227cc0a38013006a032c0328771002e1d4c28680350026019439f8a710366016c03683b50335005e81c801714e204aa032c12714e2143201ac0350026023403285850016163c3bf93d315750196555808d00ca27cc54f80350b3e025c3bf8889150e06f43ff927719aa4ed455d409780ca2a7c555835d13e600d42cf8ad315ae1a4c4a881fb11521bacc10408d95a62b6435b806513e62a7c01a859f15560d740fe81e30cda1bccacc40658e860b840d68aab00ca00d42cf8ad311f22b242e884fb075602343bf8ad700161a4c4a888a9254e15f40988ac6811b004c01a4065806a01940c685d080cb0eac0c6985e80af15b400640359556019455e8057006a29e4046980d031a637456c8ac90b0a641a046c065157a015c5698ad706ee1a4c49f818d1591019601a8a7900ae2b4cbb28ad900ca1adc5648205042a2b5c01b8aba80cb063402bc05715b22a7c03280f115ad019654f835d00ae00d453c86ad011a02b456c81a1045e2b2455e8065260d023606b8ad9153e2b4c391854d0f1222ec3ac926f237216144f991e480af2a7c5699785150e24d45698a9f011a2b24bc28a8711ee23cc04b8ad70016015a04bca9f15a623ccc80877f157a50b404b8ad0811b5e145438837015a1d0440781ad260e09e40c04035806a2a7c56986970576090c0469785026e2a1c16780ad0722065cbb5814713e6084c80d408d806a2a7c114837315a61a5c15d824311ee23cc56c80d702161adc155809d032e2024568808d034e1b8412b83d10c52082c265842b0ffa06c4a8b87db2eae2a1c16783bb2ef104de01a8a9f15a6090c47b88f32f0a2a1c09b839115ae015c0aa979a826f1dfc3bb83830ce21d6a085cad3153e2b6406b92892376095a01ac035026e2b4c15d8243059e003c3c3878915b22a1c1cc88f902d61d54186824315a600d415d8137059e003c3c482e1150e2b643a1827914e2037c9f48ac906361c7c0f0810a82d71d0c3f1827903ba029c0d74137826e07e45684137806a090c9cb8ad915a61c7447c811b074e531c27c973b02622a4c1ef974d159e1a940ea8abd0aae189201ad82507562b4c1218273059e1aec09b8ad70d2e) (q (ReplayFast.packedGroup 6 0x26cc080929a82bb5eec128415b8c16059c77841558b46168464c413b915a04ea025c04b023505368f488a9254e091a0a5d42f007504ee31396f90c4504de129887503d6116c09b800323ee574403a806d006a13dc39b4137835206ac001940916262e94625808f039a163c09a8e8f0c323a0200bc003002d031e2f280c6809b01340e54117861a0a4a085c59102e902fe001811681371d0c04d40b188a2559a03bc743017d0126024807681471c040f240838aea15dc005404389d22772008c0950106028c28c8011274a1474890912f1d7e02c408581651e563b0c02181370275010e0858fe9094a5a64021413b8006173a09bc0b123ea4e1c009404389121294b3b8a9122450046051851d22423afc058810b0022116c231912901060594761803500860002008c0a31d7e08ac28c912f0a3a448421280b102163fa408981651d860004294881700224cda058d137026e02c4ae883e08163042c058912f1fd244dc0be81130146147489084250bbd031e09080c71b0904de2eb85db226a1464897410b94e20252055c01f2fb900ee9e3803b07e602ac37f852308821a9caea86590aee0432055c13300ea00ec08586a707e657549e391c10382057c05586592c66606c06d815d00065bd424341338d4e0fccaea93c7021b606c21f84eb001500ee085859b02be04343a1838b31c600ec0f9410da3824f1c14d82208157113c3a086cf0155042e35383f3089e1212083c0350b122ad207dc0e7270d03b61cd839707262e1ca638c14813b31541d183a116b6531c5f640318062004c04e80030062005cc25409d875602740018031002e00d409a814700260d64046409d800600c400b85f6806304341398003006a00c404f869b01da027407d846f019604dc2c28107035221ac5f6885125ea11c2083cca3056a30ba07dc69b006a2d0c53280fb11a61a3c083409d80060434018809f0d3603b41398035297211bc167809d1af20c5c0d48a650b0a313c5898449286621aa04ec69b0e824f84085809d292a1eac2a581ee82170d240d640ed800604d401a4031800600d409a810b026603b40868003006a1644349818d17da251c1b5839d00624ef2086c10d026703b4627410d800604340c68b42821b043434980030e8a00d409981a900462e94a0588a9254e476c435803f2f7a30ba086c003006a04340d48b5a821b000c085809f1111042e001936a820f0d5c1b5835d0eb6314a07fc821043903f69da859b07e619a43c4404b8756012c8de40fb873a11242dd813d09a21bd437486ef0dee0cea062d8dd298e0b3c062831731ba531c0608a230b7a06342e889f4818b531cc6e80c501826374a6382cf031a2d1c08d850f006a174407d40c18756018205fc50505d20642030c061023502f603d8126816b16942de8034815f113c900819280e71d04039409f8efe005a049c589244d01f609a8591148901ce3f985c50a02047c983403f86c64f9201bc45b007e00dc00181cb0ba6051c2cd89f4807f00fc0018f0f035628ba026c59f123a262201fc03f006e00fc39f81b527de000c1dd804d00e6568c39f86ad0eaa01f406f81b303ba088c9f480bf0e76576c00291fa80fb051c9688a1c80e71ab439f87590186051c05e404d8a4a087c04c403f807e1ab439f804d070208d4170922d04de0864a5c953d31ba08f40cc872f2cf1013601f8003013e1cfc03e403f8126000c01f838131ba029c0c689890ba2080201fc0030d5a1cfc0a3804d0776065405781dd01ee29c439d807300da25744ef831d05120d84405803e815f000c04fc1470169013600186ad0e7e1b4cc44809f08aa01340c881ad003a07b418d80af14e20bda049c0fd0f120304356875b0702024c0018013028e03fc11c89890c22043207fc0070c12062c53480f081fb307c076c003019f06a401a40c1991606e4615409f846e115c0c940998a4a1f0455b40938126300203dc587088e136c5244079ae8a0512002c005041d019e002806680c7001417c4061800a28da02fc00503b5006e002801a80bb00140604051800a34fa027c00507d50136002893080970014491403f800a247a017c00507bd00860028916803f0014488401d800a243a007c005005d002e03c80058096014400580050982069401f800f034a0004010800f009a16a400e800d003d0086010804d801e069400081b913450086026800f034a00040258051001600142608020809b000c025805100160014260800f034a017c02e806100c6240cb3585c324b6230400080ff0f26007c2c2855b0b5900fe00188ec804306e44cd401f800a002c028804b009a13540cb81d8803b06940018902800b000c01080050216013a002c00f0ba206940078001251623fc002809911d9001600781a50002002c481800d0e6e008455f801f003a1b3c03d814511d2004c26d8163044a001423e4021834a003c000804f251600fc47f809911da1b3c0104099834a003c4788903001601442e0404f801e174201fc76f004306944858021001e002c03d859c8043003c0d280010b2e240c478800b01fe0034083815b0ede136c03d88e8801f1d3c00581a500be0174028801f003a012c026806100c6003c010928b16e600fc0a598151206241c47f88dd0c6604ec20d80fd029900fe0cd80218f12003e00581a500a2007c00e80210096000c0098099091e) (ReplayFast.packedGroup 6 0x1d0407d409b800a0452020c0410135048e6cb81511a4903863c48d9c814f168456540798efa01e4053812301c1029e0538146824701e428a81e880f31df436895b50e8203ac3bd87bf024601e431795212966049c23b81f5024652cc9569194824f56d43df81230efa1d0407580790c5e52cc33f86710ef6121409380ed81da0062093c1470e6235da03cd53f0ce201e428881e881db05bcb7a81470132049cada80ed0f7e1df495586710cfe029c09484810a2207bc0ab4129824605bc23b862f26aa52cc045405780ae081a093c0c102de051c12887f71332020494f41258b1249bc3c892a102d504763a5874d0dce469a089c005102904461f986a90036147a049d26f0f22024a079cb69028603cc06495792bdd016e02d834102b502ce05993e106a9042604e807a80230304008410782aa068c65f40b3847602ca074c12b01d240e200ac015272d02a600a80a88207005410b4101802a2f02011c015004503f600a8be281f3005408040f3802a2002078c015291d03b600a984a81af00541a840cb802a2d12064c01515ed031600a936a818700543c040c1802a1e1a05fc01516c102f600a8ce48177005462940b7802a2e12052c01518d5027e00a838a813b00541c34099802a167204bc0150719025608e8178811f216ca4b40439202010a046c4ed0781005600180d5002a298a038c0ed013900de46d93e107d90056001800d035600540388037031a30f201bc003001a04d400a8c4f00e2315435b824b0222204cb6f8c1f0cc211242c2885f11021aac01b95a3185e2c4c0818139189a25bc62540718006003408c80d6802b023400a873f0efe032c0618003028e1dfc1344015802a01c4056408d80060034a428003002a01c40568031013e0612038c00300b306ac00640158006005200bd1c12f5604ea00ac0170e461e2403f93b5002a0d5c00b8035026a01c4046838101aa307c62a8b1313522694625858f088e02d404786a3039a15fc4268851268620ac3e987bb275a11b4201824f02da03cc02c408d80fe4ed400b80cb028e161406a8035183e31545f6809d088e02d40a44071a812161403f8035026a4ed400b80d5183e315422380b50afe49dc460987d189d005600b872300fe004c046801500e1023639180170f1101c601a813500e202341b78c54802f1c8c00b807f8356006203dc789002101ce00180d480e316f404b406f8b2204d49ed8a4480af060c4cc40498da24902023c335030605fc78d402dadea017a015c1b900190066037800c802b000c8f1875b2b46528c3ae8671012a14648fb80dd27d22574aae8653047e05740238188801b2ac400a855b11be00ac01a802d00322aa400684fb156e174435b935d0e3e084445e88bb107649bc96393cd154a166c9da80fd0f121cb4556858b0af606848c5844b022618ac31f8048803300b400a802b006a0064553855b0ada001c55995a3154a161cc8b8ab70b8a01c42b0402d802a00ac01a8019154e167c016856d0a02001c48e8ab32b462abc55286330d6a162c34a844709b625544428883246e214c9378827149e11b437581512ec100ae00c8aa7002a156c55a802b0b3e00b42b6891d1566041c3f88aae805b0034106402b956a164400c8aa7002a00b445491990056015c2b68ab730f22aa2015cab5002a2acc3c580b7156e58fc0064019802a156c01a85a300322aa42b68ab300562ad40838a548057005400c8aa9000e15b401a84d50b461ae42ad95a3154a1a542c382870bce1b9403d8858803300d400a8529001a03e455b40158032005455a88e311be00d4083802d116222a4459883510c64a9c8cc879300e62a9c0158ab70d6e4d7416280b515524b64557818d254a0262039c69308921ae42d18b3309aa05c4b87849d0932179c10480bb084201fa016c107156a1a4c05f874c80571b3c00a8107006a2ad4953802b005a2aa42d093cd2bde2a940bb92ab03862a0453a82cf0ec23034094402d803201cc559402ba54e005408380350b8a2aa4af78131018205da00cc015156a1c8c01588b11152218c00c80350f16041c0168aa72c7e2aa4064815f00264622016c70b036e2ccc01683f70c520582015cab50e16071a00ccab7233202d4c3e40158e7e049407880a50b0a166c01a8aa5088e0314280802b0aa6062c0a78019139e1a6c0848ab7002a02f2062c035155213ec2d093cd13f6214493b8a7525ea2304c7d8ab70466089454d8177071e00fc54740a581e2049401a8127154a4ed43bf8ab7026e2aa405280c502ed04de015827928a1049e07880350b161a54223813709b61dfc55b86b7024e08544158aa9282211a2078c12502c605dc0788aa50b3600d42c5816481e3058c0bb81250b1e03c40b2d053006a03242ed802b0bc103c60b181771566049401a8245155200ac078818b05ed058e559816502ea058a0b2c12501821e22092c165156e01c45548167156605d404f80c902be162c1228aa50b3604920bad3b5154a091401a416780e22aa427d8147026208cc3bf82c914ea4ed45408761059e1a5c55286bb044e111c2c7808f1a1a5d42038c1470e7e140407581ef00e105960a3813102ca0d1439f81ad1552029401a4165ab462a942c7881302c501c6a84807082c706345544161b00e2aba0afc5a10069057688b8a8318d1026e958815d046a026c08a97bb0f0e))) (q (ReplayFast.packedGroup 6 0x5e2d3814d182d00560d58c14801701c400180190202164409a803f00164bd42cf80db116a09e42cc88f52c66322c1f98cd8801b162405a809311760472002c003001a0014039805916b5003600b801d0e861b4494092ab00960d5c00a82cb00e6079c07c878300064e6c0068095003e038c044401f875e018200bc3ab00c20eac001801d00e6012c04c80010122001400b92ab2b6a02345ad401780e60034002874301d6535c00b81ab16b500760258097003a00841d7804b0da21d0c0ce801f00be00bc09f81f0804308ec36883af204e035c357805c803f000cb9d401d803a00840d5801d003e0084b74802a8043007cb748005019e2d6a00fc0050002007c0108003006a008c93b88b301b22d6a011c005031e2db2010c0010d2600140dc8933125e2d5c35c844909aa168c092883110ae220c24c849d0bce05c4599818d083e02e40908153057e2d6200fc005016e00140dc80be803b01cc0114005800a09cc16795bb00060eac0028273003a0b3ca64801f04c600843df808b031a52ca010c7430ede07dc0758088803f001413997bb059d00161d5800500060084bdd800105620ad413980c908de0034081813515fa007cadc87f3161d008600082b500060d5c006805900622e9405d8c3d0e261a4c037401f8002032434980f2800b00743a18005003e00843b987ab1aba03aca6b4021803e00140b782731a3a1b649f095b506820094bdd8102803f0014139801f02de0eac17097650166011a00fc01d0ee61dbc002816f0e8629c40738169003e5eec45682f10035007e0b782e101e2038c5388097005a0264194401d80ca0eac01b400b827a002a00dc00314c5005e1d78048801747a419b866319b9000600597a7000a06ac0528591002e001400080310e9a32fc45492a700f9005e052837d06ee2eaa007c1350b2216f4a3a400b80160294002810b18d204d42c885bd2e16216c93b92d902b1002e0028135014a16442de808e800b000c00c4001814a1a644de8cd30d4e47049e383f3004e0004005802103a6006c083800f0a0a140c00e850b003e0014240843f086213d40668115002e459c0a083410b9e03b2007c00b004e000401081072382074c9e3821b07e61a9c2918029285e020ca9380b100660bbcae780cd002e01dc029800f03de459a00bc0d10006005a019c021238200040e98687003e039407596888053002c0008021278e0fcc29180272cf618bc8e0810703a60bbc343801f01d6004c243401ba382074c00d9550804347049e3821b03ae002c0008027020e000cb7a80178b9e121a005c00b089e47049e3821b002e00ec3658032802f002c227800123824f1c10d813300ea196436581c301a2000c0ff801703be00a200bc6ff0e02026a005c44f000247049e3821b07e61a9ca1782410296074c086857726aa0aa429380670dfe141411b80af01560114068804f00da0082000c3f30d4e005cc0d80170002052c8e093c70436015404181110a26002c08d80d08017005c000814b23824f1c10d8055010601ac00580f5021e01440e98a71089e0fcc02281c3000607fc01c4045894e12bc8b380628073000c07e809d0486021c8188fc32042360401c842501aa01140e882c72025000600b93c72382086c03586590d96113c01981c30006051c0004033814a00cc3a1874100f2027c03d400194e2005c9e391c1043601ac32c86cb004e113c02a81c3001603f40968003002604440ff85130136028c0749039014e000204dd1ef01c20642035c01707e64f1c353843f3035005e00b8027020e02f200bc027013647049e3821b053622b4083806b0cb2005c2e680c31c9e0f640c8851312c1005e364801680d747049e3821b00d5026e0138107004e026c05ec0bd01ba037c03b87410b9a000c0ff8d96817b47040e983f3037e02aa04dc0cb278e50bc0138629014a026c5a08b27017a2cba04dd3c7285e009c31480a501362f1c5ee8bbd017b16440bd409b814a1a8404d91c1278e22b414d942f01de009c0e48713017a0c843f78300817b029438986a10e8618a40c880bd09f221b445d80f702d2034a07bc0a5193255ec65f40d3814a03dc65c80d3195d03de453925b19f102f638995ae813750bc01393c70c52029403c809b17e22e6c6048b09180a229c38980fe813750bc0778027278e18a48e081c9014a026c3508229017a2f1c5ee8bbd0bda1afc4538449246902f635080ef2382072438982db1091026e0528b0116822c9c597871305b60bfc98b88a680f309341b283691601013e285873901821dbc3b88355028201e2013cbe1004e1d0438091c1278e086c1f980fd009e22b404f807b2c664e3434f404f804e1d04027856d0211013e8e080270e821c0434486870a024f1c10d83f30d4e148c5389251086a013c07a800b2b9e027408a404f94e24fa407b831b04aa03049ea40278a0247049e3821b07e6064443c82e5283a007c05e80270ada58cc9ef817314e201b49be91f3025d009e8e093c7043614040c8941d05ca21e400f83f3004e148c9ef8a7100ea494432c840b0c36044a013d1c1278e086c2808191283a0b9443c801f07e61a9c2b5856f1ad6002c02795cf004e027404d40bd8a020fccaa881dd281d029605e81b90149022e170973b011500de001985f0ef6172400c877b0b9203eca2987790d9e00da07dc77b0b92) (q (ReplayFast.packedGroup 4 0x1c48080010032002cb7f82e100260634128819100120034007851302090056001800700022cea003c0012dee002a000c00b000e000c0008017001312541d585d08003005c0038003000200241708987068222e400a8081028a037400d40158006005200dc003000200643fb80570c721fb414c80690405005e009800a802b1fdc00c4009828e0002003c18d001500060058001002a001c08f8060800f018400a83ab14e214044c484868003006400487410002072c0914001802e1d0c2548001007a365a000c7410dfe26242a88001000e02144ee40178e821a1c33e8743002a27344f98d971b1626240e58529091212fc2a38d8f018e116c04c8042802b002c00c94c50182104a009c0050181003e1c7811714e2016a006c3410081002e00180c5000600642c8800b001a00c4007859f0b6e2f0c60381872f0a2dd2007c00d0232000c00c81350cca002c018859101aa006c5a18c3d0e260282006c00300fd002e00180190016003cb859277116602a4006400f80060064005800f0b7a04d408c8b970e261644332946c8017000c2c88019026a04040008693002a005c5eb82db0e26502c03788b1115e22a4662887110a64a9c8ed8501001602b43ec946b0026199c0268a4f19c1002e0018019026a16440808001028e005400b800b17ad) (ReplayFast.packedGroup 0 0x600040058103000a0042001c0150006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38687 : (runProg 6 (evenMask 217) (s38687,get4 s38687 0) p38687).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [31] [1, 2] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [1, 2] 1 0 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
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
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4525 := (m.poolC true [38, 47] [1] 0 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4527 := (m.poolC true [38, 47] [2] 0 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4535 := (m.poolC true [38, 50] [2] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5968 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [48] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h16 h45 h64 h70 h78 h90 h91 h96 h106 h109 h112 h120 h122 h123
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have good : Claims4 f s38687 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3596,(R Z7289 u64 64),(R u1 Z4 1)⟩,⟨(R u4 Z982 4),(R Z4594 u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1788,Z5529,Z1788,Z1788⟩,⟨Z2583,(R Z6566 u64 64),Z2583,Z2583⟩⟩,⟨⟨(R u65 Z212 65),Z3826,(R Z7521 u64 64),(R u65 Z212 65)⟩,⟨Z1141,(R Z4924 u96 96),Z1141,Z1141⟩,⟨(R Z1973 u70 70),(R Z5687 u112 112),(R Z1973 u70 70),(R Z1973 u70 70)⟩,⟨(R u117 Z2745 117),(R Z6775 u70 70),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z518 u27 27),(R Z4106 u120 120),Z7699,(R Z518 u27 27)⟩,⟨Z1314,(R (R Z5084 u90 90) u120 120),Z1314,Z1314⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5958 u70 70),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2941 121),Z6926,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u16 Z714 16),(R Z4393 u112 112),(R Z7841 u64 64),(R u16 Z714 16)⟩,⟨Z1535,(R (R Z5294 u112 112) u120 120),Z1535,Z1535⟩,⟨(R (R u45 Z2320 45) u61 61),Z6256,(R (R u45 Z2320 45) u61 61),(R (R u45 Z2320 45) u61 61)⟩,⟨(R (R Z3311 u112 112) u120 120),Z7109,(R (R Z3311 u112 112) u120 120),(R (R Z3311 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3647,Z7343,(R u65 Z26 65)⟩,⟨(R u68 Z1016 68),(R Z4654 u112 112),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1828 4),(R Z5592 u96 96),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2660 u123 123),Z6634,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨Z316,Z3861,Z7567,Z316⟩,⟨Z1176,(R Z4975 u120 120),Z1176,Z1176⟩,⟨Z2005,(R Z5733 u112 112),Z2005,Z2005⟩,⟨(R u53 Z2762 53),(R Z6825 u70 70),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u16 (R u4 Z564 4) 16),Z4166,(R Z7747 u64 64),(R u16 (R u4 Z564 4) 16)⟩,⟨Z1394,(R Z5131 u112 112),Z1394,Z1394⟩,⟨(R (R u106 Z2185 106) u122 122),(R Z6014 u70 70),(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,⟨(R u57 Z3013 57),(R Z6991 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z754 u80 80),(R Z4435 u96 96),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1569,(R (R Z5341 u90 90) u96 96),Z1569,Z1569⟩,⟨(R u45 Z2402 45),Z6354,(R u45 Z2402 45),(R u45 Z2402 45)⟩,⟨Z3357,Z7141,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z88,Z3727,Z7368,Z88⟩,⟨(R u117 Z1069 117),(R Z4672 u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1864 68),(R Z5620 u96 96),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2680,(R Z6686 u64 64),Z2680,Z2680⟩⟩,⟨⟨(R u4 Z346 4),Z3885,Z7641,(R u4 Z346 4)⟩,⟨Z1202,(R Z5008 u120 120),Z1202,Z1202⟩,⟨Z2025,(R Z5799 u112 112),Z2025,Z2025⟩,⟨(R u53 Z2819 53),(R Z6850 u70 70),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z639,Z4232,Z7792,Z639⟩,⟨Z1476,(R Z5183 u120 120),Z1476,Z1476⟩,⟨Z2219,(R Z6098 u64 64),Z2219,Z2219⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7026 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4462 u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u16 Z1609 16),(R Z5372 u90 90),(R u16 Z1609 16),(R u16 Z1609 16)⟩,⟨Z2420,Z6425,Z2420,Z2420⟩,⟨Z3489,Z7176,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3776,(R Z7396 u64 64),(R u68 Z162 68)⟩,⟨Z1115,Z4704,Z1115,Z1115⟩,⟨Z1935,(R (R Z5643 u96 96) u120 120),Z1935,Z1935⟩,⟨(R u53 Z2724 53),(R Z6737 u70 70),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4070 u96 96),Z7667,(R u65 Z422 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5048,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2050,(R Z5846 u112 112),Z2050,Z2050⟩,⟨(R Z2883 u64 64),(R (R Z6883 u64 64) u70 70),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u16 (R u14 Z665 14) 16),(R (R Z4286 u90 90) u112 112),Z7819,(R u16 (R u14 Z665 14) 16)⟩,⟨Z1505,(R Z5245 u96 96),Z1505,Z1505⟩,⟨(R Z2264 u42 42),Z6158,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3211,Z7058,Z3211,Z3211⟩⟩,⟨⟨Z917,Z4518,Z917,Z917⟩,⟨Z1706,(R Z5411 u90 90),Z1706,Z1706⟩,⟨(R u16 Z2467 16),(R Z6489 u64 64),(R u16 Z2467 16),(R u16 Z2467 16)⟩,⟨Z3547,(R Z7247 u64 64),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3614,Z7317,(R u1 Z12 1)⟩,⟨(R u4 Z989 4),Z4602,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1803,(R Z5555 u120 120),Z1803,Z1803⟩,⟨(R Z2608 u122 122),Z6594,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R u65 Z219 65),Z3830,Z7531,(R u65 Z219 65)⟩,⟨Z1153,Z4932,Z1153,Z1153⟩,⟨Z1977,(R Z5691 u112 112),Z1977,Z1977⟩,⟨(R u117 Z2750 117),(R Z6794 u70 70),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u91 Z535 91),Z4114,(R Z7711 u64 64),(R u91 Z535 91)⟩,⟨(R u91 Z1372 91),(R Z5111 u120 120),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u121 Z2125 121),(R Z5974 u70 70),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z6931 u64 64),(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩,⟨⟨Z742,Z4398,(R Z7847 u64 64),Z742⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5303 u120 120),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u45 Z2351 45),Z6270,(R u45 Z2351 45),(R u45 Z2351 45)⟩,⟨(R (R (R Z3315 u96 96) u112 112) u120 120),(R Z7117 u64 64),(R (R (R Z3315 u96 96) u112 112) u120 120),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3674,Z7350,(R u65 Z31 65)⟩,⟨(R u53 Z1032 53),(R (R Z4658 u112 112) u120 120),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1836 4),(R Z5596 u96 96),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2666,(R Z6650 u64 64),Z2666,Z2666⟩⟩,⟨⟨Z327,Z3873,Z7586,Z327⟩,⟨Z1180,(R Z4982 u96 96),Z1180,Z1180⟩,⟨Z2010,(R Z5737 u112 112),Z2010,Z2010⟩,⟨(R u117 Z2786 117),(R Z6829 u70 70),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z581 68),Z4186,(R Z7758 u64 64),(R u68 Z581 68)⟩,⟨(R Z1419 u27 27),Z5147,(R Z1419 u27 27),(R Z1419 u27 27)⟩,⟨Z2189,(R (R Z6026 u64 64) u70 70),Z2189,Z2189⟩,⟨(R Z3074 u64 64),Z6998,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u16 (R u14 Z761 14) 16),(R (R Z4443 u96 96) u112 112),(R u16 (R u14 Z761 14) 16),(R u16 (R u14 Z761 14) 16)⟩,⟨(R u91 Z1591 91),(R (R Z5347 u90 90) u96 96),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2406,Z6370,Z2406,Z2406⟩,⟨Z3385,(R Z7151 u64 64),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3735,Z7381,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1088,(R Z4680 u120 120),Z1088,Z1088⟩,⟨(R u53 (R u45 Z1885 45) 53),(R Z5624 u96 96),(R u53 (R u45 Z1885 45) 53),(R u53 (R u45 Z1885 45) 53)⟩,⟨Z2694,(R Z6700 u64 64),Z2694,Z2694⟩⟩,⟨⟨(R u4 Z353 4),Z3950,Z7649,(R u4 Z353 4)⟩,⟨Z1209,(R Z5022 u112 112),Z1209,Z1209⟩,⟨Z2029,Z5806,Z2029,Z2029⟩,⟨(R u117 Z2843 117),(R Z6860 u70 70),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z4242,Z7797,(R (R Z649 u78 78) u109 109)⟩,⟨Z1485,(R (R Z5195 u90 90) u96 96),Z1485,Z1485⟩,⟨Z2226,Z6108,Z2226,Z2226⟩,⟨(R (R Z3180 u61 61) u64 64),Z7032,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z864,(R Z4467 u96 96),Z864,Z864⟩,⟨Z1617,(R Z5388 u90 90),Z1617,Z1617⟩,⟨Z2446,Z6450,Z2446,Z2446⟩,⟨Z3505,Z7184,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3783,Z7501,(R u68 Z166 68)⟩,⟨Z1124,(R Z4718 u120 120),Z1124,Z1124⟩,⟨Z1945,(R (R Z5647 u96 96) u120 120),Z1945,Z1945⟩,⟨(R u53 Z2731 53),(R Z6742 u70 70),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z430 65),Z4076,Z7674,(R u65 Z430 65)⟩,⟨(R u121 Z1280 121),(R Z5053 u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2056,(R Z5850 u112 112),Z2056,Z2056⟩,⟨(R u57 Z2916 57),(R Z6900 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u14 Z669 14),(R (R Z4298 u90 90) u120 120),Z7827,(R u14 Z669 14)⟩,⟨Z1509,(R Z5254 u120 120),Z1509,Z1509⟩,⟨(R Z2268 u42 42),Z6178,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7065,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u91 Z948 91),(R Z4527 u112 112),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u106 Z1743 106),(R Z5510 u96 96),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2507,Z6509,Z2507,Z2507⟩,⟨Z3564,(R Z7256 u64 64),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3620,Z7332,(R u1 Z16 1)⟩,⟨(R u68 Z1002 68),Z4614,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1814,(R Z5569 u112 112),Z1814,Z1814⟩,⟨Z2613,Z6606,Z2613,Z2613⟩⟩,⟨⟨Z251,Z3835,Z7554,Z251⟩,⟨Z1160,(R Z4941 u90 90),Z1160,Z1160⟩,⟨Z1984,Z5701,Z1984,Z1984⟩,⟨(R u53 Z2754 53),(R Z6803 u70 70),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z548 4),Z4122,(R Z7726 u64 64),(R u4 Z548 4)⟩,⟨(R u91 Z1379 91),(R Z5118 u96 96),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u106 Z2167 106),(R Z5986 u70 70),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u57 Z2951 57),Z6964,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z746,Z4414,(R Z7852 u64 64),Z746⟩,⟨Z1555,(R Z5309 u120 120),Z1555,Z1555⟩,⟨(R u45 (R u14 Z2358 14) 45),Z6278,(R u45 (R u14 Z2358 14) 45),(R u45 (R u14 Z2358 14) 45)⟩,⟨Z3331,(R Z7127 u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z35,Z3682,Z7354,Z35⟩,⟨(R u117 Z1053 117),(R Z4662 u112 112),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1851 68),(R Z5602 u96 96),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2670,Z6662,Z2670,Z2670⟩⟩,⟨⟨Z332,Z3877,Z7621,Z332⟩,⟨Z1186,(R (R Z4987 u96 96) u120 120),Z1186,Z1186⟩,⟨Z2014,Z5744,Z2014,Z2014⟩,⟨(R Z2805 u120 120),(R (R Z6838 u64 64) u70 70),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨Z599,(R Z4202 u96 96),Z7763,Z599⟩,⟨Z1447,Z5164,Z1447,Z1447⟩,⟨Z2195,Z6070,Z2195,Z2195⟩,⟨Z3097,Z7006,Z3097,Z3097⟩⟩,⟨⟨(R u16 (R u14 Z770 14) 16),(R Z4448 u96 96),(R u16 (R u14 Z770 14) 16),(R u16 (R u14 Z770 14) 16)⟩,⟨Z1595,(R (R Z5351 u90 90) u96 96),Z1595,Z1595⟩,⟨Z2411,Z6382,Z2411,Z2411⟩,⟨Z3425,Z7160,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3741,(R Z7387 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1098,Z4686,Z1098,Z1098⟩,⟨(R u117 Z1903 117),(R (R Z5635 u96 96) u112 112),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2713 u120 120),(R Z6710 u64 64),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R (R Z384 u70 70) u80 80),Z4052,Z7656,(R (R Z384 u70 70) u80 80)⟩,⟨(R Z1231 u120 120),(R Z5037 u112 112),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2035,(R Z5838 u112 112),Z2035,Z2035⟩,⟨(R u117 Z2847 117),(R Z6870 u70 70),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u16 (R u14 Z654 14) 16),Z4248,Z7805,(R u16 (R u14 Z654 14) 16)⟩,⟨Z1497,(R Z5231 u120 120),Z1497,Z1497⟩,⟨(R Z2236 u123 123),Z6130,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3198,Z7037,Z3198,Z3198⟩⟩,⟨⟨Z887,(R Z4486 u112 112),Z887,Z887⟩,⟨(R Z1628 u64 64),(R (R (R Z5399 u90 90) u112 112) u120 120),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R (R Z2450 u109 109) u112 112),Z6458,(R (R Z2450 u109 109) u112 112),(R (R Z2450 u109 109) u112 112)⟩,⟨Z3530,Z7209,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3789,Z7508,(R u68 Z170 68)⟩,⟨(R Z1128 u70 70),Z4727,(R Z1128 u70 70),(R Z1128 u70 70)⟩,⟨Z1950,(R Z5651 u96 96),Z1950,Z1950⟩,⟨(R u117 Z2737 117),(R (R Z6747 u64 64) u70 70),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u14 Z446 14),Z4088,Z7678,(R u14 Z446 14)⟩,⟨Z1300,Z5064,Z1300,Z1300⟩,⟨(R Z2079 u120 120),Z5855,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z2921 57),Z6907,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u16 Z706 16),(R Z4310 u90 90),(R Z7832 u64 64),(R u16 Z706 16)⟩,⟨Z1513,(R Z5264 u120 120),Z1513,Z1513⟩,⟨Z2276,Z6214,Z2276,Z2276⟩,⟨Z3246,Z7089,Z3246,Z3246⟩⟩,⟨⟨(R u91 Z958 91),Z4535,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u106 Z1752 106),(R Z5516 u96 96),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6530 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3585,(R Z7271 u64 64),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3641,Z7339,(R u65 Z22 65)⟩,⟨(R u68 Z1010 68),(R Z4650 u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1818,Z5586,Z1818,Z1818⟩,⟨Z2639,Z6622,Z2639,Z2639⟩⟩,⟨⟨Z303,Z3854,Z7561,Z303⟩,⟨Z1164,(R Z4950 u90 90),Z1164,Z1164⟩,⟨Z1998,(R Z5721 u120 120),Z1998,Z1998⟩,⟨(R u53 Z2758 53),(R Z6819 u70 70),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u16 (R u4 Z557 4) 16),Z4146,(R Z7732 u64 64),(R u16 (R u4 Z557 4) 16)⟩,⟨(R (R u91 Z1390 91) u123 123),(R (R Z5123 u96 96) u120 120),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨(R u106 Z2175 106),(R Z5998 u70 70),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u57 Z3001 57),Z6976,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z750,(R Z4426 u96 96),Z750,Z750⟩,⟨Z1562,(R Z5334 u90 90),Z1562,Z1562⟩,⟨(R u14 Z2368 14),Z6286,(R u14 Z2368 14),(R u14 Z2368 14)⟩,⟨Z3351,Z7134,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3696,Z7359,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1062 117),(R Z4668 u112 112),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1859 68),(R Z5606 u96 96),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2675,(R Z6672 u64 64),Z2675,Z2675⟩⟩,⟨⟨(R u16 (R u4 Z339 4) 16),Z3881,(R Z7632 u64 64),(R u16 (R u4 Z339 4) 16)⟩,⟨Z1195,Z4991,Z1195,Z1195⟩,⟨Z2021,(R Z5749 u120 120),Z2021,Z2021⟩,⟨(R u53 Z2809 53),(R Z6844 u70 70),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u45 (R u14 Z608 14) 45),Z4218,(R Z7768 u64 64),(R u45 (R u14 Z608 14) 45)⟩,⟨(R Z1472 u61 61),(R Z5175 u112 112),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2210,Z6086,Z2210,Z2210⟩,⟨(R (R Z3101 u122 122) u123 123),Z7013,(R (R Z3101 u122 122) u123 123),(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨(R u16 (R u14 Z774 14) 16),(R (R Z4456 u96 96) u120 120),(R u16 (R u14 Z774 14) 16),(R u16 (R u14 Z774 14) 16)⟩,⟨Z1599,(R (R Z5366 u90 90) u112 112),Z1599,Z1599⟩,⟨(R u45 Z2415 45),(R Z6398 u64 64),(R u45 Z2415 45),(R u45 Z2415 45)⟩,⟨Z3456,Z7168,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3761,Z7392,(R u4 Z156 4)⟩,⟨Z1103,(R Z4694 u120 120),Z1103,Z1103⟩,⟨(R Z1919 u109 109),(R (R Z5639 u96 96) u120 120),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R Z2717 u120 120),(R Z6727 u70 70),(R Z2717 u120 120),(R Z2717 u120 120)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4060 u90 90),Z7661,(R u1 Z401 1)⟩,⟨Z1235,(R Z5041 u112 112),Z1235,Z1235⟩,⟨Z2042,(R Z5842 u112 112),Z2042,Z2042⟩,⟨Z2878,(R Z6878 u70 70),Z2878,Z2878⟩⟩,⟨⟨(R u14 Z659 14),(R (R Z4264 u90 90) u96 96),Z7812,(R u14 Z659 14)⟩,⟨Z1501,(R Z5238 u96 96),Z1501,Z1501⟩,⟨(R Z2241 u123 123),Z6145,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R Z3205 u122 122),Z7049,(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨Z913,(R Z4498 u120 120),Z913,Z913⟩,⟨(R u65 Z1692 65),(R Z5405 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2459,Z6474,Z2459,Z2459⟩,⟨Z3538,Z7229,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3803,Z7514,(R u68 Z174 68)⟩,⟨Z1132,(R Z4914 u112 112),Z1132,Z1132⟩,⟨Z1962,Z5660,Z1962,Z1962⟩,⟨(R u117 Z2741 117),(R Z6768 u70 70),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z493,(R Z4096 u112 112),(R Z7684 u64 64),Z493⟩,⟨Z1309,Z5072,Z1309,Z1309⟩,⟨Z2083,(R Z5865 u120 120),Z2083,Z2083⟩,⟨(R u57 Z2928 57),(R Z6916 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u16 Z710 16),(R Z4372 u96 96),Z7837,(R u16 Z710 16)⟩,⟨(R u14 Z1517 14),(R Z5281 u120 120),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R Z2293 u112 112),Z6245,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R Z3259 u123 123),Z7096,(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨(R u4 Z973 4),Z4546,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1771,(R Z5520 u96 96),Z1771,Z1771⟩,⟨Z2576,Z6556,Z2576,Z2576⟩,⟨Z3591,(R Z7282 u64 64),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3609,Z7290,(R u1 Z5 1)⟩,⟨(R u4 Z984 4),(R Z4595 u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1790,(R Z5535 u112 112),Z1790,Z1790⟩,⟨Z2585,(R Z6568 u64 64),Z2585,Z2585⟩⟩,⟨⟨(R u65 Z213 65),Z3827,Z7525,(R u65 Z213 65)⟩,⟨Z1143,Z4925,Z1143,Z1143⟩,⟨(R Z1974 u70 70),(R Z5688 u112 112),(R Z1974 u70 70),(R Z1974 u70 70)⟩,⟨(R u117 Z2747 117),(R Z6776 u70 70),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u91 Z525 91),(R Z4108 u120 120),Z7702,(R u91 Z525 91)⟩,⟨(R u91 Z1368 91),(R Z5086 u90 90),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5962 u70 70),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2942 121),Z6928,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u16 Z715 16),(R Z4394 u112 112),(R Z7842 u64 64),(R u16 Z715 16)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),(R Z5295 u112 112),(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨(R (R u45 Z2321 45) u61 61),Z6258,(R (R u45 Z2321 45) u61 61),(R (R u45 Z2321 45) u61 61)⟩,⟨(R (R Z3312 u96 96) u120 120),Z7112,(R (R Z3312 u96 96) u120 120),(R (R Z3312 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3651,Z7345,(R u65 Z28 65)⟩,⟨Z1018,(R Z4655 u112 112),Z1018,Z1018⟩,⟨(R u4 Z1831 4),(R Z5593 u96 96),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2661 u123 123),Z6638,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨Z321,Z3862,Z7574,Z321⟩,⟨Z1177,Z4977,Z1177,Z1177⟩,⟨Z2007,(R (R Z5734 u112 112) u120 120),Z2007,Z2007⟩,⟨(R u53 Z2763 53),(R Z6826 u70 70),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4174 u120 120),(R Z7753 u64 64),(R u4 Z566 4)⟩,⟨Z1407,Z5137,Z1407,Z1407⟩,⟨(R (R u106 Z2186 106) u122 122),(R Z6018 u70 70),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨Z3052,Z6993,Z3052,Z3052⟩⟩,⟨⟨(R Z755 u80 80),(R Z4436 u96 96),(R Z755 u80 80),(R Z755 u80 80)⟩,⟨Z1573,(R (R Z5343 u90 90) u96 96),Z1573,Z1573⟩,⟨(R u45 Z2403 45),Z6358,(R u45 Z2403 45),(R u45 Z2403 45)⟩,⟨Z3359,Z7143,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3729,(R Z7369 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1076,Z4674,Z1076,Z1076⟩,⟨Z1871,(R (R Z5621 u96 96) u120 120),Z1871,Z1871⟩,⟨Z2681,Z6690,Z2681,Z2681⟩⟩,⟨⟨(R u4 Z347 4),Z3886,(R Z7642 u64 64),(R u4 Z347 4)⟩,⟨Z1203,Z5009,Z1203,Z1203⟩,⟨Z2026,(R Z5800 u112 112),Z2026,Z2026⟩,⟨(R u53 Z2820 53),(R Z6852 u70 70),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z646 u78 78),Z4234,(R Z7793 u64 64),(R Z646 u78 78)⟩,⟨Z1478,Z5186,Z1478,Z1478⟩,⟨Z2220,(R Z6100 u64 64),Z2220,Z2220⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7028,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4463 u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1611,(R (R Z5383 u90 90) u112 112),Z1611,Z1611⟩,⟨Z2421,Z6426,Z2421,Z2421⟩,⟨Z3498,Z7178,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3778,(R Z7397 u64 64),(R u68 Z163 68)⟩,⟨Z1117,Z4706,Z1117,Z1117⟩,⟨Z1937,(R Z5644 u96 96),Z1937,Z1937⟩,⟨(R u53 Z2725 53),(R Z6738 u70 70),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4071 u96 96),Z7669,(R u65 Z424 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5049,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2052,(R (R Z5847 u112 112) u120 120),Z2052,Z2052⟩,⟨(R Z2884 u64 64),Z6885,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u16 (R u14 Z666 14) 16),(R Z4290 u90 90),Z7820,(R u16 (R u14 Z666 14) 16)⟩,⟨(R u14 Z1506 14),(R Z5246 u96 96),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R Z2265 u42 42),Z6162,(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨Z3230,Z7059,Z3230,Z3230⟩⟩,⟨⟨Z924,Z4520,Z924,Z924⟩,⟨Z1712,(R (R Z5413 u90 90) u120 120),Z1712,Z1712⟩,⟨(R u16 Z2469 16),(R Z6490 u64 64),(R u16 Z2469 16),(R u16 Z2469 16)⟩,⟨Z3548,Z7248,Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3615,Z7321,(R u1 Z13 1)⟩,⟨(R u4 Z990 4),Z4604,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1805,(R Z5566 u112 112),Z1805,Z1805⟩,⟨Z2609,(R Z6598 u64 64),Z2609,Z2609⟩⟩,⟨⟨(R Z225 u70 70),Z3831,Z7533,(R Z225 u70 70)⟩,⟨Z1155,(R Z4933 u120 120),Z1155,Z1155⟩,⟨Z1979,(R Z5692 u112 112),Z1979,Z1979⟩,⟨(R u117 Z2751 117),(R Z6796 u70 70),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u91 Z538 91),Z4116,Z7721,(R u91 Z538 91)⟩,⟨(R u91 Z1373 91),Z5113,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u106 Z2163 106),(R Z5978 u70 70),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u57 Z2947 57),Z6947,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z743,Z4400,Z7849,Z743⟩,⟨(R (R Z1551 u78 78) u90 90),Z5305,(R (R Z1551 u78 78) u90 90),(R (R Z1551 u78 78) u90 90)⟩,⟨(R u45 (R u14 Z2352 14) 45),Z6272,(R u45 (R u14 Z2352 14) 45),(R u45 (R u14 Z2352 14) 45)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u120 120),Z7118,(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3675,Z7351,(R u65 Z32 65)⟩,⟨(R u53 Z1038 53),(R (R Z4659 u112 112) u120 120),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1837 4),(R Z5597 u96 96),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2667,Z6654,Z2667,Z2667⟩⟩,⟨⟨Z328,Z3874,(R Z7604 u64 64),Z328⟩,⟨Z1181,(R (R Z4984 u96 96) u112 112),Z1181,Z1181⟩,⟨Z2011,Z5738,Z2011,Z2011⟩,⟨(R u117 Z2787 117),(R Z6830 u70 70),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4190 u90 90),Z7759,(R u68 Z586 68)⟩,⟨(R u91 Z1429 91),(R Z5158 u112 112),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2190,(R (R Z6028 u64 64) u70 70),Z2190,Z2190⟩,⟨(R Z3075 u64 64),(R Z7000 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u16 (R u14 Z762 14) 16),(R (R Z4444 u96 96) u112 112),(R u16 (R u14 Z762 14) 16),(R u16 (R u14 Z762 14) 16)⟩,⟨(R u91 Z1592 91),(R (R (R Z5348 u90 90) u96 96) u120 120),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2407,Z6374,Z2407,Z2407⟩,⟨Z3386,Z7152,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3737,Z7384,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1090,Z4682,Z1090,Z1090⟩,⟨(R u53 (R u45 Z1888 45) 53),(R (R Z5632 u96 96) u112 112),(R u53 (R u45 Z1888 45) 53),(R u53 (R u45 Z1888 45) 53)⟩,⟨Z2701,Z6702,Z2701,Z2701⟩⟩,⟨⟨(R u68 Z366 68),Z3954,Z7650,(R u68 Z366 68)⟩,⟨Z1211,(R Z5025 u120 120),Z1211,Z1211⟩,⟨Z2030,Z5809,Z2030,Z2030⟩,⟨(R u117 Z2844 117),(R (R Z6862 u64 64) u70 70),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4243,Z7800,(R (R Z650 u78 78) u109 109)⟩,⟨Z1490,(R (R Z5201 u90 90) u112 112),Z1490,Z1490⟩,⟨Z2228,Z6114,Z2228,Z2228⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z7033 u64 64),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z879,(R Z4468 u96 96),Z879,Z879⟩,⟨(R u16 Z1618 16),(R Z5389 u90 90),(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨Z2447,Z6453,Z2447,Z2447⟩,⟨Z3512,Z7185,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3784,Z7502,(R u68 Z167 68)⟩,⟨(R Z1125 u70 70),Z4722,(R Z1125 u70 70),(R Z1125 u70 70)⟩,⟨Z1946,(R (R Z5648 u96 96) u120 120),Z1946,Z1946⟩,⟨(R u53 Z2732 53),(R Z6744 u70 70),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z431 65),Z4078,Z7675,(R u65 Z431 65)⟩,⟨Z1290,Z5055,Z1290,Z1290⟩,⟨Z2060,(R Z5851 u112 112),Z2060,Z2060⟩,⟨(R u57 Z2917 57),Z6901,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u14 Z670 14),(R Z4302 u90 90),Z7828,(R u14 Z670 14)⟩,⟨(R u14 Z1510 14),Z5255,(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R u106 Z2270 106),Z6202,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7066,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u91 Z952 91),(R Z4528 u112 112),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1744,(R Z5512 u96 96),Z1744,Z1744⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6510,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3566,Z7261,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3633,Z7333,(R u1 Z18 1)⟩,⟨(R u68 Z1004 68),Z4618,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1815,(R Z5570 u112 112),Z1815,Z1815⟩,⟨Z2623,Z6610,Z2623,Z2623⟩⟩,⟨⟨Z281,Z3837,Z7555,Z281⟩,⟨Z1161,(R (R Z4945 u90 90) u112 112),Z1161,Z1161⟩,⟨Z1986,(R Z5704 u120 120),Z1986,Z1986⟩,⟨(R u53 Z2755 53),(R Z6804 u70 70),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u16 (R u4 Z551 4) 16),(R Z4126 u90 90),Z7727,(R u16 (R u4 Z551 4) 16)⟩,⟨(R u91 Z1381 91),(R (R Z5120 u96 96) u112 112),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u106 Z2169 106),(R Z5990 u70 70),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u57 Z2953 57),Z6965,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z747,(R Z4421 u96 96),Z747,Z747⟩,⟨Z1556,Z5312,Z1556,Z1556⟩,⟨Z2362,Z6280,Z2362,Z2362⟩,⟨Z3337,Z7128,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3683,Z7356,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1056 117),(R Z4663 u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1853 68),(R Z5603 u96 96),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2671,Z6666,Z2671,Z2671⟩⟩,⟨⟨Z333,Z3878,(R Z7622 u64 64),Z333⟩,⟨Z1187,(R Z4988 u96 96),Z1187,Z1187⟩,⟨Z2016,Z5745,Z2016,Z2016⟩,⟨Z2806,(R Z6839 u70 70),Z2806,Z2806⟩⟩,⟨⟨(R u14 Z602 14),(R Z4203 u96 96),Z7764,(R u14 Z602 14)⟩,⟨(R Z1469 u61 61),(R Z5172 u112 112),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2196,Z6074,Z2196,Z2196⟩,⟨Z3098,(R Z7008 u64 64),Z3098,Z3098⟩⟩,⟨⟨(R u16 (R u14 Z771 14) 16),(R Z4449 u96 96),(R u16 (R u14 Z771 14) 16),(R u16 (R u14 Z771 14) 16)⟩,⟨(R u91 Z1596 91),(R Z5352 u90 90),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u45 Z2412 45),Z6386,(R u45 Z2412 45),(R u45 Z2412 45)⟩,⟨Z3427,Z7161,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3756,Z7388,(R u4 Z145 4)⟩,⟨Z1100,Z4688,Z1100,Z1100⟩,⟨(R u117 Z1907 117),(R (R Z5636 u96 96) u112 112),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R Z2714 u120 120),(R Z6712 u64 64),(R Z2714 u120 120),(R Z2714 u120 120)⟩⟩,⟨⟨Z387,Z4054,Z7657,Z387⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z5038 u112 112) u120 120),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2036,(R (R Z5839 u112 112) u120 120),Z2036,Z2036⟩,⟨(R u117 Z2848 117),(R Z6871 u70 70),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u16 (R u14 Z655 14) 16),(R Z4258 u90 90),Z7806,(R u16 (R u14 Z655 14) 16)⟩,⟨Z1498,Z5234,Z1498,Z1498⟩,⟨(R Z2238 u123 123),Z6134,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3199,Z7042,Z3199,Z3199⟩⟩,⟨⟨Z897,(R Z4488 u112 112),Z897,Z897⟩,⟨(R u1 Z1663 1),(R (R Z5400 u90 90) u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2451 u109 109) u112 112),Z6462,(R (R Z2451 u109 109) u112 112),(R (R Z2451 u109 109) u112 112)⟩,⟨Z3531,(R Z7214 u64 64),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3791,Z7509,(R u68 Z171 68)⟩,⟨Z1129,Z4730,Z1129,Z1129⟩,⟨Z1951,(R Z5652 u96 96),Z1951,Z1951⟩,⟨(R u117 Z2738 117),(R Z6760 u70 70),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u14 Z452 14),(R Z4093 u112 112),Z7679,(R u14 Z452 14)⟩,⟨Z1302,(R Z5066 u112 112),Z1302,Z1302⟩,⟨(R (R Z2080 u112 112) u120 120),Z5856,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R u57 Z2922 57),Z6908,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u16 Z707 16),(R Z4369 u96 96),Z7833,(R u16 Z707 16)⟩,⟨(R u14 Z1514 14),Z5267,(R u14 Z1514 14),(R u14 Z1514 14)⟩,⟨Z2278,Z6218,Z2278,Z2278⟩,⟨Z3247,Z7092,Z3247,Z3247⟩⟩,⟨⟨(R u91 Z961 91),(R Z4538 u120 120),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u106 Z1755 106),(R (R Z5517 u96 96) u120 120),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6532 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3586,Z7275,Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3642,Z7340,(R u65 Z23 65)⟩,⟨(R u68 Z1012 68),(R Z4651 u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1822 4),(R Z5587 u96 96),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2645,(R Z6626 u64 64),Z2645,Z2645⟩⟩,⟨⟨Z304,Z3858,Z7562,Z304⟩,⟨Z1165,(R Z4966 u96 96),Z1165,Z1165⟩,⟨Z2000,Z5723,Z2000,Z2000⟩,⟨(R u53 Z2759 53),(R Z6820 u70 70),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z560 4),Z4154,Z7735,(R u4 Z560 4)⟩,⟨(R (R u91 Z1391 91) u123 123),(R Z5124 u96 96),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨(R u106 Z2177 106),(R Z6002 u70 70),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z3002 57),Z6979,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z751,(R Z4428 u96 96),Z751,Z751⟩,⟨Z1563,(R (R Z5336 u90 90) u120 120),Z1563,Z1563⟩,⟨(R u106 Z2391 106),(R Z6290 u64 64),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3352,Z7135,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3719,(R Z7361 u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1064 117),(R Z4669 u112 112),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1860 68),(R Z5607 u96 96),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2677,Z6674,Z2677,Z2677⟩⟩,⟨⟨(R u4 Z340 4),Z3882,Z7633,(R u4 Z340 4)⟩,⟨Z1197,(R Z4995 u112 112),Z1197,Z1197⟩,⟨Z2022,(R Z5796 u112 112),Z2022,Z2022⟩,⟨(R u53 Z2810 53),(R Z6845 u70 70),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u45 (R u14 Z609 14) 45),(R Z4226 u112 112),Z7783,(R u45 (R u14 Z609 14) 45)⟩,⟨(R Z1473 u61 61),(R Z5176 u112 112),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2212,Z6090,Z2212,Z2212⟩,⟨(R (R Z3102 u122 122) u123 123),(R Z7015 u64 64),(R (R Z3102 u122 122) u123 123),(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨(R u16 Z783 16),(R Z4457 u96 96),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R Z1603 u96 96),(R Z5367 u90 90),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u45 Z2416 45),(R Z6400 u64 64),(R u45 Z2416 45),(R u45 Z2416 45)⟩,⟨Z3458,(R Z7169 u64 64),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3762,Z7393,(R u4 Z158 4)⟩,⟨Z1104,Z4698,Z1104,Z1104⟩,⟨Z1924,(R Z5640 u96 96),Z1924,Z1924⟩,⟨(R Z2718 u120 120),(R (R Z6730 u64 64) u70 70),(R Z2718 u120 120),(R Z2718 u120 120)⟩⟩,⟨⟨(R u65 Z415 65),Z4066,Z7663,(R u65 Z415 65)⟩,⟨(R u57 Z1242 57),Z5042,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2044,(R (R Z5843 u112 112) u120 120),Z2044,Z2044⟩,⟨(R Z2880 u64 64),(R Z6879 u70 70),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u14 Z660 14),(R Z4266 u90 90),(R Z7814 u64 64),(R u14 Z660 14)⟩,⟨Z1502,(R (R Z5240 u96 96) u112 112),Z1502,Z1502⟩,⟨Z2242,Z6146,Z2242,Z2242⟩,⟨(R Z3206 u122 122),(R Z7052 u64 64),(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨(R Z914 u90 90),Z4502,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u65 Z1698 65),(R Z5407 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u16 Z2461 16),Z6478,(R u16 Z2461 16),(R u16 Z2461 16)⟩,⟨Z3540,Z7232,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z175,Z3806,Z7516,Z175⟩,⟨Z1134,(R Z4917 u120 120),Z1134,Z1134⟩,⟨Z1964,Z5662,Z1964,Z1964⟩,⟨(R u117 Z2742 117),(R Z6769 u70 70),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z514 u27 27),Z4098,(R Z7686 u64 64),(R Z514 u27 27)⟩,⟨Z1310,(R Z5074 u90 90),Z1310,Z1310⟩,⟨(R u57 (R u45 Z2095 45) 57),Z5866,(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,⟨(R (R u57 Z2929 57) u61 61),Z6920,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u16 Z711 16),Z4374,Z7838,(R u16 Z711 16)⟩,⟨Z1518,Z5284,Z1518,Z1518⟩,⟨(R (R u45 Z2316 45) u61 61),Z6246,(R (R u45 Z2316 45) u61 61),(R (R u45 Z2316 45) u61 61)⟩,⟨(R Z3260 u123 123),Z7101,(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨(R u4 Z976 4),Z4550,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1773,Z5521,Z1773,Z1773⟩,⟨Z2579,Z6558,Z2579,Z2579⟩,⟨Z3593,(R Z7286 u64 64),Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3610,(R Z7291 u64 64),(R u1 Z7 1)⟩,⟨(R u4 Z986 4),(R Z4596 u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1796,(R Z5538 u120 120),Z1796,Z1796⟩,⟨Z2602,Z6570,Z2602,Z2602⟩⟩,⟨⟨(R u65 Z214 65),Z3828,Z7528,(R u65 Z214 65)⟩,⟨Z1146,Z4926,Z1146,Z1146⟩,⟨(R Z1975 u70 70),(R (R Z5689 u112 112) u120 120),(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨(R u117 Z2748 117),(R Z6777 u70 70),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u91 Z529 91),Z4110,(R Z7704 u64 64),(R u91 Z529 91)⟩,⟨(R u91 Z1369 91),(R Z5102 u96 96),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5966 u70 70),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2943 121),Z6929,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z716,(R Z4395 u112 112),Z7843,Z716⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z5296 u112 112),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨Z2348,Z6262,Z2348,Z2348⟩,⟨(R (R Z3313 u96 96) u112 112),Z7114,(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3671,Z7347,(R u65 Z29 65)⟩,⟨Z1023,(R Z4656 u112 112),Z1023,Z1023⟩,⟨(R u4 Z1833 4),(R (R Z5594 u96 96) u120 120),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2663 u123 123),Z6642,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨Z322,Z3866,Z7576,Z322⟩,⟨Z1178,(R Z4979 u96 96),Z1178,Z1178⟩,⟨Z2008,(R Z5735 u112 112),Z2008,Z2008⟩,⟨(R u117 Z2784 117),(R Z6827 u70 70),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z574 68),Z4178,Z7755,(R u68 Z574 68)⟩,⟨(R Z1415 u27 27),(R Z5141 u112 112),(R Z1415 u27 27),(R Z1415 u27 27)⟩,⟨(R (R u106 Z2187 106) u122 122),(R Z6020 u70 70),(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨Z3072,Z6994,Z3072,Z3072⟩⟩,⟨⟨(R Z756 u80 80),(R (R Z4441 u96 96) u112 112),(R Z756 u80 80),(R Z756 u80 80)⟩,⟨(R Z1578 u27 27),(R (R (R Z5345 u90 90) u96 96) u112 112),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R u45 Z2404 45),Z6362,(R u45 Z2404 45),(R u45 Z2404 45)⟩,⟨Z3373,(R Z7144 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3732,Z7371,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1082,Z4676,Z1082,Z1082⟩,⟨(R u53 Z1874 53),(R Z5622 u96 96),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2684,Z6694,Z2684,Z2684⟩⟩,⟨⟨(R u16 (R u4 Z351 4) 16),(R Z3923 u96 96),Z7643,(R u16 (R u4 Z351 4) 16)⟩,⟨Z1207,Z5010,Z1207,Z1207⟩,⟨Z2027,(R Z5801 u112 112),Z2027,Z2027⟩,⟨(R u53 Z2821 53),(R (R Z6855 u64 64) u70 70),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z4238 u120 120),(R Z7795 u64 64),(R (R Z647 u78 78) u109 109)⟩,⟨Z1479,(R Z5188 u120 120),Z1479,Z1479⟩,⟨Z2222,Z6102,Z2222,Z2222⟩,⟨Z3158,(R Z7030 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u65 Z851 65),(R Z4465 u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u16 Z1612 16),(R Z5385 u90 90),(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨Z2444,Z6434,Z2444,Z2444⟩,⟨Z3501,Z7179,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3780,Z7495,(R u68 Z164 68)⟩,⟨Z1120,(R Z4714 u120 120),Z1120,Z1120⟩,⟨Z1939,(R Z5645 u96 96),Z1939,Z1939⟩,⟨(R u53 Z2728 53),(R Z6739 u70 70),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4072 u96 96),Z7670,(R u65 Z427 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5050,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2053,(R (R Z5848 u112 112) u120 120),Z2053,Z2053⟩,⟨(R Z2885 u64 64),Z6895,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u16 (R u14 Z667 14) 16),(R Z4291 u90 90),(R Z7822 u64 64),(R u16 (R u14 Z667 14) 16)⟩,⟨Z1507,Z5247,Z1507,Z1507⟩,⟨(R Z2266 u42 42),(R Z6166 u64 64),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7062,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z938 u27 27),(R Z4525 u112 112),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R Z1734 u42 42),(R Z5416 u90 90),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u16 Z2472 16),Z6494,(R u16 Z2472 16),(R u16 Z2472 16)⟩,⟨Z3550,Z7253,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3617,Z7326,(R u1 Z14 1)⟩,⟨Z992,(R Z4606 u120 120),Z992,Z992⟩,⟨Z1808,(R Z5567 u112 112),Z1808,Z1808⟩,⟨(R Z2610 u122 122),(R Z6600 u64 64),(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u14 Z242 14),Z3832,Z7540,(R u14 Z242 14)⟩,⟨Z1157,Z4936,Z1157,Z1157⟩,⟨Z1981,Z5696,Z1981,Z1981⟩,⟨(R u117 Z2752 117),(R Z6800 u70 70),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z541,Z4118,(R Z7722 u64 64),Z541⟩,⟨(R u91 Z1375 91),(R Z5115 u96 96),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u106 Z2164 106),(R Z5981 u70 70),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z2948 57),Z6953,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z744,(R Z4406 u120 120),(R Z7850 u64 64),Z744⟩,⟨(R (R (R Z1552 u78 78) u90 90) u96 96),Z5306,(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96)⟩,⟨(R u45 Z2356 45),Z6274,(R u45 Z2356 45),(R u45 Z2356 45)⟩,⟨Z3325,Z7122,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3677,(R Z7352 u64 64),(R u65 Z33 65)⟩,⟨(R u53 Z1041 53),(R (R Z4660 u112 112) u120 120),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u4 Z1838 4),(R Z5599 u96 96),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2668,Z6658,Z2668,Z2668⟩⟩,⟨⟨Z329,Z3875,Z7606,Z329⟩,⟨Z1182,(R Z4985 u96 96),Z1182,Z1182⟩,⟨Z2012,Z5740,Z2012,Z2012⟩,⟨(R u117 Z2788 117),(R Z6833 u70 70),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z587 68),Z4198,Z7760,(R u68 Z587 68)⟩,⟨(R u91 Z1430 91),Z5160,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2191,Z6030,Z2191,Z2191⟩,⟨Z3095,Z7003,Z3095,Z3095⟩⟩,⟨⟨(R u16 Z765 16),(R Z4445 u96 96),(R u16 Z765 16),(R u16 Z765 16)⟩,⟨Z1593,(R (R Z5349 u90 90) u96 96),Z1593,Z1593⟩,⟨Z2409,Z6377,Z2409,Z2409⟩,⟨Z3390,(R Z7157 u64 64),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3738,Z7385,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1093,Z4683,Z1093,Z1093⟩,⟨(R u53 (R u45 Z1891 45) 53),(R (R Z5633 u96 96) u112 112),(R u53 (R u45 Z1891 45) 53),(R u53 (R u45 Z1891 45) 53)⟩,⟨Z2706,(R Z6706 u64 64),Z2706,Z2706⟩⟩,⟨⟨(R u68 Z367 68),Z3963,(R Z7651 u64 64),(R u68 Z367 68)⟩,⟨(R Z1229 u96 96),Z5028,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2032,Z5810,Z2032,Z2032⟩,⟨(R u117 Z2845 117),(R Z6863 u70 70),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z651 u109 109),Z4244,Z7801,(R Z651 u109 109)⟩,⟨Z1495,(R Z5222 u96 96),Z1495,Z1495⟩,⟨Z2230,Z6122,Z2230,Z2230⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z7035 u64 64),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z882,Z4470,Z882,Z882⟩,⟨(R u16 Z1620 16),(R (R Z5397 u90 90) u112 112),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R (R Z2448 u109 109) u112 112),Z6454,(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,⟨Z3527,Z7186,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3786,Z7504,(R u68 Z168 68)⟩,⟨(R Z1126 u70 70),Z4724,(R Z1126 u70 70),(R Z1126 u70 70)⟩,⟨Z1948,(R (R Z5649 u96 96) u120 120),Z1948,Z1948⟩,⟨(R u53 Z2735 53),(R Z6745 u70 70),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z436,Z4080,Z7676,Z436⟩,⟨Z1296,Z5056,Z1296,Z1296⟩,⟨(R (R Z2077 u112 112) u120 120),(R Z5852 u112 112),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨(R u57 Z2918 57),Z6904,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u14 Z677 14),(R Z4303 u90 90),(R Z7829 u64 64),(R u14 Z677 14)⟩,⟨Z1511,(R Z5261 u112 112),Z1511,Z1511⟩,⟨(R u106 Z2271 106),Z6206,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R Z3237 u61 61),(R Z7067 u64 64),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u91 Z954 91),Z4530,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u106 Z1746 106),(R (R Z5514 u96 96) u112 112),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6518,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3568,Z7262,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3635,Z7334,(R u65 Z20 65)⟩,⟨(R u68 Z1006 68),Z4620,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1816,(R Z5571 u112 112),Z1816,Z1816⟩,⟨Z2634,Z6614,Z2634,Z2634⟩⟩,⟨⟨Z301,Z3839,(R Z7556 u64 64),Z301⟩,⟨Z1162,(R Z4947 u90 90),Z1162,Z1162⟩,⟨Z1990,(R Z5718 u112 112),Z1990,Z1990⟩,⟨(R u53 Z2756 53),(R Z6812 u70 70),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4138 u96 96),Z7728,(R u4 Z554 4)⟩,⟨(R u91 Z1384 91),(R Z5121 u96 96),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u106 Z2171 106),(R Z5992 u70 70),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u57 Z2955 57),(R Z6970 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z748,(R Z4422 u96 96),Z748,Z748⟩,⟨Z1557,(R (R Z5327 u90 90) u96 96),Z1557,Z1557⟩,⟨(R u14 Z2363 14),Z6282,(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨Z3339,Z7131,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3684,Z7357,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1058 117),(R Z4664 u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1854 68),(R (R Z5604 u96 96) u120 120),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2672,(R Z6669 u64 64),Z2672,Z2672⟩⟩,⟨⟨Z334,Z3879,(R Z7626 u64 64),Z334⟩,⟨Z1191,(R Z4989 u96 96),Z1191,Z1191⟩,⟨Z2018,Z5746,Z2018,Z2018⟩,⟨(R u53 Z2807 53),(R Z6842 u70 70),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u45 (R u14 Z603 14) 45),Z4206,(R Z7765 u64 64),(R u45 (R u14 Z603 14) 45)⟩,⟨(R Z1470 u61 61),(R Z5173 u112 112),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2198,Z6077,Z2198,Z2198⟩,⟨(R (R Z3099 u122 122) u123 123),Z7009,(R (R Z3099 u122 122) u123 123),(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨(R u16 (R u14 Z772 14) 16),(R (R Z4453 u96 96) u120 120),(R u16 (R u14 Z772 14) 16),(R u16 (R u14 Z772 14) 16)⟩,⟨(R u91 Z1597 91),(R (R Z5356 u90 90) u112 112),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u45 Z2413 45),Z6390,(R u45 Z2413 45),(R u45 Z2413 45)⟩,⟨Z3428,(R Z7162 u64 64),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3758,Z7389,(R u4 Z146 4)⟩,⟨Z1101,Z4690,Z1101,Z1101⟩,⟨(R u117 Z1909 117),(R (R Z5637 u96 96) u112 112),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R Z2715 u120 120),(R Z6719 u70 70),(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u1 Z389 1),Z4056,Z7658,(R u1 Z389 1)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5039 u112 112),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2038,(R Z5840 u112 112),Z2038,Z2038⟩,⟨(R Z2857 u120 120),(R (R Z6873 u64 64) u70 70),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u16 (R u14 Z656 14) 16),(R (R Z4261 u90 90) u96 96),(R Z7807 u64 64),(R u16 (R u14 Z656 14) 16)⟩,⟨Z1499,(R Z5235 u96 96),Z1499,Z1499⟩,⟨(R Z2239 u123 123),Z6138,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3200,Z7043,Z3200,Z3200⟩⟩,⟨⟨Z903,Z4490,Z903,Z903⟩,⟨(R u1 Z1672 1),(R (R Z5401 u90 90) u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2455,Z6469,Z2455,Z2455⟩,⟨Z3533,(R Z7226 u64 64),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3800,Z7510,(R u68 Z172 68)⟩,⟨Z1130,(R Z4908 u96 96),Z1130,Z1130⟩,⟨Z1952,(R Z5656 u112 112),Z1952,Z1952⟩,⟨(R u117 Z2739 117),(R (R Z6763 u64 64) u70 70),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u106 Z470 106),(R Z4094 u112 112),(R Z7681 u64 64),(R u106 Z470 106)⟩,⟨Z1305,Z5070,Z1305,Z1305⟩,⟨(R (R Z2081 u112 112) u120 120),Z5860,(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R u57 Z2926 57),Z6913,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u16 Z708 16),(R Z4370 u96 96),Z7834,(R u16 Z708 16)⟩,⟨Z1515,(R Z5278 u112 112),Z1515,Z1515⟩,⟨(R u106 Z2282 106),Z6222,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3257,Z7093,Z3257,Z3257⟩⟩,⟨⟨Z966,(R Z4540 u120 120),Z966,Z966⟩,⟨Z1761,(R Z5518 u96 96),Z1761,Z1761⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6538,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3587,Z7279,Z3587,Z3587⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3644,Z7341,(R u65 Z24 65)⟩,⟨(R u68 Z1013 68),(R Z4652 u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1825 4),(R Z5589 u96 96),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2649,(R Z6628 u64 64),Z2649,Z2649⟩⟩,⟨⟨Z309,Z3859,(R Z7565 u64 64),Z309⟩,⟨Z1167,Z4968,Z1167,Z1167⟩,⟨Z2001,Z5724,Z2001,Z2001⟩,⟨(R u53 Z2760 53),(R Z6821 u70 70),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4162 u112 112),(R Z7740 u64 64),(R u4 Z561 4)⟩,⟨(R (R u91 Z1392 91) u123 123),(R Z5125 u96 96),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨(R u106 Z2180 106),(R Z6006 u70 70),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 Z3010 57),Z6980,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z752 u80 80),(R Z4433 u96 96),(R Z752 u80 80),(R Z752 u80 80)⟩,⟨Z1567,(R Z5338 u90 90),Z1567,Z1567⟩,⟨(R (R (R Z2398 u78 78) u109 109) u112 112),(R Z6292 u64 64),(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R (R Z2398 u78 78) u109 109) u112 112)⟩,⟨Z3353,(R Z7136 u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3721,Z7366,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1065 117),(R Z4670 u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1862 68),(R (R Z5618 u96 96) u112 112),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2678,Z6678,Z2678,Z2678⟩⟩,⟨⟨(R u4 Z341 4),Z3883,Z7637,(R u4 Z341 4)⟩,⟨Z1198,(R Z5005 u112 112),Z1198,Z1198⟩,⟨Z2023,(R Z5797 u112 112),Z2023,Z2023⟩,⟨(R u53 Z2817 53),(R Z6846 u70 70),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u45 Z615 45),(R Z4228 u112 112),Z7785,(R u45 Z615 45)⟩,⟨Z1474,(R Z5177 u112 112),Z1474,Z1474⟩,⟨Z2215,Z6092,Z2215,Z2215⟩,⟨(R Z3103 u123 123),(R Z7021 u64 64),(R Z3103 u123 123),(R Z3103 u123 123)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4458 u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1607,(R (R Z5369 u90 90) u120 120),Z1607,Z1607⟩,⟨(R u45 Z2417 45),Z6418,(R u45 Z2417 45),(R u45 Z2417 45)⟩,⟨Z3472,(R Z7171 u64 64),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3763,(R Z7394 u64 64),(R u68 Z160 68)⟩,⟨Z1107,Z4700,Z1107,Z1107⟩,⟨Z1928,(R Z5641 u96 96),Z1928,Z1928⟩,⟨(R u53 Z2721 53),(R Z6732 u70 70),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z418 65),Z4068,Z7665,(R u65 Z418 65)⟩,⟨(R u57 Z1244 57),Z5044,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2046,(R Z5844 u112 112),Z2046,Z2046⟩,⟨(R Z2881 u64 64),(R (R Z6880 u64 64) u70 70),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u16 (R u14 Z663 14) 16),(R Z4270 u90 90),(R Z7816 u64 64),(R u16 (R u14 Z663 14) 16)⟩,⟨(R u14 Z1503 14),(R Z5242 u96 96),(R u14 Z1503 14),(R u14 Z1503 14)⟩,⟨Z2248,Z6150,Z2248,Z2248⟩,⟨(R Z3207 u122 122),Z7056,(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨(R Z915 u90 90),Z4506,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u65 Z1700 65),(R (R Z5408 u90 90) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u16 Z2463 16),Z6481,(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3543,Z7235,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3809,Z7518,(R u1 Z176 1)⟩,⟨Z1135,Z4920,Z1135,Z1135⟩,⟨Z1971,(R Z5673 u112 112),Z1971,Z1971⟩,⟨(R u117 Z2743 117),(R Z6773 u70 70),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z515,Z4100,Z7691,Z515⟩,⟨Z1311,(R (R Z5075 u90 90) u96 96),Z1311,Z1311⟩,⟨(R u57 (R u45 Z2100 45) 57),Z5867,(R u57 (R u45 Z2100 45) 57),(R u57 (R u45 Z2100 45) 57)⟩,⟨(R u121 Z2939 121),Z6921,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u16 Z712 16),Z4378,(R Z7839 u64 64),(R u16 Z712 16)⟩,⟨(R u14 Z1519 14),(R Z5292 u112 112),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R (R u45 Z2318 45) u61 61),Z6250,(R (R u45 Z2318 45) u61 61),(R (R u45 Z2318 45) u61 61)⟩,⟨(R Z3263 u123 123),(R Z7106 u64 64),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨(R u4 Z978 4),Z4552,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1782,(R Z5525 u112 112),Z1782,Z1782⟩,⟨Z2581,Z6562,Z2581,Z2581⟩,⟨Z3594,Z7287,Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3613,(R Z7292 u64 64),(R u1 Z8 1)⟩,⟨(R u4 Z987 4),Z4598,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1802,(R Z5552 u112 112),Z1802,Z1802⟩,⟨(R Z2607 u122 122),Z6577,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R u65 Z218 65),Z3829,(R Z7530 u64 64),(R u65 Z218 65)⟩,⟨Z1151,(R Z4930 u112 112),Z1151,Z1151⟩,⟨(R Z1976 u70 70),(R Z5690 u112 112),(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨(R u117 Z2749 117),(R (R Z6778 u64 64) u70 70),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u91 Z531 91),Z4112,Z7706,(R u91 Z531 91)⟩,⟨(R u91 Z1370 91),(R Z5108 u112 112),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u121 Z2123 121),(R Z5968 u70 70),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2944 121),Z6930,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z723,(R Z4396 u112 112),(R Z7845 u64 64),Z723⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),(R Z5297 u112 112),(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,⟨(R u45 Z2350 45),Z6266,(R u45 Z2350 45),(R u45 Z2350 45)⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),Z7116,(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3672,Z7349,(R u65 Z30 65)⟩,⟨(R u53 Z1027 53),(R (R Z4657 u112 112) u120 120),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1834 4),(R Z5595 u96 96),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2665 u123 123),Z6646,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨Z323,Z3868,(R Z7577 u64 64),Z323⟩,⟨Z1179,(R Z4980 u96 96),Z1179,Z1179⟩,⟨Z2009,(R Z5736 u112 112),Z2009,Z2009⟩,⟨(R u117 Z2785 117),(R (R Z6828 u64 64) u70 70),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z580 68),Z4182,Z7757,(R u68 Z580 68)⟩,⟨(R Z1418 u27 27),(R Z5144 u120 120),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R (R u106 Z2188 106) u122 122),(R Z6022 u70 70),(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,⟨(R Z3073 u64 64),Z6997,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z757,(R (R Z4442 u96 96) u112 112),Z757,Z757⟩,⟨(R u91 Z1590 91),(R (R Z5346 u90 90) u96 96),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u45 Z2405 45),Z6366,(R u45 Z2405 45),(R u45 Z2405 45)⟩,⟨Z3382,Z7146,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3733,Z7377,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1087,(R Z4678 u120 120),Z1087,Z1087⟩,⟨(R u53 (R u45 Z1879 45) 53),(R Z5623 u96 96),(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,⟨Z2690,(R Z6698 u64 64),Z2690,Z2690⟩⟩,⟨⟨(R u16 (R u4 Z352 4) 16),(R Z3947 u112 112),Z7648,(R u16 (R u4 Z352 4) 16)⟩,⟨Z1208,Z5011,Z1208,Z1208⟩,⟨Z2028,Z5802,Z2028,Z2028⟩,⟨(R u53 Z2822 53),(R Z6859 u70 70),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z4240 u120 120),(R Z7796 u64 64),(R (R Z648 u78 78) u109 109)⟩,⟨Z1481,(R Z5189 u120 120),Z1481,Z1481⟩,⟨Z2224,Z6106,Z2224,Z2224⟩,⟨(R (R Z3179 u61 61) u64 64),Z7031,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z859,(R Z4466 u96 96),Z859,Z859⟩,⟨(R u16 Z1614 16),(R (R Z5386 u90 90) u120 120),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2445,Z6442,Z2445,Z2445⟩,⟨Z3503,Z7182,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3782,(R Z7500 u64 64),(R u68 Z165 68)⟩,⟨(R Z1123 u70 70),(R Z4716 u120 120),(R Z1123 u70 70),(R Z1123 u70 70)⟩,⟨Z1942,(R Z5646 u96 96),Z1942,Z1942⟩,⟨(R u53 Z2729 53),(R Z6740 u70 70),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z428 65),Z4074,(R Z7672 u64 64),(R u65 Z428 65)⟩,⟨(R u121 Z1279 121),(R Z5052 u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2055,(R (R Z5849 u112 112) u120 120),Z2055,Z2055⟩,⟨(R u57 Z2914 57),Z6897,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u16 (R u14 Z668 14) 16),(R Z4294 u90 90),Z7824,(R u16 (R u14 Z668 14) 16)⟩,⟨(R u14 Z1508 14),(R Z5251 u112 112),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2267,Z6170,Z2267,Z2267⟩,⟨(R (R Z3233 u61 61) u64 64),Z7064,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z940,(R Z4526 u112 112),Z940,Z940⟩,⟨Z1735,(R Z5509 u96 96),Z1735,Z1735⟩,⟨(R Z2475 u64 64),Z6502,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3563,Z7254,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3619,(R Z7331 u64 64),(R u1 Z15 1)⟩,⟨(R u68 Z999 68),Z4610,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1813,(R (R Z5568 u112 112) u120 120),Z1813,Z1813⟩,⟨(R Z2611 u122 122),Z6602,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u14 Z248 14),Z3833,Z7546,(R u14 Z248 14)⟩,⟨Z1158,(R (R Z4939 u90 90) u96 96),Z1158,Z1158⟩,⟨Z1982,Z5699,Z1982,Z1982⟩,⟨Z2753,(R Z6802 u70 70),Z2753,Z2753⟩⟩,⟨⟨Z546,Z4120,Z7724,Z546⟩,⟨(R u91 Z1378 91),(R Z5116 u96 96),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u106 Z2166 106),(R Z5982 u70 70),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 Z2950 57),(R Z6958 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z745,Z4410,(R Z7851 u64 64),Z745⟩,⟨Z1553,(R Z5308 u120 120),Z1553,Z1553⟩,⟨(R u45 (R u14 Z2357 14) 45),Z6276,(R u45 (R u14 Z2357 14) 45),(R u45 (R u14 Z2357 14) 45)⟩,⟨Z3327,Z7126,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3680,Z7353,(R u65 Z34 65)⟩,⟨(R u53 Z1043 53),(R Z4661 u112 112),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1848 68),(R (R Z5601 u96 96) u112 112),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2669,Z6661,Z2669,Z2669⟩⟩,⟨⟨Z330,Z3876,Z7620,Z330⟩,⟨Z1184,(R Z4986 u96 96),Z1184,Z1184⟩,⟨Z2013,(R Z5743 u120 120),Z2013,Z2013⟩,⟨(R u117 Z2789 117),(R Z6835 u70 70),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4201 u96 96),(R Z7762 u64 64),(R u68 Z592 68)⟩,⟨(R (R Z1446 u90 90) u96 96),(R Z5161 u120 120),(R (R Z1446 u90 90) u96 96),(R (R Z1446 u90 90) u96 96)⟩,⟨Z2194,Z6040,Z2194,Z2194⟩,⟨Z3096,Z7005,Z3096,Z3096⟩⟩,⟨⟨(R u16 Z768 16),(R Z4446 u96 96),(R u16 Z768 16),(R u16 Z768 16)⟩,⟨Z1594,(R (R Z5350 u90 90) u96 96),Z1594,Z1594⟩,⟨Z2410,Z6378,Z2410,Z2410⟩,⟨Z3422,Z7159,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3739,Z7386,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1097,Z4684,Z1097,Z1097⟩,⟨(R u117 Z1900 117),(R (R (R Z5634 u96 96) u112 112) u120 120),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2707,(R Z6708 u64 64),Z2707,Z2707⟩⟩,⟨⟨(R u68 Z379 68),Z3967,Z7654,(R u68 Z379 68)⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z5036 u112 112),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2033,(R Z5812 u120 120),Z2033,Z2033⟩,⟨(R u117 Z2846 117),(R (R Z6868 u64 64) u70 70),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u16 (R u14 Z653 14) 16),Z4246,(R Z7802 u64 64),(R u16 (R u14 Z653 14) 16)⟩,⟨Z1496,(R Z5228 u112 112),Z1496,Z1496⟩,⟨Z2233,Z6126,Z2233,Z2233⟩,⟨(R Z3183 u61 61),(R Z7036 u64 64),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z885,Z4478,Z885,Z885⟩,⟨(R u16 Z1623 16),(R (R Z5398 u90 90) u112 112),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R (R Z2449 u109 109) u112 112),Z6457,(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,⟨Z3528,(R Z7187 u64 64),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3787,Z7506,(R u68 Z169 68)⟩,⟨(R Z1127 u70 70),Z4726,(R Z1127 u70 70),(R Z1127 u70 70)⟩,⟨Z1949,(R Z5650 u96 96),Z1949,Z1949⟩,⟨(R (R u53 Z2736 53) u61 61),(R Z6746 u70 70),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨Z440,Z4086,(R Z7677 u64 64),Z440⟩,⟨Z1299,Z5061,Z1299,Z1299⟩,⟨(R Z2078 u112 112),Z5854,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u57 Z2920 57),Z6905,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z705,(R Z4306 u90 90),(R Z7831 u64 64),Z705⟩,⟨(R u14 Z1512 14),Z5263,(R u14 Z1512 14),(R u14 Z1512 14)⟩,⟨(R u106 Z2272 106),Z6210,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3245,Z7084,Z3245,Z3245⟩⟩,⟨⟨Z956,Z4534,Z956,Z956⟩,⟨Z1750,(R Z5515 u96 96),Z1750,Z1750⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6526,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3570,(R Z7264 u64 64),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3637,Z7337,(R u65 Z21 65)⟩,⟨(R u68 Z1008 68),(R Z4649 u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1817,(R Z5582 u120 120),Z1817,Z1817⟩,⟨Z2635,Z6618,Z2635,Z2635⟩⟩,⟨⟨Z302,Z3840,Z7558,Z302⟩,⟨Z1163,(R (R Z4948 u90 90) u120 120),Z1163,Z1163⟩,⟨Z1995,Z5720,Z1995,Z1995⟩,⟨(R u53 Z2757 53),(R Z6818 u70 70),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z555 4),Z4142,(R Z7731 u64 64),(R u4 Z555 4)⟩,⟨(R (R u91 Z1389 91) u123 123),(R Z5122 u96 96),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R u106 Z2173 106),(R Z5994 u70 70),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 Z3000 57),Z6973,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z749,(R Z4425 u96 96),Z749,Z749⟩,⟨Z1561,(R (R Z5333 u90 90) u112 112),Z1561,Z1561⟩,⟨(R u14 Z2364 14),Z6284,(R u14 Z2364 14),(R u14 Z2364 14)⟩,⟨Z3341,Z7133,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3691,Z7358,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1059 117),(R Z4666 u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1857 68),(R Z5605 u96 96),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2673,(R Z6670 u64 64),Z2673,Z2673⟩⟩,⟨⟨(R u4 Z335 4),Z3880,Z7628,(R u4 Z335 4)⟩,⟨Z1193,(R Z4990 u96 96),Z1193,Z1193⟩,⟨Z2020,(R Z5748 u120 120),Z2020,Z2020⟩,⟨(R u53 Z2808 53),(R Z6843 u70 70),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u45 (R u14 Z606 14) 45),Z4210,(R Z7767 u64 64),(R u45 (R u14 Z606 14) 45)⟩,⟨(R Z1471 u61 61),(R (R Z5174 u112 112) u120 120),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2207,Z6078,Z2207,Z2207⟩,⟨(R (R Z3100 u122 122) u123 123),Z7010,(R (R Z3100 u122 122) u123 123),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨(R u16 (R u14 Z773 14) 16),(R (R Z4454 u96 96) u120 120),(R u16 (R u14 Z773 14) 16),(R u16 (R u14 Z773 14) 16)⟩,⟨(R u91 Z1598 91),(R (R Z5359 u90 90) u120 120),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u45 Z2414 45),Z6394,(R u45 Z2414 45),(R u45 Z2414 45)⟩,⟨Z3430,Z7167,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3759,(R Z7391 u64 64),(R u4 Z147 4)⟩,⟨Z1102,Z4692,Z1102,Z1102⟩,⟨(R u117 Z1913 117),(R Z5638 u96 96),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2716,(R Z6725 u70 70),Z2716,Z2716⟩⟩,⟨⟨(R u1 Z398 1),(R Z4058 u90 90),(R Z7659 u64 64),(R u1 Z398 1)⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z5040 u112 112),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2040,(R Z5841 u112 112),Z2040,Z2040⟩,⟨Z2871,(R Z6875 u70 70),Z2871,Z2871⟩⟩,⟨⟨(R u14 Z657 14),(R (R Z4262 u90 90) u96 96),Z7809,(R u14 Z657 14)⟩,⟨Z1500,(R Z5236 u96 96),Z1500,Z1500⟩,⟨(R Z2240 u123 123),Z6142,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3204,Z7047,Z3204,Z3204⟩⟩,⟨⟨(R Z911 u90 90),Z4494,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u65 Z1689 65),(R (R Z5402 u90 90) u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u16 Z2458 16),Z6470,(R u16 Z2458 16),(R u16 Z2458 16)⟩,⟨Z3534,Z7228,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3801,(R Z7511 u64 64),(R u68 Z173 68)⟩,⟨Z1131,Z4912,Z1131,Z1131⟩,⟨Z1961,Z5657,Z1961,Z1961⟩,⟨(R u117 Z2740 117),(R Z6767 u70 70),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4095 u112 112),Z7682,(R (R Z487 u78 78) u90 90)⟩,⟨Z1308,Z5071,Z1308,Z1308⟩,⟨(R (R Z2082 u112 112) u120 120),Z5861,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u57 Z2927 57),Z6914,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u16 Z709 16),(R Z4371 u96 96),(R Z7836 u64 64),(R u16 Z709 16)⟩,⟨(R u14 Z1516 14),Z5280,(R u14 Z1516 14),(R u14 Z1516 14)⟩,⟨(R u106 Z2284 106),(R Z6230 u64 64),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R Z3258 u123 123),(R Z7094 u64 64),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨Z970,Z4542,Z970,Z970⟩,⟨Z1765,(R Z5519 u96 96),Z1765,Z1765⟩,⟨Z2560,Z6546,Z2560,Z2560⟩,⟨Z3589,Z7280,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3645,(R Z7342 u64 64),(R u65 Z25 65)⟩,⟨(R u68 Z1015 68),(R Z4653 u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1827 4),(R (R Z5591 u96 96) u112 112),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2658,Z6630,Z2658,Z2658⟩⟩,⟨⟨Z311,Z3860,(R Z7566 u64 64),Z311⟩,⟨Z1174,(R Z4972 u112 112),Z1174,Z1174⟩,⟨Z2003,(R Z5732 u112 112),Z2003,Z2003⟩,⟨(R u53 Z2761 53),(R Z6823 u70 70),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u16 (R u4 Z563 4) 16),(R Z4164 u112 112),Z7742,(R u16 (R u4 Z563 4) 16)⟩,⟨(R (R u91 Z1393 91) u123 123),(R Z5126 u96 96),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨(R (R u106 Z2183 106) u122 122),(R Z6010 u70 70),(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨(R u57 Z3011 57),(R Z6981 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z753 u80 80),(R Z4434 u96 96),(R Z753 u80 80),(R Z753 u80 80)⟩,⟨Z1568,(R (R Z5340 u90 90) u96 96),Z1568,Z1568⟩,⟨Z2401,Z6350,Z2401,Z2401⟩,⟨Z3355,Z7139,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3725,Z7367,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1067 117),(R Z4671 u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1863 68),(R Z5619 u96 96),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2679,Z6682,Z2679,Z2679⟩⟩,⟨⟨(R u16 (R u4 Z345 4) 16),Z3884,Z7640,(R u16 (R u4 Z345 4) 16)⟩,⟨Z1200,Z5007,Z1200,Z1200⟩,⟨Z2024,(R (R Z5798 u112 112) u120 120),Z2024,Z2024⟩,⟨(R u53 Z2818 53),(R (R Z6847 u64 64) u70 70),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z637,Z4230,Z7791,Z637⟩,⟨Z1475,Z5182,Z1475,Z1475⟩,⟨Z2216,Z6094,Z2216,Z2216⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7023,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4461 u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1608,(R Z5371 u90 90),Z1608,Z1608⟩,⟨Z2418,Z6422,Z2418,Z2418⟩,⟨Z3488,(R Z7172 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3775,Z7395,(R u68 Z161 68)⟩,⟨Z1113,Z4702,Z1113,Z1113⟩,⟨Z1931,(R Z5642 u96 96),Z1931,Z1931⟩,⟨(R u53 Z2722 53),(R Z6736 u70 70),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4069 u96 96),(R Z7666 u64 64),(R u65 Z421 65)⟩,⟨(R u57 Z1245 57),Z5045,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2047,(R Z5845 u112 112),Z2047,Z2047⟩,⟨Z2882,(R (R Z6882 u64 64) u70 70),Z2882,Z2882⟩⟩,⟨⟨(R u16 (R u14 Z664 14) 16),(R Z4278 u90 90),(R Z7817 u64 64),(R u16 (R u14 Z664 14) 16)⟩,⟨Z1504,(R (R Z5243 u96 96) u120 120),Z1504,Z1504⟩,⟨(R Z2263 u42 42),Z6154,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R Z3209 u122 122),Z7057,(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨(R Z916 u90 90),Z4510,(R Z916 u90 90),(R Z916 u90 90)⟩,⟨(R u65 Z1703 65),(R Z5410 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2465,Z6486,Z2465,Z2465⟩,⟨Z3546,(R Z7237 u64 64),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3823,Z7520,(R u1 Z186 1)⟩,⟨Z1137,Z4923,Z1137,Z1137⟩,⟨(R Z1972 u70 70),Z5677,(R Z1972 u70 70),(R Z1972 u70 70)⟩,⟨(R u117 Z2744 117),(R Z6774 u70 70),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z517 u27 27),Z4104,(R Z7696 u64 64),(R Z517 u27 27)⟩,⟨Z1313,(R (R Z5081 u90 90) u112 112),Z1313,Z1313⟩,⟨(R u57 (R u45 Z2102 45) 57),(R Z5954 u70 70),(R u57 (R u45 Z2102 45) 57),(R u57 (R u45 Z2102 45) 57)⟩,⟨(R u121 Z2940 121),Z6923,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u16 Z713 16),Z4386,Z7840,(R u16 Z713 16)⟩,⟨(R u14 Z1520 14),(R Z5293 u112 112),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R (R u45 Z2319 45) u61 61),Z6254,(R (R u45 Z2319 45) u61 61),(R (R u45 Z2319 45) u61 61)⟩,⟨Z3291,Z7108,Z3291,Z3291⟩⟩,⟨⟨(R u4 Z980 4),(R Z4593 u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1787,(R Z5528 u120 120),Z1787,Z1787⟩,⟨Z2582,(R Z6565 u64 64),Z2582,Z2582⟩,⟨Z3595,Z7288,Z3595,Z3595⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38687 ok38687)
