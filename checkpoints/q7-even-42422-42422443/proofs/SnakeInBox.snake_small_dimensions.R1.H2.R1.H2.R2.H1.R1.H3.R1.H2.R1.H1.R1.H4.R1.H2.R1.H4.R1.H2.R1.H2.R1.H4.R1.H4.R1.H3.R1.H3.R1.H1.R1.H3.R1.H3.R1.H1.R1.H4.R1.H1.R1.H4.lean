import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s30600 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 94567060209708) (lf 155653) (lf 155653)) (node (lf 130304812884109) (lf 8412643141396086767674) (lf 130304812884109) (lf 130304812884109)) (node (lf 131406606491791) (lf 1022435873675477028) (lf 131406606491791) (lf 131406606491791)) (node (lf 958515) (lf 8191345245313766752282) (lf 958515) (lf 958515))) (node (node (lf 81604190059559036492267526) (lf 138547525812336) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12416508055) (lf 1117019159478976576) (lf 12416508055) (lf 12416508055)) (node (lf 66526963769431) (lf 140754334285892) (lf 66526963769431) (lf 66526963769431)) (node (lf 141304358887647) (lf 8191327247407931654200) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 6241345549) (lf 8486529181489698734110) (lf 6241345549) (lf 6241345549)) (node (lf 140200551866543) (lf 1117010363385905238) (lf 140200551866543) (lf 140200551866543)) (node (lf 53332690018385) (lf 8560136003903971360780) (lf 53332690018385) (lf 53332690018385)) (node (lf 3309873) (lf 1153049062854688862) (lf 3309873) (lf 3309873))) (node (node (lf 10846892702916925472774) (lf 837765192497971246) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 14027399367) (lf 1022439170599796748) (lf 14027399367) (lf 14027399367)) (node (lf 811051) (lf 8559982887014198624278) (lf 811051) (lf 811051)) (lf 3408231))) (node (node (node (lf 1105927) (lf 102263641997370) (lf 1105927) (lf 1105927)) (node (lf 91277957880799342247591950) (lf 1144016568389992506) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 101553901350691461164236816) (lf 1130506872374657072) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8523817079) (lf 8560280132286187012132) (lf 8523817079) (lf 8523817079))) (node (node (lf 1140973581) (lf 783713203023888414) (lf 1140973581) (lf 1140973581)) (node (lf 16711622825) (lf 1026932871938129996) (lf 16711622825) (lf 16711622825)) (node (lf 104576584816600607743361050) (lf 1022439175700070488) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3227907) (lf 8191327249606954909756) (lf 3227907) (lf 3227907))) (node (node (lf 17044242358287) (lf 9297942734051098345516) (lf 17044242358287) (lf 17044242358287)) (node (lf 4362543153) (lf 1144039658134208602) (lf 4362543153) (lf 4362543153)) (node (lf 107598678076773038304280612) (lf 1153049057351761932) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3473729)) (node (node (lf 3825606697) (lf 95665028333614) (lf 3825606697) (lf 3825606697)) (node (lf 13893214411) (lf 1022431474152505358) (lf 13893214411) (lf 13893214411)) (node (lf 1663147) (lf 8117423158830949711894) (lf 1663147) (lf 1663147)) (lf 3482023))) (node (node (node (lf 1187975) (lf 1035940073541779532) (lf 1187975) (lf 1187975)) (node (lf 8781442908838841073806) (lf 113256140750912) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14832787653) (lf 1022438074040942648) (lf 14832787653) (lf 14832787653)) (node (lf 140754200232120) (lf 8191201142220318539824) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 1812127763) (lf 86868935311390) (lf 1812127763) (lf 1812127763)) (node (lf 1126004372998013082) (lf 9371981929517390020684) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 53332690034775) (lf 5682272791614206427148) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326223) (lf 8117459212916736180292) (lf 3326223) (lf 3326223))) (node (node (lf 999903581552459926) (lf 1116987273641459756) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 15369543875) (lf 138546787516512) (lf 15369543875) (lf 15369543875)) (node (lf 1071984270166999238) (lf 1153012773601722382) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3457357)) (node (node (lf 3959808043) (lf 8486466139891008454702) (lf 3959808043) (lf 3959808043)) (node (lf 121510062301381) (lf 1022435872735952918) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906480301) (lf 6789194537325686030362) (lf 15906480301) (lf 15906480301)) (lf 3473789))) (node (node (node (lf 13624270987) (lf 6443188231) (lf 13624270987) (lf 13624270987)) (node (lf 97318524526761) (lf 126450683035712) (lf 97318524526761) (lf 97318524526761)) (node (lf 122610110882003) (lf 1044959920737026108) (lf 122610110882003) (lf 122610110882003)) (node (lf 114852565098911132447113276) (lf 8560262124484747264048) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 3959676955) (lf 963857188119035934) (lf 3959676955) (lf 3959676955)) (node (lf 138551150198956) (lf 1135020364117311566) (lf 138551150198956) (lf 138551150198956)) (node (lf 69825364418639) (lf 1153011673955860492) (lf 69825364418639) (lf 69825364418639)) (node (lf 3227943) (lf 8191327260602071187536) (lf 3227943) (lf 3227943))) (node (node (lf 11208532131) (lf 9371909854331165917228) (lf 11208532131) (lf 11208532131)) (node (lf 7896134315035445444742) (lf 1022395190134030348) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 128108608659657) (lf 8117504219226196017166) (lf 128108608659657) (lf 128108608659657)) (lf 3293529)) (node (node (lf 90673421238059478307651620) (lf 918836583665762362) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 52232238784527) (lf 1022435873004388378) (lf 52232238784527) (lf 52232238784527)) (node (lf 17114718415) (lf 8560136011600552755226) (lf 17114718415) (lf 17114718415)) (lf 837756401169678366)))) (node (node (node (node (lf 286731) (lf 95661806960647) (lf 286731) (lf 286731)) (node (lf 8707709976289488486540) (lf 963872581281824826) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8781650092566125297806) (lf 1044959919126413348) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 974899) (lf 1153043560733065242) (lf 974899) (lf 974899))) (node (node (lf 113809185431691) (lf 6862963501421172195358) (lf 113809185431691) (lf 113809185431691)) (node (lf 12349390998) (lf 138546787516480) (lf 12349390998) (lf 12349390998)) (node (lf 12691900407449987498008) (lf 1022439174492110918) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 1153061709118554334) (lf 1153043562746331192) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 1279072875734843404) (lf 9150620975343705309214) (lf 1279072875734843404) (lf 1279072875734843404)) (node (lf 17114325151) (lf 9371972927815693402198) (lf 17114325151) (lf 17114325151)) (node (lf 6510321753) (lf 8191237151226128269324) (lf 6510321753) (lf 6510321753)) (lf 3277113)) (node (node (lf 127005338427555) (lf 837765194242801710) (lf 127005338427555) (lf 127005338427555)) (node (lf 14564270277) (lf 140754333827084) (lf 14564270277) (lf 14564270277)) (node (lf 1941731) (lf 6936768487716607623190) (lf 1941731) (lf 1941731)) (lf 3211625))) (node (node (node (lf 581639) (lf 6040322053) (lf 581639) (lf 581639)) (node (lf 105015240155303) (lf 9372080998813587701818) (lf 105015240155303) (lf 105015240155303)) (node (lf 941365585509941392) (lf 1022431476434206768) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8523800663) (lf 1153024869840420902) (lf 8523800663) (lf 8523800663))) (node (node (lf 139277) (lf 837756396404949022) (lf 139277) (lf 139277)) (node (lf 32439015923739) (lf 1144026463994593356) (lf 32439015923739) (lf 32439015923739)) (node (lf 68725987057755) (lf 1022439175968505948) (lf 68725987057755) (lf 68725987057755)) (node (lf 3383707) (lf 1153042463503122492) (lf 3383707) (lf 3383707))) (node (node (lf 87421577519247) (lf 7600896322462261133356) (lf 87421577519247) (lf 87421577519247)) (node (lf 13356277955) (lf 1135043453861691482) (lf 13356277955) (lf 13356277955)) (node (lf 1062977070778040516) (lf 8117243010447808053262) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3178821)) (node (node (lf 11879653543) (lf 7600977388355065577518) (lf 11879653543) (lf 11879653543)) (node (lf 13893197963) (lf 1022439170734014478) (lf 13893197963) (lf 13893197963)) (node (lf 8389533805) (lf 8191246163922941165590) (lf 8389533805) (lf 8389533805)) (lf 3424627))) (node (node (node (lf 1646737) (lf 113258758275150) (lf 1646737) (lf 1646737)) (node (lf 1450033) (lf 1117005965339246656) (lf 1450033) (lf 1450033)) (node (lf 1810649) (lf 140754334187576) (lf 1810649) (lf 1810649)) (node (lf 1040507) (lf 8117423173124600873008) (lf 1040507) (lf 1040507))) (node (node (lf 10256777027746147745798) (lf 7600977379558972555294) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 68723839311931) (lf 8486466157483194499150) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332690001999) (lf 6493947545257412608012) (lf 53332690001999) (lf 53332690001999)) (node (lf 3293463) (lf 1153035866970128452) (lf 3293463) (lf 3293463))) (node (node (lf 532511) (lf 918828888023990316) (lf 532511) (lf 532511)) (node (lf 1026932878649893058) (lf 1144052852273938528) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1908841) (lf 8191147080333092323342) (lf 1908841) (lf 1908841)) (lf 3457359)) (node (node (lf 11611234443) (lf 95665028546606) (lf 11611234443) (lf 11611234443)) (node (lf 130306155323533) (lf 1044959918186889238) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523751535) (lf 8191147086930162090010) (lf 8523751535) (lf 8523751535)) (lf 3383707))) (node (node (node (lf 1155085) (lf 138547525812314) (lf 1155085) (lf 1155085)) (node (lf 797232803100295312) (lf 139646433181760) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 122610110881943) (lf 1022425979815510078) (lf 122610110881943) (lf 122610110881943)) (node (lf 139104127525053) (lf 8560289146082511536176) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 6107389979) (lf 86867861782558) (lf 6107389979) (lf 6107389979)) (node (lf 69823350956091) (lf 9371981930616901648462) (lf 69823350956091) (lf 69823350956091)) (node (lf 122609976598687) (lf 7674638245168773726220) (lf 122609976598687) (lf 122609976598687)) (node (lf 3391789) (lf 8560280156475442823248) (lf 3391789) (lf 3391789))) (node (node (lf 10773096719422698307588) (lf 1144008871808548908) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 8486466157489704943750) (lf 1022408384273760268) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1117020816129425576) (lf 1153040261392826382) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3440987)) (node (node (lf 103915728511147) (lf 102261024358458) (lf 103915728511147) (lf 103915728511147)) (node (lf 100949364644899552838074382) (lf 1022439171539320858) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129856913457) (lf 8117423161029972967450) (lf 62129856913457) (lf 62129856913457)) (lf 927828393717252126)))) (node (node (node (node (lf 1138823) (lf 1116988373152940039) (lf 1138823) (lf 1138823)) (node (lf 26941189349391) (lf 102262098313274) (lf 26941189349391) (lf 26941189349391)) (node (lf 53331750412365) (lf 1022424878693253158) (lf 53331750412365) (lf 53331750412365)) (node (lf 111830139851395718072385586) (lf 8560081973902582349860) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 113811198697611) (lf 774706003366477854) (lf 113811198697611) (lf 113811198697611)) (node (lf 66524816023593) (lf 1144052852273938496) (lf 66524816023593) (lf 66524816023593)) (node (lf 16711885015) (lf 1022438075651555408) (lf 16711885015) (lf 16711885015)) (node (lf 141304359002361) (lf 1153029269363392572) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 4228112411) (lf 783720897457799212) (lf 4228112411) (lf 4228112411)) (node (lf 35738356260913) (lf 9372081014206750490710) (lf 35738356260913) (lf 35738356260913)) (node (lf 827491) (lf 8191291194421656813580) (lf 827491) (lf 827491)) (lf 3391803)) (node (node (lf 1384489) (lf 9371783754641110941742) (lf 1384489) (lf 1384489)) (node (lf 15638143177) (lf 1022407284896333838) (lf 15638143177) (lf 15638143177)) (node (lf 1958115) (lf 7674674279463350894614) (lf 1958115) (lf 1958115)) (lf 3457387))) (node (node (node (lf 1630343) (lf 9060483136) (lf 1630343) (lf 1630343)) (node (lf 131404458762415) (lf 112156629106752) (lf 131404458762415) (lf 131404458762415)) (node (lf 1728595) (lf 1022439173015715888) (lf 1728595) (lf 1728595)) (node (lf 13872496543863466164312) (lf 1153042462026727462) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 663569) (lf 9371783745845017919518) (lf 663569) (lf 663569)) (node (lf 94905178115550791936065562) (lf 1117004865827766348) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 8389369947) (lf 140754334482524) (lf 8389369947) (lf 8389369947)) (node (lf 3260681) (lf 7969930293024530235454) (lf 3260681) (lf 3260681))) (node (node (lf 122606218076303) (lf 9297996777246626889772) (lf 122606218076303) (lf 122606218076303)) (node (lf 14161633475) (lf 1117018059967332448) (lf 14161633475) (lf 14161633475)) (node (lf 57731273252903) (lf 6936669404126758780942) (lf 57731273252903) (lf 57731273252903)) (lf 3342661)) (node (node (lf 12416524453) (lf 918829989012013102) (lf 12416524453) (lf 12416524453)) (node (lf 44535388872717) (lf 140754333843470) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389501005) (lf 1153042460952985622) (lf 8389501005) (lf 8389501005)) (lf 3449251))) (node (node (node (lf 1006739467) (lf 117654187327493) (lf 1006739467) (lf 1006739467)) (node (lf 62125695688749) (lf 117654187327552) (lf 62125695688749) (lf 62125695688749)) (node (lf 1761367) (lf 1022425979681292348) (lf 1761367) (lf 1761367)) (node (lf 2089211) (lf 1153029268558086192) (lf 2089211) (lf 2089211))) (node (node (lf 117658348609670) (lf 9298077834343338311710) (lf 117658348609670) (lf 117658348609670)) (node (lf 4362575917) (lf 113257214591054) (lf 4362575917) (lf 4362575917)) (node (lf 53332689936415) (lf 7969687071156861091852) (lf 53332689936415) (lf 53332689936415)) (node (lf 3211553) (lf 1153049061109858372) (lf 3211553) (lf 3211553))) (node (node (lf 6510092319) (lf 9150503889449974857772) (lf 6510092319) (lf 6510092319)) (node (lf 56630687948871) (lf 1135032458745348196) (lf 56630687948871) (lf 56630687948871)) (node (lf 66527500754985) (lf 1153024868229808142) (lf 66527500754985) (lf 66527500754985)) (lf 3244369)) (node (node (lf 12550758563) (lf 1116988373153349678) (lf 12550758563) (lf 12550758563)) (node (lf 8707800064226900869260) (lf 1022418280818081818) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449927759) (lf 7010591495007622332442) (lf 7449927759) (lf 7449927759)) (lf 3506559))) (node (node (node (lf 95117487743115) (lf 136347495694341) (lf 95117487743115) (lf 95117487743115)) (node (lf 3959840803) (lf 136347495694400) (lf 3959840803) (lf 3959840803)) (node (lf 118211661586583) (lf 140754334236734) (lf 118211661586583) (lf 118211661586583)) (node (lf 1139548160517701820) (lf 8117414170323392626744) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 10604470410) (lf 1134993975838195742) (lf 10604470410) (lf 10604470410)) (node (lf 34638576082975) (lf 1026938369496268886) (lf 34638576082975) (lf 34638576082975)) (node (lf 122609909481630) (lf 7010591487311040937996) (lf 122609909481630) (lf 122609909481630)) (node (lf 3359023) (lf 8191345279398627213400) (lf 3359023) (lf 3359023))) (node (node (lf 11611185315) (lf 1116987273641721900) (lf 11611185315) (lf 11611185315)) (node (lf 7047028807) (lf 1022420478901846028) (lf 7047028807) (lf 7047028807)) (node (lf 1117020815994978472) (lf 6493947550754970746902) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3318163)) (node (node (lf 103915728511141) (lf 1116994970222854202) (lf 103915728511141) (lf 103915728511141)) (node (lf 131406606508239) (lf 140754333941786) (lf 131406606508239) (lf 131406606508239)) (node (lf 13577312605488510992464) (lf 8117459189826991996954) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 86867861291015)))) (node (node (node (node (lf 106663500660870) (lf 927843783054671877) (lf 106663500660870) (lf 106663500660870)) (node (lf 61027123601455) (lf 1035930175722487866) (lf 61027123601455) (lf 61027123601455)) (node (lf 62128917192777) (lf 1044959919260631078) (lf 62128917192777) (lf 62128917192777)) (node (lf 16779067602) (lf 8191201135623248773156) (lf 16779067602) (lf 16779067602))) (node (node (lf 7600842263877932630150) (lf 9371720695450234617886) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11511308769138242289688) (lf 9150512914241415659596) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 52233044189211) (lf 140752723771472) (lf 52233044189211) (lf 52233044189211)) (node (lf 17249059068) (lf 8117504244514963456060) (lf 17249059068) (lf 17249059068))) (node (node (lf 6375596055) (lf 783720899202629676) (lf 6375596055) (lf 6375596055)) (node (lf 4362592305) (lf 136347495694426) (lf 4362592305) (lf 4362592305)) (node (lf 1859779) (lf 8191345237617185357836) (lf 1859779) (lf 1859779)) (lf 3522875)) (node (node (lf 7046766631) (lf 95663551938606) (lf 7046766631) (lf 7046766631)) (node (lf 6107537483) (lf 1022420479036063758) (lf 6107537483) (lf 6107537483)) (node (lf 1859787) (lf 8191201127926667378710) (lf 1859787) (lf 1859787)) (lf 3375473))) (node (node (node (lf 335889) (lf 9060614208) (lf 335889) (lf 335889)) (node (lf 105015105872015) (lf 1135019264605519936) (lf 105015105872015) (lf 105015105872015)) (node (lf 14430134467) (lf 1022420481854636088) (lf 14430134467) (lf 14430134467)) (node (lf 141303956054201) (lf 1153022671488221232) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14026940559) (lf 86867458916382) (lf 14026940559) (lf 14026940559)) (node (lf 1126004373065261226) (lf 1026932872743518284) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 8389369933) (lf 140753059471464) (lf 8389369933) (lf 8389369933)) (node (lf 3162383) (lf 8117540274411494113342) (lf 3162383) (lf 3162383))) (node (node (lf 122608365592727) (lf 94564040310828) (lf 122608365592727) (lf 122608365592727)) (node (lf 11953940559313576148996) (lf 1117019159478976608) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 131407277777095) (lf 8559982882616152113166) (lf 131407277777095) (lf 131407277777095)) (lf 3293511)) (node (node (lf 15637881001) (lf 927837188266770478) (lf 15637881001) (lf 15637881001)) (node (lf 100344827939109294114947084) (lf 1022418280549646358) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906676941) (lf 8117306067439661121562) (lf 15906676941) (lf 15906676941)) (lf 3375485))) (node (node (node (lf 11476770955) (lf 1035945571099918422) (lf 11476770955) (lf 11476770955)) (node (lf 62125695672337) (lf 1135024762163740736) (lf 62125695672337) (lf 62125695672337)) (node (lf 52232641372183) (lf 1022438074309378108) (lf 52232641372183) (lf 52232641372183)) (node (lf 14020088513050675347548) (lf 8191291214212866113584) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 466969) (lf 8486430102297896402974) (lf 466969) (lf 466969)) (node (lf 12685107373) (lf 1026933971449806926) (lf 12685107373) (lf 12685107373)) (node (lf 52232909938719) (lf 1153006176397639692) (lf 52232909938719) (lf 52232909938719)) (node (lf 3195173) (lf 1153042464174211142) (lf 3195173) (lf 3195173))) (node (node (lf 794641) (lf 927836088755142700) (lf 794641) (lf 794641)) (node (lf 118211393167559) (lf 1135033558256975974) (lf 118211393167559) (lf 118211393167559)) (node (lf 66527500738601) (lf 1153029266276384782) (lf 66527500738601) (lf 66527500738601)) (lf 3473751)) (node (node (lf 33538393350181) (lf 9298194936729743179822) (lf 33538393350181) (lf 33538393350181)) (node (lf 1695823) (lf 1022424877887946778) (lf 1695823) (lf 1695823)) (node (lf 7449731119) (lf 7674692296060883664922) (lf 7449731119) (lf 7449731119)) (lf 126452897726469))) (node (node (node (lf 112159850864778) (lf 139646433230853) (lf 112159850864778) (lf 112159850864778)) (node (lf 1515685) (lf 125351842578496) (lf 1515685) (lf 1515685)) (node (lf 972895731106496662) (lf 1022438074846249028) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 14093884496544902529086) (lf 8191210153817619808312) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 221197) (lf 86868935573534) (lf 221197) (lf 221197)) (node (lf 12819325103) (lf 1144031961552732246) (lf 12819325103) (lf 12819325103)) (node (lf 1144036915261587614) (lf 7674692288364302270476) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3522863) (lf 1153049062452035672) (lf 3522863) (lf 3522863))) (node (node (lf 125905692598437) (lf 9371972904725949218860) (lf 125905692598437) (lf 125905692598437)) (node (lf 5973352521) (lf 1022431474018287628) (lf 5973352521) (lf 5973352521)) (node (lf 892971) (lf 7674539171474529533974) (lf 892971) (lf 892971)) (lf 3490145)) (node (node (lf 130304812916909) (lf 918836584605384762) (lf 130304812916909) (lf 130304812916909)) (node (lf 122609439694991) (lf 1022420480512458788) (lf 122609439694991) (lf 122609439694991)) (node (lf 13577312604388730732592) (lf 8560226083593100328986) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 1116979578067157022))))) (node (node (node (node (node (lf 548869) (lf 918828891043889196) (lf 548869) (lf 548869)) (node (lf 6936768500368374268044) (lf 927843785336537146) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8781650092566125297862) (lf 1022438072698765348) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1007735) (lf 8560280126788628873242) (lf 1007735) (lf 1007735))) (node (node (lf 81605370651179753903570950) (lf 139647037456496) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 12819161239) (lf 1135033558256894016) (lf 12819161239) (lf 12819161239)) (node (lf 66526426882121) (lf 1022431477910601798) (lf 66526426882121) (lf 66526426882121)) (node (lf 141304358887615) (lf 1153040264211398712) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 499725) (lf 1026907583976079390) (lf 499725) (lf 499725)) (node (lf 140200551866527) (lf 1135024762163822678) (lf 140200551866527) (lf 140200551866527)) (node (lf 6510338137) (lf 1153024868095590412) (lf 6510338137) (lf 6510338137)) (lf 3178809)) (node (node (lf 10847144904496058220550) (lf 7527109347266800336942) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14564270279) (lf 1130525561656688652) (lf 14564270279) (lf 14564270279)) (node (lf 614443) (lf 1153006177068728342) (lf 614443) (lf 614443)) (lf 3424615))) (node (node (node (lf 122887) (lf 1135009369739460666) (lf 122887) (lf 122887)) (node (lf 91277957943850287122169870) (lf 9150611983537613340730) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912858317001) (lf 1022421580829409328) (lf 114912858317001) (lf 114912858317001)) (node (lf 8121147495) (lf 1153042461892509732) (lf 8121147495) (lf 8121147495))) (node (node (lf 139279) (lf 8486285987109820284958) (lf 139279) (lf 139279)) (node (lf 1531963) (lf 1035940071327088716) (lf 1531963) (lf 1531963)) (node (lf 104576584825607806998102042) (lf 1044959922616074328) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3416479) (lf 1153040264479834172) (lf 3416479) (lf 3416479))) (node (node (lf 34636696870935) (lf 9371729710346070769708) (lf 34636696870935) (lf 34636696870935)) (node (lf 11806208975238779568176) (lf 1117019159478976602) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 107598678076771388835266596) (lf 5682272792713718054926) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3506497)) (node (node (lf 7046832169) (lf 1116988373153087534) (lf 7046832169) (lf 7046832169)) (node (lf 13758980291) (lf 1022435872199081998) (lf 13758980291) (lf 13758980291)) (node (lf 9224444023323630321834) (lf 8191210135125922136086) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3506545))) (node (node (node (lf 1384583) (lf 1117004866834595916) (lf 1384583) (lf 1384583)) (node (lf 8781505959783715651726) (lf 1026933971449659456) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1810643) (lf 1130524465097834552) (lf 1810643) (lf 1810643)) (node (lf 136904768684216) (lf 8560136023695180660784) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 1237015) (lf 1116979577060065310) (lf 1237015) (lf 1237015)) (node (lf 1548349) (lf 1144026463994773580) (lf 1548349) (lf 1548349)) (node (lf 53332690034767) (lf 8117243009348296425484) (lf 53332690034767) (lf 53332690034767)) (node (lf 3162391) (lf 7969930296323065118788) (lf 3162391) (lf 3162391))) (node (node (lf 999903581552459918) (lf 1135001672419377196) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 13758963909) (lf 139646433362016) (lf 13758963909) (lf 13758963909)) (node (lf 1071984270166999206) (lf 7010555459613533536270) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3490125)) (node (node (lf 11745468587) (lf 963865985285799982) (lf 11745468587) (lf 11745468587)) (node (lf 114912724033677) (lf 1022438071759241238) (lf 114912724033677) (lf 114912724033677)) (node (lf 1135037413527748780) (lf 6936768489915630878746) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3506557))) (node (node (node (lf 11476885643) (lf 9060483162) (lf 11476885643) (lf 11476885643)) (node (lf 97318524526737) (lf 7516930112) (lf 97318524526737) (lf 97318524526737)) (node (lf 119311441748167) (lf 140752723607612) (lf 119311441748167) (lf 119311441748167)) (node (lf 141304224653533) (lf 8191345257408394657840) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 6107160603) (lf 8412679154799943008286) (lf 6107160603) (lf 6107160603)) (node (lf 1564735) (lf 1144027563506270286) (lf 1564735) (lf 1564735)) (node (lf 69825364418591) (lf 1153012773467504652) (lf 69825364418591) (lf 69825364418591)) (node (lf 3260711) (lf 8560262142076933308496) (lf 3260711) (lf 3260711))) (node (node (lf 11476983971) (lf 94564443177004) (lf 11476983971) (lf 11476983971)) (node (lf 8486430125394151096454) (lf 1022399588180606988) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835899593) (lf 1153035863346249742) (lf 136904835899593) (lf 136904835899593)) (lf 3342681)) (node (node (lf 90673421238059478307651596) (lf 927843783054721082) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 52232104501263) (lf 1130522264061280282) (lf 52232104501263) (lf 52232104501263)) (node (lf 17114718383) (lf 1153024869035114522) (lf 17114718383) (lf 17114718383)) (lf 86865713807365)))) (node (node (node (node (lf 286739) (lf 95666571837486) (lf 286739) (lf 286739)) (node (lf 8707709974640019669132) (lf 963872582355566650) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8781650092566125265038) (lf 140752723410980) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 811091) (lf 1153049058291286042) (lf 811091) (lf 811091))) (node (node (lf 113810124972175) (lf 774706001621647390) (lf 113810124972175) (lf 113810124972175)) (node (lf 104465954029718) (lf 139646433361984) (lf 104465954029718) (lf 104465954029718)) (node (lf 12691900403601495359512) (lf 1044959921408114758) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1153061709118554302) (lf 8117423179721670639676) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 1302559) (lf 9298194927933650157598) (lf 1302559) (lf 1302559)) (node (lf 140200551768223) (lf 9298194958719975735382) (lf 140200551768223) (lf 140200551768223)) (node (lf 6510321745) (lf 1153029266142167052) (lf 6510321745) (lf 6510321745)) (lf 3309881)) (node (node (lf 15503515811) (lf 837765194645454894) (lf 15503515811) (lf 15503515811)) (node (lf 15638012101) (lf 1022399588314824718) (lf 15638012101) (lf 15638012101)) (node (lf 2056429) (lf 7010555464011580047382) (lf 2056429) (lf 2056429)) (lf 3309929))) (node (node (node (lf 1171591) (lf 6040322055) (lf 1171591) (lf 1171591)) (node (lf 97318524477583) (lf 927853678659469376) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912791199888) (lf 1022435874480783408) (lf 114912791199888) (lf 114912791199888)) (node (lf 7986798679) (lf 8117423167627042734118) (lf 7986798679) (lf 7986798679))) (node (node (lf 3288473613) (lf 837756398552432670) (lf 3288473613) (lf 3288473613)) (node (lf 94905178124558541550665770) (lf 1026932871938179148) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510321755) (lf 1130525567025397852) (lf 6510321755) (lf 6510321755)) (node (lf 3178761) (lf 1153043563014766652) (lf 3178761) (lf 3178761))) (node (node (lf 105014032031895) (lf 837764094731173932) (lf 105014032031895) (lf 105014032031895)) (node (lf 13624713411) (lf 1144052852273938522) (lf 13624713411) (lf 13624713411)) (node (lf 1062977070778040484) (lf 8191029986742780477454) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3195205)) (node (node (lf 12416524455) (lf 918829987535618094) (lf 12416524455) (lf 12416524455)) (node (lf 1679437) (lf 1130525561790906382) (lf 1679437) (lf 1679437)) (node (lf 7584194637) (lf 8191291199919214952470) (lf 7584194637) (lf 7584194637)) (lf 3252619))) (node (node (node (lf 1646761) (lf 1135020364855738446) (lf 1646761) (lf 1646761)) (node (lf 26941189365801) (lf 1135020364117164096) (lf 26941189365801) (lf 26941189365801)) (node (lf 1777861) (lf 1022421581634715708) (lf 1777861) (lf 1777861)) (node (lf 1007707) (lf 8191210149419573297200) (lf 1007707) (lf 1007707))) (node (node (lf 10256777031044749778950) (lf 918821191442595870) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 4094124077) (lf 963883577471844430) (lf 4094124077) (lf 4094124077)) (node (lf 69825498701911) (lf 6789095450437302304780) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326231) (lf 8560262135479863541828) (lf 3326231) (lf 3326231))) (node (node (lf 794655) (lf 918828888426643500) (lf 794655) (lf 794655)) (node (lf 1630279) (lf 9150621013826612281444) (lf 1630279) (lf 1630279)) (node (lf 62129454243941) (lf 1153018271159943182) (lf 62129454243941) (lf 62129454243941)) (lf 3490127)) (node (node (lf 11745452195) (lf 1135002771931217966) (lf 11745452195) (lf 11745452195)) (node (lf 121509793800333) (lf 140754333909014) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584211023) (lf 8560081968405024210970) (lf 7584211023) (lf 7584211023)) (lf 3408255))) (node (node (node (lf 3020038157) (lf 125353386082400) (lf 3020038157) (lf 3020038157)) (node (lf 97318457409680) (lf 125351037239360) (lf 97318457409680) (lf 97318457409680)) (node (lf 119311441649815) (lf 1022431477373730878) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153060609606910172) (lf 1153043562209460272) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 50031738740763) (lf 1026907583170691102) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738356146207) (lf 1135020364117442638) (lf 35738356146207) (lf 35738356146207)) (node (lf 140202699579551) (lf 8117360102938608271372) (lf 140202699579551) (lf 140202699579551)) (node (lf 3457325) (lf 1153042464845299792) (lf 3457325) (lf 3457325))) (node (node (lf 88255274378863047984037892) (lf 1026915279752134700) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1646665) (lf 792710506875322380) (lf 1646665) (lf 1646665)) (node (lf 1049465172316979368) (lf 1153042460416114702) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3473755)) (node (node (lf 97318390292621) (lf 1026922976333267002) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912858300559) (lf 1130525562596212762) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129856716849) (lf 8191210137324945391642) (lf 62129856716849) (lf 62129856716849)) (lf 963857190736281630)))) (node (node (node (node (lf 1335431) (lf 102258876825605) (lf 1335431) (lf 1335431)) (node (lf 34637904994343) (lf 1135009369000984634) (lf 34637904994343) (lf 34637904994343)) (node (lf 62127843434573) (lf 1022431475763118118) (lf 62127843434573) (lf 62127843434573)) (node (lf 2056419) (lf 1153018272636338212) (lf 2056419) (lf 2056419))) (node (node (lf 113811198828687) (lf 774706003769131038) (lf 113811198828687) (lf 113811198828687)) (node (lf 1405158271937216536) (lf 927853679464792140) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 136903762043081) (lf 1130524466708447312) (lf 136903762043081) (lf 136903762043081)) (node (lf 141304291885304) (lf 8117459208518689669180) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 6375596059) (lf 7527055302971760164908) (lf 6375596059) (lf 6375596059)) (node (lf 4362592317) (lf 125351037239386) (lf 4362592317) (lf 4362592317)) (node (lf 843875) (lf 1153035863212032012) (lf 843875) (lf 843875)) (lf 3440955)) (node (node (lf 2751782949) (lf 918829986595995694) (lf 2751782949) (lf 2751782949)) (node (lf 8560262142083443769540) (lf 1022408384407977998) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 2056431) (lf 8117396137233185439766) (lf 2056431) (lf 2056431)) (lf 3506539))) (node (node (node (lf 204807) (lf 125351036977159) (lf 204807) (lf 204807)) (node (lf 131403519221903) (lf 1026932871938015296) (lf 131403519221903) (lf 131403519221903)) (node (lf 6107619411) (lf 1044959919931719728) (lf 6107619411) (lf 6107619411)) (node (lf 13872496543863466164280) (lf 7674674293757002055728) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 5436219409) (lf 918821190502973470) (lf 5436219409) (lf 5436219409)) (node (lf 94905178124557991190806554) (lf 1135019264605683788) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 68725987057741) (lf 1044959923018727518) (lf 68725987057741) (lf 68725987057741)) (node (lf 3293449) (lf 8117504245614475083838) (lf 3293449) (lf 3293449))) (node (node (lf 122608365592731) (lf 918828887084367916) (lf 122608365592731) (lf 122608365592731)) (node (lf 8338874188302428700867) (lf 1135032458745249888) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563847118798918) (lf 7010456380421731205134) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3162439)) (node (node (lf 15637749925) (lf 927837187193028654) (lf 15637749925) (lf 15637749925)) (node (lf 51132727140365) (lf 1022401787874983958) (lf 51132727140365) (lf 51132727140365)) (node (lf 8389500973) (lf 8560289131788860375062) (lf 8389500973) (lf 8389500973)) (lf 3473785))) (node (node (node (lf 1812062219) (lf 117654187327495) (lf 1812062219) (lf 1812062219)) (node (lf 62126769446959) (lf 1026938369496236096) (lf 62126769446959) (lf 62126769446959)) (node (lf 52232775721031) (lf 1022431477239513148) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056379) (lf 1153030368069730352) (lf 2056379) (lf 2056379))) (node (node (lf 204823) (lf 7896134291938117009438) (lf 204823) (lf 204823)) (node (lf 68723839311917) (lf 1117005965339344974) (lf 68723839311917) (lf 68723839311917)) (node (lf 69825498701855) (lf 8117261023746805940236) (lf 69825498701855) (lf 69825498701855)) (node (lf 3244321) (lf 8191291226307494019142) (lf 3244321) (lf 3244321))) (node (node (lf 532505) (lf 9298077842039919706156) (lf 532505) (lf 532505)) (node (lf 98530627489893313900199942) (lf 1144039658134306916) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66528037642341) (lf 8117423154432903200782) (lf 66528037642341) (lf 66528037642341)) (lf 3260753)) (node (node (lf 12550758539) (lf 1135002771931267118) (lf 12550758539) (lf 12550758539)) (node (lf 8707854109071898132620) (lf 1022420479841370138) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449927727) (lf 8117396139432208695322) (lf 7449927727) (lf 7449927727)) (lf 3539327))) (node (node (node (lf 112711552835723) (lf 136347495694343) (lf 112711552835723) (lf 112711552835723)) (node (lf 3959840787) (lf 138546787385408) (lf 3959840787) (lf 3959840787)) (node (lf 122609976533143) (lf 1022425980218163268) (lf 122609976533143) (lf 122609976533143)) (node (lf 2089087) (lf 1153024871048380472) (lf 2089087) (lf 2089087))) (node (node (lf 12483543195) (lf 1144001175227154462) (lf 12483543195) (lf 12483543195)) (node (lf 69823216705583) (lf 1035945568885227606) (lf 69823216705583) (lf 69823216705583)) (node (lf 139652943757470) (lf 8117396131735627300876) (lf 139652943757470) (lf 139652943757470)) (node (lf 3408175) (lf 8560280160873489334360) (lf 3408175) (lf 3408175))) (node (node (lf 125905692565667) (lf 1135001672419639340) (lf 125905692565667) (lf 125905692565667)) (node (lf 5436416069) (lf 1022421578413490188) (lf 5436416069) (lf 5436416069)) (node (lf 909421) (lf 6789095455934860443670) (lf 909421) (lf 909421)) (lf 3375457)) (node (node (lf 97318390243469) (lf 1135009369000771642) (lf 97318390243469) (lf 97318390243469)) (node (lf 122609573945487) (lf 1022408385884373028) (lf 122609573945487) (lf 122609573945487)) (node (lf 13577312605488510992432) (lf 8560181047596826542106) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 86870479077406)))) (node (node (node (node (lf 106501) (lf 102261024309253) (lf 106501) (lf 106501)) (node (lf 25841409253391) (lf 102262098362426) (lf 25841409253391) (lf 25841409253391)) (node (lf 62128917192721) (lf 140752723427366) (lf 62128917192721) (lf 62128917192721)) (node (lf 8389599349) (lf 1153024869706203172) (lf 8389599349) (lf 8389599349))) (node (node (lf 7600842271574581174406) (lf 6862972508620426952734) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 11511308769138242289688) (lf 9371873843126332932172) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 104576584825608357357961290) (lf 140754334384208) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 17249059064) (lf 8191291220809935880252) (lf 17249059064) (lf 17249059064))) (node (node (lf 4228112399) (lf 783720899605282860) (lf 4228112399) (lf 4228112399)) (node (lf 35738222010417) (lf 138546787385434) (lf 35738222010417) (lf 35738222010417)) (node (lf 1859747) (lf 8560280119092047478796) (lf 1859747) (lf 1859747)) (lf 3350935)) (node (node (lf 3288670245) (lf 95663954591790) (lf 3288670245) (lf 3288670245)) (node (lf 6107553867) (lf 1022421578547707918) (lf 6107553867) (lf 6107553867)) (node (lf 1859755) (lf 1153024868766679062) (lf 1859755) (lf 1859755)) (lf 3408241))) (node (node (node (lf 598033) (lf 136347495432199) (lf 598033) (lf 598033)) (node (lf 131404458745999) (lf 1144026463994478656) (lf 131404458745999) (lf 131404458745999)) (node (lf 14832836819) (lf 1022424879901212728) (lf 14832836819) (lf 14832836819)) (node (lf 136904835801273) (lf 7010609521500759752752) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 11879456909) (lf 86867861569566) (lf 11879456909) (lf 11879456909)) (node (lf 1126004373065261210) (lf 9150611993433217990732) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16980353229) (lf 140754334580840) (lf 16980353229) (lf 16980353229)) (node (lf 3211535) (lf 8191345265104976052286) (lf 3211535) (lf 3211535))) (node (node (lf 122608365592719) (lf 94564442964012) (lf 122608365592719) (lf 122608365592719)) (node (lf 11953940561512800755716) (lf 1135033558256894048) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 131407277777063) (lf 1153006176531857422) (lf 131407277777063) (lf 131407277777063)) (lf 3342663)) (node (node (lf 1400875) (lf 9150512897748741242926) (lf 1400875) (lf 1400875)) (node (lf 100344827939107644646129676) (lf 1022424877619511318) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15906676909) (lf 1153011674895384602) (lf 15906676909) (lf 15906676909)) (lf 3391869))) (node (node (node (lf 13624254603) (lf 1117010364392734806) (lf 13624254603) (lf 13624254603)) (node (lf 62126769446953) (lf 1144031961552699456) (lf 62126769446953) (lf 62126769446953)) (node (lf 103367511432038939215151174) (lf 1130524465366270012) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 14020088513050675347516) (lf 1153035865627951152) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 729113) (lf 927828392173748254) (lf 729113) (lf 729113)) (node (lf 16980091067) (lf 1035941170838765646) (lf 16980091067) (lf 16980091067)) (node (lf 69825364451407) (lf 7231862344203410636812) (lf 69825364451407) (lf 69825364451407)) (node (lf 3227941) (lf 1153043563685855302) (lf 3227941) (lf 3227941))) (node (node (lf 794689) (lf 963864884297777196) (lf 794689) (lf 794689)) (node (lf 118211393151171) (lf 9298276032309361573990) (lf 118211393151171) (lf 118211393151171)) (node (lf 108807751456828358694338600) (lf 8117459183229922230286) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3178841)) (node (node (lf 26941055082509) (lf 9371981913024715604014) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535523139599) (lf 1022425977399590938) (lf 44535523139599) (lf 44535523139599)) (node (lf 17114718439) (lf 7969840201240773361690) (lf 17114718439) (lf 17114718439)) (lf 9060614149))) (node (node (node (lf 112161729912970) (lf 139646433230855) (lf 112161729912970) (lf 112161729912970)) (node (lf 1548453) (lf 1117018059967332416) (lf 1548453) (lf 1548453)) (node (lf 999917878962077846) (lf 1022439174357893188) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 14093884496544902398014) (lf 1153025970560024632) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 499739) (lf 1116979577060327454) (lf 499739) (lf 499739)) (node (lf 12819325087) (lf 1026938369496318038) (lf 12819325087) (lf 12819325087)) (node (lf 53332690051161) (lf 7969840193544191967244) (lf 53332690051161) (lf 53332690051161)) (node (lf 3178801) (lf 8560289170271767347292) (lf 3178801) (lf 3178801))) (node (node (lf 15369347237) (lf 9371981911925203976236) (lf 15369347237) (lf 15369347237)) (node (lf 7047094345) (lf 1022435872064864268) (lf 7047094345) (lf 7047094345)) (node (lf 909387) (lf 7969687076654419230742) (lf 909387) (lf 909387)) (lf 3514795)) (node (node (lf 130304007577741) (lf 918836585008037946) (lf 130304007577741) (lf 130304007577741)) (node (lf 131406606491847) (lf 1022424878559035428) (lf 131406606491847) (lf 131406606491847)) (node (lf 974965) (lf 1153035864151556122) (lf 974965) (lf 974965)) (lf 1134993976576671774))))) (node (node (node (node (node (lf 548871) (lf 94567060602924) (lf 548871) (lf 548871)) (node (lf 8707709976289488486564) (lf 9150512904345811009594) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8191291231262545068174) (lf 1130524463755657252) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 974947) (lf 1153042461221421082) (lf 974947) (lf 974947))) (node (node (lf 81605370723237347941498886) (lf 1144050653250650119) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12752191654) (lf 1144040757645852736) (lf 12752191654) (lf 12752191654)) (node (lf 12691900407449987498056) (lf 1022435875957178438) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 141304358756543) (lf 8560280143281303289912) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 761869) (lf 9150611968144450551838) (lf 761869) (lf 761869)) (node (lf 12819226783) (lf 1144031961552781398) (lf 12819226783) (lf 12819226783)) (node (lf 6510338129) (lf 8117423153333391573004) (lf 6510338129) (lf 6510338129)) (lf 3211577)) (node (node (lf 11745435815) (lf 7600896323561772761134) (lf 11745435815) (lf 11745435815)) (node (lf 15638012103) (lf 1044959917515800588) (lf 15638012103) (lf 15638012103)) (node (lf 109412288176133264657432618) (lf 7305658333195195957270) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3457383))) (node (node (node (lf 188423) (lf 113258757996608) (lf 188423) (lf 188423)) (node (lf 105015240155307) (lf 1144016568390123578) (lf 105015240155307) (lf 105015240155307)) (node (lf 114912858316945) (lf 1022424879364341808) (lf 114912858316945) (lf 114912858316945)) (node (lf 8121147479) (lf 8117360117232259432486) (lf 8121147479) (lf 8121147479))) (node (node (lf 3288473615) (lf 783713204097630238) (lf 3288473615) (lf 3288473615)) (node (lf 34638710399003) (lf 112157702963276) (lf 34638710399003) (lf 34638710399003)) (node (lf 1810525) (lf 140752723837016) (lf 1810525) (lf 1810525)) (node (lf 3514795) (lf 8191345264005464424508) (lf 3514795) (lf 3514795))) (node (node (lf 52228882915343) (lf 837764092986343468) (lf 52228882915343) (lf 52228882915343)) (node (lf 1597507) (lf 138546787516506) (lf 1597507) (lf 1597507)) (node (lf 130307766132901) (lf 6493929531958414721038) (lf 130307766132901) (lf 130307766132901)) (lf 3522881)) (node (node (lf 7046897705) (lf 1135002771931004974) (lf 7046897705) (lf 7046897705)) (node (lf 13758980235) (lf 1022438071222370318) (lf 13758980235) (lf 13758980235)) (node (lf 1941613) (lf 1153025968278323222) (lf 1941613) (lf 1941613)) (lf 3539313))) (node (node (node (lf 1646727) (lf 963883579015348302) (lf 1646727) (lf 1646727)) (node (lf 8781505959783715618958) (lf 1035941170838618176) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1728709) (lf 1044959920468590648) (lf 1728709) (lf 1728709)) (node (lf 1153058409375531192) (lf 1153024870511509552) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 10256524826167014998022) (lf 1134993975837982750) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 35738222026797) (lf 963883575995449422) (lf 35738222026797) (lf 35738222026797)) (node (lf 69825498701915) (lf 8191029985643268849676) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227927) (lf 8191291225207982391364) (lf 3227927) (lf 3227927))) (node (node (lf 999903581552427150) (lf 1144008871808335916) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 125907840344261) (lf 1135043453861691488) (lf 125907840344261) (lf 125907840344261)) (node (lf 1044962122311188646) (lf 7674638246268285353998) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3408207)) (node (node (lf 11611234467) (lf 95663954804782) (lf 11611234467) (lf 11611234467)) (node (lf 130306960662733) (lf 1130524462816133142) (lf 130306960662733) (lf 130306960662733)) (node (lf 1957999) (lf 7010555466210603302938) (lf 1957999) (lf 1957999)) (lf 3539325))) (node (node (node (lf 13624369291) (lf 9060614234) (lf 13624369291) (lf 13624369291)) (node (lf 797232803100295312) (lf 136347495645248) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 119311441748119) (lf 140754334220348) (lf 119311441748119) (lf 119311441748119)) (node (lf 141304224653501) (lf 8560280138883256778800) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 3959644179) (lf 963857189192777758) (lf 3959644179) (lf 3959644179)) (node (lf 35738356244527) (lf 9150611994532729618510) (lf 35738356244527) (lf 35738356244527)) (node (lf 69825364353055) (lf 6936768482219049484300) (lf 69825364353055) (lf 69825364353055)) (node (lf 3309863) (lf 1153040265822011472) (lf 3309863) (lf 3309863))) (node (node (lf 1017906985415508131) (lf 94565516918828) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 8486466154191170060422) (lf 1022401787203895308) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136904835899561) (lf 8117540248023215046670) (lf 136904835899561) (lf 136904835899561)) (lf 3359067)) (node (node (lf 90673421238057828838834188) (lf 963872580610555962) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100949364644900102929465414) (lf 1022438072027676698) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040714415) (lf 7674701303260138422298) (lf 16040714415) (lf 16040714415)) (lf 86865713807367)))) (node (node (node (node (lf 548883) (lf 95666572099630) (lf 548883) (lf 548883)) (node (lf 8707709976289488437388) (lf 9298122885732774887482) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8781650092016033906830) (lf 140754334023716) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 811059) (lf 8117360116132747804708) (lf 811059) (lf 811059))) (node (node (lf 96217938911371) (lf 7527046288075924013086) (lf 96217938911371) (lf 96217938911371)) (node (lf 12752044182) (lf 1135043453861691456) (lf 12752044182) (lf 12752044182)) (node (lf 12691900407449987383320) (lf 140752723689542) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 1153061709118423230) (lf 8560145037491505184828) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 2080595991) (lf 1144001175227334686) (lf 2080595991) (lf 2080595991)) (node (lf 1144019321196232862) (lf 1135024762163953750) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 6510288977) (lf 7969930265536739541004) (lf 6510288977) (lf 6510288977)) (lf 3326265)) (node (node (lf 15503581351) (lf 8412553062806469427246) (lf 15503581351) (lf 15503581351)) (node (lf 14564335817) (lf 1022401787338113038) (lf 14564335817) (lf 14564335817)) (node (lf 1941707) (lf 8191147084731138834454) (lf 1941707) (lf 1941707)) (lf 3359083))) (node (node (node (lf 1237127) (lf 6442975237) (lf 1237127) (lf 1237127)) (node (lf 131403519221927) (lf 963882476215304256) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912791167120) (lf 1022438073504071728) (lf 114912791167120) (lf 114912791167120)) (node (lf 2039929) (lf 1153025969352065062) (lf 2039929) (lf 2039929))) (node (node (lf 5435957261) (lf 837756399626174494) (lf 5435957261) (lf 5435957261)) (node (lf 94905178124558541550665754) (lf 1035940071327137868) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718605901) (lf 1044959922884509788) (lf 68725718605901) (lf 68725718605901)) (node (lf 3211529) (lf 1153049060572987452) (lf 3211529) (lf 3211529))) (node (node (lf 122606218076311) (lf 837764095133827116) (lf 122606218076311) (lf 122606218076311)) (node (lf 13624729795) (lf 1035953265466703968) (lf 13624729795) (lf 13624729795)) (node (lf 1044961022799544484) (lf 1153003977508569102) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3260741)) (node (node (lf 15637749927) (lf 918829987938271278) (lf 15637749927) (lf 15637749927)) (node (lf 44535388921869) (lf 1044959917650018318) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584194605) (lf 8560226081394077073430) (lf 7584194605) (lf 7584194605)) (lf 3408249))) (node (node (node (lf 109962438246534) (lf 1144027564110495822) (lf 109962438246534) (lf 109962438246534)) (node (lf 35737416622125) (lf 1144027563506122816) (lf 35737416622125) (lf 35737416622125)) (node (lf 1810629) (lf 1130507972691607612) (lf 1810629) (lf 1810629)) (node (lf 1007675) (lf 8560145030894435418160) (lf 1007675) (lf 1007675))) (node (node (lf 10256777031044682629126) (lf 918821191845249054) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 68723570860077) (lf 9371909873022863589454) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332690001951) (lf 6936669403027247153164) (lf 53332690001951) (lf 53332690001951)) (node (lf 3375389) (lf 8191345268403510935620) (lf 3375389) (lf 3375389))) (node (node (lf 6509813785) (lf 8486421102795223040044) (lf 6509813785) (lf 6509813785)) (node (lf 56630687899719) (lf 9298194966416557129828) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500755045) (lf 7305739393590442262542) (lf 66527500755045) (lf 66527500755045)) (lf 3178833)) (node (node (lf 12550791339) (lf 1035923578652721198) (lf 12550791339) (lf 12550791339)) (node (lf 8707854109071898132676) (lf 1022407285701640218) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7584210991) (lf 1153018271965249562) (lf 7584210991) (lf 7584210991)) (lf 3441023))) (node (node (node (lf 5167751181) (lf 126452897726560) (lf 5167751181) (lf 5167751181)) (node (lf 97318457376912) (lf 126450683084864) (lf 97318457376912) (lf 97318457376912)) (node (lf 122609976631495) (lf 1130524465500487742) (lf 122609976631495) (lf 122609976631495)) (node (lf 1153060609606910140) (lf 1153049059767681072) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 102815008776331) (lf 1035914782559649822) (lf 102815008776331) (lf 102815008776331)) (node (lf 69823350956079) (lf 1144027563506401358) (lf 69823350956079) (lf 69823350956079)) (node (lf 140202699514015) (lf 8191147079233580695564) (lf 140202699514015) (lf 140202699514015)) (node (lf 3506477) (lf 8560289163674697580624) (lf 3506477) (lf 3506477))) (node (node (lf 10773348921001831055364) (lf 1035922479141093420) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 4899528773) (lf 1022413881831981068) (lf 4899528773) (lf 4899528773)) (node (lf 9150634525732254580904) (lf 1153043559927758862) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3490139)) (node (node (lf 95119232770189) (lf 1035930175722225722) (lf 95119232770189) (lf 95119232770189)) (node (lf 122609573945543) (lf 1044959918455324698) (lf 122609573945543) (lf 122609573945543)) (node (lf 62129722695761) (lf 1153025968546758682) (lf 62129722695761) (lf 62129722695761)) (lf 86870479028254)))) (node (node (node (node (lf 1335435) (lf 102258876825607) (lf 1335435) (lf 1335435)) (node (lf 26941189316623) (lf 1144016568389943354) (lf 26941189316623) (lf 26941189316623)) (node (lf 62128917192783) (lf 1022438072832983078) (lf 62128917192783) (lf 62128917192783)) (node (lf 2056403) (lf 8117396144929766834212) (lf 2056403) (lf 2056403))) (node (node (lf 6420178585566483398790) (lf 774706004842872862) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1405189058732695576) (lf 927853679867445324) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 16711885001) (lf 1022439175163199568) (lf 16711885001) (lf 16711885001)) (node (lf 141304291885304) (lf 1153030368875036732) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 2080563215) (lf 7600842279266732589100) (lf 2080563215) (lf 2080563215)) (node (lf 35738356228145) (lf 126450683084890) (lf 35738356228145) (lf 35738356228145)) (node (lf 1876195) (lf 8117540246923703418892) (lf 1876195) (lf 1876195)) (lf 3473723)) (node (node (lf 3288670247) (lf 927837185984954414) (lf 3288670247) (lf 3288670247)) (node (lf 1663051) (lf 1022413881966198798) (lf 1663051) (lf 1663051)) (node (lf 1958091) (lf 1153022669743390742) (lf 1958091) (lf 1958091)) (lf 3539307))) (node (node (node (lf 335879) (lf 7516717061) (lf 335879) (lf 335879)) (node (lf 96218744414351) (lf 1035940071326974016) (lf 96218744414351) (lf 96218744414351)) (node (lf 1761491) (lf 140752723509296) (lf 1761491) (lf 1761491)) (node (lf 141303956185305) (lf 8117396151526836600880) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 9731956877) (lf 927828389891932190) (lf 9731956877) (lf 9731956877)) (node (lf 105016045559963) (lf 1144026463994642508) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510321741) (lf 140752723886174) (lf 6510321741) (lf 6510321741)) (node (lf 3326217) (lf 8191291221909447508030) (lf 3326217) (lf 3326217))) (node (node (lf 105014031999119) (lf 927836086473326636) (lf 105014031999119) (lf 105014031999119)) (node (lf 1613893) (lf 1144039658134208608) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798886) (lf 8117261024846317568014) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3211591)) (node (node (lf 12416589993) (lf 8412643134799017001006) (lf 12416589993) (lf 12416589993)) (node (lf 51132458639373) (lf 1022407285433204758) (lf 51132458639373) (lf 51132458639373)) (node (lf 7315497005) (lf 1153043560464629782) (lf 7315497005) (lf 7315497005)) (lf 3187075))) (node (node (node (lf 9597722763) (lf 117656804655190) (lf 9597722763) (lf 9597722763)) (node (lf 62125695672361) (lf 1035945568885194816) (lf 62125695672361) (lf 62125695672361)) (node (lf 52232775720983) (lf 1022435875286089788) (lf 52232775720983) (lf 52232775720983)) (node (lf 2072701) (lf 7969930285327948841008) (lf 2072701) (lf 2072701))) (node (node (lf 3825410071) (lf 927828390697353246) (lf 3825410071) (lf 3825410071)) (node (lf 8389140541) (lf 1135020364117262414) (lf 8389140541) (lf 8389140541)) (node (lf 52232909938767) (lf 8191048000041778364428) (lf 52232909938767) (lf 52232909938767)) (node (lf 3277089) (lf 1153035867104346182) (lf 3277089) (lf 3277089))) (node (node (lf 794649) (lf 9371864818334892130348) (lf 794649) (lf 794649)) (node (lf 98531217785703672605851654) (lf 9298276031209849946212) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129454227529) (lf 8191210130727875624974) (lf 62129454227529) (lf 62129454227529)) (lf 3342673)) (node (node (lf 6862972516324592599178) (lf 1144009971320225838) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8707854107422429315212) (lf 1130506870898262042) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523735119) (lf 1153022670011826202) (lf 8523735119) (lf 8523735119)) (lf 113258757996549))) (node (node (node (lf 112711552868493) (lf 136348502524000) (lf 112711552868493) (lf 112711552868493)) (node (lf 12685090981) (lf 139646433230912) (lf 12685090981) (lf 12685090981)) (node (lf 999917878962176198) (lf 1022431477776384068) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 69826975096895) (lf 7674701319752812838968) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 12483518602) (lf 1026907583170740254) (lf 12483518602) (lf 12483518602)) (node (lf 69823216705567) (lf 117655261102166) (lf 69823216705567) (lf 69823216705567)) (node (lf 139652943691934) (lf 1153022669072302092) (lf 139652943691934) (lf 139652943691934)) (node (lf 3457327) (lf 1153042465382170712) (lf 3457327) (lf 3457327))) (node (node (lf 15369281699) (lf 1144008871808598060) (lf 15369281699) (lf 15369281699)) (node (lf 5973286981) (lf 1022424876948422668) (lf 5973286981) (lf 5973286981)) (node (lf 893027) (lf 6936669408524805292054) (lf 893027) (lf 893027)) (lf 3408225)) (node (node (lf 130304007577765) (lf 1144016568389730362) (lf 130304007577765) (lf 130304007577765)) (node (lf 131405666967695) (lf 1022413883442593828) (lf 131405666967695) (lf 131405666967695)) (node (lf 13577312605488510795824) (lf 8117504225823265783834) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 1035914784774340638)))) (node (node (node (node (lf 303109) (lf 102261024309255) (lf 303109) (lf 303109)) (node (lf 34637770711055) (lf 1116994970223116346) (lf 34637770711055) (lf 34637770711055)) (node (lf 101553310987325458780586000) (lf 1022418282294476848) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8121131109) (lf 7674728330355460833316) (lf 8121131109) (lf 8121131109))) (node (node (lf 7600842271574514024582) (lf 783713200876404766) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1515689) (lf 963882476886474828) (lf 1515689) (lf 1515689)) (node (lf 104576584825608357357961242) (lf 1022438076188426328) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17249042680) (lf 1153035866433257532) (lf 17249042680) (lf 17249042680))) (node (node (lf 6375596047) (lf 8412499018511429255212) (lf 6375596047) (lf 6375596047)) (node (lf 4362575929) (lf 139646433230938) (lf 4362575929) (lf 4362575929)) (node (lf 57731139018789) (lf 1153042460281896972) (lf 57731139018789) (lf 57731139018789)) (lf 3375425)) (node (node (lf 3825541157) (lf 1026916379263500334) (lf 3825541157) (lf 3825541157)) (node (lf 6107521091) (lf 1022424877082640398) (lf 6107521091) (lf 6107521091)) (node (lf 2056395) (lf 7674701301061115166742) (lf 2056395) (lf 2056395)) (lf 3441009))) (node (node (node (lf 598041) (lf 112159246467148) (lf 598041) (lf 598041)) (node (lf 7010555477762724118670) (lf 963883575726948416) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14564352197) (lf 1022431476971077688) (lf 14564352197) (lf 14564352197)) (node (lf 140754200363224) (lf 7674692308155511570480) (lf 140754200363224) (lf 140754200363224))) (node (node (lf 14026940557) (lf 1026907583170478110) (lf 14026940557) (lf 14026940557)) (node (lf 9224227824150619963546) (lf 1035940071998275660) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16913244364) (lf 6493893502061884063756) (lf 16913244364) (lf 16913244364)) (node (lf 3244303) (lf 1153042463637340222) (lf 3244303) (lf 3244303))) (node (node (lf 855771350710796430) (lf 1026915279751872556) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 13758931139) (lf 1144040757645852768) (lf 13758931139) (lf 13758931139)) (node (lf 128108608413863) (lf 1153011674090078222) (lf 128108608413863) (lf 128108608413863)) (lf 3375437)) (node (node (lf 3154485291) (lf 963865983809404974) (lf 3154485291) (lf 3154485291)) (node (lf 121510062301387) (lf 1022425977131155478) (lf 121510062301387) (lf 121510062301387)) (node (lf 16980484301) (lf 8117315074638915878938) (lf 16980484301) (lf 16980484301)) (lf 3416479))) (node (node (node (lf 10403045515) (lf 1144031962157006934) (lf 10403045515) (lf 10403045515)) (node (lf 91880723694654925561987088) (lf 6443188288) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 103367511432038939215151126) (lf 1022439173821022268) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 14020088513050675216444) (lf 8117540266714912718896) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 5973155865) (lf 9371873817837565493278) (lf 5973155865) (lf 5973155865)) (node (lf 139100906021037) (lf 113257214640206) (lf 139100906021037) (lf 139100906021037)) (node (lf 52232909873183) (lf 8117306059743079727116) (lf 52232909873183) (lf 52232909873183)) (node (lf 3309861) (lf 1153049061244076102) (lf 3309861) (lf 3309861))) (node (node (lf 10625756967207314849808) (lf 963864884700430380) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 127007486173379) (lf 9372063008604333998182) (lf 127007486173379) (lf 127007486173379)) (node (lf 108807751488355205353373736) (lf 1153030365788028942) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3227993)) (node (node (lf 33538393350157) (lf 1135002771931398190) (lf 33538393350157) (lf 33538393350157)) (node (lf 52232238784583) (lf 1022431474957811738) (lf 52232238784583) (lf 52232238784583)) (node (lf 16040911055) (lf 8117414153830718210074) (lf 16040911055) (lf 16040911055)) (lf 774706006386376734))) (node (node (node (lf 112161729937549) (lf 139647037456480) (lf 112161729937549) (lf 112161729937549)) (node (lf 12617973924) (lf 1144039658134208576) (lf 12617973924) (lf 12617973924)) (node (lf 999917328870719638) (lf 1044959921273897028) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 14093884496544365527102) (lf 8117504242315940200504) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 761883) (lf 1134993975838244894) (lf 761883) (lf 761883)) (node (lf 17114325179) (lf 1035945568885276758) (lf 17114325179) (lf 17114325179)) (node (lf 53332690051153) (lf 8117414146134136815628) (lf 53332690051153) (lf 53332690051153)) (node (lf 3211569) (lf 1153043565162250332) (lf 3211569) (lf 3211569))) (node (node (lf 1026915284316102818) (lf 1135001672419770412) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 7047159881) (lf 1022438071088152588) (lf 7047159881) (lf 7047159881)) (node (lf 909355) (lf 8117261029244364079126) (lf 909355) (lf 909355)) (lf 3424613)) (node (node (lf 103915460010125) (lf 918836586081779770) (lf 103915460010125) (lf 103915460010125)) (node (lf 122609439662223) (lf 1022425978070679588) (lf 122609439662223) (lf 122609439662223)) (node (lf 958563) (lf 8117540254620284813338) (lf 958563) (lf 958563)) (lf 1144001175831429150))))) (node (node (node (node (node (lf 155659) (lf 95661806960645) (lf 155659) (lf 155659)) (node (lf 8707655931444491223180) (lf 963872580879171642) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8781587041621250719886) (lf 1022439172210409508) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 974931) (lf 8560289133987883630618) (lf 974931) (lf 974931))) (node (node (lf 81605370723245044590043142) (lf 1144052852877934716) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 12752191638) (lf 136347495825472) (lf 12752191638) (lf 12752191638)) (node (lf 12691792317210438467608) (lf 1022438074980466758) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 140203773386943) (lf 1153042463234687032) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 761917) (lf 9298185920734395400222) (lf 761917) (lf 761917)) (node (lf 17114325167) (lf 9150611998930776129622) (lf 17114325167) (lf 17114325167)) (node (lf 53332555800657) (lf 1153025967607234572) (lf 53332555800657) (lf 53332555800657)) (lf 3227961)) (node (node (lf 11745419427) (lf 7896044228741662457902) (lf 11745419427) (lf 11745419427)) (node (lf 14027399365) (lf 140752723214348) (lf 14027399365) (lf 14027399365)) (node (lf 1958125) (lf 1153012774138593302) (lf 1958125) (lf 1958125)) (lf 3506535))) (node (node (node (lf 319495) (lf 117656804573248) (lf 319495) (lf 319495)) (node (lf 97318524510351) (lf 9298276008120105762874) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912791199944) (lf 1022425978875985968) (lf 114912791199944) (lf 114912791199944)) (node (lf 8523800679) (lf 8117414160427787976742) (lf 8523800679) (lf 8523800679))) (node (node (lf 5435957263) (lf 9371729702649489375262) (lf 5435957263) (lf 5435957263)) (node (lf 34638576115755) (lf 1135019264605634636) (lf 34638576115755) (lf 34638576115755)) (node (lf 53332555817037) (lf 140754334449752) (lf 53332555817037) (lf 53332555817037)) (node (lf 3547567) (lf 8560280145480326545468) (lf 3547567) (lf 3547567))) (node (node (lf 52231030431771) (lf 7527109346167288709164) (lf 52231030431771) (lf 52231030431771)) (node (lf 4765294659) (lf 139646433362010) (lf 4765294659) (lf 4765294659)) (node (lf 128108474179749) (lf 7010438366023221690382) (lf 128108474179749) (lf 128108474179749)) (lf 3547567)) (node (node (lf 11342766245) (lf 1144009971319963694) (lf 11342766245) (lf 11342766245)) (node (lf 13893198019) (lf 1130524462279262222) (lf 13893198019) (lf 13893198019)) (node (lf 7584194661) (lf 7674737329858134196246) (lf 7584194661) (lf 7584194661)) (lf 3359091))) (node (node (node (lf 1384593) (lf 113258758144078) (lf 1384593) (lf 1384593)) (node (lf 8781505959233624260750) (lf 113257214492736) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14832836805) (lf 140752723574840) (lf 14832836805) (lf 14832836805)) (node (lf 1024123) (lf 7674701315354766327856) (lf 1024123) (lf 1024123))) (node (node (lf 84023517438318590189256710) (lf 1144001175226941470) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4362575931) (lf 963883576398102606) (lf 4362575931) (lf 4362575931)) (node (lf 53332690034719) (lf 1153003977374351372) (lf 53332690034719) (lf 53332690034719)) (node (lf 3277079) (lf 8560226106682844512324) (lf 3277079) (lf 3277079))) (node (node (lf 253977) (lf 7600977387255553949740) (lf 253977) (lf 253977)) (node (lf 15369609413) (lf 1144050653250650208) (lf 15369609413) (lf 15369609413)) (node (lf 1071983720075411622) (lf 8117360104038119899150) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3440975)) (node (node (lf 12550774955) (lf 1026916379263713326) (lf 12550774955) (lf 12550774955)) (node (lf 121510062301325) (lf 1022439171270885398) (lf 121510062301325) (lf 121510062301325)) (node (lf 7584211047) (lf 8117360110635189665818) (lf 7584211047) (lf 7584211047)) (lf 3359103))) (node (node (node (lf 7453250302387237781643) (lf 136347495645191) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318457409704) (lf 138546787336256) (lf 97318457409704) (lf 97318457409704)) (node (lf 122610110881991) (lf 1022424880303865918) (lf 122610110881991) (lf 122610110881991)) (node (lf 141304224522429) (lf 1153042462697816112) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 3959644171) (lf 9371909846634584522782) (lf 3959644171) (lf 3959644171)) (node (lf 35738356244511) (lf 9298194954321929224270) (lf 35738356244511) (lf 35738356244511)) (node (lf 140202699579599) (lf 7010555458514021908492) (lf 140202699579599) (lf 140202699579599)) (node (lf 3375405) (lf 8191345275000580702288) (lf 3375405) (lf 3375405))) (node (node (lf 1351717) (lf 1135001672419590188) (lf 1351717) (lf 1351717)) (node (lf 8486466157489772093574) (lf 1022407284762116108) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1117020816129425608) (lf 8191327224318187470862) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3391835)) (node (node (lf 97318390292645) (lf 102260621705274) (lf 97318390292645) (lf 97318390292645)) (node (lf 100949364644900102929465358) (lf 1130524463084568602) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1144045712428351662) (lf 7969849208440028119066) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 86870478815262)))) (node (node (node (node (lf 77978150488493595035746308) (lf 95666572230702) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1433647) (lf 102261024571450) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 1022413883576811558) (lf 1712209) (lf 1712209)) (node (lf 679987) (lf 8191147092427720228900) (lf 679987) (lf 679987))) (node (node (lf 113810124955787) (lf 7895981169550786134046) (lf 113810124955787) (lf 113810124955787)) (node (lf 1515577) (lf 1144050653250650176) (lf 1515577) (lf 1515577)) (node (lf 14564384969) (lf 1022435876628267088) (lf 14564384969) (lf 14564384969)) (node (lf 1148555359906676926) (lf 1153025970828460092) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 2080595983) (lf 6862972516317008347180) (lf 2080595983) (lf 2080595983)) (node (lf 35738356260921) (lf 1144031961552912470) (lf 35738356260921) (lf 35738356260921)) (node (lf 12986944728738600517712) (lf 8117504218126684389388) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3359035)) (node (node (lf 8486285992611741450374) (lf 837765195719196718) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638077641) (lf 1130488178395004942) (lf 15638077641) (lf 15638077641)) (node (lf 1941675) (lf 1153018271696814102) (lf 1941675) (lf 1941675)) (lf 3391851))) (node (node (node (lf 1368199) (lf 6442975239) (lf 1368199) (lf 1368199)) (node (lf 105015240155279) (lf 112156226453568) (lf 105015240155279) (lf 105015240155279)) (node (lf 114912656949392) (lf 1130524464560963632) (lf 114912656949392) (lf 114912656949392)) (node (lf 66527500640313) (lf 8191291208715307974694) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 401425) (lf 9297996769550045495326) (lf 401425) (lf 401425)) (node (lf 94905178124558541550600218) (lf 112157703012428) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6241869901) (lf 140752723869788) (lf 6241869901) (lf 6241869901)) (node (lf 3227913) (lf 8191246185913173721150) (lf 3227913) (lf 3227913))) (node (node (lf 105014032031887) (lf 837764096207568940) (lf 105014032031887) (lf 105014032031887)) (node (lf 14161600707) (lf 125351842578528) (lf 14161600707) (lf 14161600707)) (node (lf 1062975421309026468) (lf 6493947546356924235790) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3293509)) (node (node (lf 11879653541) (lf 8412634127599762243630) (lf 11879653541) (lf 11879653541)) (node (lf 51132727140421) (lf 140752723230734) (lf 51132727140421) (lf 51132727140421)) (node (lf 8389501029) (lf 8191345243114743496726) (lf 8389501029) (lf 8389501029)) (lf 3424633))) (node (node (node (lf 1138699) (lf 117656804606038) (lf 1138699) (lf 1138699)) (node (lf 26941189365777) (lf 117653784674368) (lf 26941189365777) (lf 26941189365777)) (node (lf 120960776290500) (lf 1022424880169648188) (lf 120960776290500) (lf 120960776290500)) (node (lf 2072827) (lf 1153025970023153712) (lf 2072827) (lf 2072827))) (node (node (lf 14429708439) (lf 918821192918990878) (lf 14429708439) (lf 14429708439)) (node (lf 8389107771) (lf 113256140849230) (lf 8389107771) (lf 8389107771)) (node (lf 69825498701903) (lf 7674539165976971395084) (lf 69825498701903) (lf 69825498701903)) (node (lf 3178785) (lf 1153042464039993412) (lf 3178785) (lf 3178785))) (node (node (lf 4362330129) (lf 918828889500385324) (lf 4362330129) (lf 4362330129)) (node (lf 47834057990211) (lf 9371981942711529554020) (lf 47834057990211) (lf 47834057990211)) (node (lf 66528037642343) (lf 1153022669206519822) (lf 66528037642343) (lf 66528037642343)) (lf 3211601)) (node (node (lf 11745452171) (lf 95665028595758) (lf 11745452171) (lf 11745452171)) (node (lf 8117504253868195217548) (lf 1022413882771505178) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8523735143) (lf 6936804518712649908250) (lf 8523735143) (lf 8523735143)) (lf 3473791))) (node (node (node (lf 81000834017446539126980612) (lf 9060614240) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318323159184) (lf 7516979264) (lf 97318323159184) (lf 97318323159184)) (node (lf 122609976631447) (lf 1044959920871243838) (lf 122609976631447) (lf 122609976631447)) (node (lf 1153060609606779068) (lf 7674692312553558081592) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 102265185853578) (lf 86868935524382) (lf 102265185853578) (lf 102265185853578)) (node (lf 69823350956063) (lf 117654187360342) (lf 69823350956063) (lf 69823350956063)) (node (lf 139652943757518) (lf 1153018271025725452) (lf 139652943757518) (lf 139652943757518)) (node (lf 3522861) (lf 1153043564356943952) (lf 3522861) (lf 3522861))) (node (node (lf 10773348923201055662084) (lf 94565516967980) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 5973286983) (lf 1022418279878557708) (lf 5973286983) (lf 5973286983)) (node (lf 1117020816129196200) (lf 1153049057485979662) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3539291)) (node (node (lf 103915460059277) (lf 102262098100282) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912858267791) (lf 140752723329050) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129454063665) (lf 8117450182627737239578) (lf 62129454063665) (lf 62129454063665)) (lf 86867861291013)))) (node (node (node (node (lf 1597579) (lf 102263641604154) (lf 1597579) (lf 1597579)) (node (lf 34637904994319) (lf 1026922976333529146) (lf 34637904994319) (lf 34637904994319)) (node (lf 62128917192781) (lf 1130524463889874982) (lf 62128917192781) (lf 62128917192781)) (node (lf 1859795) (lf 8117414159328276348964) (lf 1859795) (lf 1859795))) (node (node (lf 7600770206283894702214) (lf 9297933719155262193694) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1405189058262794264) (lf 8412643151291691417676) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 136354006221000) (lf 1044959922079203408) (lf 136354006221000) (lf 136354006221000)) (node (lf 141304291885304) (lf 7969930291925018607676) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 4228112407) (lf 7895990184446622285868) (lf 4228112407) (lf 4228112407)) (node (lf 4362592313) (lf 7516979290) (lf 4362592313) (lf 4362592313)) (node (lf 1892579) (lf 1153040261258608652) (lf 1892579) (lf 1892579)) (lf 3506491)) (node (node (lf 3825541159) (lf 963865983540789294) (lf 3825541159) (lf 3825541159)) (node (lf 5302231115) (lf 1022418280012775438) (lf 5302231115) (lf 5302231115)) (node (lf 1958059) (lf 8117414151631694954518) (lf 1958059) (lf 1958059)) (lf 3285391))) (node (node (node (lf 598023) (lf 7516717063) (lf 598023) (lf 598023)) (node (lf 105015105904783) (lf 112157702848576) (lf 105015105904783) (lf 105015105904783)) (node (lf 1728707) (lf 140754334122032) (lf 1728707) (lf 1728707)) (node (lf 141303956185273) (lf 8191183127821809025072) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 11879456911) (lf 963857187447767070) (lf 11879456911) (lf 11879456911)) (node (lf 103916399583387) (lf 8486529206778466173004) (lf 103916399583387) (lf 103916399583387)) (node (lf 8389402717) (lf 140754334498910) (lf 8389402717) (lf 8389402717)) (node (lf 3195149) (lf 8560226103384309628990) (lf 3195149) (lf 3195149))) (node (node (lf 122606218043535) (lf 963864884029161516) (lf 122606218043535) (lf 122606218043535)) (node (lf 11953832472922519257092) (lf 126451354222688) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 108203214782563297027211302) (lf 8191048001141289992206) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3260743)) (node (node (lf 15637815465) (lf 8486430111093989425198) (lf 15637815465) (lf 15637815465)) (node (lf 100344827939109294114947140) (lf 1022408384944848918) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16980484325) (lf 1153049058022850582) (lf 16980484325) (lf 16980484325)) (lf 3219847))) (node (node (node (lf 10403029131) (lf 1026938371845161046) (lf 10403029131) (lf 10403029131)) (node (lf 62126769446957) (lf 117655261069376) (lf 62126769446957) (lf 62126769446957)) (node (lf 48934106488855) (lf 990895278759051324) (lf 48934106488855) (lf 48934106488855)) (node (lf 68727329366109) (lf 8117504237917893689392) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 5972893719) (lf 927828391100006430) (lf 5972893719) (lf 5972893719)) (node (lf 8389107757) (lf 1144027563506221134) (lf 8389107757) (lf 8389107757)) (node (lf 69825364451415) (lf 8559982881516640485388) (lf 69825364451415) (lf 69825364451415)) (node (lf 3178789) (lf 8191327255104513048646) (lf 3178789) (lf 3178789))) (node (node (lf 532497) (lf 927836087681400876) (lf 532497) (lf 532497)) (node (lf 98531217821732469624815622) (lf 9372063007504822370404) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129454227497) (lf 1153025967741452302) (lf 62129454227497) (lf 62129454227497)) (lf 3424599)) (node (node (lf 1417261) (lf 8486529190285791756334) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898083468) (lf 1130507970409906202) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523735087) (lf 7010609509406131847194) (lf 8523735087) (lf 8523735087)) (lf 125353386082309))) (node (node (node (lf 94567664820362) (lf 138547525812320) (lf 94567664820362) (lf 94567664820362)) (node (lf 1548473) (lf 1035953265466703936) (lf 1548473) (lf 1548473)) (node (lf 999917878962176150) (lf 1022435875822960708) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 14093884496544902529118) (lf 8117423177522647384120) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 102265185853578) (lf 1035914782559698974) (lf 102265185853578) (lf 102265185853578)) (node (lf 69823216607263) (lf 1135024762163773526) (lf 69823216607263) (lf 69823216607263)) (node (lf 1144036915261587614) (lf 7010609501709550452748) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3506479) (lf 1153043564893814872) (lf 3506479) (lf 3506479))) (node (node (lf 11611218085) (lf 1026915280557473836) (lf 11611218085) (lf 11611218085)) (node (lf 7047028805) (lf 1022425976460066828) (lf 7047028805) (lf 7047028805)) (node (lf 893003) (lf 7010456384819777716246) (lf 893003) (lf 893003)) (lf 3473761)) (node (node (lf 103915728511117) (lf 7600977394952135344186) (lf 103915728511117) (lf 103915728511117)) (node (lf 113813078204559) (lf 1022418281489170468) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577312605488242360368) (lf 8191291202118238208026) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 86870479208478)))) (node (node (node (node (lf 565253) (lf 102263641866298) (lf 565253) (lf 565253)) (node (lf 91277957943850287122169894) (lf 1135009369001033786) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 101553901350691461298454544) (lf 1022420481317765168) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8389566565) (lf 7969876235535350530084) (lf 8389566565) (lf 8389566565))) (node (node (lf 1187857) (lf 783713202621235230) (lf 1187857) (lf 1187857)) (node (lf 2039993) (lf 112156629221452) (lf 2039993) (lf 2039993)) (node (lf 104576584825608357357895706) (lf 1130524467245318232) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3162371) (lf 8117540273311982485564) (lf 3162371) (lf 3162371))) (node (node (lf 6375858207) (lf 9150368781461153497132) (lf 6375858207) (lf 6375858207)) (node (lf 4362575921) (lf 1117018059967332442) (lf 4362575921) (lf 4362575921)) (node (lf 107598678076773038304280644) (lf 1153043559793541132) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3408193)) (node (node (lf 7046766629) (lf 1035923578652459054) (lf 7046766629) (lf 7046766629)) (node (lf 6107521035) (lf 1022425976594284558) (lf 6107521035) (lf 6107521035)) (node (lf 2056363) (lf 7969849206241004863510) (lf 2056363) (lf 2056363)) (lf 3457393))) (node (node (node (lf 79791760605869320014184452) (lf 1026932874287022156) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 8781505959783715651750) (lf 113255738097728) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1777875) (lf 1022435875017654328) (lf 1777875) (lf 1777875)) (node (lf 140754200363192) (lf 8117414165925346115632) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 14027202705) (lf 1035914782559436830) (lf 14027202705) (lf 14027202705)) (node (lf 1126003273486385306) (lf 9150621000632472748108) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1826911) (lf 1152999579327774732) (lf 1826911) (lf 1826911)) (node (lf 3293455) (lf 1153043563148984382) (lf 3293455) (lf 3293455))) (node (node (lf 999886538786652302) (lf 94565516705836) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 125907840311491) (lf 136347495825504) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407143297191) (lf 8117315068041846112270) (lf 131407143297191) (lf 131407143297191)) (lf 3391821)) (node (node (lf 3959791659) (lf 963865984212058158) (lf 3959791659) (lf 3959791659)) (node (lf 114912724082829) (lf 1022431474689376278) (lf 114912724082829) (lf 114912724082829)) (node (lf 16980484269) (lf 1153012774407028762) (lf 16980484269) (lf 16980484269)) (lf 3441021))) (node (node (node (lf 11476787339) (lf 6443188229) (lf 11476787339) (lf 11476787339)) (node (lf 91882494649641645491159056) (lf 125351037190208) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 103367511432038389123694614) (lf 1130525564877914172) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 14020088513050138345532) (lf 8191327243009885143088) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1269787) (lf 963857187716382750) (lf 1269787) (lf 1269787)) (node (lf 16980091053) (lf 1117005965339394126) (lf 16980091053) (lf 16980091053)) (node (lf 69825364451359) (lf 8191093036038052151308) (lf 69825364451359) (lf 69825364451359)) (node (lf 3162407) (lf 8117540284307098763344) (lf 3162407) (lf 3162407))) (node (node (lf 2617548835) (lf 963864885774172204) (lf 2617548835) (lf 2617548835)) (node (lf 127008023109831) (lf 1135043453861691504) (lf 127008023109831) (lf 127008023109831)) (node (lf 136904835916005) (lf 7969930266636251168782) (lf 136904835916005) (lf 136904835916005)) (lf 3277145)) (node (node (lf 33538124849165) (lf 1144009971320356910) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535523106831) (lf 1130517866014703642) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040911023) (lf 8191201130125690634266) (lf 16040911023) (lf 16040911023)) (lf 783713205641134110))) (node (node (node (lf 1171471) (lf 1035953267681312868) (lf 1171471) (lf 1171471)) (node (lf 12819308711) (lf 126451354222656) (lf 12819308711) (lf 12819308711)) (node (lf 1777753) (lf 140752723673156) (lf 1777753) (lf 1777753)) (node (lf 115457101795695841518534718) (lf 1153035866164822072) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 4093861901) (lf 1144001175227203614) (lf 4093861901) (lf 4093861901)) (node (lf 105015911243935) (lf 117655261151318) (lf 105015911243935) (lf 105015911243935)) (node (lf 6510338141) (lf 8191201122429109239820) (lf 6510338141) (lf 6510338141)) (node (lf 3244337) (lf 1153049062720471132) (lf 3244337) (lf 3244337))) (node (node (lf 1368103) (lf 1144008871808729132) (lf 1368103) (lf 1368103)) (node (lf 13490512069) (lf 1130524462145044492) (lf 13490512069) (lf 13490512069)) (node (lf 811083) (lf 8191048005539336503318) (lf 811083) (lf 811083)) (lf 3457381)) (node (node (lf 130303739076749) (lf 927843784262795322) (lf 130303739076749) (lf 130303739076749)) (node (lf 131405532684431) (lf 1022431475628900388) (lf 131405532684431) (lf 131405532684431)) (node (lf 958547) (lf 1153040262198132762) (lf 958547) (lf 958547)) (lf 783720902222528556))))))
set_option maxRecDepth 524288 in
private def p30600 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d963b287c90ee6143a3c1c7830f621d1a3bfc7a10efd416e3288653045e0c3282cc5cf0a65107e20f815d0ea61e5c36a46af8f561abc01f5027883e409c01f5057913a0bcc4545031807e40c40b450558efa1ec43df50538452063a828c46708d60512827c75b0d871ed4361504d8f0a1daa825c3750919412638087710d7d2b3682484c1098613145665049a0922b8c26a8b04a093135c26d8ac6a08f2b3c2708aeea08b2be42648ad6958b132c2678ac4a08729d452e84d714a1410612f82990e0e1bfa81fc4ff196140f65a4903b9636135c581503986ca10323d4c02d005e0a32308c7b10f5218423aec7ab0eb91ae63da86b88d6f1edc35b503782720a2281ac0cf051140ce016802f05112bc62628af0a0631b64356502f817a081a816c48d0d6300fc358875ea04f409c357502b86f2036c286848d084240a63ae90278f561d42812c65305c1408e35e86db8f561b6a810c0b900993c1e78383228edb18a426b8433093a1db43bd87170fa20abc2be867e9edf175c3148f6ea03f07dc1705015855e4054251501d81a20a3280dc19b02d140661978329089d405e2d982d30cbd3ec632885e31f61405638c87270edd404e32885db0d151d5e3d887568e971dec3a54f0d8b92135c3148f0ca02302fc0264f3b8c9a03a42578f3aa01f1c9c38c47858f421e12806c24d04451f1e3e3870f0cf3192433c86090555402e79887b8a01317cc124823e9fff162c2c383090d1d3ce632682e701d63ffc15685831e71401e21984c10935401632680eb098e127a801c0bf085e4006025826e9fff0b9c7854ffd8f7a1dd27b9c5131ee53fee31385cf0ced3fe60c682409fef02dc04b4ff586a214ca7ccc7791f313fce2a585f29fe30e841e64fef871601327f6c6b1007d3fae36987078f561c1a3b0c7610e171dc43854fe9886611727f3c53d0ad93f962e48fd09fc71aa433b4fe18b9219da3c8c7910b091a8e35187ba9edb104c2fa46a98962192c3e387cb0d521a8c3dc87671eda15dc32f4fdf8d521ee432d4fdd839a168a7edcfa30b453f6604984089faf0d1c1e64fd18c961de47e88f989f773eec3ab4fd5838e0ae27e9c6530602178c3474fd18eca19dc35485fb0f7219627e7c7c90ec93e66325849f093a15ec7cc467d8c9219f27e6c35f1e053f2e2ea867c8ef3191c3e387cb0d521a8c3dc87671f951a9635287789e2f194c78b4fcb893e12742bb85ff0cb13f260e980ed1f8f0bec1604fc5897a3bf215cc65305713f0e32982fb05753c3e1768f0e9f8310dc00c426b8ca60c0c347426784d6011c1334fbf8ca60bf43474fbd819e0a327ddc7b10f993ee61d483a700313ede37c8fb58c92189c2e786788a6f144c29b4fb38a2e17741af85469f130e847c44fb186021a2a7d7c3070d153eb628b851b031d3c3678686768f1b1aa43c685849f571a943b64fa989b619247d386590f721aa43b287c71e513e9e26d839b0baa19242fd85ff0cee10ac24d4fa58f7a1d9a7d1c3a507460062215c42b0ecd3e8630c8f9f80ca0cc400c4f9d845209b27cdcf790f993e6630386769f2f146428d80188583194c1604f958c52138433b47418f421d027c9c5f31f231eec3de879a9f1f3c143cc4f8d886a11e27c5c5ad1eea17cc378c6f10f921e627c4c5c11ea93e1e2e48f858c9219e27c1c2570be93e0628a85b70a553dfe04981cd05fe090a7bec1cd04853dee06782868df33d9c3e346a78d4e1be27bcc7b10f053dde0e0821e9eeb06f4128821e8f1f1e3c2c24f7386a214da7b8c5850ed61e843c842b985f60ae27b7c64b03820bcc0748f2d9e5a19fa7b6c64b0962126c2ff865c842315e42c185f504220f9a33bc6490ced1cf624d83b90eca1f2439e4f6b8382094c10f4f698eca3d9e3e487b88deb1e8437a4f658dea1e843e74f63862a0a4a7b0c299007e1c24358c7970d613d7e19483628a7700bc29d822d031d3d760fb80769eb7118430c4f5982c205f2196c031065a0e841b04f5782c607527aac653038e168a7a9c3911e9d3d462ee83a10b453d3e01781ab009911b623686189e9b0e047a5c3ed08593d26018838500993d1e0fb826e9e8b145c7a1c6510c313d060fe80769e7f01dc03c85c104091b663db86d88e671ed43994f3d8c8e1c3c38b86a90d4a1ee43b6849d093e17fc2bb86609e770ac479cc60f09413cde0e3820b040a0afc02b8f35817601e23d3c64f0b6e19b2389c38f009915d62ba86610f721aa438787a70556160430845758aea15e430882ab0f521ec43894f338bca1032798c7c90e1d3cbe792850e88571a8c3e54427884e01242154f2d9e3a0aba795c15b14fd14a628a85289e5319242ea839b0cee181c24d47258d4e1c92793c0eb05653c967828772867f0cfc00c4f2382f63c8628a83470a5d3c7e32982b89e33199c34c47118c923c6435487b91e2a1c4435187cb0cf619f42fd85730cb53c5615686011e293c763e58f1b8f7a1c4278cc6490e1e1f1c15686090cf53c5e0e682b89e2b0abc2bc865a9e270e2c2b74f118c921d943b386a90d461ee43e586590ae619da787c6490cf61f2c3518767073216d4787860b09353c3e32485d7037a19e4786c5850f961e3e3de878e9e17192c07582ae9e1309342eb82ed064619e4783c71d1e0b1f243e34f038a2e177c0c685468ad313241cb835107c9159e2b3804b0ad1) (ReplayFast.packedGroup 6 0xbd433e867b0afa1824159511f85ee175c33e47ab8bc61eaa88ec29f0c81446e14f827ca233070c12151178386168a883c5b1220d25de2d785b312ed0fa61cd85d907d13eee7dd8fe8a22b196437c867aa1bb177486e51138b622aba888c0550031443e2d98658a21b03a43b6510b8b660b5c0f0510982f614aa883c5b3129d44160e982bca20715242a1510182f614ba6cfc10d0222367a87fc6af0d7943f62d082089f431a0c7d08f54a1f70cf422750f9856a03ca87bc17b21eb16ec29750f385b619c2878c2c521df06fc15750ed8bca168a875c6210c36435a874c5af0c3e196204ec05f0139439e0e38f1ea1cb0744871c1d31f81438602c8076a1bf12bc24f50dd86be100a86dc55f211d43662ed8688a1af3c4424d85770af6196437c8676a1ab3c1424d857b0ced434e3bf851ea1a315241a58540a19f3eac24e50cd8df2196a865c0b9048543261948360a18f196c80582aca18b0cd4861c435089d43060868da4a17f3e9424d50bd866e1c6c01f50bb8b6e19aa1a2c5b9068a14a285cc1cd048d42de147827ca16b16dc29450b380ba0252858c4950c811eb635187aca15f06e42b550ad8c3a153431950ab837215ba854c7c30cc1429e252849aa14b116c851c7570ed11c0638086aca13b427424f50a180ba027212fc6ad0e02097a84fc17b04f93a267448f00a13b3da4330509b8d861a827ebc5b91fad42662de866aa12f01747fb509580ba025a3cac4a707321e52849c5e30d11424625985b10cb1423e2dc83470a5142367b4865c8ad310442b4508ba0160aba844c0b90135421e2de866ca0f316f425d866aa0b3119c24b5053886612b41cc849aa073045c696502b836e15aa80ec39b0935406e2d78660a02f07041595015836e15ba803c5e10d111d1e3a38ff58eae116a7d7c0b7013510162ca84049d133a243178ef69f170ca41b2469f8d3e1a827bac13301e13d9e32690149e1b192478642118bb2084239ec64b0e793cde3298f368aeb191c2ba497d805625f27b1c01120713cee1cc8f3a9e8f1ea480e476d8c9a1db2794c2511f153c563238f149e1319247844f27816240aa3dec62b1fe91ede0d08f628f6b136c79447b18c9a3c9a2b4c5d10ad11ebe28990788f5719447d747a18a2641623cfc02f20a51e5e3248f668f2b192c8034793803a406a3c8c647202d1dee2e68f748ea702ec7a342af8c9a0aba28fc5110a3d14ce289853282d700740b5416d803a05b20b4c01d02d10cde00f83368673007c19c406f803601ba064c0250191031e01280c6819b009406640cb804a032a062c025018902060118080810b008c04240838046020a043c023010d060e01381828303009c0c0433b803e0cea0b7c01d02dd0d56014835486af00a41ab435380520d4a33dc6490cf514d628985348dd31ef4374473f8f7a1cfa396c7970e591b8e3cb86e28e6f1e5c3a947278f2e1cda007c7ab001d1b863d586e08d8b1eac36246ef8e4e1bba3a1c77b0e851e2e3d087908efb1e843cf47718f621eba398c7b10ef91c6e38d87308ec71c6c3b147558e361d5239dc71b0e751cae3b8878a8e031dc438046e58ee21b9236ec7710db91b7e3db872a8d3f1ed434f46b58f6a1b7a2c2c7950b091ace3c98584807f1ad401f46ad8d6600fa355c6ad007d1a86355803e801f1a840074f2d85e6175c32480e903823cb238cc7190e4e1f4c33f508589be0bd407582ad0c1e192415785830c1215f433f87678f961ef43b384a29f9719247e542ab8c9a0aaa159c64d05650ab632682ac8563193415846598c8e1962330c6470cc1197e323865e8cff192433f449f8c96127a251c64b0945126e325849a893b192c24e44a18c961282290c5110a41148e28885229fef00ac7fb453b835214ea7aec0bb1eb93d7e0188f5e9eff17947bf4f958baa3e527acc1a71eb1063e017818e86cb00c41b2436980620da21b1c03106c50d86018836086cf00c41b3468d8ca21a32345c6510d151a2632886888d1f1944347466f8c9e19ba0b2c51b02c90cce28c8332813300ac04c409d805602722a3c5170a8d034601680d0813700ac04d40958056025204bc02b012d14ae28a852a8a5b145429645458a2e15122a1c5170a85150628b85408577194c15d42bd8ca60af215fc653057d14be28a852e8ce3193c338466d8c9e19b2335c64f0cd541de01590769f5b00bc7d6508383ba0764670469f8d3e003a4bec09500be018603085a2924325f449089a504a2250a490c25304ae24824beca8913ba09344be508186ca14641978618887310e400c507f9d3a1434751507d8b3616640338f96a06f40dc142507b9ce60c847224e939d2614c471350798b9e14d283bc0b907d6018404b5075805600bc1204fbd85f63ef2839c03108f541c61908e889c5b355c10a8e2ca0df373407c8ceea0db124432049d98bae173c4ec5039802e0ea481c506b8752023c033506988821862757cd551d6a0f7c7575067802203c2832d065118a052c53950658292056c47e470f8c8e1c3a7fec1c105e641923ddcffd0f7541962eb87c78c8e1f1a831c61f0b5e196e323865a8dd71e84375506186a2322232ec6470cb9417e0f485a29ecf10cc26b849c8f8f196c7b387c68e931e843a44fdf89ae19da387cfdf0e1d3ede3238fb70cb5118e23186188f9309343e4505d832630623e4c1bd043d)) (q (ReplayFast.packedGroup 6 0x3f9e2f084ed0d1d281e2e486211f09221626b84c51411219e50384cb141d20ee1c28fe6806700940198d2c90231ac424340378d5a1c2c3db40358b0e163c1214033805235745d88baf242200dc01a8033004e35040148d5d005a2ec414090811a9e14f46b7862f092e35a201bc0350066009c6a080291aba00b45d882831aae42040c6901310222214176883a806b00cc0138d41005235745d88baf24224852019c0271a8200a46ae8383241a009c6a09213005235741c28d6f070635a40198037006a2ec45d7862f052e186438684430ec6219c6b584ab09193f9e0d68fe68e5b1cb43af5215805a0a0431f853d2101484e1408d4ea42311c430c520f8da60572906c2810c81482e05d80768a8b06a40db8544a413074478f52078a5e06cc29449a9882e10544d44e198b82082a67fccff1c32076c7205205826613d2901c51723fd480616d866ca3ff10d430c51f98c5210cc8fc51fd89463eac3e88f94a3f7433433b51f98952435a3dec5130f7947de32c8f69203947d62f084ed04d51eb632c87ad0c6147ce17e82c0a3e347a421351ef8a6618c41a5847f08e947b62f0868e9fbf18a47ef51eb8aa618c28f4c5bd23cf12ec33851e5886a45727a8c5171ea1478e80787d31f0947862a586fd8b8e476235bc6b70df9477e31991dd8ee21e728edc25703c147662d682570be5475e3c686e6a3ab157c32151d3895240748e8cfab0f86197a8e7cf6909394736184868ea3970ba48bbc1bf0555438e31a908ea16f152412485f29e4b152484749c7a372438c15f490f8b52243c831861f05aa1964258899893571f3c3e6877f13131dc4290863302ce42da487c90f13120b5416789809313243c2d4865f0cb612c425c85fb0b5217244d58989138e266484782e91e4a15247c28257133b260c3e7490f921e16a44ce82c321a6197a880c3470b7209ec297499d921e2674869c4b113893c961a385b9220224624cec5a90cbe196416a82d70bf624442d485c9038e3c7c1718f850f9e1df479285490be609244ce909182f616ec1024f259e4a05ec4ce4f25a36e2672487c5a9121e12dc32f865905aa186c4d149afa2ee1f323d9d0d30f651e9637787a4931b08341048171039200624c3c4b7059e197a4c1c77d0be5243e48786550ce6247634c911c921f243c248847f0b5224744c38983135e263479249bd853e0a1a4c6c61f059e0b8c4c690db068e423c2dc852f0c7615940ba89b5831e0a124d7c5a91369260e4c182e91325261e2d484b32122197c2fd89870b9226ba48ec90f05c616a448e89bd0966197c1618f1f05aa0b5c0e38910937b26f4792c4b70cbd26f617182c31e3e0b5c0e38912935f472c7928676923b124423f85a90b9212dc32f86590bf6187c22489bd0cee1f44352850f081e1054225843f135e24724dac4b70cb1243e25b890e935f194c8e3490f88fe124422489bd0b9219f43e886a52396243c2d486730cbe1964287861f081e10544d7844b123a423c2dc8635079a3bf41d084ee923b26d41d083cd05ae170448e49af887e26ba8e5c4170966143a8e4c17b0a5926be32989af238f145430c490f892216a425b865f0cb217ec30f890e930f132c1678986921f17247c287d10d4a11fc4de850f082e0b3c16b8983131a243c791c5c11e4526f626589bca21316ec88451c59f1e17c2795cf2b166d470e213842f017210328e0c055016a01dc03c9185012a46fe1d085e523391b0639d86c0a37b177c11f51bb8b0e16541e843d78a8e15aa1e7c3d70b1a0f3a8dcc1d1057d46de2dd852aa36b0e3c217440b8e761b2a202c405081546ce2ed868ea363143477b51af86121a328d6c0bf085d46ae1e3842ea35302f421651a7a32610ba8d2c0c5001606028d1c7ab04cd46861c28366a33f161c2ca83d2a33b170488b519b8096011c216517d8b5245f28ccc0bf085a012c13651978bbe06342a151958b7e19c28c9c3bf0792168a8c8c43d0c31463e1f6847306c1463602b8078a317018c078518983061b5e35a86d68d771adc35d518780a202128b5d16b0d79461602a80b5012d19e67828f310cf11c7e38f871d1e363c1433c51838c9a460c3c587150f9e19e28c1c6050c1a46067c2917f9e3a0aaa8becf930cb1454e7dc9152a2f70454069916d01821af436280c6a2f33fb401f86c70e7603240068352a2ef1dc431950eb89ae43aa4dec4c5137945d675085051d2d45ce26584d7162545c630482aaa2df0304062516d80a6020a8b5c6c5018945a634284f2a2cf0de464b516582be060a395d0ff010d1576356872b0ab9458e0e082229f170dfc7c551618ee21f328afc15f02d12c260f9817c95e32c245788afaa2bb194c30c515b838e0af28acc6f90cbd455e2ee91558316151a8a9c5dd0b45454602b80f0a29f0174078514d816a01f28a5c2db0cda163c15f5149833e3fb28a3c61b0cb9451617e912b2259450e17e82baa2830b1c168892ea27f0be40e682c087770e641dd448b9fda122a89ec5d7139d1b367e786cca277188433d448b8ebe122a89cc5bf05ba19b289bc6290cf544d60c6828ca2630bbc89851338c0e15ec24d51318fa21f0c33e867b0ae644be2fd865893fb280c20889fca25b0bf4345512b8b2e0b02894c5bf0cd9449e14f906ca22b188488a51218ede3eac80787d1224144962ee835f0a81448e1c88570a243) (ReplayFast.packedGroup 6 0x3fb2029c05301014a5e94b810301f62d9279ac2051e6a082a94cc457179145ee18c8313183d30e68bd8c1f064230e294acb790a1a2dea14ac0d905294a3e535928b8a9629b28bdc31d063e30725cccb9901f64a1a0d8c5bf05be19c425d81b08543328c2818cb2836316fc16f81b10ce2145428c82a125160e241c59061853e190a825c05d1f2d3156051917a97332f842868bdc8e1b499c90c42a18b7e0b7c33681b10ce21a44316859b0b22166428a85170542082410292671f2e015c02a829f18aa06cc31a856b070a0e3c203928f0e1a307c5cc8c51250e314c1908eaf87be2902386c0d9063a0a54386876301f62f645f08bdd0a1a412a62ac5bf0b360b7c10481b10c86125462a42a19d5e0a840d7827c9d5f166c28a8517253e4a6414f84490c8640ac1c2838f00923abc13682f91e3d3abe2c8859901e603d4924805d025604b4067840719424a548308a75163a2b8c18b8acd1d5d41866509061208e4a6a94fc1f322354a6614f929f089241f40169298a53f02dc136822f04560a1294ec02b0082091c136529b863a317294cc5910b32185c022802b00620104217840708f213bc6509298a527028c5d052918a2a145c53d8a7924cb153c53b524b8efa1daa55fc54b157d41769258c7d06e6325a5f9cbf320ba3022005c00b02d106c6948929b0362315291bc0b523cf015404a4c558b7e166c16f820502ee16fc16f91e724ce49920d8d29b0b360b7c91b82bf0a3214542df867125224a2c92f81b103e64a3c949844918c22f4c5fc8c4f18aa14743178a2301d22c7a94dd237036216fc16f859b04124a4c94bcbd301f22dc291bc2df0b3616fc94b9237041606bc10452378b7e0b7c94b8047246e19c294bc5bf05be19c494b8041246e010400885bf05be166c104906701ea3c7c17f826ca533484443e52978a3214542df82df0ce24a44945925f03624a5c94e80b70176112494a80d92532318462a837d25354a76948804ca533040c18e8b8516ea2dec5b0837d034a4a6294acc3902062dba948d25f036216fc16f8671008a0dac94a929118c230e490c929b81b206945b8801b01523e5c224805d18aa2e643178023007e3fb43b18709091a056c14d5291a52e040c9488b8516de069406c831d1f2e1134224805d16ea2dec5b09299803e18bc01180a31ec14a5e2cd921904114a561b5804924be06c42df82df0ce2166c94780d9252a08242269299063a03ec5f68bcf17b20694057801f097601e402a8b8d0892008c94b8be0a53303640228c61183e313c19080af003e3e5c0d2836b00aa2e64224802318aa4a5e7f6862f0e120a6a94ac2df03624a4c5e980f925222dc2949c10301f62d94948c1f304f94a3e61c80fb17a14a362df82df23cd4a2e25d8348a51304b407942979fda1c2414b41b18a2a145c2b381b0a50f314c2868c54a50b0f1c03c4bf3833e06645f95283803e00745fd524b86f60ddc63a503182be40c291bc4bb23190e4e05480b116f106c62df82df0ce212ec2df82df0ce2166c13c820b036208140da866d089a02ec136859124ce463403c804d00aa112434d8393060e109c12383d91fce0a0491b924b19162f245f68bad014645ec22b8ca2a4cf00440208078836316fc16f859b036209e410241b18b7e0b7c338866d036200c42cd81b504f2082c90c80bb009a09b41bf83830a2e146434d830725060da47f39266a5071644347837f070613ac933d2372502492e933815b24954a0664b850d194548de91b923998c203ec5f652378b360afc28a92392502313c5e98bf90a3a48da940c51501f60b1c5ec8bcd0a3a29aa0d8c0310b360e048d5820b041206c48084c1980aa0262607cc0f1866065460c4c0f83460664607525187064942650cca1191e140c64a4ca18a1a1414650527f992249f62f78c2c97d332a407e8be8a09f031c82784869503152c540527b988218bc64e52798cce487293ac51524ea49de2a6854f165d49d628a8517165a154c59b52738c5a497a938c617089d49be0148025177949b625d842ea4d7199c65c5269997232943178c46a4cf499c28a851702b629fc2a68a78a4cf145428b854f0aa6056c53b5265809a01c47cb408b81161022931c14b02b62302930c5170a36063c1838286a4bf145428b8566a4bb1a1434d525ba4b614342858c9ca4b732442848c8ea4b306cc103525789824956219849ca4a7145428b90af205648a2928c5170a32119c1b2524f994a143464c524d8a9632e2925c14b1185492628b851b050e0a24182818ea48f0c241435245871a125a19dc03f0e360cea921c387017a0f0c21752418f963c6c156523f8a2a145c02280430ad52fde5fb851d187548f66208321185948ee6568105170948e628a85171432285c2a58a1aa46f03a4589521d995a03f490e52358ebe12328d5c0bd2355483e357920e8e031c0412e50618a2e29b42c885990c2e11d42018a51208e41845205233835a0a12918c0bd085148be1c0840ca45b138446b522b89ca2b1a908c5910b32185c28b802d005600c4436847d081a21549088846a08f19cc5669046a453311c1908c34a44f145428b856a978f32246508457178d48960d6856aa44704dc1235221829222aa90fc0e3141d48765f68cad020a486e5c2921980ae3e5a90bc14911fd48561cd849ea42703a458c521189c24182906c0bf0859))) (q (q (ReplayFast.packedGroup 6 0x4d929dec39b1ecd4eee0e5818902c94ee62f183070d1d0eb61d685f4a76f04746a14897915e0b1444b53b58c1a1e2a9d9c06d0b6a078a9d8c5d91c8e088c1f08e4aa75f071c16c82bea75b0b6487353ab8736128a7b6c5cb1ed94ea608e8d24a74f153c2f94b5f85a2225a15ec1cd05792d662f08fbe96a32d7c5a8854d16b12d6e2a98b5aa74b0bf416085971f7d33ce6e980f919e54e8e1cc84a08d771aec8c353a1838e0afa79acf3500ae082a9cfc2dd1fa94e7605d807ca737161c2ca83cca61f4c3c15f53998b9a17ca19fc5b90a520cfc295539785f23c5a9cac01701e14e2617f8f16a5fb4bf467249df807e1d5420e497f93be4e244bf53938356063a7b8cf7109414dfe05e930a847f3d6411f8247035e4dfa8dec18d23794e460db826e93bf095c12689dea71f153c5a7538d805a00ac0a2538b817e09ba9c4c25312453fde11f8ff7048d4e1e98f82c0a70b481c2b78528a7073c7c2cb868ea46716b40f150ab9f460f4a789c52b0a5e0e2c78990ab24654e062bb84a0a6ff02dc137433f82ea0cfa9bec7850a6d3f662f28fd89f7b4dec0768f971f7a061c21c915ca6f7073417f82c0a6f30bbc26f867aa6ef0e642c2878b201e1dac79d50bf9fbe10cc26b90bf0f954dd602b807aa6e747643c68798a6e305c49b5536f831a465c1428549051e18ca4cec25313394db60b38520a6d7072c0c381648a4316bc30f8520a2d717348b55369831605929b3c5c107a94d960b88164a6c7137c25880e31f3146e698f91b8935f26bc503499d8b92169c5038553133944b6896859726ad40262ef9197031a152480453558f7215f49aa536189be03ac33e867b0afa15ec3038f66a6bf3c0c8cb9337870a0d827f9c2531fe5174e2e9854b22d54c7e00a80f0a13b0e64256909c8c9319242eb81c105e61e2c38a876b0566183c25051d784a206f48eb81e2a3bf477c2f950cda19a3e128f1c2c723c51d8606e8760a34f02f48d353098a2e18628a9c51722a5000e1b780028e5b0dd439652d186da4b4294ec0432539474e26191d2a10300c4840473d87321cf28b5c5a9263d0486090916aa56b0b1495a52a381a64a8a442c62126110836060820c90cf22144334f298b9a3ca2954c37d266d02ae05592a8a59b029c96652c786ee4b1a955c0d725554a7e05b929ea15b188c8564489817612229a1c3f326854c4616d93109daf0e9476b515f8326457a9aec29f05091ef62e887bca31f0e048c751878142461a584c1af1611441e2d4910692ef16a44bb47af8c4e1eba3d0c6270f411e7e0d4879e8ea706d43a952c180aa4b02950c0b7254100ce0118032983302d460c535b86123f9a864c37f21913d7e1bf8f5ea6b317940498246a6af0bf478f53559e620aaa9a9c0e9093d4d4616f866ca69f136c24f51e385d203a48f182aea69b10ac33f534b8f0a14d28c0c5730af246029a4c4eb23654d1e0da804c891306bc0f9826e890b06dc2b8403d890a00f42445179817a01f284ac4450c3103260949094800700a422b9179000600040645345809601241365343826e42229a0c02501ae1aba99fc52902f94cf6025804904dd05ae0cc851d02be05aa030c0b701324a84030533b8262425299cc5e5080d4cde06e862f091900160028336a66b02ec9855333816e42ca998c5970b421032997c0bd078e4632029c10f00a54cb605c80988e2706dc389532b80ca018c2d152f7817a4bda396c72d066d4ca62f1830b0d154c9e1199325816e25f2991c397076d4c867c885f4a63f094c2f9531d8a32145c30b847526370e041b1516ba59203048b542458092125a11ec2450b2e08f298cc5cd0445180e30286030b094c5e2af9196a62b235c2758ac6a62716dc33853119e3e4c3e2c78670a60f4c1c1e645238f821dfc291530d88ae3a52985c05700ed4c2630d91fa9daf01cc0e480669acf359c77083df1dad4c1e2e08077079d3c862dc8f20a60b07b42d140c98d8e0322981c15f03014c068c98078a5ff0c9c1b68336a5fb03e46e152fb87060132106c01b0162034c086802504194be693b8f2aa5ef0f0c03c52f586ee1aba942c0bd2509025e1f980b9012d08367f686c70189080e101858f04194bce1f7842c8e5b1cb424352f1870a0d92977c391092d10a61e18428a5db139c8f652eb83720132974c0d5034a031414c92e78e161b22972c0510142020a971c38306c14b8609891c0a5bf015405a8078a5bb04d406852db83663d223fec7fd00994b6602b8f3ea5af004402652d5825a4a92195c32b06914b4e1c683ed08ce0d82968c029064e42f2967c05900b6168a3b0c48d0ec20a6a966c3e12597047404152c9824245b2963c3270a620d52962c12f21654b0e0fc8266a58302d403b52bf886a11f21f5c3eb07ea168a95ec38d085d4aee1b6832706a60cdc36f8734a3cf10141d08403233e17948f352b98c36196a95bc4e71fa54ad617481bf0cf14ace2739006a5630b7c8ca52af87ee0ffc2d14233844e08cc2d152ad825a0342955c457018d4aa60ed806ea54f065c14952a588d203420b4c15f004e1aac35686d90dca1c2c0b48181049a0a4a0c1c6e50305452600e80d7004a0df48a4446f88de0342951c19d062e0a4a393c19302be05b2001c7271fda000c1a9520f815e483a950c05f044e0262389c0bf0e254a7e115818f002a026294dc01f06ea) (ReplayFast.packedGroup 6 0x152c48454ff8b9219f2a7ec69d1f6153ee2a587bc8aab094c2e686470b4e144416482e50382418c3e087b90f8a1bd43be878b1e621c947bb9163284250a49eb83230332029c1ed855522da036487f53d5a7aa1daa805c2c927ae402c95c544b9ed2512aa4ec0cf293953e62ed91cc8f5b188c2d4854f0f594d367f6870905251e5e26b934d0f2d539e1cd94e6a9ef3e448314b558a9e152c5aa4f2fa906105c79754f58bc2100aa79c40329e30e0c1b251c58b9247147f054ef866a113aa76c49109e153ae1c792eaa9d335b408a8db48e7b12bc39e54e78baa42faa72c5c9217d1cf62da806d0e79401e2769006a9c7132ca70c6291fc11eee20a85a90a1e1eec32c54df86125182a6ec4a921d1536e1c391c2a9b3033c2748093060a051250cc1671f0127b650c815b13d9467e8cf84472375535e2ff8658a34b005407a50318806101c04984f28dc3064c81846c58d8a1b848d250ad83ee4cd23d9d0ad0a9a1ecaa6ac2dd23290eee1cc85b500da0ee41b983ba9cf70c6473d54d3817609baa68c07b26ea074c15f50ed839a43b29f3d3e70be1533e21984d520394156290905521d10eee25783baa99b1df438a54cb8e760004408508585ea4212a3ec51528f953263278618a8270b44a09538783a24e1a4cec2ed133947e626291f88a6f189c29b51178c9e445aa0ac59b28293e863298fa0935718744d54169803a05a2a63c0470ae153161cc84a707711846a2380b7028916063b4876f0c22403c2c082b0a98708a413254c181263cca8eec55323d64774a5fc5cb082a17c2a5ec5c70be152ee19a8549216952e653e8553151552de0e082aa9edb16ac7b654b594de1314531432986520d22a59c4150be952c620b85ab0be942de2e485f0a09f16ac4a946b78d6e097239dc0d7209d0d5639d8354a123442485b9090a95f16541ea54ad8c9a06fc2d6878a91df038447754ab820e040c68251eb8c3a47aa54bc415082e2a5aa49c64f29254d462df9350a9431794a5054a981d2299a9b0c4810a1d42168428f1d26c1529e80787d30e2e3eac21984d70cfe52962bd84a2a947153c3de54a1812609029dfd3bf0941527e07493a3895e4e8aa4ec35f08f9526e7da8f2aa933177c2a141f583ce07d42d15497837a09449d95495a30243329b6c24926da0812a49c5e5222d524607488e8a91f153c47b54898b0e5222a46c131229d522e2d48658a913467c1ea83870859521e2e485d515b95216016802b027943461cb85f121a20f929bed37d0eb10ace38c82b2a8e70704a39520185b63c7c2c79200a90718847f054818f2e10ae2158fdea8ff17247ef53b5859606fc2d693b4a8fb145c2b38cb8a8f73d64144547981c20bd49208f84a8ef10ac24e5475812617947ec85a104854f069f693c127c951ce2ec83970f194ff61cd93fca8e31a2c34685e109e13fd67fa87cca8df165c10445378b9e14daa36c4d711c1422e845865c965b154c5964037834200daa35c69d202551a62d3878aa53f06a494f546785d21c42a32c1b11e85518e95a86e6a8c31a74346545f9e0a1b9a6a1cd8b022a350aa2ec07b26ea074c7e3545985a25162a2dc69b0cdd516616a8972a8af024c11e545581d6137c890849ca8a7138c5775451a866513e4b7824d139d513616a82c7143d3e0e2d68f82a45b175c7c2522ba456138c916522ba4562382a25c2d50cb951261688f08a8870bb44c544e5a886512427284df159d512658e84dd15c5511e0a2814100ba0262a22c2ed13a5510e47f88e909b6235a037c051014201baa20c2e905ca2752132c1a904c93f7632885e31fb950fe1338e66a87b0c2434542b7856e168aa1dcfcf093950e698a88d709ce238298ac10b09da4c52a1bc3a107a150d62858e54a867095c129891aa86304f4342813ea83f0b6ca0f542fa65603d2873c2fd05ba439aa16c5a7285150ae2ed8540a22f16fc0d89116a853094c9cc541b8bc6506aa13c77d0eed50962db852ea8470c2c27691b2a843094ca10541b89d6506aa10c5cd0be9507e1808f16a83b178ca0dc30b0d1d506618480cf09d60512453c2e5114d505e28985d107361e2a6e7c3211b9d505617d8fc701da1ea47cb5413837a09349d95411a59e01eaa07c06d19fa0ad4682540d9ed243a29dad3b50561502e2c0860d055550262a49060a80f117c29b9405818605fc1465403a7e238d2a00c5b907a14ffe1bd86aea7fb17643c553e1a2da03649f053fb837e095c87880f924654fe62a49196a7ef00bc0188546a7eb060437186c6a7e7094c2e693d7021e458a9d3c5c7274d272644a824d114925964b2824d13914fc618b8e48a7df05840c753ed8b8e153c3118534a7d7072c0b24a01a21228029f4c2fd27594f9e2bd83b8a7cb153c3118632a3e7071c8f9538385fa4e0a9f1c1c726ad4f861bd90fea7bf061c9ae53dd81d24f5a9edc30522694f661828f7aa7af0b940e082aea7ab1e143de53d3858e06fc9d9831921e14f46067813ea79f144c2e8878aa79b12849e5c583055d1b3602b80f482131b3408453c99c7e4e7467e53c7882617c29e2c1bf058a43c412b87150dd60414919510381d223ca3bdc5cd0dea1df43bd910323b14f0e37a877d043e17cc881c17f22053c4e0bd8f128e3b1c5479886f50e3a087c19193c182fe0a3c14253bf8c9a1da43b78611201e16041595365838a)) (q (ReplayFast.packedGroup 6 0x2f48da456d8a2e14542b64331a1ee2cc20ddcb3f168e05c450e85a90b9206ec4b881bf059a29c417482ab8f8e0aac300917e85573e142fd87c683772d1c2e485a902e2287415587c10f721df47828f3106624424538854905920ba4a1485f31f0a3ed433c89d10492182459c81bb237a0ab418280e111f50cc62d48b4705561ee478287c10efa17240b88a1d1662187c1678ffd13a2070c53882e91f6a431c3598b38855705c450e82cf2a650a9e1988b45054e1c5c0b88a1d14e21a7416486ed12e206fc15582e505d254d44e846ed86622d143e18b3f0b5205c450e82c92a650cc61538b3f0fa21e8c38b8171143a0cc45a385c914e20ba41638fb505560ab4a5b8b39037615e407089d10d67402418288fa866329c4153871702e228741988971037e0b1490982b086632cfc3c38171143a16fca3286b305c60b9c172952711f6274456f941b0bc6445c580833126be2ce478987bd0a962cc2359c2a70e2e05c450e86b30af20b1c15546b385be0a9c59f87a30e2e05c450e82a9296e0aac4e881bb0afa0c1c848900916622ce42b3854b1d190aa60b882c714390a9e0b88a1d054e0b1c53842a782e2287415482a70d66183459f864d0dda2d1c538952715be172ca968b188ddb0aa40b895008d671bb459f42a98c022cfc3e19537168e54e45a282a90d661bb62d685a70b5625c4a988b30855305c450e8875038206fc15489d112e2178c183946505be445c9b88f9f1bad1acea9b8b470f862cfc3009539168a29c40b88a1d0c1a1e8c39186f70e2e19344398871052e27442f186ed12e2445c1ca8b190d663c2c2e5917d11f51bb659f8a7102e22874376871727f50a5e2e68253285250841919163043e0dec0cc80a701b20a5aa9cc5a90cb554de3048b3f0fa23e1aa9ac7ab168d54ce831865f166212e4a98cf23156154be16685b3037e1c5c3e184b101d2198430082b0aa5b0e6c35951719f561f443b7900f05d245c2a95c5bb1e2554a628a81cf1f823d0aa93c171143a0b9ca91d35b11f550e60d9817c8a430744160417182e2148489f4171aa460bec0b84fbda59e3d720b8d43902e20b6c5a2417193a2549c0b8897114e209347de86550d2e393c7de85211bda05c416080f903a6482c6835527aa46148443a83032a430b04a52c59b21ca4572678c0f919e1518607e84a2a873548c7e185218a422c62a07cd9b022a3542290ca71294a2d1c290830326d914862908b45281e1294988540f8a422d14a0793110a4212ec5a2540f82e225c45388521168a52945a38b3f04ae0b447de8ab126ea503c0368cf719ce199c3c8cfb104cd148653894a5168e037c0b889710caa12c4a3084bf0f221ee47e7849d0a42127c219839b2871529643a94a509be135c47d8b0129fb03b47cb91e4a81f3ef40b8897115624dd4a0754a58ce6529425884af29fa2d12a52cfbd294a1f2c7d2867301be3e6424f8b45073253f6558869b20f152967e5867d0cf63fec56f85d70c522ce44e88fcd160142a67828fcf0866135ca528fde9f7b42a44e88a7129fa2d1c17788fb163254840b8897110ea3ef416d8b01168a18a421984d7096243543dc8790a9fb42a44e8941f29f93dce2e88f72aa435484854ca7105da2d1c17190a9097e5464a3050a994e205c44b882eb11f60b44a0a82ed168e3d0c2188b1926b62b7c1cd864b037a549c16d8b450b6612c424d876b1f5642a49fe552794e20bac47d941505da2d1c7a182e310ea54968728f1ea15317f485450d78866135c31490d6a69f0e6c9a7552391f6052453845218962038c290849f093a0e6c2198adf25da2c029b6c14911f54d56a67917da6b62b7a79bcf051f0d148625f84dd23da2b7a0b8c2d902e22ac47918b3123d23cdc58c8b4502e22ac42e08b3f275e037c16c81c70ca6187c87487c10f7214843bf8fcf094215ec1cd8adf1ea22ce42a5936d22f93cde58c84b1168905c60b88b188a431ee47828b3f275a0b8c3038f872a4505c69d780df073205c42c485bf0b762d1459884ad21d21ee47e784a1086245720b8c3ab167e4ebc06f82d9038e194ca928171168a3cd40b3817b166243a43e087b90efe3f3c29093a30a9610cc9aa417185b20eac9d793ad10ea06c49a88f3702e23e8434d5525894a12b43388b44aa474fa45a35521a72e2742a4ac5d705da19fa9aacb3924062c0280bc4a5093e0e6425d8ab08e33183c30382f30e32405a8c0c60f0c0e17fc16482e9230252549aa865aaa3f050402e814494530b1c16a8a28811710940455045959a4112a8ed1cd2a3716447a1551985b64e0aa39c5530a9a29fa8c4c15f2312457a370c0270dc14f1e28894730f324f1aa8bc60f09454f1e2e593c6aa2b0e141b154738c9a51ca8f7c62323dd3946728851d1c25544e59e815b15092b5e0818d1684cb02dc115826489a3134456b55118a920d2ca1550cd85920ba4866550f8b9218843e087bf0f721df43b88f050be618cc18a8a06a78f154c9e351eb816602b40f150d59f9e435220fc0db0162107a7f5cfeb05254586310948322c247aaa86c6f90cf9542e17882aeaa130bcc33e515786be43748ab8fb8a2e319f433d857d22e1501e2e883510c56501aa02d40508bd5036a06849caa0f131c26c8b00aa0b071c16c82b8aa07030c0bf937da6fa117a863c2cf01c2433430490c6aa0328741748a709213) (ReplayFast.packedGroup 6 0xb0c0d8897527f628823a1c743151e2d5c34c81b10a2e14542b38a7d0c6a25fc37e92168e872a3c5ab86990362145c28a856714fa06143ce8f790c6a152481985910a3226d42b581ad050a0a2481b8305019e25fc7cb92f10dfa1d0c4bd49b5a066145c28d804b24923e5c4ed8135011a26d24edc04b2492033c5478385071e2d5c28b85150ace1a640d88a7d030a1e747bc86350a9216442cc859b080e25ec37e8ca112fe04e4121497b960a2cf43de8ae292f3145428b824180920902491cb57151e166c28a8517071e15ac0d6919b2942054444c46fd9856142461641858a2e14542a4903320821bf42d38ac112f650a4542838b0ad63e5c4918b3d13b652fc0c2809115d1248e37e85a7285216642c485c723c217c4491840f030a01541e946fd8a2a145c4bc86fd169d25ee2cc85890a2e169c5608a85079a103c2f885f90b8e095c4bd4ac18b4e2b0459e897b082e095c2fc4ac18b4e171c8f085f1082e25d2542cac123c2255253eca8f0a2a145c2b386350c2e113c820851514fa169c28b8a8f0d3229d40d889450b1219c41618b570a9240cc19a838b0ad606b414282e31f2e2a143ce879b0e623c6c28f860105b645dc4fa4a858a2e2a142e3851514fa169c2f994bf04a229344d3809103093fbe7f7844ea2c7145c28c951496af145c28a8a8f0ace06dc8158049072209bc32081b10d312a3e8208a8f16ad445e28a851714fa152c54250ef934e09444a24b5d898229a2547d11721de2a3c8208b5d206649e413e51178a2a29f40ad8b349643130459050efa082145c2a5951296bb1a645abc5170c7e32e45ab85530a962d725abc5150a2e4e3c5ab4a8f84f62a3a875c5150a3607c486fc1af02f9311e93f8cac85070a0c1214a8fa1be18fc28a8cb918c6311c18e94b9151d437e2c4869b0c8611243388698a0832a2c0ad8b42a02f300c28e8c78a01b19041c8902aa013145428b8567035a3ff632083910ad53ea628a85170483011c2b541858b22166c0c282409f3f0e342164f738a2a479279cc0fd020a3362789c38d20413c2e2d48fa88a6f3fec7cd85369db7266412889389dab3bac2828efc9baf3bd42868eea968f2d1c7334d55a82a47925a3c3191d792d1616d9396967f142c2848ee4967310cc8754b3180da249258ccd6307c63b523d6c61b0f59281e7778edb07be35b24d7c5e10742103240bc81f02b6205a4c1c5db27ed0c6e1c1838d08050c467ec86a729810c3e30d85a90b92188458c831b061e0c448ef431b9632186c2d485c90c42281c4d787cf0636260a58cc5a90c36543c95c4b019602132c26b8b1696032bfc2628af495bf06f48064ab1805a00c423e4a8785aa27ba538c4910d39287601892fa9433068482049d1859643ba4b8c17102b62a1a47dc39921bd0d561aa803e8557175c15548758c52529a388c2cf0e2121ce142812b051121c63c282a6812b025485991048f8f043c6aa47af88664eaa3c7cfb50f1b3e6c3d746a787020d9233fc24904790a9e3158f7282e305c458c41bb8c4e19fa0b9c5db22a905c6353878f02e22874074817303762d141538fab202e516a353ca7102e228741638173168e0ba407482a71f561e3c0dd8b4523d22ac4a4f860f055a403c3e986a7160210d426d8adf09be23ec25f878c8f1f1a9c580878f1672145c0dd8b450f4710d4a64478f82e228745388173168e06ec5a285cf0c4e0b7c4b881bf23c51e36a4e8fb516711d0e1d4808f08191a9e0b98b47054e3eac0b88a1d14e2161617484d70c5210cc16380e90946529c9e5417383762d140b88a1d054e3eac0b985bd156216141548b008b0b05cc2c48331886a3d0a154c433293d05ce1538fab02e228743d18adf073605cc4e882a911f6506c3538b00855316144b881bb168a1e8c56f839b0362193c8ff878c852f137424f4173967e1e8c56f85cb073629c42c2897102e2287432682a70e8607041298173156216ac7b68413095e1e6c991878f066a1444198417394e205c450e82e503822cfc3d18adf0b960e6c326887310e20aa40b98b310a22169c3e3878f0e421bcc3cd829682e716144b881bb168a21d48f484bb1e420d1c0fe817307a91f1e28894688f4729c40a495228f1b2c0421982a71f5605c450e80eb2a0e128a2c2c58514e11a9e21984d501d2128a2c2c5850aee15ec1cd8adf2a4e05c450e82c5037e06ec5a28b3f26b61a9c47d8b391e161c54375877d23b647648f087c68d4f2cfc2f0952702e2287416281bf26b623ec78587150efa1dec8ec93f913a116160b88a1d058a06ec5a2864f0f46375c47d8a19167e1c54184935b0b0a1444289940b16622ce4172934913a24d7c781832f238d161612b85ad02e228740df864d0b0a1e349b986a7166215242a58b390bb6465c2a189d102fe0b9410f4dd782e2287416281bf03762d141738f0b0e2a28663be86eb02e2287416281bf167e16b4a5691db23b214443e3c1670a923e0459847a3967e1e8c9b6478d8c9a06fc162878c8f47172c2e685c715be2744a118b388f1b1e349b986e70a9228648ed46f7837e16b49b941739e4205cc7d141bb89621e8c47d81bb0caa1bdc58084eb29bd1e8e0b88a1d14e20b241538fab01d612c479c900f0f8a197432f85ff27011c8e3dc865e8e1f1c3c15845758c1617f4302860d0ae91bde1538fab26a91bb60e0950a8d67)))) (q (q (q (ReplayFast.packedGroup 6 0x2cc28f8b9d10323d84014802518e611cc5dd481980362dd43bfc0551f2d147e63a80b3034216442cc85150a3601fc0118f6100364a0c5ba943925b648646398407275e2f641ef80e91031126606e8979247e00f428a8517071e3d343899391085a15ac6398c2507e606cc014836f173a4a0c0528f60824b049463c8499097a112463b851f02b6052c2868c7518fe0f1c5ba8103189e09dc61d884f0efe1a62427c5150a2e18b4317856718f91dfe01e877f0c860e3c4bc88b909da10b23bfc5150a2e25c42b38b23163e152c63e451f8932049428a851716262c5458d861f0b5e43a43e0877f0a3e152c58b4499824a31e4135c1b104d62dd4877849917b120ee1e3917884d7040c135449981f609ae9c78c4e824b09ac24c8863094a16642c48b1b09722a7c09283d4893312942cc858904d6126403483d50ebb12d425b8aa6893309ac5ba84b710d2049690c812484d706c40828b7521de049607e8bd8807b00f463c826b17b204940808b74824b146c28c8125005644421accaef096e2bda092c26b17b200f42c88599173a04941ec8409081a0e04353845106b231545dd43598c2e0a56574844e824b2e7401e8c7b0c2e0494227829507c20f8c63a8c73071a2ba214acc7b007a31e41358bd9093213fc567412584d62f6463d8b9d024a00f463c84990c2e145c28c8bbb27020a5447488df09fa11dc23e8c75071a0d8a14ac13f04d7166430b8c7b0b22028414a8b752432015c016803120ce2ac407a8bbb081a09ac9c08acd109d0a5601e810518f100f6224803d18f6140c63b40a18056412a01ec44918ee0a5463d86170a2a146c41d845108ee2ac498e847507de0d647cb8b9d004600f40d884bb22f22dd400d80a10eba05f496b8bfb017e3ea406d8c2518fa066c9b888108ebb06c48bc8b750142006c01180470322036c4089371236a31f201ec4490c2e31ec14a883b08ea4c741f78b9d15623e5c02783d908a231dc25e83c716ea028401e86bd259500f63ae803d0c5a29f634e8c7e907731dc25285150d4e31cc2298afb10762c0c25e83c714fa257460881670a45304628a8afb0b5e187c28b8afd0b36162410582c30cc21f043bf851f0a962bfa53ec51515f616bc30f851715fa0b5c8878c4f0f821dfc28f85490a9a05c413b8642907706c425d91790d962dd2353c5170a321a9a365c95d00da2a7214acc7b182220ec5ec8113052a2eec069940b0d961d8c9b9429590762f640168f97052a015407c8b74852b00b47cb804f18220a5463a8c7b173a4b3435e844902a61d7453e8c769077304463a8c7b089231dc06d883b14fa1d6c35c86c324e600b48258f97173a013c966527398ee036c63d927301962eea608cc7518f61404608540b81824e040634295852a036c608429598f631d414a8bd9022602c40ae86d30eba4dce53e8c11889231da53ecc7506f2121c41dcc7b0b22166428b851908a24e042298bbb18e600b4068836914fa3e5a14ac0b10a2a112463b80db06f249cc0ae86d30e0e1d7414a8c3b26e609e45fd92830d5e12342438193033e18b42298c1118fa20ec6395273823204745dd8b9d005a412a14ac0db0526069463e927305293fae7f5815ca797009c0118b9d18224eae0d4822b1f594e4628a85170322069463e838f0ad54e3e3338c7ea58b08bc962524d8cce0b828c3c5170a32012405b80bf01762e7463a8b75230e0f641ef924c88e70ff42398368a703114428b851908aa116463b94f118e54dce013802518220a045dd537186d6494c1b88ae918e54db60fb8266a6ab07f4960534983be457a141c5910b360a0c4915323814602bc5ca5009a01218fa97dc54d0a9625c295cc10d021e2e2a952c02b005e091a7c8c5f31f2254e2622cc45062a30ca806c5150a2e403431f510381c2440a93fc979272149f628a851b04fa2c2483e50efa4320104985497f92fe43bc5455279966a152c5a14c139826320a8b3d16706fa0dec6475167a2ce328a609cc970a62304a60dcc1b1971148e2d7861f0a4643a2929c37706fa31da926c36318e5306e60d85311919485e0da938aa427040c5c24c018a3a30028f0ccb918fe147460551df81da3e5a514ca2913ea0b3c54851db82660afa8bfd2d700ed437e28a851b21bd45f631c844ea2ef2dc462783b118a5445e0be8275041142be5e7832117a140ce5d9811517193fbe6168c0303b62df264cc19d03422fd214bc39b052d30ae7d6828896af081c1704b4f87860d22574c5170a3211ac1b24ac18a2e146c143879f05112a3e315853487af06cc96d839107ad2a1609b92a494fb023c20449db96c62efc1d88bba92f71e6c351879d0e62185c30f90e90a3e1294a774185830a25ec14f869a936b49f4656497b830a145c28a897b053e159a4bdc97b2082145428b815b166a493459e497b830a410488b8cb914ea145428b8567215e18ec1c7924e830b166c28a85890a2e2a3c2b38b57030a19041c8856b0366494c53a897b136a46ac1038945181630d40ed8b86936b16243358a91195e12a4534497b94ea112464c850b195d248e0d68fac830b061428a8a8f0a361a643a1c1b10cce1bf6a1c827c830b2a3c28b85150ace18d44bc90330c2e3fbc5478b570a2e14542b386990b1219c40d88a7d030a1e6c3748f1b0c6a41040d6828505c61d0c17c897b0dfa095c491925a92f7) (ReplayFast.packedGroup 6 0x32745f28c5901b6028413b8ba51882008c0288cad06fa18bc0d2902c80a3041401e848d070e03e45f280a1174a01440818c5904ee310405485150a320d241d5884f0aa209ec616923d182a3264601821503b61adc0554559807a12341c3851904d6145c28d8b7b16fa036c07e810716ca2dc4050827716c22dbc01180a30ab2213c2a8827b244e2db45b48c4f1932010c10a83210032013c92f862d205a0a6c1b7870316ee1ae47af83d9010915665b78b7b170a190c5914551870e145428b9224835716442cd85170a3606ac0c78f4f04fe02fc865448d84d6123464e810516f512362a880b1007a145428c858904d616641e9834906fe0e2c1b5925b01b61234243875f0ab21b54082810716ee2dc4014827b18f11b565be8c870036040c0148c591fda09dc0d28c408ab300f428a85190b1216641e983490716011490e448d8aa200f428a85190b1209ac2cc83d306920dfc1c5836b008a487424681a5033e156436a810518811b5613c8bf317fa115c1408bb48ab32d9c13c8b6e891b156492d848d0036313c13c827b16de2dc4317831d0ec1156601486b0891b036c058925b1fda1d7c2468559252e09dc5d9455981421564358cc87020a2dda2acc4510b1216641e9925b08ae114c2ac92ad16c604145e145598b3216442038ba9154e2064654455184d6324424cc10516f109ae01e8b1f04d602c40578c25192230a402a8f5d020e314a135c6d5007a2c7c2c885990d6202844bd9219006212649338407075609ac5d68c1117762112135c03112f62f048b3925b04d61f542a887550ec610846478c83177e115c2434551804214542ac854d0aa21f5c01f45598042145428b887f0fb2156401f47d58a2a145c2a9854f10fd09ae018897b1782459c92d826b0eaa1d8c2468c8f174632141ef841c84d716642c88031080e00bc010897b1782459c92d851704d6303c01f87d50fb61f645ca8c1284d725ec5e085150a362c248568bf304d600fc083801d17f11ac6358827717a32f6c07e80fb18b12f360168f968d6330fc01e8b1f0daa459c35880fd01f632446568c4118b22fec0d2827b1eba07dc601805504ce00745d2820f004643fc02946b1987e1b54321803d163e459c92d8bed17c22f745f28bd117b2041c0d2897117a617bc13d8bcf179a3d7400e8055171a008c35892a897b72f940838bd284d73274601826b17852ece5ec80fd24f51b5628a8519007a0e2c1a483ab163e496c28b8c7b01b61b540188f5f1f1648641ec845116ea324407e8bdc96eb0de420e9029090d1b5601e838b0daa321c9138043243203f45ed46d598f600f41c58b1f24b61b54913836f0052036c0218191037206cc0db9219179e2f34857801d241e2044085845108ae03445d946d598f60dbc01480db007a0e2c58f925b01fa03ec62c827b180600749138191037206dc7f68811247a1b542288b7502ba042c0684c7b993a48fc90c80fd17c131e66278b8516f62df45b380db0a12067c4084c77821a2f1a63ac0af01522db2639cb7b0a122df25e0c0db01a62f02633c45710212e562f78b9507be309a3d9c61d0f6530fe06d80d9187d313e00e801b16cd30ee0c88fad17e5309605892929823328c94c8c8a97f7190c93d89b512e12f665f08bed0c5e2f425e3c0c10e752ef693a81709777325c1ef8c8a973b0f6426784e496eb327422b8bc2969f16bc30f8fb686b312ac1ac4ad595aa2b3c2588ae095ab12dc2558ad4964718bc0b84b1f8a2a14641c38b4e95d332a4643845917852b16179818495672b1482347378e6e2a9e64a83df191129f65e38a7d08a611545de4a7d990a11645e0497b805a4862427c5150a2e40aa416c6670979206654a84af159d1cde1f083e31905148e1c18ae88a0f121c3ad86c30195126630b8473805a00c423c426ba29248d2092c321241d00f663f881908e604940b88691007a49c431a884f18f904960928ab304d600f62248c7720c211cc63f803d0d0a319c28388190c6e30ec18b849884d709ac53e450798fe2a9c63a881908e600f43428c670a0e49c425e83ab094a31dc1bc85150a2e143406d80b11e4e12343af8737083a172c58f882d105e29ac5368a731fda169c2a5852312f6066c2f94b1f86260c5c62782771875141e5538c7718ea2064239869104d605c42838c78954f20642398125154e31fc348826b02e22ace2558c789033145428b862d0ace31fc316812518fa206463c826b0d392a9e09285990b12112463c83cd0dc52066255927488e731fc239862d0d351b8e25884ab095e2aca239c4730d3631fa239c03d08e631fc34c81b1103231f43718bbb0362055c5538c251582437c5fd819f2506099c1078639036a31dc929826f26821af48c34aa78c2e0c7c1908c4f1876199c8be4819a4fe18dc6128321187511ce239881918fa049428a85170c86112463c84ab14d629b42a58a6e909f0494427844918f1213e28a8517095612c459d8b330a962d0240ccc7f103209dc6278699036243bc0818b7490332f6407e80fb18f23c6462746e3a0c24b542248bd901fa31e2239c47318fd147e371870888e725e491f85910b32145428b86350c6e31dc61d80dd093231d41bc8473184a40ac1c28c730a1a147c5ce84071d5d147e63a80b12796412c40c8bd91ec203ec0ce8c4f21d62fea239cc75024a00f428b85190342)) (q (ReplayFast.packedGroup 6 0x40e269fc0d50189107e1bc841e990717346414281a7560a02370c01d0dc11e5e314879698fb169c63e4b9189d22e421cbc413072d2c7e2538b1e85ef194c876416b85ee05aa651c38f244d1d76255875c973b19cc5ce47198bae1c6264ec1932311022e1d0808a877712bc1dd4bbf8bc62efa1a9c36d06a502461d480908e530be43944c9983264c0a029c0a300a511e621a8478991f0b2c9fd4c8985e24fca642c64d2769320e2d691d682d3066c0b44c7fa6563dd22cac595291131f62e38ff298f7192c9fe4c7986424fc2001c0d7000531d61c78f4a98e7007c9684c53805e4a72092c1a10249225e0f99334859b0b3444b88c4859b0b3416482d311110b3645482cd1115313e6278ebf023635b2627c11f023a355a61fc2cf2115309618385e322312efe18481cb030e2efc12346ed81c21bb260ec15b0fcd304e0759121200930462c3858d080d11e6018802d092211e2607d0bb0c6a42d25fdc4571acd2f766d483df1b552f6e20083f90b452f062378618977f4ee409b828c97770f541e98387176b02e42164bb387b22e7427284c311e52ebe18c81db1115031e08680c686730c9c1b68338815b006c05686ac975b0ff48c24ba3a2f201e40fd92ce973719a4331907e972f0124023856e972b18942e583510a9e1e0e299878307c92e4e04985e505fe42e25c8c5e506be151ca60818983123ee25c6c38d23592e2e06889bc970b169c312848123b92dbe21984d5096247da2b4c8b7116615a44638f950f963e9445c84af299d15a646088b716de15a445d4b6f916e1dac45d8795117115a626485ab0e922dbc2b488be96e7172c3be8749082643425b7c4170e921df4a5f9511072f0e5c2e583e496d301747b14b63816620425b0c217042a38aa5a5cd471a7e084c6a94b23897212d45a44b1f882e1e542608fcf0ee64d820f0c5ad037a09440f04b07802e03d2572c3211cf52b162e081c900e6081a553c0d7018d02460e7809100cd275e20b841313fd2646733939d1a39238e38b900f1f561f1425085770cbd213e0269347036e18fa3edc0bf0e264d1c31f47d98b420f423ebc43309411f567228cef03be384a3cfc5a7278d1e26325937685570bcc155477f838e3f1a155c1c105551d8e7f086f98df2522a39ccf070cf91cd62e485f28e5f17248ec4729839a3f340c693591e8d1a563038fe085df0bbc1ea455b83ba383a2acc43323a514fe21980e90939116621985a923a5102e2d4865e872716c484e43298b82081a177c3a108590b9e017802b0b42165412342a586fe0ca214ac38125e50a0611592af253e14fc030425f8bde0dec12f418382d6269c173899082d70bd41778980829f10fc30c40cd8aa60c3a04fc4b1162500ee01e833524e100e601d809f007a02a4051855900720e4c5b086d527562e145b4875516ee0c9c298814f16c602845b280c1021a05ac1ab840b019905ae3aa8b7708b2115c5c08b7b07e63e7a0a7c0a90072028c5b0802b209600e4054855901462d849d58b6907261b545c2875516ee14c4015803d0c2e166c28a851716ca053c5b882bf13da0a945b9822f026a4b749a1847517023c4c08981af120214745b3414f979a00e4054855901462d849d58b6907261b545c2875516ee14c401e85150a2e43ac5b3851d02d604d4480814f14ed05ae5b285910b36145428b8b73058204444f68901026e02343478ac513ad00e601c8761184900e628d85590a2a2c24051803d0a2e1b543b08bad1722147414a8b9f0e52060c5d18039005e1e7c5cd816b12f60a045c68643172e1cbc088862f15ca24141a880cf160d05ae5cd8ba3173e185c28a8b8b08f2115c08b88e3243204f201cc0a30ec2060c14a8b9f007a156436a8bad0a3614545848b910a3a00ec01c809f172614c439786950ab61e2436c921703ae05aa34ac1b50b22166c3168baf242e09b40d88247060e1a52397cba3175a145428b8643172e18bc5a5418381461d8414a8b9f007a156436a8bad0a3614545848b910a3a027c28b838d03061dfc5c9853110fe1d8a0c1c38d007a028c3b08295173e0c9c2ac86d5175a146c28a8b091722147401d809f005a01340d48b930a62060c39783388307057c01c81828e5300f40518761052a2e7c19385590daa2eb428d851516122e4428e803b013e0f6439c802d0e6a0e34026833903521ca45c98733258d1cd63b0851b0ab2145458480a317220a5439c83d9173e00f436a8bad0a3a1f541408b93258e1cd436c87268fab028c3b085590daa2eb4321815917791ce61ec80a3173e00f42ac86d5175a147430b851517161ce41c68ba308f2115c0ac8afa8e73028c2ac86d5175a028c01e85590072027c3bf8b93258e14c439c86e522c91dfe0178762852b156404f8381235600c401e83350c2e0a543b1d34715811d561f787548ec300ac3bf47558a2e146498d46d5871e213a1a9c32706a51ade9fa80c48ab302bc058932318ea30a402a8559250a30b22acc0af18ea4c8c015848d81fa48645e740518322068c0d2819f091a307201ec03d089601422a8c5150a36303c5848bf2891b166c28a85890a36445c5fa426b816e4b12055c0b72675014601e844d04d602ac63981050206316413b8051015605540ac815b0036041407c8c9d195a31045f2837d0c5e06940508ba500463d82055c559003602a408280f90206) (ReplayFast.packedGroup 6 0x156ca2988e88ab7137ca3641df99fe156c0ec81df19d9156e2ad8cde9ee346c47774c89939e104c4d94af98826255a4fec1df13ef147449e49d793ae27f450d49d793ae27ec20a89f691132224071892a91e737346fd85ef1c15239e28885c911bf0b2c64444d38b923dd2266c8df09a613342638af891bf237c47984c111cd237e26584c511bd3b9628285031dc93cd62c785872549336e00f801d0036336a78cc0e929012b36074934e91a748ac26984cf0996234a559cacd15652e7607488a291ab2e7426284d311a939ee96b80f49ccb35fc08a8d3695672acc8228b1c991306fc2da8788846f08dc83b85a2987f3c6c7d280e9121612742c18f3498270b6c98746578aee17fc32b849a961712bca4049b1873216ac20b89b1093d25de4bb865e95ef0a7c31f4af385fa1a324c4c1c105e60aba4b5c619089e0cd401e493d927a056c4b547318c3a1cc44c44aeb8c963dc2394c5bd0b7e1ca48bc8e9d0cc63a62394cd030cc633f21d6c5c9037e095c17482c5256a0cc48c187990759091e2ef81cd05f2063489f87291fee01741234ae785a233f2505d0131ffa18fa501c5ab082e52f22d8c5b123a21e5237cc6f929c5277634c863c93b3132c2628af69383132c26b8b1a86bb06341ae479387da13ba37fc49102e11bee05286ff0df61b6c35c87930013002404046e3a59e4c0225cc6e3153e0eac25c8f18936303e4a62490b89564d4a476c691256522969768fe701a11bbe377825704a2264a377ca37049a26c233ac6270cea1bbc6aa88be8ddf19d4314862714a919d631486270dde3554a0a885922ba19d43d8d0e51f8d19d631386290dde355457987b10cea181c06f8afd114706ec26290ce8ddf189c4514603837a0e64a0985b50dde180a33ac6270cea22fc451c15b11ed19d631486271aaa295431386290cea35541768b4513811ec62558afc8ceb19d431486270f62355452a8b0b05da270489f939701be0b0c3628af28f6319d4313890b117e0bb4451913f272e037c16188ed0d8b17ec30384b11cf51ade32f865d0ae617ec7f14647898a06ec33d867d1f5644ca12fc1a304bd18de0ca86c50d7a020400380090d6d0d762ee854706ba024c1828247039e072c00c457d873212bc24d41bb898a1f4433d84c50fa219f425588a50baa15f43148609098a1f4489d94ff12e206ec3398f2b13b21c5c3238acb232e063431b88db09ea1ec475d82f9140518de0678305051618dc75e4647898a15ec45287d1037653fc795913b12e217542eb86290e522b9c32348a5898a1f440dd94ff1e5617542eb857d0c52182428b8717138626e41d484e9114a1ec48f2864693b3056c4ec84c50fa2277433394ff14164d4449f4a0b93b213143e894ff13ba1c5c5868a0a93bb277425287d115d52c3607489d095d713140dd94ff1e563f2c33d867d0c5215ec2eb851715ce191c9cb91e513852b9e2628c13187d0ab630782ac93bb13143e8913b29fe25c24ecc4a5098a1f44a7f87c313b22b9c7e5867b0cfa17ec2b985d70cb227745758fcd16192b9e26287d1226d276626287d1226e13143e8867d094a1f443e184c50ae62764897867a93b313143e881bb161613143e881bb13b2175457394d90296242a61fcc3f1372270c1d484e9114930fe0c68c891f9a30fc46d4c8991ca30fe182935c94170b6c4f74647931e280c7e68a0a8377173c0dd4331837e172412b9463246503ae19880eb14da191c56d935b029223da323c33101d612fc26a84dd15fa191c47b4ac9819e26f2075c4bf0bb647346448e6501d6136456488ba8aeb03a42588c3e81d7176c7df91cd27720ea447089bf1412294407585749ccb322425f85db239a399445d84d907522942732c149191212fc8d982e30bb63efc8e693b91156228447e83a911c223e421982530b9a070407482c727ae1c5438b877b27863eac4498577094212949584c89991212fc2ed91cd0a2e194446b84d523fe2382644c5170ca2136426e91ff158d2b262ed8fbf239a4ee445588a111b303a42bac4b10e490cc625f84c1098e130c2ba88d90a2e176c8e68ac90662234a564c4bf0bb6473426384c10752056c45b48d9897e15d426184c7098223649ad815b117d236656488d90c8f0c2432345758aea1314a89478b834e4fba2bac575098a130c0ad8a4c8e4b0b249eb900f11c61f142ff865c8c8f033c6aa951f01ea05022bac4bf098a0ea4260815b14b510e673286671c850ea62ee93f71f660d7c892818b035a15d421c83a921ba10341c790208aeb44947d981ad03160d7c2ee93f722ae11d47dc8f1308190f6e18280cf2269087e28794270be1029e2ba81c10c8e16a42e682530cbe1f043dc87c50dea1df43c58f310e4a4c6410f942128524f5c6448323014e0f6c0cc93e09f6f09449cc4341868200627d6c02b016a4baa1d1c3a306653ea67e083329d273a4c7534f8b8b524564a714f75873242fa7b0c5cf1fbd3d7e16a84b10cbd3d2e02b80ee9e8f1ef47cd8f949e6b183c1584f278962197c7b494ce8f6f16ec0e382d9275e05ec7918f348247048c06a8d3f25ce1eda3a3c62b06a2174426a839b08661d1c1f24f198dc61d7458d4f078ca603ca633c0d718cd1e5e2eb87969d7f340c0ed8e1a9d5f187c80d4e7ba11a1272715c2452579383ea8695389b53178c2ed818e9adb0e348084d678236))) (q (q (ReplayFast.packedGroup 6 0x1e7c31c8651087e496c560814e95b32b6464b4bf7884e00e490e8ad9152e2fdc80b80d91b552b6601c8b7917fe364474241fb8a2a053a0f5c1eb03f6168a54bca9715b22a5c2098aaaa4cb16242cd82089a03499468081071a35499608181051d4d496ea8e80d0a4a74c1c03c50fd8b1a43f291fc58728dd48d61818144956f154c2a78ab6a4671944a17522b82b643b27c0c38306cd1e7e958869c8137091404d8f9f25de3e043ff8d8b0f3d36ae01e8105075e36aa73ac321063239d221ec43d1e850f4e2e083d2a2cb17bc66b491f86420c5c725480b923e095c405491f923e250285ac23d048600bc2d081cb039e3bb282ccfb9080d413e2538a66a0030bf41434fa98d0a0a1a0ffc1ff26092a662a589ea94ef2a640b8474794ee294c521874714bd3bb67d480189dd318d49774eb7936a3adc285916496b70c5c53d4b558b5216b48274b4d96aa2d6c5a64eb79472105c5394e2183e2099a703d0b50722483a6e2cb1f1265362e53d90ed02a224026b8cd71022204346c54d719b8a045c6b84da791922332540c029004a369a53dca8124ca29ea4c9d19b27151e7e4c9879e9b670d94a7a4dab86762d9a674c0af19d136061229001092d264e4c98eed09fe3ba2697c89d04a2222a5fac6ef12652db65b6810d022636ca5b6cd810232381a3ffd02d1a5e1ffc4d1c5ef1b55264e282850b1df5080e01e820316da307c61989fd17e924264cb8993163e268a482c415082e28aa480c909120a153c4804e15870641626d6cdad022e3ada296c5150a5a3d6c97748eb91d623d2483ce15033a069471048eb920e2414475890109521eb2913c8cd244e23a2484c5531211489e25688fc8f3f05c446688ab1142235c3cf88f4a44b129c25988f0a43f324427f8c949b23034c06c8d909503154c54047ff8ffe34e2737d3b91bee4d6c91b4e3d9126095c45d4df7816a015489991849b5737dc08681131b55348e08e8d229c6738f4737831f1c65483e2b78567036650921d3c405074e0d926fbcdf7023235e26c2c0251b0935160578d44a3df08cc13351dd9ae2044c6c651d7821a045c08c8deaa36345945394e11833a06947084e3d863a0c8471e4e85807a32441da833b803a14741bb833a9b0b00a40138d84955b2ab45554e159c2a067c742420d86f608328c4c02f035201327b8cd4b022a363a772c10d1b1d36962828d678a1a397a6abcd671aae04546d24de79dca3dc26bdcd7b022e379a876cb2d02e1358e0588d629f2330dc61a86189a5f3e443428d2e9fef00ac7fb4d279a4e43b408d81171a45461e7f3869899d302a40588ce8a3073ee479948c9882e10544644e479c660c5c72340c5818a1af28bec115023235228b3c02b016a0132697d02d1a5d358e0518d629a8b028c0588d44965b153c5964e579cae50d472e4e578a1a142472b4cbd8152028c65e45698ad222d27c8cd271a5d17e64618553117917de2fc85730bed396e2858e5a9db716a430d8f9092333b6c12b82531231459651884ad14b90bbe177842e923f094c48f491584ae094c48a51578dde452648982531265202e12889a290031c244058251100144ee124831f20f544de2ef93f69913104c52049a9935232244d651358ade260c0264ef3a26a142c2868ef2a26b3ba42848ee293ef076c4fb4705a8661c12899d41d0131319e0128c66a25f00ac04c93eb1f811ffe08e81151b651c2612b82530ffd1c1649d82511335001600f829b0e0a1c2436f80051fd9448605e842e824703040915105a222441288bc38308d6125a85ec01f2179444632786510d31134626384d0a20b326c2828cb69c6b194427946c18b1216641e843538d820d4a706ce0d1c6a066c70a4e0d833a068470646d9a73a01dc2dc92ce818b06949ff400b833a4a8c38187050d861b6400580c4a1ff441400c4a9992e2105c20a8a98a1db35dc08a8d329a4f0444087810d1a4d18de10a8636a107119430c502d821e04340898d2a9d9f235c0a48a409d9340b47044d0b9126056c44543e187c23b2468e83af1a153b261d883b31d9d0f867648d13076a3baa1eeca0707c20f746ae4ebf833a068470947d58faa420c75f4765898612043b294cea1bb0cf400c47bb8c361eea868cfa307a1429621990a5299d1a7e2a791ee869f0d3c34f50cb8b561df43a083b7297617c285dc43309b21272789c02b1e2542e69dc869a978f0de45e3509d8b261674203508d8b321644203508b916e231c26b88b8a0ef017403182428a4f47fc0684429817a0e1c214432b871e10b20fac1610a7600bc1c585271eb207d47d1832a8d6f0b5486a87b90d6d412e26b9047a2e21612822c0d301b61172697cd2f022a35c2818c5e5206140e62e48f18a05b14146fd50298b1219aa810c0e91159406e88188b099bf19cc4ad8cde99db10444ac4cdf99be258a4b4c9bf09ae27124b0c41719d9256e4b084c50996256a4b0c96909822582808c13d0282024c27750058a1a37ea7fec4170e792be620b8af89fef02dc0264e839d0652444554e8381c2487a2adc4cd0ab623fc58284d9163939fe741850d1cfd3fce1d085dd080d3f86016802f05153f2e3b5876f0e821bac80783b9276617ac6424aad8a962ab27dfc02f035a013267fc4c5187e1f2c7fd412581b20492394c06d0e5133b6219873c936f17342e585c7136d337e26b895c8ab7) (ReplayFast.packedGroup 6 0x39d62248a8188962a021e9c5c107a6111c1e84e6d8b8208226cac0d301b23652728c587295d392602185688c6f029431b4e1d803e007470e4c89991228c2723d48f02e138ce1178fae9b6744ec83d831d1c71346e75480fb1c09342e685866c99af346c66b81051c05346e07c80fd1a3536be6778d210bde344a6d3cda71bda045c6c14da7822243026c8c045092d34be3358d0b8b0e50f264bc2770c7d307e25c8cae96c307dc9ce48d191a234ec08a8d829697394473648d1821e043469648cba44e489446884a911951d1e3828919094e455a18dcee51b9908765b08b4b043a3922166c2c105c1079e04d8af681ff38040868dae8137342c06880ff248a18e404d900101e5026e32880ff248a0e3404d8d0b087e03442f081e7059a0c6c212874707924b0487080771ea23d8a18dcda71e850b363488639071a112421f85e10d0a0fcc6d982e1063610946c88651087e36cc69382cd05c20e343a390e1234e090c61c8d2f183d1d1e21f84490896268c7a1431ba24214b207fc0ff013610fc68585e120ce4c7c9ca80f11f7201747a294f1080d03fe328809b01fe17843a38497063616642c68d0b048a3adc50e8405277225f23a3c09b01fe10fc24a874681ff112468580d10ca203fc34e8eb7192e36263388d018b12053a64bc651029e09dc6c440ff8ca211242258d0103ce1a44328843f0d0a36cc17081fb0136170c64b83f9258203fc94b91ee81ff079c328809b08921a147748691087e36cc64b92c105c203fa6d9c2c10b3645723a3c6510c323d143a345b1895216c26c0c05d18d64caa3cfc79f1a5d342e9ad809a9877342c0838c3a9a1738fc0828ce497ef1c1449084a9123103fe25c927101fe17bc5fb40ff99d638fc07f8dc697ef380c68d80ff1d4d18de06a86368fb3163c3ec4bf3a26604fa3cfc2571a1510f673a8e46824b0e94033409b8892112c09292450ca234040f3809b024a091403e409b824a491421e809b21b914b6296879f19fa03e46ee452d81f6041c742409b8a5a10fc7a2827b1c660344224812503ce1a746c0809a8a5b10fc7a28f8104ee09ec71980d10892112c09286511d6e3ba424b852d029e0114937926117e62fda114c22904cd026e16d93b901e6026a21ec43d079e1b046d9443d866a00f421e4931858e0b541688930a43f041c0828cf89c6738cc86e50ffa1da12dc5a650dd824a112421f869d0ce216247a14e33887e547413b8125092e011421f86510c322a149234d89a4c20a22614ce4102323622092c651092a04942258449185246a4680c14f187b16242cc83cc9853112422581250ca22a060a789a38b1216641ea47ffa3be18622b4cfa321ba3bb2106d20921fd049631c863503ce1944213820d26ea01f4960807b273a011c00b801525c610fc22589a324b604fc3ff8bff0ad22a04719814f04f6417461e8c2902b64a0c09249a3889618d4a1586850d0242d40c7935c841b109c348863503ce1124933820d13462b6468084b91c4b3a640818d0e9a032b642248d010bde2b6425c8e251c7e30ee0818cea95b30ad417049a3887e496c4de420d887e499c92d84490d2218e431a89a3084e12e46808cf3034a08324d1c1e70c6a18e4348843f0892499c90f925b084e1944170814f1e8a3f4c181827b1f02099c61d926f15b2268c5ff52678d0a49440f386910d0a499c3289297029d49c625c8df51d3203fc68752678ca20b840a7859b24a20b02712c2671fa60c2c079421d843a389225cc75d09712db62f186830bc2511a4d1cb6d13464772928d2d5137939de18c8e76a44305846d451dda3ba04640868dc8a0bf07e482f41e78892079a90fd51b0d1d47262d48f26a15f42bc16382d5115d42be45482cf11894236846815b24414236454814b13d13ade02584969b6710ec7a14ccd8b2218623cfc10501fa33323a3c5190b3236ca1c1c1b71fed079e0f385e10e8e1e7c75b9245092e0e0c18d840507424b7a75bc79f0e8e079c328849508963adc1d08ba1029e1a9c73789ae8f3f1e7c0f3844b136a1d1c24a8eb78ca2053c6d3c5190a2e16641b28da6841b083407d8e858206334a106ce9919fa37741068d969b4f17848e194f496c32d845a547478e8e1e7a64bc14f18d7494484649b587424d9a3a3c1e709da034434289bc83cf1e7c31a81e72392145421e420584a60b941638e3a83cf1e7c24a865103ce112c64b41e78e8e079c3cf84950ca226d42258e851d9e16242cd8599079a081493392df243253b4a188bcd02ee01c496b4ba180e601d498349b58e8e1a140f3879f0d2218e431a86510896053c2c4859b0b3241741e6827b040e1d843868ba11d6e26d407e90ae974300e401e801f185230f45d08c6b01b2008c01b47478f3e1254328844b0e8e325e21391a90b820f542cc814e8e8f112c0f3879f0d2218e431a847f1b4e3b3c28b85890b3230e41e68eb70e8e325c90f928a9d9f19440a74bff91922ffa742d265029d369e3cf843f24b6112c0f386910c7218d4328814f0b1216641e68da71bee499c90c94310ffe15a491e815b0971369e2cd858918a709ec1034bff9b4e104c76741e78f3e18e43288bff0d0a1a04742814f0912079c6298a85050d3a163cf8bff0d0a1a0488d865103d207dc0a78c53137a2a1696a8a8520f936ae0a4815b0fe5082e2c4859b041536468c4828a97ff)) (q (ReplayFast.packedGroup 6 0x3ca46ec5170a2a159c2cc858904ee237469387611f3e2eec51a8d8b1b59237628b85150ace240446e8c6f188a1f9a5d9c47d09221a6c12e86851765022630b86851562123c7cb8c2d257a4484044907c985b00f419a89a30ec230b429189ae9767185c55885170a2a159c6c5921c91bb145c28a85671202487246acbdb00be0a2a272cbb309ca235446e4e0f8b92383a7a2c1cb2a51107e286841e9e8306a47ce4edd8c96505a768c06501e939e62d68fb6875b16ac1d640c781a6031a11ac5a9297d017e02f823498d731ac8594e11834238422b2c56502f1069e0d392209c973f847ed4e498b9a4f0a6ddc0d729951f6e1c687da9b0f16ac9f34d5b85ea431a3c1c5d10f05097e059825e9a8700b493e441395c6104c55a4d2599b2076c6dd4c9597e2044c65b4bf39b0e04546a044d19a86046c08b8d2485e341c473542eb81fa03e45be418389ca2354268416b830605ac17882eb13e92a069db8e4a94674b3c724425d84ee09722f7d35b17e511f624884351e861a6a12eca810bde097423e844b0bde3ce48248a3288fb112c248848f086a02f489083bf23520f242748d5b00aa459c1f792c11e82481c73c81ef08fa04d45e68c9515ca311c8928a7b1975356e274813f08d6455c206859123fd333e76e92bb1da1311e96081ef07d51d1e01480231ab517be538864f199e10d424784910d3613aca0e844b029e3d1479c81b10bde483c62384ff0e8e2ef46194fe785be4b02667ca8104ba0e348d48fe722412a0612e9165150245f4519825d22ca333a8bec491199e1a728b9c591029d333e32784910896123c0a78517241e333c623516584ba2a0495e8427008202e4274813f08d641f40a791578b2616742064a8189220974540869d157d45362c5859d07a92a063278a80a27713ac34450c189d21014235813e9fcf124486083ef0d3613a47f38135257d4306274813f08d626bc34d4ecd827a11a40a1425d84ba017401594fd01e9097612e8057218213a407a8ecd0ca642cc8ff50c184ba015c24791a9089603d416c8f3900f5021e10b808684bb430412e90498cd616245abc64f029d28ce25c8cb1195e053a12ec491086a43042258b570a2e1454657922928fa268c5194087814a021c824825c9dcb2b947728e4ea26704cc4de50c1a18204bc0948286a247124434d4f9f81723e7a86ec4052166118a860c49128321a6a859c5990b221022827c4e908091ffe32987fea0471c144bf84c5123126a64828253135140561d0939b08053d5e0828d1e9d9b015c9bf82d901e939e661a8c37029d2d5e13d814f22ba162c2cf8b569c9340cc03b4b2b93b22caa71bc3a1260d351e59d84b11629337e4ba825113a932567908fbf224605947244c31814602bc6a3495b99be256c4ba4b218896268c07a814f00ca162c1ea43b387663b9c68c83b11d9908d611a8f5695e30c1401a45ef8a2e483c2f7491f923e38dc18c8e788bdf325461885ef19652aee578917316422cd255bcab715753e3e8c2923725be4b041d094928e6b3e1c7c78734a013146428b85990b2253ca762cab5153e135c54e4d0997d23a9c7aa91c094ef29dc6fa43b3876634241d78d1087670ecc1da8ec4999f03f40829009199d403625b84ab13953a9e75380fd020a335248bc25304ae245a131c26304c20132804d1651991401e80380fb020e3802803cddf01fa3a926c9c0d901a6364a37dc6fb04b93d5665580fd17d53ce661e814f0b1616741e64ea79a3203e47004e75a3d246548a64e259c4a03ec0838be69c4b316c07e8bd49b6b0e8460883cc9913316407d8be4952f487c7124a779b8e17bc7014905920a322251aca77152e154c66b4a3394664a3c2538a5f0a962982519ca330a9628d267fc4ab19fd1ec63d8915c82f305e48db44ad941e12b450f4d8d8b4e16b449e4163802a058c79f40ff81fe044c08c8d7c9b0302e485945bb8b7604340898db4957f3ce468e80f91c092aee55f8aba9a030f542d081651f4533361c893850acd079e21f83d68137079c04d86890b223b3a58cc3912029281e08e81191a590f761ee8b19140d32f6627890082df408c0b74c7f815e32f22e1d17d275236322ddcd83023238220f3c09b0ca23a9c22481e70b76112c21f85c30896015c22482451b224914929930b24324e6c2c68f55275a50ba2e1c057092a170c8d4900701e1170e61e939b22ba1a2c0998f4a8b77194473a81e783ce38ac75385bb1c2a523427685e10ca230446c080f08b773a9c04d8ecf0b221a2c09984f087af457407941e79d4e19440f3870d029d079e1eb865101363a9c56c8ccd0b8616ec34381e70a2e31fa56cc4491a0219aa0f3c1e7199a12542b581b30c7609f475385bb07ae2b62666c43f0ca2471a505c2cb059e0b1c4a145bb887e026c3288ccd0d150f5e04d904f0c76282c34385bb1d9e16242cd8979201a40241eb82068b771a1c75386510a2a16ec63f4a0ba09e18ec24a865120261a2c2c3859703f6282c8159258a09f194431f8277029e09e41054f558b8231fa6fcd37f0b823d540794df3814602a465f4355882a10641aa4a39a09e28e269ccdf91a720f7c6f9507b9dfe03f470550338b8207bc2d14f8187424ce2772c3171c7136be922844b079d23ce47980f91b5d3a9e04d865108923a140a74c2da57240ca246c48d18593a1665780fd17dd) (q (ReplayFast.packedGroup 6 0x43543b941ab987e0ba40a6417982f20ba417989a082f327bc176898e829b1f2c323414589d2109a044c8cf0822236a030c14d00c2145c01e90eb066a02242488b19028a05e40d88267283606ac3338c3d16c2145428b8d8b247506ae0d891a282f3164428a85170d3a44ec6c5947c828b00f419a85150a2e1a6ca3e91e102f10226030803d066a14542c48517029a0e3405f86d5241a051495992ed09ce06ac0d888ed0cce099c17792b7283642b40448901195a2fb465984ff1d0506ae0a6838d241a051453892b2828b05341c691ad00c243ac11886d5007a0cd428a85170d3232e48f0814502f348ac94841458daa145428b81ab0fb600c460d887e815707043c440618f460534030848f092210d434e825d04c200ac1c19125015610041fc8c2d02f102ae0a6848f04c200ac21a80ab028a30b4999414580c2053424782610706449405b802b04ba124434e80ab028a0d6c1fb83ff02f2089c54d435b89221a740a6835b23ce0d7e5b08abe86b7124434e84470a5212f2130c061028a098412e806109221a740a680ab028a10141af8b1906b632ec0a7435b829a1244202835f1632313c4808e47211e12f4590425d829a02ac12e905b029d0976030814504ba0986233909d23fd097603084910d3a053405583d9028a114487c840508d60d7c58c8d6f0bcd079e6b58db118aa38120bcc0b7005638849a28267070607e4295905e81930d6c00c40ab80c205140a684e90156079c8c380b70126023c13682671eba06a40db8fb3019205e40d784bd164212e48768efe835f0e841e940ab829a2eac055826b09221a7411740c9816e00ac24940ab829a2eac03084e9028a43045dd86990ca24372030c0c900c23b3c27a40618192119c0a684910d3a123c275825d005602dc950813b01560e0c7fb82cd035e09842a281f900c109760a684910d3a051412e8bb11d9a2eee62284bd1775311621a919f22ba0b840fc83d30b3a50ba12ec0c9029a124434e8133175609745ab4bab83ee4db417f82e084bb032409984910d3a051455f8435088e323430c40c9891e0534064825d005638cc950909717550976064814d09221a7412e90ad21f21a3462784e506c73d5c1b1425d8192124434e825d0d1a313c27286119c1203f41b1c4491df909760a684910d3a179c064814d09221a74247814508a208bc05d81f72416534c9b69189002e06dc849949906c609741ee8d6e845f112455f40c9829a10d42478c45005602dc117826b01921844616c26322ba0b82117c14d091e3114248869d028a08bc2f3cb6116ad018629585e700c108be95080b7005608bc16681f707a6098c1d28098845f02dc117826726da30b404c4c4589221a740a693d1215a3114637814e988b05349e88145097a42b421a915d05c203d4616c3a507a52eae7d78a9b84c60b3212ec4f5210609745d54413995e104c20a8a9a976342b476644938926213a1f0c44b07c12d5e25e8abe96433b5428584ff1ddd23ae2d48f93081506d62d48fe4828b05341c6920d235a0e845ab81450b7a06d49768231a24641e20dac64f017e3d04112826d04ce06d40f482dd1a46417c18683eb07e221cc09f4225844a08c42d1414596ae05341c6920d017e103c1618b2125da1a640a288eb097e11846168d57199a12945d883d7157d23ae0a2814d071a48345908b570586333c1c6920d25da1a648d683a1081e092423f8d57188a124458c908f197a23ac2fb94f720c93336124847f199a1fec9a38286988b0d7c2ee840c828b05341c6920d16422d5c2748ccf02892c860a6838d235a48341d08b210d32139c69182671fa60b82590c14d071a483405f8f411f662d5c1ec91ad08a22c8462284911632423c87c8d8b176535be8478a07120243e45d9cdb71766382a590c14d071a48345ab91ad09d22c84667c3ef257d2c860a684e9027e42b415a844916413116117905b07ea4b0c9924b5b8b524c842054b5796ae05341c6920d199e4bb434c802d1ada11ac2a28713235a1124622452ba68e31246388cbb109e14ac5ad4ccf88d611a40a6838d235a48341d08ccf04ce348c067830d0ca6420a691c65125661a0c82f4ccf845e3cca622c14f0922423c6224ccd8b52197c3e087c30efa1a942fa850f0b9223fa0d5c38d035618fa657c417082532567168213042e350235fc70b0d7d32362c5859d07a130d61af8ff29757139465b473381724af21abc73306ad2e3e8168e650232348a23ec47d17d604745c7447d821e044c5d5425d88d23254841414d88920532063c0c1018d079e8288404829b079c23e825d092240a401e85150a2e30d4657947d034600e45de8901169a13fc0a684b3196a31cc2338c8c976311a422880bd235244841e48c2d07b20e841f88df914662fc45e58c55176131be65881051711311665890ff1975281e50394e8985b0fcc7cf41e788fa09740f38465185a532425c8cb10a4d14a61ec83ab08a2423c8928d8b199d079e12e81e704ba11f42948c2d16ae114455f92df097223446d88eeb1c0a35ac5ff83d918a930b6294844b1e7114a623e8b570a522eee25c88dd9962053a294c25d03ce12441c6844b04ba11f446e8425157e0f245dd8529224a362c83d4bbb999a3efc7d94bb398aa35ba46ec38d08fa46a455f447d84ba11f42c884910d361a745d992ed0d1e11a446e8a3585b6) (ReplayFast.packedGroup 6 0xb4e20f850905a50f0e686850b1a290e1e03b83c3002a4cfa199c38707020cca20fc2d30a163ac217fc50d1bf90b4e75c850d1d650a9630d911484531874319415180760b4c0a891e9232a107c1148b4312ea095c44d887f05a24f22114c2d302a20a9411489c722b908a60a882d323d2465433882a52626169420f84cd0b0e037c9ba844f04ae4c4417f873d05c6172431484331fbe135c39a87cb0a923e942518399155a30ec114854285ff095c61d814904ce0bfc474473d953a1b2c2578ae6889f47a48ca937501be133458b8aaf1602113c257806d12c23462266c96f12c625744a585c90732236c85f444f95fe2c5c55788f90c5210cc1cc876726f1107e5288a5d14ea28c42668a6e854b4c4c33891e9232a1694152873d083e28845a1889b12ea21fc1638898883f107c22782d110ea223c50789fb143612bc44cc2572791223e16880e906622c5a43ac0690a591cf606f9375089e288444d887f058e33f2227c41f089e283c50489fb143613361cc84af29c9113e17490f1201e1f4c22783ad1d8a53fa227caff10ea2c5a20fc92d12c6257446d82e9058e4432152ca5114ba27a453a8a6b127628c453783990a2206fc78641df820a3a2a0a8c2d3083e24cc33891950b1e05444b08caf03be3c7c17f82670a06142418f8e6283bf32bc4f082d112b50546338858d0b0e46548f49313099a13cc8dc8caf07f6278439e8427054a113c4e380f101be01740a8840d070210bc8d6804702fa077a1fdc3fb150505462798caf232a0542152c2a529b505460a885090626226444788910866228a4f0cef1063e0c741fd8e5f242e3a02499c41f05a627844994a2f89962d724f0c6710b1e0ae24b0cc1302664c42499c41f05a613cc266919523d232bca6888e702063462473c4b5095628ba39ec67123d2109c2c685871cea48bc890441f85a632f40ad841e8e53502439744d3858a43c407c8330883f107c4f389e513ea47a44f084d313dd107e08591e9232a107c52d8a691476251454584c112c1107e8ca91e9262632ec65784ef07b2107c5278a53126e28b44738a56883f32bc25f86710b4a46548f49313126606fc6918c570e5210cc25383991d3e323420f873c8e53298c20b84b50e51348e5178a37095640e2666c5c9290124ce49c8d231265315e52f8a79094e0e6462b8f0c997732ec66682cb1272348e49f84d3894e134a666c2cb126d32ee1658932988b311465d4cbd85a64c4c33885bf199932be6578cbc999b13cc3c98ccd0d35333e12091b4999b034459fc29f28f6446a505c4131685276659f8dd68f271e4c4ec49319262282c49282d713e532f674f85031d4932ee74f850d1d312a0e54185030a0a3b7a1fdc4ff07f532be27f8cae98f304cc09689bc988b14242858e96985b133c2658a3c97db14346874b2b838a0062541cee70a1a3bc24eccef50a063bf23c9c4ff15050fee284850b1dc10b4e3c983fb0d323aa45f68b2b05a63bf427989d91d520c7c9c4943e96571a640e38b2b057213ca595c1c716563bf25f6cef51d52140c2868efd1dd613cc27783f11a36040c0768d1d017a01dc7c4918c96ff51644ecca7305ae24ea169d04312b60b4c81e4967a89e29ba1fdc10712ce1e4c25c8a390d3227641fd84b101fa04144b18b171bc6340c12b93351c890fee0e383fb1d562cae15c855a87f717040e38ea301b60eac32984f309de2f6c1ec8f891aa20fc41fd80a31d3a3a545ba84571b3604b415f49d98d3228e45818b1b1692135c755906501fa378c0998e8f1e2e51124b3cc2d096e31bc4ec879309561a6454184f305a2259c588d3af02664eb2541c5091ded1e4e63c8bed188a2a0c5bf89f318f21e4a541cb7f188a31e45418bec93b327645958b1095072a0c1638a6695072a0c1638a58950728a421994550f2652a44628b9d29020bcc2e785d5134a2a0c1ae8a4a98f331145bf8c790956284a63ccb7f18f230b2657c5091d412cae2608b2a98f32dfc6228c78991b14442d38f0c98f30b1c637c4ab14cd31165bf84b717da12dc6228c6f0f271a6477a83130a1a140c75e8eeb1dfa1e4c27984ef1db204cc09c813b07b236c422b81e698df1a644fa89e713ca2ce488e89f0988b12dc1678bec985b1a642848ea2983712c458e4b7f923a2dfa5f6c6991d512eeea2689e917570b3c5394b7f96fe2eaa5d8c4b1141d2eae34b8ea901fa04146f186cd1a052dfe0b8944d16f3294452e8a7514e62c962588b3890cf219c5104b198a0a142c75d433b807a0cec6398bfc95db4b0403d917900b61022564c0f916fd2a6e2248ea694e327bc0748a62947329742588a7280e701cc2b4498f9c1203f477e48ed896e12ac59248db92c612bc4a5489b956a12bc58e487f956a01b44ba42139cb238bc1098eb48fb712ac25a8aa48f6b2b0c2088aec813f418c04f47a3802a4dac04c4791807a0ed41d78b788f131a743c844ad895a27ea3b9ca1b14de0ba45a144b3947212a42598a2e8caf31e473b94028bcf0dc41bb8ec0822b179c08b81151aa5179e6d0811b1a5115162a28117021a37a22a2cd7d02223682295c0af015233aa294c03d06ee0db4645449382961f9a223c02b006210121ffc6911f610fde18389bc87a70ba4176889a8707197c32b865c86b70b94a5b4261860a2b2212ecfa70cba1ee47e78f050f6908c61718ac8844f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18a47078a0905e626fa131c09304c521de6d18b690b523f8c43b91fa91bb12f425c8e8511b933f65bf8b1117752da62e4913c909f327c32f47b585d2490433e4797953e258c4e2949528be504a244ca0f143e28244c584b109111db63b6946716062c6c7b789d28edb0a8c52e8a51147236dc3b64725a08e2c5a131c5e504c64462353c08b026649421d9c5c915de2c0c1d9868d95de12c458143b38b523f421d3c6290b92520433b8d61163507ee68181051d5106be8478a168117022c0d7809b15fe2c5c0fd93a5143507ee1d38b41096229bc16a941d139e0b940e080e9055e07ec79e822589aa2b720d7c08b01362bfc06f8a6f074e2d0416a941d139e089458b8267086612c40d781fb155e2b7426a94cf1e7a3eac9eb87c314363abc1818b2f21c61a321d3c691235d089606f8a6f283a273c16a8b17096207ec56e84d51e7a4f5c50d83030d1a18e448f41fb94de50744e791f50e4a286a0d7c4b105aa4e8c3b78fab201e1f0c9eb8eaf14361edc597408b8116193c0fd83b3035e1a9c2de83a11c5e099c0498fd90286370411241af83f6022c0d783b30c9e11241d385bd074233f46e743a788920ecc24a808b03f646b41d391950f2e19c21d3c3b3092a07ec8d6844701160b7c1338fd901260d741d3479784ce16347ec448985da1e5a1d9c4950116193c0fd8ab307662a6c05d8abb0c9e12ec21d807d036218621d9cab3241a037c0d7844908960f3c1d98a9d153e2ad43da8a94835f42b405d91e92319022e0fd869901162da424a861120862ce45598489207a35ec16a8df9035e2afc7ae8011109d06be12484a51af22d6c20781ae9af7172443e884e9af312541e38447109d2da625e84b9157e2d8468d4489817e02ec55f81af0979022e0fd8699092a12240458b69030a48444274d6f8d320d8c8568eab0892041c77e4b6983f61254244869901162aac5b484491add06be1d081af1fb2099a5b4c057087e457407a4aab8d32368495e918d1555022e05f80bb06c62aac8cf808a955712f41f08ec489131a649068ab315560d8c856848901764d1c13e4b4794a229d42708a408c7f48b478e898883f718fc32781fb168e112455d4b4b94a229d452e8a310c5210cc6f5857c968f18fc3278ab3168e12ec1d0844b1af2053c79c81b1258237025a3c63f15661a9e3278495029e16642c890090d4e470a55dcbe9029d256e1908c428c7f1a640fd8611208618fc6fc82d5207918fe0fd861120862b6434c849508922afc742844b087e18fc31d814f18920c847c8463f9672410c34c908f157618fc4ad827b169518fe8478abb156607bc0fe80751696094c4b4863f2941184634c861095b31a6425e8d7b060a2d1a555c02b1b391ffe5598eaa83f707ec3ff864f15b11ffe0fd8aab16fe1ffc722895b1d551ffe55582e1087e1ffa555caab038e2da415c4d7b9b42375c8218e2116712da616c8aaa8c7f3d3c31f4b479b4212e45a390428fff0ad49c687fe955707ec555844901ea018c02b82090c3a17046bd4aab83f6125421f827b01ea018c02b8ac5040e36842c3858b15664c245b441fb8d3207ec5558449087e19c42c4915c95570b6c34c495ba086256c12b8b3883f71a6432781fb089236220fdc6990c9e3ba431c84950cce21cc017814f04f607ec07a85170b2200f490c921d19fa2da45598aab0a3a301a717c64f1c5b06c40a74e2184a625a26fccde301fa11247544deba1463fa26d1caff16862ce46d14de595662bfc5a18b41162e521c3148fe29baf12f425c8e669b9f18648c8843b07a937062c886a7081936de4f48a7505e6266a6d6cfc122b92c2e5288a7514ba2c2c5184da394362c5c7b789ce9b4312f425c8efc9b3f12c4a404d9d80620f744234aab966a2bec5558b13142e521c2578f189b17275453a82e5144135fe93c8b3c9af712e47544d7999fa35be225914d029d21de30f8b1290c7218c43b885510de21f435494e09acb05c487692f89ac316a48ac4d57963a03a4510480d90c621f44068f2d103d354e63584ee98a7314c1664d379d7a36c47438e67024638123b3cb17095e2aba31fd0b11f7e18fa39ec73d09f61d9a616cc2d1bfd34a64828a47082228da691cd1922b91b0601e83350d81346687282c09a2729ec53c947312e1343693286189193185c4b542bda716485c0dbc1b70c85025615e8094811323240444cfd807a0cd44d14cbd8a1a344a65dc5031c1132be0e781248ecf1d9c731440188024c9a3e3ccaf02221f1a657cdeb023634da62bcc5723ae35fc08f8d76993f16a48894c93992604440868d9c9927379408b8d78863b324c6e1831d1b81324e18f8dce991b3aac18f8e6a98af04440868da2985b03e468b4a4d985a296c2648a4c9837367c6bd4ba391fa12c44744b5d9f8243ec00c431186ba0c4259ccb01168525a64b489d496471a4c7554af9886615f24d5c55313552b9e57382d7059e24b2573c9730596287a541c9bf13a62ce44e24a5392962be44b749e198362d22499c6251609236e5918ab483d702fc0f54899817a22648bc48a3836e3d247c0826890eb21d46b2488f911e324a0f5cba303d622668709192911f143464f48758a1a35823dac433073647f23b3c5091cbd1cf673185031cb918ce68c85031a29187608181071a39113e05e918c883f0124a63441388261ed2145c18d0515) (ReplayFast.packedGroup 6 0x1e8485b8631032e03741b78b628a8f0b3c30d85a90cb61efc3b887c10f0a17248fd90cd14da114e2a787a108a618c2244c48910de2d0450d82cf1b460d746f24489851605c42448a1f177616a42e4886711091226145817109122eec58182f12076520c3e687570ee215044e98f0326de4f6c1a585ff0186117a2a0cf2d163512261458171059e16a42e4888505560bc430d90cd091217749fb835d12d112262d485c9168e221222dc55f13b90e260748d9e85170a7c34c80750c81022e5a491c915c501d604580751b220a2ca0a87b0851721dc045c08b01360e242768add15fe01d40b88625097e11fc2448b170866286c074839b09461da43ab845b06a22cdc1a585db0a8e09142a08f531fd2030c42788db139e1a1414543898116026c50d807509121a9c58b80e912660c24045809b00ea122458b8aff048a3adc0b88143236609bc9608f1325de2cdc24b8a9b071213547038add24ee51d43018dca9267026c58b8a1b01d21c94184809b02e246cc9778b37092e0e24703927705be3782353c07502e2022c04d8aff0c4a037c5838b1726b62bfc219847f15ba4b8c1cd84d50946213c3b489cf0eae116c78186a689131224045809b00ea05c457f8b41162e25bc30d84b107c3443c3dc8fcf299e0f82244c08b12660c0c24481c7058124ce045809b00ea05c41c9ca1b162e03a41c9476d8eda2c6a244c48910ef01d46c891df1d9e022a3b6c4d515c1184650784d513fd125652e84d51481122606f808b013601d40b8839395fe2d0450d8b170c360b3c258843309120e4c24e8aaf1f561f0c757952f165e3c8c4b7448989aa0f869ad8adc86c704f41f9814085e31884499418992ce362a045c075011609140c4836320f21124178436380ea1a6a178cabf0cd616fc03e418980ea022c34d90791c5606242778131089219ac70a8c108313091434d9079231a38ac1b18ec508920f82045c08b058606247ea8b7e811701d4122869303123adc04584ef05e2112455f9245089628742448e3700aa36d2244cfc900f10bc603a8171048a062404584bf01be125425284b91b5e2c44985408b80ea09143498eb705e218445598449157e49142258a1d01161012178c0751b22062432991df029d062603a869302e209146c88eb708fe2eec17884bf09de11242448df9157e09ec17081ef03ee491422590f525de287443b907b294240c40c48d64891301d40b88bbb05e212fc18884ef1b22037c5838495147212e41d0848906ba53c4922903089131db424448778622368c43b916116650c466ab89e106211256188849516060e9c5a044958c42186c8a38f110f723e647829483162d0c465828b49163a451c21991ce85e301d434982451d6e11241788ab3062237e455f82e103ee49142258ad9143a4052188c07502e211241788b39207a219c2d48ab3208609146c880df160e2aac80583a1062225a2178c6931dfa2c8c4c78a391ade09dc178408ba02a4b7a03ac47f011612fc03a809b09da125434888dba6522bfc56e8b17139e0e6c219884f0606404c3458b370b0e18ac1a8866b094a4292427ca6f14361c94074877f83820b947b34495811601d4276809b15fe2b7458b8b4114de0b5425894cf1f561f0c7578b2f0ed61e1424a884e8d4f0d4459b4495a11e436c2a487bd166d098e5108d5727a501d613180750c9e06140a7407584c60614582808b097e01d44ba8495087e45722b2c2491efe337a24acb49163a2784219856480eb1a9c3bf844904c62c140458075089612544da84ee892b1a9c2248263030a236c6ab8be7029d04266fa80f91a1d01d624a8b49097e04244f08074821301a45a48a21059e12fc46d8ab5163a355c08490528acb2c745108d57219e54ba03aca21059e21f403a8d57163a01342198565093a2cd47d587c31d5d259e6db944128852586314862715f9180e382896684c71a9c13186030586022c25f91e91f8610ae39285c908551e5e4f482cb12751c9650d82c714dd10ae43182c71412283c2158af88c07098c04587250c0612ec4b046038e4a098c04586a7097e0bec585913f08fe13345b488630f2e2b7c54e89bf0c0612bc7874adf8c5210cc7ef87cf0f9a1f2c37a87571f4a3fa42be80c3135a04f4176807f15bd1e5e57786290f2d2c2e16e915a90c729745288a31101b12bc7ba472584c6022c27786a7097e218c25d83a10e4a0c1440648dd991e25742c28962901b237442a862910191c9623f948511ba4044a4980c316162d2c57f872514352d2e2e48b4b14122f3c4964b4b85d253fc3e787cd0f961bac3ab8f1b191e25744b186291fd12c2e5378a5d14a217247ef86291f7523763278e2d11b9218e6b085c9011612fc43184cd16960b8ca7f87cf0f961bac7d28f1b15f2323c5854b4b88fe022c25f8d6110c613345a580c30d4e40446bc4b4b99fa2d2a6bcc6a7290a218c131864f08922372585ca5d01d22c2a57cca0913f62be45074d6195fe2c5c50d87670ee6443267ec5c9179e2a741d68a08979f18a433b87cd0f961d5c78d8fe908ba283c30791ca91bb368c1338705029e12341758bce90c738bc131c08b19fa1a6404586a7097e218c6fc826305f6194c3bf82cd0b36439430c42638d4e1a646fc808b097e218c277849505c223747918263160629cc58d9047143d098e43b830504c521de6d188770bf6)) (q (ReplayFast.packedGroup 6 0x2c4c8478a9e87672b3c56a853e874f294452e8f2714810cfe3b68b02863b18445044311937e271479389b2861f125452842219606287c58d89d314e62b84074843307361dfa0c4c5cb0b8e2b6a053c5cd0b8e2732049c2e5014d022e179863e8107020c04582db23d20622045c1890756024c582808300ea0c3c58e89e1011625d49bd89d5037a2d2416b85b302162d0c66f85cd08163c9c5ad87c10dd61bd43be81e3221647ac73c806902ce0dec20e87510e9a1b6c35c92e504421c9c2a9831102e1022e0498b050106062418789e101da037c58e8433169225d416b85b3075621f40858b430816022c79387c10f720e842b286eb0dea1df47e787d7093a160c2bd84bf03c617d42f9806b081e0dec20e85491fb21d3419f89d50d7235fc97285dd044205fc2a1431192ea275453a8b4916861a64133916b0faa152413b8644861f024c5a48189160a020c32981c70b821edc16c9389166a275458e89e114ea16bc30f82d50cc21f043dc877d1f9e533c5718f511686174c59e41898126020c5a1818914ea4e7c4ba887f05a2095c16d938929a20c3a0c4c0930106226c58e8b43156a2c1425e818912ea21fc53a869904ae26420c4cb4908662d0c2d581c714ea3d7c3dc8fcf03124e8a187c26719c90bc65818b1b0f5e2b820c4c0df1f8d024e041809305b647a40c4808301260b6c9c4860304ce2da4a688863099a0b4467286cb00da18a476289ad1c820bb4a248e3b051e03e4099831c83d74e4c14641a985f650543d48d228313024c9cf80828127020c329807505e2062457f8b0310aa257416b8aef0d1a102c12e87c1158e1bac3be81eb137e4dec7bf80931726037c0d483b3271609bc25f804906ba420420241eb9606257416b8aff0b5209440de8e7903c6152436589dd211e05c457d899d14a1062631482f103122d04580896f0b660b5c58b843309624354391418985e2020c03a8189227e4e5c06f82c30d3244740b88b79061e40f458d8973074e42a412b85ad094a1e640f593a71a8d0c3e314861b08a60c3c9fc83108313020c17882fb00ea2dfc21594510d32099c88e8e4f02e20bb40c4442b94e617243148a5d20863f8a178d5050105088e16a840a832b3a8c6cd84551d5506260ca89d2830f0b1c82340dd8f363c6c3748c8e818b16ac5b94083830e01d406e8a2110ce27a45048a0f0c52042c50d85c90cee1f3c3e587850efa3e9457c91e920f20b0c34d8083018a1ca449640c589762884504864f036246fc4ff80c503d627b2062d4fb1e8e3c9450b4083944218a42e489e90cee1f2c7d287cd0eae1f3c3be86f50866206c40e898b0312094c822873902ae098c2c1857707360e7c1119421285203140414263a8c2126a0c3c18701ba1a6c83c82f1160a29d46ab8b1d156a10cc9d1876b0ede1bac807826326a225d2178c0dd030e1a6c83c817105e24d4426682cb037e35842e48863075a478c54f43898c9a16021b0caef162a528c5674341938a26fc4d980e90f5d07ae7819197226e0d741c2901906c1061e06e818705860b1c8f48a75208610aa0c3c0dd0c9e01d41a0887d030a2d0c53a90610c32152421884371aae2c7422d89d5060a4d744de8187031a006459e92f1011a073c1c491830bca3ee4096824300ce07ac818445b8b9a094c9eb87150e2e1df47d585f31cf24e8c2d38975156a3c8c59a4389960a2c742198ae315660e6c3de904d09450d061a0830500ea41849ae854902fe06344b0838914a22bf4174878e87130e243b982e90b9229b429a8f790f9a3d8452e438987121e3c8258b14871329bc536878d1f0d0d0606e807516d20624830854907122bfc52889bf03820d0433c8f870f322584a14855f0b4e2bea1c4c18916d218a47c287cb1f4a0d044cd858513890d063e58f1b1f4a1f3c375829f031226240748a5d1b460d0446e82df213d0d063e58f1b0f9e1df44c480e914ba50b45894311962a351c86b41c592c62a7c7918b12832b434c54140dd80ea03740ca8b4914420b3c0e28b3d060a2d0c2e38b4913aa247453a817104a60a2e2a78eda838b0c145a48b4314420b8c4ea81c1038a2cd422d81710c3615d458e41c590f621e4085855514e9065606e82e3032a286c504881f143e17242d486291f0a1f3c3e5877d0d462ec420590e905862b9c50b909121ee07140e48340832b0374171819516822c0c3148f870f963e945398585163506560ca8aff07120b3c0ca8de510de0d746d14195859e037417185a905560c144df890f0c523cdc3dc40dd851605c41788489160a21e443d8a2116922d0c30d85a9059e196c3e087bf0f0a1df43b88311167a153c2e394a327da4e9c9f285330be218c4571817f032a092406e834d0166515c9a6916b13a90c462448b4914420b3c1458171062215042448ab310fa0d722a0c48916920a2c0b8861b14420b3c5a185a90cb61ee479889d51aae4f5c53a44898912150457f8b4114360e2679585cf07122c5a2a0c489051605c42a08a1f13da153c18789e888a716a430d85c92a7247ec3e087bf0f0a1dc4229454189120a2c0b882f10a8e2c0c59d8bbb0a9e3d1c57089c129061f3c3c2877d27da1e840bf834b0a82274c2f2809326b2515c2d08249080e103c2fb454789120a2c0b882f10c3616a4167865b0f821efc3c2877d0ee2151c428885315fa153c9f293ed274e) (ReplayFast.packedGroup 6 0x175416381c4839f3c0c9af832f261107161cd84db01d2039a062c5fd0189070e68181af81f2378a0c5cb4d16a1055e31484b109ae10cc35b4101a26e0d72073d1712a2e1ed2072d18105d2238c78a8f690319031630586050c1a0e2425040a785aa029a061c2c727b9029e258825c813f18ac9ae95031379020e0d0934c80eb020c04f807506064804041809f00ea029c1819310814f0c0c3339209060650547e4915d0f523f0203ac08326b6030c04f80830ca201d418480a715fe28245778afd158e193407485130b8e0e6c0ab81710a9e03144df85e314a20b1c07286f712b903960d885bf2a560b7ca1785671bc1031618480e714a1029e041809f01860c24328807501ca029c2f193b9177e1eac25f869102e218940628101143627b44ff85c70a9e0d44a51839b0f063de44eb879d09764764958892c820310cc0b88625097e03a40808add166e0e6c1a884a30ed61da43c287570435040607482c7086605c425f81010736172c251876b0ede1e1480794a3190a25b40d885bf285e54ac16f8567165a3782080c0e9097e2b6c2e3854f02021dac3c2877d27da47640bf8957051a070c9114101908e127425184a510320e54464896b0b7a168c0e78fc0818b2c5c58a8acf06c2171c2a783510f0e3de43a5879d072e476454f928d12c5029e0c580a7143627b44c589ff063a0e6c062817129462e543c089d71f4a47a41618100818b0e6c21986910c7a03142a493d4814f062c16380e902ae05c40538433139e2b7417281c109aa4ef2053c0a701ce27344d984d5294641341a0418b941e2c5c58a8acf138a0b94129815702e2528c3c08f791e361ba43ce8c8f18fa3db40e241578d224472072c0e50f56297453789e9148229b41878691086603a41cd817109464134a5140e594ba29bc4f48a4114da0c3c4cd8433014e03a41cd83510382128c3b587490f0a3b741f285ed0f79030e04180c315fe2824577935b158e172c0418a510a2e0c2407380e5137d039e16382e503824f74129871c8187020c9ad80830612030a062caf90936129484c40c3813e020c8d984bf0bb6145c15380c5018603969af8f03065e3d0a062c2c30e4a0b1c4ff91e915f227ec062876a818719442ed91b3097e404c3488171054e030c072898b139e26cc1a080e90b960e6c3b5876f018a403c4d68c8509764ac448d40e58866176c8d984bf20261a440b882a713061944072828f02ae286c4ff85cd04a64c241438285086e04dc0c58101025a00643b5877d018a27ec8f480e722023b5c6c685f282030e6c219864b15f2533c25d91e922024ac42518101142e24b42888c8282af03a417281c127ba3d9c38a857707362b741298e4881cb10cc07287150ed64f740d789fe81cb189407287690ede1dc480793dd143627fc06289fb02ae47a2072c4330afa03940d7c39b04c5055e07382292202285a073c5490aa606ba072c9ff15ba2a54172877b09764ac44ab40c38c4a283c58b885f10c22b3c4e285cb05ca094c0e0930908621c749eb835b01ce039413882ad0e421d641919045051e0a440ab82870186117422f8483069d0ab612980c50ef639242d381c4854f29bc4f48a5d148210cc07485cb0736128c3b5876f018a403c5188c8509760886958893a831312c4a258188831b0ab49e6418981d212c41888577093d027e04181890606027c0b8818d15fe2d0458b861b09624eb41f0896e831b027c0c4818d0442020c1818b3b275a25cc581865126b6505430c8ae10d3a29cc3c4843706a2095c1b48e528443063404f8171010606242d4861b06064d6c110948b0cb612c416182d727c6258a110c61b0f821efc3c28771278210720c6c09f01060624181946a813f062404191f5013e2bfc5a08b1715ba12c4a67876b0ed21e143ab8b1723ea2b7426a843310de0c0ca0a8fc9035245747e0818d280e2cda10dd405054d027e0c4808323ea0c0c32894151f9206a43d4861901be3f045df818d014e027c59d8b031636274c19f8ae105e20d44325839b0ed61d243c283e907ca1ef4153821b0bda4f3a04fc08303120c0c3d48fc90ca2505430c8fc1177e06a40c680a700ea43949ab82c323ea16a49f4906126ba26f414f860304ce15240b0812d0be60e9c7ff879b0886111435186570a5e027a0c6d1b3031604b414641898106062450f818d02e22c6c0748b4116060c249ad8ae105e21dac3c294a328d62cea0c6c0831776287c58d80e916060c249ad935d15c20bc4110817f031a1dac4388b3a8623196c3dc8fcf01d212c424f849d0b06183c3874189831205c430d808307260b3c5048a1b141e16a45b783108727102c0b8861b06124d6c1c985a90cb61f043dc87490f0a3f3ca6f869d20260eca20ec5a90c360d8457e8b6f15b506260418bbb0312102e5048a1b141e16a47938311a6b627fa0c4cbbb010601d4328830926b641849ae89bd053e1ea42a4817f01860c442f193b9177e063425f812d026e102c30c84311f82073c121824903122bfc58b8add166e03a436283510ba24df20c4c5a9083a1f043be81890be5107632f84b9013e16e4725440b850641f493f81f71a850c4618889cf162e236453743118b520e9c188825305ca50a42e686f11eed0bc619f82f084430cfc11043b3897e0ecc98a8aef0d1a03a490a43b38b520ecc5b78b1506a21ef4a7d83970a92))) (q (q (ReplayFast.packedGroup 6 0x56c9a645cf872a07bc09e818b0b0b0bec17043e9829e186422183e88797038c07089e6872b0f2c1ca8fe70a6707bc1e0c61d157d0e561e5907923fe0f2c16d839503de062c16183c100fa45e412280d111a213c42f094110cd227642998e3d11f10f061ca81ef07822afa2afc8c3116e120445d45559bda03e46834533915623a446682a711250f2e1ca83c383de062c8a282e086c31e7c4e488c083df47fc1e581ef06c218746974361878607be1e592ad04f609dc0c5836120f24dd430e8075026204cc277810b07b207bc0ad88e686c30f2c0988133255a09ec13b818b09de0f6430e807502160d840f7815b02c90f2e51a83ca8113022432243cb89e60f0e95682770316400417041ef9c463af46b58d1d1d0e07bc6d84395a3fe13ca1b0d30b26fe04421acc13321f100de66d834f01b2335c2f38036845b04f496080d503ce0d642408394840301d4277863d13b107f600f801d1c3a143470f41f18786048e286810881ab0d3c1a0853f0a8a155406a812319a636e40ed800a83df4b9435f92a2822307c403a40839b0a35c46498c1b06f2036c04181110c6d062e16f869d024105961b08a3882430484328861d05be05940fb820103de04840fe82d903ae09dc0c5810b09d61b3403a822d1dca0d847338e231c1a3af41e58d37026e35aa1e5c0a3042e1bea116c6510d0e157c116418b8ca23d2c29391c111a218c47338e871c0a4234190868c8243048416f816503fa07dc0c58277088612f41e583c7089214cc22891ff186e303464d8c811892329c057832101b200740cd83730a1a20bc4084533897a0f1c03a85850c31062e299812105be059416c84bd09e60f1c22491ff17e2329c64d850d1d050486299859523fe075c16f816503ee07f410081ef04ee14cc0c5810b0b2a01d427783d917b6173c6eb84b91d0e35ac7068321010e3af409c81208b9f0e8481983f113b2112c5d04121897235ac6d88e051862364c090418b8b2a062c279459597e203f4658418b89ea12fc29391c111a2062c31882e30dcd14ce0b2845f85b21b320f8c24513b105960f881650783110c7a141f183e207e40b2865105b22afc07984eb00ea50bc2ca822d829e27620f8cabf05be059413d827703ae1b8c0858133025a13ac03a8ee506c21b9a0b2c6f10c2207a40fc81f105be14cc2b28165097a117c79183a109de480c2b386f70be5059605f8f4d097a0ef41e085a307e246642168233195e08b402281651dd914ce37882d905be09dc30881f903e2075c07984bd021604cc09685cf0df250bc1f8853309dd1be66068c4918e22f2c6ca800a8def344c0ad8d648de30b6455f82770de204cc09682868de303cc55f4595817e0fc42ca84268c2318443788abe88bf12f42e0845e8de3159430e461185b20b7c37884bd04f61842378c2df04f609dc16c81d70dc6042c099812d01ea2b1425c86e79d0e388c6d88ebd01a6002a371c2d901e5192e221915c867f0cfc97e4111822e04446b9463799e237422bac5750c9618dc6df80f919c51b6e28a85170ace1a6c65c86cb977a056c689461d888618620f5c1eb050d07ee30e81fa81e3019407846c598e60cec64546b79d0642340a5815b0d191a9e8028dfe8d1b03a445c467991ce22ea33bcc7318a1198634092328cb7079c2c08dfc8c9b0f1c918464b9a7603e465f464597fe23e231fc061013517ce69080f91c15144e289810301f633420e1c5f303850a965f080f916f5079e07e810519a1062e22883d911a218c40f388d108a20f6425e83c7186a3c842b38bb31202062c4b8890d120616bc152463d87e22262318cba30c4b12ac25b88f0841b083407680188c232b1407a45f78c9e20ec92786188be703ec0818cd88bdb375407c8cf48bab476c78f45d3818e378a2e8ccbd01f240122e7c44d1da20f422d9c8ed168212c458b458599361434653458181f234522becdb11c623a1c73386371ad515d66c180f9198d15965f880f917110e4e1c9889a8abf02f43714555998603e46be45478c5e4ba2205d1750a06102a15bc653056d150e40589708193111c06484048a8300946dd41b783ee1d4c0db94d28a7f37a429ac0f91a090f0e6fe80f907850a5605c829486fb14d41be8ee306ee3b0a29ac3790a69144e2898dda8a6b0dcc1bd8eca86fb0dd41be8ec68a6704cc7bd451381f233ea26dc50d1bb5058e0b08162890706c424144cd8a1a2f1a209c41314151286694890514dd125601480231a9912263ed87668907071c2df923f21fa168a22fc44d07a11176552841115a1116e27787fe83570b1c0d542dd85ba47a2229c4b5095627e2215c4271d35107620a87648817143474d43e9884e27621f0c4ab187d0f361288b5a876712aca6743a78cce38021d2c6210c361d8a1cbcea11dee199c7784395896e12ac5944393896a12ac55443899232298a1b4c4b70c361be2055c5cd01550d8625b8c6e86bb12ac666435b86420d021a8d0c9079a0e94196804900ed0d3e1a7810501fa33221a7cdc701f233aa1a0ccf3020a03f4665433f81f6040c664431d8dde253a187c24d12bd0bc6176922d1eca1f22156c2d71e4d0a9e0df93b30dce3f3c7988f3a852316b40df80e9055212bc1cc806d1f95098e1cc88df059603120c3c4d7030d097616382cb127108a6128899683c716b412881bd03c5086e18293de838b) (ReplayFast.packedGroup 6 0xcd42248c3d17d2022496f8ab324b604fa044c067004e07bc059844917d200f419a8c3d201203448c28b8f01121a4427240b380ce009c80485910d1211245598be880cf019c05980270892062c11791328167019c03a8027007a0cd42c481ef0166112461e86710eba32220f7c03d066a112412140b38222009c152806704f607bc31c803d066a4174316801f0a2a0bbc04d86850d2252142d98449091a48746209017247a324448380b301b220cc2ae42ef8d323f9c6a942a5807a0cd45b084491e71019e013806701a207bc31c8449031602846358fa909ed090e61e870c83df2bdc088c027007a0cd42c48635089219ac61e8c1e811f11242cc9009007a0cd42c4808f11a60f4425c8ca8811f184c80488d30892454455d4089919602246484067804e00f419a844929da30f496f8c6a804f00f419a859b0b120444047802701420a7c320864300ce328c1c786d50086011c0d981ad05de081c13e81ef23be49320f7d0f926b9019e01e83350b32185c2c48ca107a242cc8b1847500ea034453e88e1158e2a7439b89db02322ea2013c08f022218b42cc86170b360a940c5929703de199c25e86c104ee190c6518191233606b40138bcd00ce1d54835847501a1009e01e83750c2e145c28c84770072009c9788a7d06b507be13b8640811f04442c885990c2e184c04780a1243225ec0228031156229f420688c910aa1934650408f8222184c0f78643011e0d44464408f8c2e3284121807508ea11dc8b18bcd011e42ca121c61704862f34068805508ea42cc8b14243994216442cc86170a2e146423b92f1080629f48c28b8f11c107be13b8279223504460f78243053e190c088803b06b212f43608ca3036609f21acc5150a3606c437e4111853e190c0f78359025a04421acc29f0c8609ec32081ef0486028401e83350b3614542c4851706c60e3c36a8ca312f23d342168ccf040e31fc0c882ef075612ec1ac8699114a03546398b9f16ee2ff46138c6902362eba1b1c29f0c8207bc121803d066a1664309858907a220b4464435b807a007c19ec0db09150a0e2ea9066848743bc8a88b110d9907be14f86410486062c94b86670c86166c2c481ef0daa1a643428c5283df0a7c121818b0c824a5c33381ee8487184c464829f0c86190428a851b0e860a7c3218351094a145428d8243067a09f4584876102220a0c81b433d8b360afc2a485150a360cf413e8167161230e41ad80e113e641544f5435ba15e4a1c45d4351878e1aca121c29f0c8619042c8859b0ec2247434281b70486248c142433d8b360afc5e9908d059e4192175c4cb099e2112013c027004a2eda10ac21517e50a9e16582a684cb0114020842e845b03ec353413987e213ba046c0f323163c7a02fc17110d615344364037806e164430b85150a2e08b436d856703e206c416d805f04ca199c345813904ee11242fb808c84cb145428b8567005a1b2c90e405f806e07c416d81b10a2a145c2b386db045a1644117866725121a2c02f830704ee1124273826724d241e421388f312e108be0168a85007508b613b8037158200dc0f885150a2e159c11686672452344c65c422d806e07c4814925d050d07c628a85170d3a1b2ca3e41ef807a0cd42cc858907a212f20e7c045008615b20c5c2eb17ca04145b24111a49206b414440d581a603645dc408d81e605c47418bd881073d64142405f8272034201bc18b006e193c8124037a3fe00dc01581ef0222062c0e7868500be199c69182e080bf04440e78685031600dc96081ef04ee09ec0a7861900be01d409b84ed0106199484a852f01aa099c05b8265011a44ba06ac34f01aa0d6c2558a3f14be29945318b85149d020e16692a10459017e08881cf03de062c01b8619029e09ec13b868503e20b6c33292c10a4e425466d84f107fa0fcc1fc8bdb080233a402f834f045e0d6c04141f18056346417041cf831600dc088869705b6199413b84f3026e04ec46a84ee806f47fc088803705b61a7201bc33d00ea04440c582e10cca199c0f783630d021a142769485006e22647de9411259e0d4403b8569048a44048aa841f1de6344c13b86570a1610f201bc11106c607bc19e94310d0a5214276818b05c21a0403a86650cce09dc13d9095029e18642978437006e099c4c981cf079e07c42b38489096a2adc779403786820d3c1ad8037079e239c0f84037869e31fc213918f07aa42d42d08fa307124da425585670a7e1d1c01b43638d36044219ec11109e61a1413b8527050d08be1a780d506b6157c0f34201a34a42aa0f7c1ef05b6044433286610d3507f647f88ab05d222ea0f7c69d02230e54088813b03de09dc7bd41ef872a01d40c58111258207bc55f8443089207f47a184ee83fb4b0409d8137185a0d8c2e84111872a0444067839500ea07f427683c320f20fa20fec39503de062c0fe9079045e0f0430e8200845f091403e822e83fb00cc1ca8075022204e401681ef03160b84166937b0a42165c2d081d321ca14cc277857104ee09ec9848f21003215a419e83ed0ace099c0fe8e7f06fa38446a28ee501b24d322b8d117248a101a299c18b05c20e540f7945d16ad04460f78395022204f40c590790b0904468ff8033072a062c16180750b9e09dc13d853316c201f48bc8d450092011c1228111173639fc22680d91d7e07f4297857106fa)) (q (ReplayFast.packedGroup 6 0x245c1148936822f044c08c8d7481cb315c08991d71aed035606a811f0f8d03563e38113023a34ca063c0050c3102ce002915c81430b2c14840938bae0bc2047c47f0e79023616480e48017034c005408380d237ca013c5cd004d019e162833080bf106c1aa404b895e26c2005c117001500f6164809280770dbc63340398d022db2013c2e51ed500862558b9c800b00ec0178005039e00f419a80270c2623246c884510042012c28b851500be020c4d18551075600e40338031020e055401b8676810712d4041404b807600b401c8005039e00c40178027007a0cd45e48c8b01a6012c1d589a30aa231ca025c03b000a184c01388c91b2211440108067097e010400880790141008600281cf006214a40168039005e0084013803d003e2f0c60a8c87195a034c0cc83270a620d5c350403b8076009c01e8335018e268c90c804b01aa13fc013808d17d100ee02580c7007602cc04784ff01430014083810516e200dc5c0408f804e00f428a80a1076a12bc0838b7104f6023c589403b818e012c01d81590f220284285849882b3009c0028589097206c4338807d048a018424440b3816645e2063c02704864872059c1b10971012e01d8027000a00f400f83350072090c656837700960eac61e89a3071a491405e921908a201345f2819101662f0c01280d32136031a059c451004e00f42348523179a32a4643805525760f8c5d2404b804e00ec1218cad00960e345c68159004e012c01d8243195a02cc0b78047257905be28a85890a3614640be827b1319056601c8027007a0cd405e844f24624b7c8bc804d17ca0f645d281d7032205dc087916d202e05bc60140b3804e00f419a90170315012e01d80271922090c01e81590166012c1d88b7d03de0232025c027009632b20acc027195a03560028bbc811b009c002803717a1020e00285150a2e210c420854d107d012e00285170a2a2adc55c92fb157900ee01d802785de06c401380670082004403b804a80cf00140e78031005a185c28a85171562364453e885b10aa215c42c854d0541012e013804100860114002859b006e4a5c1418e7a804f009c025808d0362020c00290b904cd012e04680830cce06c406a883b0892090c013803d066a162428d8067267e012c023926c8107090c04140d58892090c013800519422ef406a8c610676040c90d40d5800a090c013844919422ef4935808c80cf166c2c482090a2a080c0ee806701aa0c7c49e893b007a0a842818c00811b090c19c8083804e00142248cb5197232942818bbc804f009c00282a5010609f486f81b103e1020e0418027011a06c490b408d800a1a7413c8083054a090c046883b02b1023613c82a5041648641174083854a090c013858905de06c433680830892437c94b80050d36099c92e8185011a040ca0d929500e9020e8f4939c804f0bbc12181d903621624152866d1076001428a925d004e09e40414027800a145428b8203004e019c689921283b30bbc12182a50892162433681b10b2200142cd85150a2e49740ec8279047e30e46898c332502180a0ecc0050a2a145c0138d13186631849408c0903b224ea19dc00524722e645de4339800a1a72177c00503e10a9600280368487001492f4027a2f6009c61141858d82001401e83350a2a145c8bb818518c22adc55c422f98c603ec5f741dd98ba00f428a8cb3170227f4603418b8b3614542c482071fde24f20c2c03d17f214746304159807a14546318cb9170e27f46054111896646c206ac1d903ba2d9a050c5150a2e2ab45574067807a14545b88bf913ee3182028c8011071009e8bd831f18950016013803d066a16442cc86170c2614542c485170a361464033838d000a014494b80a1089212441ea80d50c7218d45c6827d1a1a4cfc0218047003210b47b192d5167d0356013800500a211240fd4051800a009c2248bd1243211e401380670a2e1464a7880bd000a11245e8918d075600e490c802f004200f402888970daa1544044807502aa1b12044cdab092620c2028c005004e019c2248bd12432010c02b897b017a16442cd8f3f20ea09e46154005804e019c1c6803d066a16442cc85890a2e146424894f1089200141ea8051045e470a028c03d0a2e1464013849129e2019c22480050d620db413d8277066a16642c483d5003e00e493780d5011218d45c6923b00a2023c35586df0671023e01e8335202e14740828b668113009c0028517007a019c22483350b3216241ea8515199e325a002c00508be43ba002c02700ce0e3424884490a2e1464a78803d0b22166430b8613000a2aec04486890136496c34891a9238616cc1ec83ab190e2ba495d40898b2216645598761081900160138067071a124422480bd0a2e1464a78862d011218e431a808f03621a4403e807722fe13cc1d58011032201d413d921d258214a40ac815502b60012047c0270112019c1c68491011e1a6427691a8800b00f419d80050929023e013863901a23ea42794089804e11247424067804e1244013803d066a16642c4808907a2019c2248671097231640818b7c80cf009c044803d066a16642c483d100ce044428a85170892023c03a80b30f2212ac5518aa5154220f42a5921c816732a42828c90811f009c04485890892062c033859101e643e4879868f011e0612044c61700ce009c0f79009007a) (q (ReplayFast.packedGroup 6 0x16b412b81d700ce4ee401e88a104ce05c417280dd274e23a40798e8301d63722033c093115606fc16888f90b5a095c0eb87f10fde23fc0fe82470b920eb403380dd0e3e23dc035872f0bea064c1918549034a103c1bd871502a6465c37a89df1142099c18693b0807b024c45588f90fe21fbc9dc88a1031a0b9447e803d01fa4f12123c8f9115623fc0fe8fb51e3a064a049c2d111f216b412b81d7056623fc12388a104ce0bb4082869b01660be433a8f0901261cd4147817f0a920a24321846501a10be6159824711f2095c0eb8267020a1a6434d80b30ca60b6c14f83b5087e475459f424785f2091c47b42f991f20acc47f85c905a2095c5a288fd0d320a2c0b882f9224e2e2a28cc63104450ace159951911f90ace7e988a111f2195416885ad0c62088c3e086eb0efa07848b5949702ce233479088f50a9623dc2ed91b305c60aca269c3f908764472046c631011a23a20c9c2e909a5020e11f855a8067020c6a8804500860104019917f03ae004403c85191a9e00c46ae802f1a8200b469682790a3634f406981070dc235ac1e38d628107146413b8d4e806732fc00d85191a9e00c46ae802f1a8200b4696803304f209dc28d8d3d1aa2064c9a486dd0106034c356451b86da0dbc6ac844b1ad11466016802f051e0a2228bc26d0209145618881c288ab11540654501819e01d2082cc37000a041227bc4490c811396069916e89c711542808bc686370cc403a412987b24b22082ce6701fa04146e68cef22a2399c0838e4501fa37340828cef04ee38e40948d4b0146036418d8c3704f63afc2718d8f025a04ac7358ee509fe3faa271ce6701fa37340838e4504ee38e413d8ebf1c26041467781291a96028c27182b50d99138e71c80d906363b94727829300161c1c0eb86d326fe396c0ae4129986e0c449aa92c1025204bc70981d71b1e002c727431b89c6363c18d8f710232523473544e3821630dc1da41b983723d2226ccbdd1a55060e0c184e489af347c2818d16856706f41288e48804303a401081bb0c0e183c7d5890b0b0615ec15944d581d212ac92a44a39de200dc74f44618a9e152c511412b82560ed2164c02d20e50a4621a81dc846310c40ee422188c2026a0c6c691053e4474836809a82f713a401384b302e212fc0bd9487031905ee25f84eb09d212cc013817b14ba2c5c58982e929fe1f2c351849516360b2430f953882f705c41108a5d162e0ba4a7f87cf0f963c6c3758a5d162e0ba4647896302f60b7c248891c82f705ec88d4221a90e05c40c6c23101d21c4433e87cb1f4a3c6c0c684a315c1063658680e9044229044ab82c7256212940c64221959a07142528220804f13ac27484b3019e29d45718b1d073621e443d8171137a0a7c182903513aa05fc0138b49096200f45a14027937a0b8c14f84bf0c9e0fe414884310c8615245a180271e521bcc4ba8fa5214e4ac2259c4950c5a13ac1988697006e31941638baa8947071453942498f4e44a449e407f84ae135c4aa84d926b6095c4a582531226135c4aa84d900fe037c9bd8927283612cc4a384f712a62d541648559129101fe12b82531226135c4aa84d9283612cc18585e30492138c4938f7d1efe252403f89470866172c26a839b09461dac3a483e7082a252a271c4e309ef095c129891309ae255426c941b09660c2c401824927724d6c3d584bf128e1a444a4894b073610544a88b85172a24f44a68f452379138e12b82531226135c4aa84d9283612cc4a98b5505924d6c4a389490ab2252a26cc2570292223226bc25709b2249c26b84b304a6244c1638949038a42144a394d91119136626b823f0965135e12b815b08a2052403a888c8997172412b85ad256a1e6428585f4835713140d544b3945a056c54e44998d2244e222ec69126a1104622e8417082a2a4a18ec4a11352180c18e841112b209344dc44958c9e0cc2249c443261112363148fdf09ae10cc7fa41c983922caa0c2d103030a2852236d08b08da29a42718a4e89174d743c5911a88db137c26c8a5a81cb315c08f80e4879b17341e64389871224644b244698dde452418e44638b5616d449f445f81c64082217c1171bbd08ee844823b046d107e07180e9115d0016002861c883700143254121800a048215bc005056d10360028462880300146d643f9800a53221f5c00511310fa60028c4687af001451943d1800a40ca1e5c00507ad0f0e002941083ff00140ff43c1800a1b6211bc005046d07d600281f4876b00142934395800a50ba1bec00517810bde00282f6829f00140a74363800a3e221adc00526550d660028fdc86af00148df4355800a42521a8c005259d0cee00283ea846700141194339800a4b82198c00523fd0c4600291c085e300148ce42ef800a3e82152c00512f90a860029068852f00142364291800a3d6a141c0050b45098e06f937a848b355403a424381c60a5a11fc00523c908be3db893e845316a430d8208841b1edc0cc420b8dda533473c4209859e0c420c5c1b112e2038c0c5420381d2098a0f8c2cf1ab617ec300947883df038c0708a1283bb00147a141d98796073e34688a8836b482410641b189be188430d8f1126c506660cc82d516bd066644582d71189062e26f81b4830b038c80d417d8f8643a48988a7f13424c5c53c408d81d202320b7c1a30e0105661678a86823b) (ReplayFast.packedGroup 6 0x1040188011005600b40218045002600cc4c1913500f203d4a1887f70ff21fd43f687e10a9e03a469c83ad01ed01e61ac80338d36004e09080310022004c0158033006e0324164806107ba2122019c121005600c42288079011203bc8278215006604fc25b823c806700ac0198121006222044108849059e3a741ef8e94842b0484015803108a201e404480ef209e05c4423843d07b904fe090802b0062114403c808901de413c09f884b082a326c198413f8112111c40b8449059e3aa2077c12109fa00443fd808d01de1f8425b8465059e112483f40899aaa022203cc0792296048401580310cda3044337802d0886112490081dd240a11ea03cc0110082421c03c81c30082010c0228e7a824304fc24a84fd0242307426e41218242085409ec041005600b402180451cf604f210ac121027e099425d9310827f13f40208043008a04fc10a87f71cf608a211ec4ab10d1085609f8215002203d4114c121290908560208045085a04fc10a8121081e13f4017802b00861fec3fe87e10a2e16a42e482cf05562d6c33f87de842b13f49ad822909ce1fdc04687fb0fc21fb43f585a903fa3da44c3413f84ca0104022842d081e13f409f82e726b617843fb87fb0fbe18c41b181930fb904fe0208121005e00ac0218699275a09bc11e8105192a20044074121808200c40158043008a04842168265074204fc09994c104524cc473d82b504da085434c841b09fa0104017802b005a07ec96c82790afa36cc0b242158082010c1328045024239ec15a91e883ab0f3434d413fa0ce04860088121250a075410a84fd008200bc015802d00860114216826505f615940e182e104ee0d5c2f6826d0aea41ba090c1d5042a0b8c0208011005600b40218045085a099417d8abf0b2a45fc97b835721ee0f44186813f09d20f3425f80750242093425b8d1a87a30114020804322fe0e8427e8031005e260c2f0935b0fea15ac1e890af011a189474942fb806200ac34c8685135d075610a80410022004c015802d008a193c17d813f085a09941d083f10b7a0a0c25d92b103a90bee020804524da13f43f387f70082004402192b100ee09bc3ee8257069d09364438823004221a210ac215005600b409f84fd0fce1fdc02080310022010c9d780770fba09bc12b834f089211ec0ad84dc842b0bec10a82e309fa010402180450ffa1f9c27e87f70b9212fc20794ff0f9e1df47c193af0fb9085627e804100860c0c17386850fee1f7c136821480a3093402842eb85d6137228bc4b10fd913f60858dab029620c226ec0750119075618281d4844f089c28744d5892a13ca126c709100a0934407428d805e00b4184828c85cf0c0417343ad89ce13ac3f44215805e00ac0168033075a041410a87e686b30bf43d442e785ce3cd41ac44738e4e1b5c64c4465805600cc018802d1db236c47758e0507be3152223c43508e510f6259881e81ef00b40158031080a1fa45c78011054603da217cbfb1da50f36017802d05130a7c14443ad8082010c10782530a2d0dee2e594b28647130c80e430f8d22190217cc657123e13f421e42ef84ce25fc08242dd85ba0b3c16a89f085bb2a341638a268567295c18789c2848f202c08e8389048e0aa4484408f811e397427f8e5e8553202c08e82511b8a0e22153d3b30f4a52c2123c389163e01fa105c3a1041508a60158031088e26bc132420b8b820a0a101c54302a507f626084d483270b5c1e6418d898a1dac3e78695093506260a4818782b602320abc3510121054e133810481d704346cc40e793d2421453a40dd876a2e3a049c0932562110c0ee4093811a024c0798e8301d6039c16181710292423449d80dd14de4404535855304164ee44cd40dd811a052452e893b211a3a0c0798a3100da12bc03382a70b8a037426e8a410d122bb43338cd281cf193c04680e7076a10ba075c08d097e00dc8f48149211a037449d8a31054e2972073c1490f2d03760468149211a24ec5188a5d14de23ec03684af00ce1dac2f485eb0e821df46c3409385b6507c8f4809304ce180ca68841b1875024e89c82db237216fc9d693af20ce0bba046c03d097e23e4474808d1156024c0b880dd045223f206ec03d012600dc04688ab11d223e432791e90662233447084f30142077444984432561024e474809301ba129431884af0d22426446640dd9176024c0468e83115623a401e84bf01ba1a443d588a101861c5c7d588fb20f2233206ec08d115622ec1638e8311d200f425f88f911fa16a47af81890f7217fca1d409391f223fc2e4808d1d0622ac474803d097e22ec16380e70f6a160c30491e2811b194c19888bb011a23a401e84bf11f21fcc47084f308660bf4049869111fa18c42d48f5f0f723f3c24e80df2a41024e17e803d0fe600dca9281dc811b00f4046823f09e5023617e823f28e101ae248809a807b00f445d4067895e080a01ec06b11ae019c01e889311d20234873823f29aa23fc47084a529cd0236474806b11ae019c47c88fd05aa16a4793823f11c101ae01e889300ce23e45ac88ff00d6172447088e902ae203447e82dd119901ae11f806780ce23fc455806b011a23f2035c8ab00ce193c47f88e9030e0cc44704067915600f444993b911420a4447088e901861c5c8078fab0f8a0aa4033928d1199019e47e851911f100f604988ab11f2))))) (q (q (q (ReplayFast.packedGroup 6 0x3e3201ec3d907da4b941a98e94800f07ec2268e911a060004154800707560ec474e81c3291a503c046814509b9001e0fd8d03035e1124751844d1d220dd400082a91b36034ca46940f09ba1144003872c801b0dcc19b90bd0dbe0644368874f0072057421080bb04b60412003c00d0e75000675582f30552366c755811918ca000401e844b089210fc3378e911d5237e403a81fb00ae11442068e95097203d41d583a3036a4aec09782de80030aa40ca8ea31b363aac08c80d3007a01d423d8001089a3a441ba850680033a8c1548d9b0232034c0128ea903f603f46f1805721864bdc1bf8e9d01620de4243875b0ebe1ae43618aa70002001c7f692cd0322459c6a843bb81b602c45ba42df87c63542154c2df05521402119cc65015e02a40518e451a06354496f8c19077e0f2411942a985523aac179c4ff0a063aa42248ea283eb39cc0ce81f51c350b7e63283b4855331941da812d1bc603f40028ea88547010ca00424fa54e147c64c41f59ce631940cb81a1034a38a472281f51d59092e29294388493010406342198b720d1c903908f043208c61c784250071086610c844303ba0d1c10c84491e4216e49039437211e12ec13d8231123a2e5a118d2c1074245fc870930b25b6228c2b182bf2672101c2f08693020a24c483f8602843316e41a39207211e0e841ea8ff1017a0e3c8bf41df890e114426e41c1811a22e425488c4835701a4a5581de828f4ee40ee846f07ed01be35d806e815712ac0d5406781d212bc231839900ce0b2c48880ab12fe1924179860b0bfa181430693be8157019c165893f12220a8c49882c308c60eac0e082490d22180c24a82a880cf02ac03381470b9a172405085cb0b8e269c08e899505be267a0a3c0ab00ce06fc036839908c612bc0748837106a26842eb824b049e176410c897f148e0abc9ad871524c623043a0814707720eec81340ab895e0e6407480c508c624fc0558910838307042e68399095e03a4288823115d50816102871928ed0f3683c84bb068e303c34d43b385fa014478f432fa612465c78183db02020cbc99b43ad8bc20d8a1c1c5a71355060634c82ee815b060437280ac859313cc164435985fa0bea19ac5090a16357a17dc13d01650be626284df01190bc620a8627099e4712175c69101250b9e254838285cb038c25890ba85bf139c1d442d19316056c4c042c99a120372155c2a302d6229c14642a782d60f4c146414982920232152d24b06f50a761ec84c308550a360b59057118d05de14e817704f90a2e5808b2709822c3a137c63f0cce023a134c5970d063c7a132c4a70732105c865424d806e4ee211ec1a70d1d08a61c48152842b031c1c2853d08e2420205cc5970b1e02e415242058bae5422100c3b51379078e95881e188860fe20e4c04305e1004600881c8836b00440da41d5802241620b3c011040105460088400827f0044389413d80223462090c01116b901ce008807281ef00440a840ef80223bb2064c0110ad1030e0088d6c811300445c84079802253aa028c01121c9013600889c6808b00448a9404380223e8a020c0111f810066008801880730044026403380225292018cda51ca900be6d28e58805b004422690d080572c647594013a77253e4009802b0d3a07741848fff0ca226f49ae848b053e033c3c5863f0c860d5426e81ad088614bc2b59345071e0be2015d35b136e292c52289950056278c34e85a9148a0c244db89bd26ba122c14f8a41019e05fc31f8643130e28f42a487c10c564d2a015cd5527064fa451f809b058624d4258825111d60a2c2a490611491004ea7c93b90d22004c015935b2a3200b41338915005e00c44948a0513fe0b4401940318d220b1c01889bb136600ce2a78e691c8610e431f84fb1cc100c616383090b8e1a440e082e50e3a3934061854f15a500be348935b172e0cac3488b97239a00bc333863f07f600e406784dc805f077434885670b6e110c338402daa324ac416f802d0ace43dc22081dc805b4d6c3289109061200b44c28a051402118431185a718fa1cc43ce402da21200b40ad89b2805b0b1c17282051d1a4664876814f081500aea8c802b26b6278a015c0110026171c348935b149229047ff83092772153c4ca81c1005624d42d682cb04a239e4153879d0f3628ac7bc86e927da078c0f0817f00d2059c14284bb1a023c8414783350f66290a015d35b1492153c311830914820b7ca958a430b4e1cc43ce8a0323d228aa009d35b15b6056c5224011806600ac01881210026101427e8051002213f426e803300220104264802f013600b2019c0330083004427e84dd02b6209a019c033002213f426e802b006204840098405008500ce0228883002213f426e80330081011600884fd1f2a1f2c7d2804509ba0ecc432404589c2010600884fd008a1374020802c80a30a343f4404382b62092016c013024200c4015802d082a10bc26c4033805600c40908013080a004427e82eb10ba1324426402f89fa0a343fb4013802600bc0998033002213f426e8121008a0f3424b80370d4e03ec83f402f805e04f40094041879a125a017c0131622010c020802f04d200cc0288104805f004c008802f05ce2e4c277403383aa0a34009c03300261a143d44033802213cc00884fd09ba04843fb809b13b238d4002401389e6004623c812109fa) (ReplayFast.packedGroup 6 0x42c00940558ce60a9a022c35b02ad00862628020807712c40d8402b8ca6120a014c57f018900961488074803f16f40b3401b817a0e1a005c02900bd000e0018be7174e2b24712810f0ca6193c0e7901f04ee256c61740038006007c1888651001613cc328855b1955002e001801f06222f9c329801b00aa002c04b8e83006e1244447400b803e000c1888cab0006007c188800b18da2f9c09392c1003607dc61786530632073a00fc0032582006c0fb800b2562007c09b802500563d546178319019e194403a8a4d230e40fa015c003003e006c067813700ea00ac0a783fa80574d5496092df0b8202d41f482950f4601ca012c00325be007c09b92c10036002c0fb85c118da3aec13b8657019e01d4737802b07d2293200fc00b003e009400d401f8016050200dc0032582015405a92df1c4a0c440bb801b026e033c8b38343200e39bc03a815b149a108c71b401b80064b0400592b1137a1a7468d400b80064b7c05a92c1015a30641d080790b82002c1eb83e906aa4e6a005c01f01f6000c05a8055007604ec96081350bde02b403c810b03ae401c05484e50d921b740058e2722be385c13c81f31ce2006c71f400ba58205dc60c92df0b8202d413f800b02c609f40c781ed008902b6001801f060a00ea054c0fb1b2d01e600180b500aa007c01d813b258204d42f7810b1c4a3d545e281f704ee30bc00d8c4280770b8c96081d7062248dc7c786530ca2083c11c8185000e305c0ec82d518b64d546028c9d169e11ca003c1ef000d007e0018be7062204d46be813b1c02042c96080551cde007c6e980c704fe4d94020401f851e006c6e381f303ee09f200dc0d3015e068419082930e061c1c36186d3019628bc0ae400b816a3d02001c01f17ce000c29682771ba6006c06b813b001601d401d83211b8e02dc81a80c7298610fc0fc81e9050211ea01dc0030016007c29682771ba6036413d8db9033a334c054810b1fd5002e00f8be70036000c09d800b1c01006e00f80030a5a09dc6e980d904f636e40ce8cd30152042c6f4831705261c1c369815d0036380409b8025937a00da00dcbe70017140c03c4003803e2f9c1da8d7d19a614b413d82771b72374c01d8003015a0d3c0ed800b1bd208e48448df50642067405480d3004a006c5f3934d06f201e2056c22b1f5d000e00f852d04ee374c13d8db9033a2f9c1da800300f100ee00f852d04ee374c13d8db917ce0ed401d8079829e37f201dcd7d1b7a067466980a901a6009400d8003007637d4844820f19321ad4350836b176900ee0af819d06f202b40b4820f1f5e371a001ccd3015235f4069802500360f640018df107de0ff46fa8e0101fe01e422a401f8a5a09dc060801f007602ec56480d71f1a04ec1fe829109e90306296801f006e00ec09d80bb22d2190200fc0bb0b0200ec56480d71d4e03fc00f81090182140c26e40c19592030406bc1350769030614a847a803f007c75380ff09c502e61fa823701720cea058c45f11de284201dcac9029e03e401d8ac9076a04dc319831a807714b42a2801f018214d405d858101ae00ec13b834101f234fc36486c3062e1c2c36785470532335c31680fd02ba14ac058813f021103f601b8632807700ec13b834081772b240a7403b833a09ec01d407986f21b1c0588fec807f185423b403d911203a40708890807703e466e401f81f2330a006c3911f7d001e20f88f080030aa46cd8001000e02ec01e8451003e3a740068e9108961134751907f1d5219bc266808d1bc6015c366813309724824090400d803e3a7401e80bb0002051400382a91b36034c012803b1d461124233848f1d523a5428583af064e003200fc03d08a200040a280070552366c0698025017a01e4748801f007600fc7518467091e00e474a819118e61a841d586c3089e174a03cc03d0176001c000844b089a10a47518ea909d21424046403f86ea0db475184671d2900f60038001007a3a8c22584491d223aa403c850b1d3a02f401f837706da3ab463a8e94807f00f4751800708923aa403c850b1d3a02f41c680390322112c748801f000205141548d9b01a60094357803f0d7a1c6c07e83ab25fe0cdc74a832525a503f601e8ea308923aa403c850b1d3a0e340008145000e0aa46cd92df089e48c46a881291bc501e605d84dc807b02ec0008145000e11fc01d8e91089a3aa407b8509007a023403c84ed06f210a474e40bb800e00041548d9b18ca0434a0783391bc501e61548d9b011a1504276845721923a5201ec03b1d2207d401e8ead00763a440fa844d1d52142400382a907163eb4a0784dc807711fc0008145000e0aa46cd80d306ea03f472280bb007604bc7398195037201e474a907f08ae0c9c63b872d1bc60eac8c641959d5a00f60cf803c828b02c40518e9d1aa20fcc119412f800e02ec63281a5033a065c7568e1b1c5207cc0b0853b07823d6207ec0af0076068407e8e72807711fc00380010552366c069802525361b1c01d850920fe3aa49978de323560304086838125563a5201dc2a91b36034c012929b0ebe0dd400f803b03be3a540858bad281d03f60cd803d84f2386a003c1c303f61124003907f089a3a4475184431a060004154948d1aa2503c01e80fd025d00f61548d9b07da4c3401e412f83ba116a07ec00103f6112463280fd052e3a5207ec2a90696)) (q (ReplayFast.packedGroup 6 0xc1419793d926ba053c3218a6101de293c0bf85491ff63e6c547409181420b2c04840a18d36066c4fa89ef098a094405082d0821f27d426280a193de193c14f8305065e4f649ae814f0c86059c4f6817f0a921e32048c19b01222a2ca5a802119fe049c0bc81691e5502460cd864f066203a40f1864f01de049c1f084ef0f9602441ae810f02cd02460f1864f12fe296c04885e5014228ec2de83a10506072c124419b83c6009403a860304c21a6a01ec1e3031242340a2800b029624ec165803d05d6039a01ec1e30312002c0a5893b007a06660e1827b1a49065e31f864080fb078c327807d00ee16f41a841958c9e0e52093c0e9024e377a0c9c64f0635064665d8c2c81af078c34d82ee8063099c06b402f805e140c018418f83c64cf205cc0b9047506362f0820a8157275c208841301561282087c32f00bd03de4eb82c514a6043c4a38415129d020e32782db029e03da02ac0550105061e1338543030b1a6c082416d8ce216f4213406d80da255c0ad893482d71a4404b416982020f6c2774167a9c63fec52a416384a20b420afc69b0001057617482ed05a1055e22180f6828b0624005814b14b902c649880b0827f197432f85ff0c0215e447182b081af017c082405981e60c448bc939d00f601f406e8d27002e016c02c804909f20c342f2933901ae0d9209dc013148d04d62f18f7c823f2a0408f811b1a9104ce18a824e825f18ec97740098046007435686af0dba1af4004816c8253056c0054127895603a41d38e088243430c07b411982323302088cdd926ea33e2087c41719d903f606082311fad01162f2804481df28bc52784c514b503662d081d303a203ba069c31111a102c6170800080d71454468404b830e002e460804b08fe22e43f1806b011a036405888b7013610cc46384f30b923f7c314848d0f9a1f2c3ab8fa51fd21e5445984bb20f20f3434d8635117a12ac24d82271df60e74069854b0aae002a058c0d9009601ac04680b1116a11fc45c849100c2230c8f488b30b560e6425384171e5e143c463877709ce1d0408883b900d22a6a06cc04b00d6023405888b5117212fc06c8491086a01841d488c323d222fc459854f0b8e239c2d58399082e280c3ce879b1ef21dc47d2873f0d3e0ee42ff80f9274501ae05888b5009611fc462806b097e036424883a9118607043d688be81b3026c236406b918a22e425880b1116a012c45c80d90f723c1407e806b0922231ca3f88b681fb231402588c30d3a0e9446392b3013502c6025847f1172023426180b1116e124446180fd118a07043dd40fd809602c445b80610922023420a88b90986172c23f91e9116616ac253821f0a1e17e413287768163023445c804b08a2026c46384ab29cd012e02580b1118a22e43f287e3011a070406c87c10f721f0c3a4877d1f9e3c14352810f116a03f446385c91fbe191c17c88b71ff622fc11f8fcd0519043e2d4839b0b96130c11a841506f6533c1f383e50a1e068c0528371067903660e088c50b52036432f40fd8bc202c40e0808d118a22e47e780fd052222dc260879524ae22cc0ec8fd306c6227444582670f3e359c0c940fd9f9e02c40e0808d1172139c45b925701be0d640ec404b816218b434e808d021e1ee407e8fcf0f821d04462861b0b5222e409084bf006e08240258001115222cc0cc83ad052213c2090c0b10c5a1a74046810f0f7203f43e0877d118a16a46f390d9081e22fc2a794bc821f231430d85a9117212c432c40fd918e22e478282f9290502c632780fd016212ec4598331011a22e445b843309821e547fe8fab11161f44a71845d118d02c607e80b11172023408788b320f21a444638495116e0d7460981d8821f22e407e808d095616ac1cc8097082e1a4446385c9031a20343a088b7218a0eda07ec0b101fa076408788b3097622e404684ab1bfa12542af410f918622e40468b1f092a22da07ec8c3021e049c07e410f81620d6434d40b19172043c4638111116e0484461812705d6157c05884ab163e22cc25d91e90586128a093c8b920f222cc58f808c824322e408888b7086603cc06f84990d220ffc4459079113a1e7c13385ad11664dd42e681bd073212bc0368b6b15d5044611f80f2821f037c32788b9066222dc1ae808c81fb08fc45b40d9a1d222f410690ae8163023426088b8807b00f40ec82570161035e7fc830c81ab47a41a4408382d60aac458402b9faa020c0e3802b1cda4f8c34c8c8d02223f12041d3e30105006e1e4801a8197050c06a808c818b031456884c11595031626484c315e9030684783470b723f5c1ea838f235102ee19a8874816b0ecc05940ad8c5210cc86a87b90cbe15cc2bb90be8153436c10c4093804a024a04bc66b0b0e19bc0548097006e1a22054c64f00f1025e3378037012e4ac405680b5060a02a205ac26705de041430184b51dfa13141c440ad812e426495880a9060a099c2348104815319ac2c3866f05b6426495880f3157e263c5768182812f025c3278079213219bc01b80a90f2602b40309262812f193c33782db066201d40798096815b1e4c7158b208153193c33790990cd6161c2c68079006e1e4c5908e2b0e660e3482891c280ff122425a807f11cd025e84c866f06be041484c866f0c9e09dc1da8d3715ca369c33c4079829e4472039c50d0775017e08e82b28027) (ReplayFast.packedGroup 6 0x99c0c789930bc6506c24b8017152e311400f81e301ee128200bc0090c9e198c1ca401380420024079800f26b6024c36680131876198c22481950d0247c40174013a3d20024079800f26b6024c36680df002600744b88023002e109c0f1807f063a0e24234805f02221d94036402383c64d6c21384eb2836102c18e8449152d004e00480f303c6003c9ad84270042024c366802309d6506c009831d0712130c68881030539008e00480f303c6003c0498247002f178c00b80f4804300240798d0b001d005e1859076801f0784a2d40098012003c0f081e30a5a19c42de939c801f0024327800f002e00840b583310c9e01d426e855b05910086004800f002e199c2694017831e078c04981710d3641e404b939d089219a4226827b04ee30b429785ed0c5e12142f9400f801209dc007801702d61124187401783c60934133400f8012078c007869b006e025c2248de70976400a007c277001e199c27b400f84ee09ec04b866502fe0fe40f18495031e099c327864306aa0af421b852f07f640ac27793bb008a0062004c1e30c9e0024082800f030a005c333834f04ee05fc010808f1cae02f41f583f10656190a010c009020a005c007866703c60d3c960864f066201d426e84d501b9005e004833f001e061401081e103c619c498985870b7a01f403d8049002e0354090862d03c6193c37f807509ba034402c40218c9e053c004833f03c607843388e570b7a45e2007c009020a003c010833f0046125404d40238d22024c0f18023011e20ec01740238d22024c0f1864f0d020fac72b866309760f0a010c691012600dc137400f801e00760f1801ba28227bc165893e801f0024082800f14e2298c5378dc30956199c6e3400f82b6064c0a44009801200f400781a1001200f4007815b162e05240128088801f078c960864f13de29c449f8a6314de0b2c255800f012e377469a926300360b8c10b8143134200dc3488a8b19fe0cbc795401b812e29bc53184ab03c624fc16580211bd22a2c3428126801f27bc0f18a711076003c25d8066801f02bc0f1893f059620d441b8a6f041e003c6fd8ec90d4e00040aa803704be18b42488e0b025e28646ea400f841e20d441b8a6f0cce376426d926302aa097c6f0863507221a6ca0d84968013078400e8009001e076401e8069012e078c01e92c1003a00240ec800f00521a440cd864f01d224944fa85ad00360fac8bc80bd0bca177c8d4832b13c627b41a28a9905e1006e00e800903b2025c0cd81e3007a4b04007802901d2249412c8255102a204c255820f0c5a03ec0aa801b0d7a014c0bf80ba80371c1c357829b083239f413b8e98801f078c1c480e902c62492004c01d03c600f49608035021602140f08097033612ac69a80a502aa0024048891105a2201c12a82cb1bba003c6fa809f0a0a00dc700400f8b5a078c9608d350046193c20783eb017a490c2e280771bde003c027871501021df435e92f50be100260aa81e3258234d405280970216193c1078029013e0fac8bc80bd248617942168def0656466c1b5801b1c0636e40d1851d0011027e53b8df50c6a0bfa048c19b03c6094449280a1128a408c1024085807a007401a810b03c64b041c48939105620a452e89e704ba083c12a825900d220ec04886671a7602146fd40919bb234c4042c155082a1064395406983c62974960864f012e00a43488a690b920a7c182832f27b2086c063814314c203bc527843109de027c2f2834b07d60752014c09700521a6a01ac1e3258242340a2800b03c6193c0a5893b0c060b2c07382eb0bc623441be8688803b062412b815b003900a61858035028600dc338401d83c6180c4b1892d004a05a2007c023059603a401481bf03c64b0403489d105620b8c08d860f04e609c40058aeb02860e7c1cd839d097e021424e86bd0ed6003c375801d03c900f601e8091038609dc19085ec807b043c048803d03c604cc5388199127d04ce0e1827703c604cc07481991276059c4a281970c7e00dc0c8416783c624ec074802106ba0b8c7bd89368267070c13d82770bda3afc0f1864f045224e4415882914ba083c0bc8259033229a40aa80f919c24d34182832f27b2155453080ef149e04cc1a6853680cf078c1c4806717e9043e04881c303c6059c4928091007a27bc12882d10332279c4f480f902f227d42628d1f021e00da0bcc277032e09320b3c091007a06940f1892f04a60b440e18277060a2b92048c03d03c6193c0488179033e06bc497825302ce0b440f1892d0956199c13b83050cad06be0488179034b095c0d0c15b1435067e0f1892b04ae28420bcc091007a05e40cec15b004905e6048803d0112056c0bc417f8c9e053a0bcc1e312c6095c58b4089858e078c074815b00ea180c0b48257037e2d0c3b982af038a403c56e87d30112526a0b4c07503c625d40e294d912ad024601e81e30336024449f8925127212ac07480a10d362514262820506ba244413089368143078c49c84ab127e1a449ad8941126a10741488936812300f40cd80910d224d6c05089f113de279c4f1825109561074168941b13c9028634882cb014205a4093d35b024e130c09d41698d22193c01b8167800a14b2050c1e326b60e245328a63147e506c04d8a4f099212040f38513006e0e5a048c19b03c6193c34d8091071229a453185c9053e))) (q (q (ReplayFast.packedGroup 6 0xb5400b807f098e29ba01ac05305ae005c03f80e305aa042c01a80430f6e02cc53c8431281900d60ac8052806700cc03f8053002e00ec4b880e30962137c9b187791f563fec0be4033802e01fc07180530962137c0194017802e0a4401a404d8126014201ac017006a0134049807f00a6029e2588051886a031c2248cb0809b005c0258d55006a024c00b84350096014c067847702b200dc0004035821e005a00dc39b098612a416780e90236242a00bc01711ca023400d88ad00a601fc254845f059e029a00dc05300fe005c04684a911ca130400d890d23f202b430f82d70069006e00b88e5011a014c03f84a9098210cc05c85b1119e006c48194dd0f723f3c24e80df06b1005e03f805300ea12a4026935b0152005c52b8a47299e3eac3e194dd14f2006c51b85b1058602d200bc05300ea02a4026807f26b603142548303022202cc218807f00a604f406f849d1f561f0c7af8051002d02a603a815b00a6056403f80750952295c4f78a71014f046c0fe404d80ea01fc145805309520134587809115160b542d88001015216bc30f94dd04121ee45128fcf05b2495c13180fa809b01d403f828b00a612a402691f9015a187c16a8a7902b20b5c117404d80ea01fc14580530952295c16a8119014e1aa41768ffb009a3caa054cac300362d4a03fca6302b62c5a02bc0530b5e327c00d8b2e80a3006c883404d938604045654043831224fa00dc07f1e423c8c02680430036110c13d80c70ca2057c054814d018a317a021cf2102ea423c0d9804301f9013602890db00fe423c79180a92342194c7908175068e16e4059804301b20324141804d04ea030421d864101221a0434182c101da04ca026cf2102ea014486d807f211e3c8c05491a101920d1c02180b30b72013402b844307a90146329807f211e16e4065856102060cb429c80b300a20a0a081c0530b723c841a3807f1e4605d44b880cb0ca6025c02180d90506176c2ef82ef04522c9401840cb9e4205d484781b3068e15bc1c7838505460364064805704f60afa03fcf7306621944791810f0ca2024c00f405380fe056c02940b980160b5404f40b7a70e07aa057c3fb0195025688e8651029d011603482e900d9002600483b506220b0c8a7804501ca02540a1800a812b039416180b7012a02ba022c3110586453c0aa83b5017202bc081804481730c4401e82bf089a163c05c87d882ab0b0c188914f0a59054e5f580f91705053605484ee828b3be42818f0081871e4c0618b208287050c0a283191876308400241458626050e0a18103063e339a0a1cc4d19ee00140d5413f812e000208cc2d502320532099c68f22a204cc7288445079504e60858133883603ca097c0b30111049e32982b900a2031a090c2a1237504762548fa50d46535c191411b9ed204fa08ccfa50d460b9a08bc4a9113d02f6382811d017a02841c491d124ad044e04b820282230c0c9d6409d813a42841604031812e00c2087c49101224472086c09100010416534815b163903160628b17044a2bfa075c0a102a502760e6809c80ef042c1da8114803b007416a82c700ed002608b80eb1bbd001e004800681f700240c040f78012407a077c00905b9039e004816481bb00245bf40d7801212b206ac009201902f60048bf68163002416640af801242ba055c009097102960048a2881430024490409f8012419204bc0090d39024e00486928123002434c408f80122cca044c00905c102160048942810700244e540818012269203fc009168101f60048a7280f7002458d407780122832036c009169101a60048a1e80cf00244f940658012274a02fc009149501760048a5880b30024548405380122a22027c00914cd01260048972808b01140898118808b33140868cd4801f003c046403d801212f201ac8950f6e240a019c779223d000e7838002805316541da40238962062a010c4a929161f043be87490b52130c20a91f70422182c63d401f801202c200ec00913ca0b3c52c40138352004a00bc2d512ed004e329833109e6156c00486991c1206240a280e30015002600980090c9e0784198808280270024019800905b64d5a007c361005d002600480f3001e004c0b5935b002e0024007801301e600940b58691003a11246f3401d801203cc0969133001d004e0f080970026002407980df03c61b3407a805d003a06542d285bd0cca007c207900318762bc401081e308d225fc1c48399098a127c3b58fab0e8206eca62815d00ce2cc200fc009003a065400f81e1012e19942db80f500ba019400780f303c610240968b3e8043078c24484ab096a114c47383930996252200fc1e1012e002400e81950cca16f4366801302da02ac54b401d801203d403286cd03c205fc00f801d0b0e109c1ea844507f1007e0f0817f0b8a004c00480df03c617941338495003a04e4047897f0712017c2559480803b0784009800f001203cc63c83fa802f12ec21340138012064c079400f80261a6c04b8449001e004c34d80970cd200dc00480f303c641e40c98de7084e09dc13d8195089a14bc2f285dd0ace035c0c38229098a3a22009c00f006e002407980130cce46ba009c00f0012193c04b8665002645cc0ca4013801e002404980370d9a0fec079935b084e025c332864f032a0d54728400f801203cc0f186cd001e024c9ad80210026) (ReplayFast.packedGroup 6 0x6b40eb8651042a4d6c0ee8025021609ec2218355086e43dc0088015071e003c05d820f184a2efc0e480f7015600bc0848415082e01ba00ac0390ad605cc0208071024a196c05584270245003e1c7934505a602ec72b8217008e0b447068657010e020400d8998800b0244184809726ba0a7c32181ad26b6077400586510d1e50748d983551b52110c87b8015234a15ac120838f013202ba000c001053e446c00e80910ca20774184814f137a003c9ae8643000a1a0409681610a5a010402d835103fe092a00ed11d087e053c0ee810d0892041c6584001802e049c04b8003000200b400e81dd0046110c0838d1a805b049c04b80010006008c0e180271c4a0cc2013c449006608b200ec0a501de00741b4804e8047049c04b800101de007c0bb8003234a1b3407a81fb00c6112401e8ad70b8238647368481005a09e405f801d27b209b2007c091047a0a12001c00f0156009c00184dd0096008c19880cf009a00fa013c00309ba012c011800f02e212cc0348a2101ae01cc5074003801e042c00183b502160174007810b0006008c01b869b01e60192007c00f0047009402e8037031227a403e82cf027d003e0b8802300da01a4310800f00ea024c03e8331019e10d42598045058e01ec23b8c7101d20144182808b008d003e02e802300d201b402582f501c205c431084bf006e19ec3e58f1b13a20124791800f011d008e0118a21059e009c02580e101e6002401b84f317aa0cc2013ca2100ea024c0678435004e041405384768047005c0b8869b0b52172403b804b004607c4507407780ea007c06784351e4601dc167817b0002018423b407793d2033450b407382e200ec26e804b09d227fc785801680d7379c2248b2080cf0244468406580d6012a02fcc4f009501760798008806b002c32880f3053e077400482210c821a141004029821600a40698abe801300241da804b08fa194401a91850306054a01ac0350ca60fbc02e86b717d5017632886150ab611d400b806100a7112471240358ca216742c98653001244147418beb17be156c0c1845107b2100c2358be300e60eac001c03d0156000a004c06500be1944025805d171e014c0048089018e19441888437002200d4719827b0651017e0258b8f00a60c3402f82390511019602593a5012216ea02ec03d00b9017e04985ba80bb02ac07f405980160242015c09705b2071c329800b00b20ae402e802a80b30b640e393af1e3e09ac00586530572012c02c8a0700bb0cc427940598ca604aa015c1c705b200ac9cb82b9047e48dc02580d1140d013e0ad805d00b2019ca7187cb1f4a07f40274057996e140c653405381ca05040254033878e00f2010c6850121003e1c1801680170bf40058021275a099a005c2fd05f60bf40058653007a015c00791ed0156523403b804a801f015c9f4800b016a00f400b863f084e00cc7e983fb2142003c301811e8067002ca4680ab0066014a02bc00b26b602ac0298fd3026200ca017cbed1a29002e0058021860202d47d88097039a3f4c01093ad01624ab44de400b805e002c0a5802f00a6002c9ad81288017014c9ad800b0292266a029c00b002e014c02b805f004a02340328fab0f86088c4cd40658016090c4d9405f8016271202bc00b00ae056c4cc4057802e16a4005815b1012201c4ca85cb07361054261811d0e8a1dd43cd83e507ce143c1bd8235047e0dbc05180db02de0ab44cb405380160194005815b010100be01780971f62014a017c02f26b6051c029c00b008f03548698064805f0bf4023802f02160084278868f026644aa023c301008d00be005802f011a045c04f4047894a4eb40e68fd3002e02d431f86530162523401981b713260d541e7402f801600bc04184ab00c900be25b8024804302d49d68435025d002e005820f04ce47cc107800b04ce044417e800b041e014c133802103f200bc8d98043016d00be34080f1056d0086005820f27c6099a005c2fd008e1a3c8f68017005e09441298053041e002c30180a1127224d42d480210bfe474c16182688017044400b802f04a6011c073868f0b2e161c8f6820f00164e9404e9151040e069c09c821c808f011c0178043002e0944129820f26b613ac09682bb0586044400b8603014224e449b84591269011e0178057008e482429082c300be037c00b8253041e002c2758111002e02842d480bc80bf005c02392090c7e005402b802f04a6083c32991ed0d1e002c91a8df7265a00941fd81210079011e02b805f010a1a3c8f68017005e09441298053041e002ca8f9447265a011c012813b1b52105410984c3022224e2042c017005e094c005813105f5017e02b8017005e094c029800b286203b40a8405780ae00bc00b825301ce106c08a4057841e015c08580e523da428202bd48d05f500be029805700be00bc34284d1291a35c2017c05f00ae042c107865323ba170c8508d8123da0ad461493e301ba053c017407f877a00f202fc0570216010a02bc0570096014c00b85cd004a12dc04b823f013641840938549058623aa02bc09f033a0c0c9ad8017004a02cc9d6843100be013c0738085098640742d682a480a70254896803715e5010e32983b4806b19440c64033860204d200bc0332082005c0a5805300fe12c401a801700ae0a4432f8aff0f723f3c172403580fe014c258803500a6)) (q (ReplayFast.packedGroup 4 0xe00080f3000a000c007800703ba00260008009001a0804010801c801b0004025809708860032003c00527420014001800f00020c34100815f000a000c000800f061a080402a8007012637b2003c001000d003e00086530ca201541868bd7189a001e0ec82d5000d000e0008009000a012c89f800f0022024471a810d001a070c893802700050046000800f012200441ab8001009600f400640118002003c27a8008801f19443d583070402025a006c59500510016002802b000200dc02e400580020034002800f1c6a01e2007c0050002002402e82b5229e000402f400580020012006c00109224474002c017006a0242000c0010586005c002800d0ca60b646aa8fc90016091413d8079006e01ac00a8793094a00f4221807f078a4c24007936b05ee0064064833306cd003e01880eb1f1603ea006c00500220004044827b04ee003c00d911d15ee41b4439814f089201d40d6800d0b16167c88280c3205d006e00b800500220004044800300d600543c98057089a43dc0ad84930ace29ec0a2400f8002005c0028011001e000c03580150f2600f41e384d7185a03e465d401580c24912007c005001e4472008c005000200dc88e8c79001f053c2248594800b005c0488309012e26f4000863f00160224002812d026e1a049ae829f0c86) (q (ReplayFast.packedGroup 2 0x10c8008287056a004a002c0010006012c0038005012e070c00f92c10ca6450c1da8066800b001c04b800101e64e5c0058004800f0004003814f1e0e014a003c0070012444488e40098012031a003c00101e6462c9ab823f02ae02ca002c0030002012c08980eb05de00ec1144003800a000c01580590039) (ReplayFast.packedGroup 0 0x60004002808904ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30600 : (runProg 6 (evenMask 217) (s30600,get4 s30600 0) p30600).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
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
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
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
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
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
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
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
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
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
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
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
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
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
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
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
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h16 h64 h74 h78 h90 h91 h96 h106 h109 h112 h120 h122 h123
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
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
  have u10 := (R u74 Z440 74)
  have u73 := (R u106 (R u90 (R u74 Z476 74) 90) 106)
  have u76 := (R u106 (R u90 (R u74 Z482 74) 90) 106)
  have u80 := (R u16 Z758 16)
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have good : Claims4 f s30600 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4140 u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1122,Z5536,Z1122,Z1122⟩,⟨Z2023,Z6382,Z2023,Z2023⟩,⟨(R u57 Z2918 57),Z7392,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z302,(R Z4716 u120 120),Z302,Z302⟩,⟨(R u91 Z1375 91),(R Z5644 u96 96),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2248,(R Z6628 u64 64),Z2248,Z2248⟩,⟨Z3245,Z7724,Z3245,Z3245⟩⟩,⟨⟨(R u14 Z661 14),Z5042,(R u14 Z661 14),(R u14 Z661 14)⟩,⟨Z1594,(R Z5799 u112 112),Z1594,Z1594⟩,⟨Z2459,Z6846,Z2459,Z2459⟩,⟨Z3550,(R Z7852 u64 64),Z3550,Z3550⟩⟩,⟨⟨(R Z938 u27 27),(R Z5222 u96 96),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u68 Z1851 68),Z6018,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2732 53),Z7186,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3786⟩⟩,⟨⟨⟨Z88,(R Z4408 u120 120),Z88,Z88⟩,⟨Z1152,(R Z5571 u112 112),Z1152,Z1152⟩,⟨Z2056,Z6456,Z2056,Z2056⟩,⟨(R u57 Z3000 57),Z7562,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4930 u112 112),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u91 Z1429 91),(R Z5681 u109 109),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2320,Z6678,Z2320,Z2320⟩,⟨Z3321,Z7760,Z3321,Z3321⟩⟩,⟨⟨Z716,Z5071,Z716,Z716⟩,⟨(R u16 Z1623 16),(R Z5827 u109 109),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2582,(R Z6883 u64 64),Z2582,Z2582⟩,Z3617⟩,⟨⟨(R u4 Z987 4),(R (R Z5243 u96 96) u120 120),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1900 117),Z6078,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2751 117),Z7261,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3830⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4496,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1178,(R (R Z5601 u96 96) u112 112),Z1178,Z1178⟩,⟨(R u106 Z2167 106),Z6518,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R (R Z3101 u122 122) u123 123),Z7649,(R (R Z3101 u122 122) u123 123),(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4987 u96 96) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1499 u89 89),Z5701,(R Z1499 u89 89),(R Z1499 u89 89)⟩,⟨Z2402,Z6748,Z2402,Z2402⟩,⟨Z3390,Z7799,Z3390,Z3390⟩⟩,⟨⟨(R Z754 u80 80),(R Z5124 u96 96),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u106 Z1746 106),(R (R Z5848 u112 112) u120 120),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R Z2660 u123 123),(R Z6970 u64 64),(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3675⟩,⟨⟨(R u53 Z1038 53),Z5280,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1961,Z6214,Z1961,Z1961⟩,⟨(R u117 Z2789 117),Z7332,(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z4623 u109 109) u112 112),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1209,(R (R Z5627 u96 96) u109 109),Z1209,Z1209⟩,⟨Z2216,Z6562,Z2216,Z2216⟩,⟨Z3183,Z7680,Z3183,Z3183⟩⟩,⟨⟨(R u14 Z602 14),(R Z5022 u112 112),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5736 u112 112),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2418,(R Z6805 u64 64),Z2418,Z2418⟩,⟨Z3501,Z7834,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z840 65),Z5164,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1813,Z5954,Z1813,Z1813⟩,⟨Z2695,Z7023,Z2695,Z2695⟩,Z3730⟩,⟨⟨Z1098,(R Z5509 u96 96),Z1098,Z1098⟩,⟨Z1986,Z6274,Z1986,Z1986⟩,⟨(R u117 Z2846 117),Z7360,(R u117 Z2846 117),(R u117 Z2846 117)⟩,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4203 u96 96),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1126,(R Z5552 u112 112),Z1126,Z1126⟩,⟨Z2027,Z6394,Z2027,Z2027⟩,⟨(R u57 Z2922 57),(R Z7396 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z311,Z4907,Z311,Z311⟩,⟨(R (R u91 (R Z1391 u89 89) 91) u123 123),(R (R Z5648 u96 96) u120 120),(R (R u91 (R Z1391 u89 89) 91) u123 123),(R (R u91 (R Z1391 u89 89) 91) u123 123)⟩,⟨(R Z2265 u42 42),Z6642,(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨(R Z3258 u123 123),(R Z7731 u64 64),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨(R u14 (R Z677 u10 10) 14),Z5048,(R u14 (R Z677 u10 10) 14),(R u14 (R Z677 u10 10) 14)⟩,⟨(R u91 Z1598 91),Z5806,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u16 Z2467 16),Z6860,(R u16 Z2467 16),(R u16 Z2467 16)⟩,Z3585⟩,⟨⟨Z956,(R Z5227 u109 109),Z956,Z956⟩,⟨(R u68 Z1859 68),(R Z6028 u64 64),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2738 117),Z7228,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3794⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4437 u96 96) u109 109),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1160,Z5586,Z1160,Z1160⟩,⟨(R Z2078 u112 112),Z6470,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u57 Z3011 57),(R Z7596 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u16 (R u4 Z345 4) 16),(R Z4966 u96 96),(R u16 (R u4 Z345 4) 16),(R u16 (R u4 Z345 4) 16)⟩,⟨Z1464,(R Z5686 u109 109),Z1464,Z1464⟩,⟨Z2351,Z6690,Z2351,Z2351⟩,⟨Z3341,(R Z7765 u64 64),Z3341,Z3341⟩⟩,⟨⟨Z742,Z5104,Z742,Z742⟩,⟨(R u65 Z1689 65),(R Z5835 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2607 u122 122),Z6913,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3632⟩,⟨⟨(R u68 Z1002 68),Z5247,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1913 117),Z6090,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2755 53),Z7275,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3837⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4540 u120 120),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1182,(R Z5605 u96 96),Z1182,Z1182⟩,⟨(R u106 (R u74 Z2175 74) 106),(R Z6532 u64 64),(R u106 (R u74 Z2175 74) 106),(R u106 (R u74 Z2175 74) 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7656,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z517 u27 27),Z4991,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1504,Z5720,Z1504,Z1504⟩,⟨Z2406,Z6767,Z2406,Z2406⟩,⟨Z3428,(R Z7807 u64 64),Z3428,Z3428⟩⟩,⟨⟨(R u16 (R u14 Z761 14) 16),(R Z5130 u109 109),(R u16 (R u14 Z761 14) 16),(R u16 (R u14 Z761 14) 16)⟩,⟨(R Z1761 u66 66),(R Z5852 u112 112),(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨Z2666,Z6979,Z2666,Z2666⟩,Z3684⟩,⟨⟨(R u117 Z1059 117),(R (R Z5288 u109 109) u120 120),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1966,Z6226,Z1966,Z1966⟩,⟨(R u53 Z2808 53),Z7340,(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3881⟩⟩,⟨⟨⟨Z228,(R Z4644 u109 109),Z228,Z228⟩,⟨(R Z1231 u120 120),(R (R Z5631 u96 96) u109 109),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2222,Z6574,Z2222,Z2222⟩,⟨Z3204,Z7685,Z3204,Z3204⟩⟩,⟨⟨(R u14 Z609 14),(R (R Z5029 u109 109) u112 112),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1557,Z5746,Z1557,Z1557⟩,⟨Z2445,Z6823,Z2445,Z2445⟩,⟨Z3528,Z7838,Z3528,Z3528⟩⟩,⟨⟨(R Z885 u26 26),(R Z5171 u109 109),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1817,Z5978,Z1817,Z1817⟩,⟨(R Z2714 u120 120),(R Z7030 u64 64),(R Z2714 u120 120),(R Z2714 u120 120)⟩,Z3737⟩,⟨⟨Z1104,(R (R Z5514 u96 96) u112 112),Z1104,Z1104⟩,⟨Z2003,Z6282,Z2003,Z2003⟩,⟨Z2866,Z7366,Z2866,Z2866⟩,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4243,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1132,(R (R Z5562 u109 109) u120 120),Z1132,Z1132⟩,⟨Z2032,Z6418,Z2032,Z2032⟩,⟨(R u57 Z2929 57),Z7510,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z323,(R Z4913 u109 109),Z323,Z323⟩,⟨Z1412,(R Z5652 u96 96),Z1412,Z1412⟩,⟨(R u106 Z2271 106),Z6658,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3291,(R Z7747 u64 64),Z3291,Z3291⟩⟩,⟨⟨(R u16 Z708 16),(R Z5060 u96 96),(R u16 Z708 16),(R u16 Z708 16)⟩,⟨Z1608,Z5816,Z1608,Z1608⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6871,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3591⟩,⟨⟨Z970,Z5234,Z970,Z970⟩,⟨(R u68 Z1864 68),Z6046,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2742 117),Z7242,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3806⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4444 u96 96) u112 112),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1164,(R (R Z5591 u96 96) u112 112),Z1164,Z1164⟩,⟨Z2083,Z6482,Z2083,Z2083⟩,⟨(R Z3073 u64 64),(R Z7629 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u16 (R u4 Z352 4) 16),Z4978,(R u16 (R u4 Z352 4) 16),(R u16 (R u4 Z352 4) 16)⟩,⟨Z1472,(R Z5690 u112 112),Z1472,Z1472⟩,⟨(R u14 Z2358 14),(R Z6700 u64 64),(R u14 Z2358 14),(R u14 Z2358 14)⟩,⟨Z3355,Z7782,Z3355,Z3355⟩⟩,⟨⟨Z746,Z5113,Z746,Z746⟩,⟨(R u65 Z1703 65),(R Z5840 u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2623,Z6922,Z2623,Z2623⟩,Z3641⟩,⟨⟨(R u68 Z1010 68),(R Z5254 u120 120),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1937,(R Z6100 u64 64),Z1937,Z1937⟩,⟨(R u53 Z2761 53),(R Z7289 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4593 u112 112),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1186,(R (R Z5618 u96 96) u112 112),Z1186,Z1186⟩,⟨Z2189,Z6542,Z2189,Z2189⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7666 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R Z541 u73 73) u76 76),Z5000,(R (R Z541 u73 73) u76 76),(R (R Z541 u73 73) u76 76)⟩,⟨(R u14 Z1514 14),(R (R Z5728 u109 109) u120 120),(R u14 Z1514 14),(R u14 Z1514 14)⟩,⟨Z2410,Z6774,Z2410,Z2410⟩,⟨Z3470,(R Z7817 u64 64),Z3470,Z3470⟩⟩,⟨⟨(R u16 Z768 16),Z5135,(R u16 Z768 16),(R u16 Z768 16)⟩,⟨Z1782,(R Z5858 u120 120),Z1782,Z1782⟩,⟨Z2675,(R Z7000 u64 64),Z2675,Z2675⟩,Z3691⟩,⟨⟨(R u117 Z1067 117),(R Z5295 u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1973,Z6250,Z1973,Z1973⟩,⟨(R u53 Z2818 53),Z7344,(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3885⟩⟩,⟨⟨⟨Z257,(R Z4661 u112 112),Z257,Z257⟩,⟨(R u57 Z1253 57),(R (R Z5635 u96 96) u112 112),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2230,(R Z6600 u64 64),Z2230,Z2230⟩,⟨(R Z3209 u122 122),Z7693,(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨(R (R (R Z647 u73 73) u78 78) u109 109),(R Z5034 u109 109),(R (R (R Z647 u73 73) u78 78) u109 109),(R (R (R Z647 u73 73) u78 78) u109 109)⟩,⟨Z1567,(R Z5790 u109 109),Z1567,Z1567⟩,⟨(R (R Z2449 u109 109) u112 112),Z6830,(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,⟨Z3536,Z7843,Z3536,Z3536⟩⟩,⟨⟨(R u90 Z895 90),(R Z5175 u112 112),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u4 Z1828 4),Z5990,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2718 u120 120),Z7176,(R Z2718 u120 120),(R Z2718 u120 120)⟩,Z3756⟩,⟨⟨Z1113,(R Z5518 u96 96),Z1113,Z1113⟩,⟨Z2011,(R Z6292 u64 64),Z2011,Z2011⟩,⟨(R Z2880 u64 64),Z7379,(R Z2880 u64 64),(R Z2880 u64 64)⟩,(R Z4095 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),Z4377,(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨Z1138,(R Z5567 u112 112),Z1138,Z1138⟩,⟨Z2047,Z6442,Z2047,Z2047⟩,⟨(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123),Z7528,(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123)⟩⟩,⟨⟨Z330,Z4920,Z330,Z330⟩,⟨(R Z1419 u27 27),Z5660,(R Z1419 u27 27),(R Z1419 u27 27)⟩,⟨Z2299,(R Z6670 u64 64),Z2299,Z2299⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),Z7755,(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R u16 Z712 16),(R Z5065 u109 109),(R u16 Z712 16),(R u16 Z712 16)⟩,⟨(R u16 Z1614 16),(R (R Z5820 u109 109) u112 112),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6878,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3596⟩,⟨⟨(R u4 Z980 4),(R (R Z5239 u96 96) u109 109),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1879 53),Z6062,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2747 117),Z7254,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3826⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4456 u96 96) u120 120),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1172,(R Z5596 u96 96),Z1172,Z1172⟩,⟨(R u121 Z2123 121),Z6494,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3097,(R Z7642 u64 64),Z3097,Z3097⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4983 u96 96) u109 109),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1495 u89 89),(R Z5694 u120 120),(R Z1495 u89 89),(R Z1495 u89 89)⟩,⟨(R u14 Z2368 14),(R Z6710 u64 64),(R u14 Z2368 14),(R u14 Z2368 14)⟩,⟨Z3382,Z7787,Z3382,Z3382⟩⟩,⟨⟨Z750,(R (R Z5119 u96 96) u109 109),Z750,Z750⟩,⟨(R Z1736 u42 42),(R Z5844 u112 112),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2645,Z6930,Z2645,Z2645⟩,Z3649⟩,⟨⟨(R u68 Z1016 68),(R Z5264 u120 120),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1948,Z6190,Z1948,Z1948⟩,⟨(R u117 Z2785 117),Z7316,(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z207 65),Z4604,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1198,(R Z5623 u96 96),Z1198,Z1198⟩,⟨Z2207,Z6554,Z2207,Z2207⟩,⟨(R Z3179 u64 64),Z7675,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u16 (R u4 Z563 4) 16),Z5007,(R u16 (R u4 Z563 4) 16),(R u16 (R u4 Z563 4) 16)⟩,⟨(R u90 Z1531 90),(R Z5732 u112 112),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨Z2414,(R Z6778 u64 64),Z2414,Z2414⟩,⟨Z3489,(R Z7829 u64 64),Z3489,Z3489⟩⟩,⟨⟨(R u16 (R u14 Z773 14) 16),(R Z5144 u120 120),(R u16 (R u14 Z773 14) 16),(R u16 (R u14 Z773 14) 16)⟩,⟨Z1796,(R Z5864 u120 120),Z1796,Z1796⟩,⟨Z2681,(R Z7015 u64 64),Z2681,Z2681⟩,Z3721⟩,⟨⟨Z1087,Z5305,Z1087,Z1087⟩,⟨Z1977,Z6262,Z1977,Z1977⟩,⟨(R u53 Z2822 53),Z7356,(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3954⟩⟩,⟨⟨⟨(R (R Z276 u66 66) u78 78),(R Z4669 u112 112),(R (R Z276 u66 66) u78 78),(R (R Z276 u66 66) u78 78)⟩,⟨(R u90 (R u74 Z1328 74) 90),(R (R Z5639 u96 96) u120 120),(R u90 (R u74 Z1328 74) 90),(R u90 (R u74 Z1328 74) 90)⟩,⟨(R Z2239 u123 123),Z6614,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R Z3233 u64 64),Z7702,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u16 (R u14 Z654 14) 16),(R (R Z5038 u112 112) u120 120),(R u16 (R u14 Z654 14) 16),(R u16 (R u14 Z654 14) 16)⟩,⟨(R u91 Z1590 91),(R Z5795 u109 109),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2453 u109 109),Z6842,(R Z2453 u109 109),(R Z2453 u109 109)⟩,⟨Z3543,(R Z7848 u64 64),Z3543,Z3543⟩⟩,⟨⟨Z903,Z5182,Z903,Z903⟩,⟨(R u4 Z1836 4),Z6006,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2725 53),Z7182,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3762⟩,⟨⟨Z1117,(R Z5524 u109 109),Z1117,Z1117⟩,⟨Z2018,Z6362,Z2018,Z2018⟩,⟨(R Z2885 u64 64),Z7386,(R Z2885 u64 64),(R Z2885 u64 64)⟩,Z4112⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4144,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1123,(R Z5538 u120 120),Z1123,Z1123⟩,⟨Z2024,Z6386,Z2024,Z2024⟩,⟨(R u57 Z2919 57),Z7393,(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨Z303,(R Z4720 u120 120),Z303,Z303⟩,⟨(R u91 Z1384 91),(R Z5645 u96 96),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2250,Z6630,Z2250,Z2250⟩,⟨Z3246,(R Z7726 u64 64),Z3246,Z3246⟩⟩,⟨⟨(R u16 (R u14 Z666 14) 16),(R Z5043 u120 120),(R u16 (R u14 Z666 14) 16),(R u16 (R u14 Z666 14) 16)⟩,⟨Z1595,(R Z5800 u112 112),Z1595,Z1595⟩,⟨(R u16 Z2461 16),(R Z6847 u64 64),(R u16 Z2461 16),(R u16 Z2461 16)⟩,Z3581⟩,⟨⟨(R Z941 u27 27),Z5223,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u68 Z1853 68),Z6020,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2735 53),(R Z7187 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3787⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4416,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1153,Z5574,Z1153,Z1153⟩,⟨Z2057,Z6458,Z2057,Z2057⟩,⟨(R u57 Z3001 57),(R Z7563 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u16 (R u4 Z339 4) 16),Z4932,(R u16 (R u4 Z339 4) 16),(R u16 (R u4 Z339 4) 16)⟩,⟨Z1447,(R Z5682 u109 109),Z1447,Z1447⟩,⟨Z2321,Z6682,Z2321,Z2321⟩,⟨Z3331,(R Z7762 u64 64),Z3331,Z3331⟩⟩,⟨⟨Z717,Z5072,Z717,Z717⟩,⟨(R Z1628 u64 64),(R Z5829 u109 109),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2585,Z6901,Z2585,Z2585⟩,Z3618⟩,⟨⟨(R u4 Z989 4),(R Z5244 u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1903 117),Z6082,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2752 117),Z7262,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3831⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4504,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1179,(R Z5602 u96 96),Z1179,Z1179⟩,⟨(R u106 (R u74 Z2169 74) 106),Z6520,(R u106 (R u74 Z2169 74) 106),(R u106 (R u74 Z2169 74) 106)⟩,⟨(R (R Z3102 u122 122) u123 123),Z7650,(R (R Z3102 u122 122) u123 123),(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨Z493,(R Z4988 u96 96),Z493,Z493⟩,⟨Z1500,(R Z5704 u120 120),Z1500,Z1500⟩,⟨Z2403,Z6760,Z2403,Z2403⟩,⟨Z3422,Z7803,Z3422,Z3422⟩⟩,⟨⟨(R Z755 u80 80),(R Z5125 u96 96),(R Z755 u80 80),(R Z755 u80 80)⟩,⟨(R u106 Z1749 106),(R (R Z5849 u112 112) u120 120),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R Z2661 u123 123),Z6973,(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3677⟩,⟨⟨(R u117 Z1053 117),(R Z5281 u120 120),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1963,Z6218,Z1963,Z1963⟩,⟨(R Z2805 u120 120),Z7333,(R Z2805 u120 120),(R Z2805 u120 120)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R Z4624 u109 109) u112 112),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1211,(R (R (R Z5628 u96 96) u109 109) u120 120),Z1211,Z1211⟩,⟨Z2217,(R Z6566 u64 64),Z2217,Z2217⟩,⟨Z3198,Z7682,Z3198,Z3198⟩⟩,⟨⟨(R u14 Z603 14),Z5023,(R u14 Z603 14),(R u14 Z603 14)⟩,⟨Z1553,(R Z5737 u112 112),Z1553,Z1553⟩,⟨Z2420,(R Z6817 u64 64),Z2420,Z2420⟩,⟨Z3503,Z7835,Z3503,Z3503⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5165 u109 109) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1814,Z5962,Z1814,Z1814⟩,⟨Z2706,(R Z7026 u64 64),Z2706,Z2706⟩,Z3732⟩,⟨⟨Z1100,(R Z5510 u96 96),Z1100,Z1100⟩,⟨Z1995,Z6276,Z1995,Z1995⟩,⟨(R u117 Z2847 117),(R Z7361 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩,(R Z4069 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4204 u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1127,(R Z5555 u120 120),Z1127,Z1127⟩,⟨Z2028,(R Z6398 u64 64),Z2028,Z2028⟩,⟨(R u57 Z2926 57),(R Z7397 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z316,(R Z4908 u96 96),Z316,Z316⟩,⟨(R (R u91 Z1392 91) u123 123),(R (R Z5649 u96 96) u120 120),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨(R Z2266 u42 42),Z6646,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R Z3259 u123 123),Z7737,(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨Z705,Z5049,Z705,Z705⟩,⟨Z1599,Z5809,Z1599,Z1599⟩,⟨(R u16 Z2469 16),(R Z6862 u64 64),(R u16 Z2469 16),(R u16 Z2469 16)⟩,Z3586⟩,⟨⟨(R u91 Z958 91),(R Z5228 u112 112),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u68 Z1860 68),Z6034,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2739 117),Z7229,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3799⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4439 u96 96) u109 109),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1161,(R Z5587 u96 96),Z1161,Z1161⟩,⟨(R (R Z2080 u112 112) u120 120),Z6474,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R u57 Z3013 57),Z7601,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4972 u112 112),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1469,(R Z5687 u112 112),Z1469,Z1469⟩,⟨(R u14 Z2352 14),Z6692,(R u14 Z2352 14),(R u14 Z2352 14)⟩,⟨Z3351,(R Z7767 u64 64),Z3351,Z3351⟩⟩,⟨⟨Z743,(R Z5107 u109 109),Z743,Z743⟩,⟨(R u65 Z1692 65),(R Z5837 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2608 u122 122),Z6914,(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3633⟩,⟨⟨(R u68 Z1004 68),(R Z5250 u109 109),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1924,Z6092,Z1924,Z1924⟩,⟨(R u53 Z2756 53),Z7280,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3854⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4548,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1183,(R Z5606 u96 96),Z1183,Z1183⟩,⟨(R u106 (R u74 Z2177 74) 106),Z6534,(R u106 (R u74 Z2177 74) 106),(R u106 (R u74 Z2177 74) 106)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7657,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z518 u27 27),(R Z4994 u109 109),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u14 Z1508 14),(R Z5721 u120 120),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2407,Z6768,Z2407,Z2407⟩,⟨Z3430,Z7810,Z3430,Z3430⟩⟩,⟨⟨(R u16 (R u14 Z762 14) 16),(R Z5131 u112 112),(R u16 (R u14 Z762 14) 16),(R u16 (R u14 Z762 14) 16)⟩,⟨Z1765,Z5854,Z1765,Z1765⟩,⟨Z2667,(R Z6981 u64 64),Z2667,Z2667⟩,Z3686⟩,⟨⟨(R u117 Z1062 117),(R Z5290 u109 109),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1968,(R Z6232 u64 64),Z1968,Z1968⟩,⟨(R u53 Z2809 53),Z7341,(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3882⟩⟩,⟨⟨⟨(R u14 Z242 14),(R Z4652 u112 112),(R u14 Z242 14),(R u14 Z242 14)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z5632 u96 96) u112 112),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2224,Z6578,Z2224,Z2224⟩,⟨(R Z3205 u122 122),(R Z7686 u64 64),(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨Z615,(R Z5030 u109 109),Z615,Z615⟩,⟨Z1561,(R Z5748 u120 120),Z1561,Z1561⟩,⟨Z2446,Z6825,Z2446,Z2446⟩,⟨Z3531,(R Z7839 u64 64),Z3531,Z3531⟩⟩,⟨⟨Z887,(R Z5172 u112 112),Z887,Z887⟩,⟨Z1818,Z5981,Z1818,Z1818⟩,⟨(R Z2715 u120 120),(R Z7033 u64 64),(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z3738⟩,⟨⟨Z1105,(R Z5515 u96 96),Z1105,Z1105⟩,⟨Z2007,Z6284,Z2007,Z2007⟩,⟨Z2869,Z7367,Z2869,Z2869⟩,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4369 u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1134,(R Z5564 u109 109),Z1134,Z1134⟩,⟨Z2033,Z6426,Z2033,Z2033⟩,⟨(R u121 Z2939 121),(R Z7511 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z327,(R Z4914 u112 112),Z327,Z327⟩,⟨(R (R Z1415 u26 26) u27 27),(R Z5655 u109 109),(R (R Z1415 u26 26) u27 27),(R (R Z1415 u26 26) u27 27)⟩,⟨Z2276,Z6660,Z2276,Z2276⟩,⟨(R (R Z3311 u112 112) u120 120),Z7750,(R (R Z3311 u112 112) u120 120),(R (R Z3311 u112 112) u120 120)⟩⟩,⟨⟨(R u16 Z709 16),Z5061,(R u16 Z709 16),(R u16 Z709 16)⟩,⟨(R u16 Z1609 16),(R (R Z5817 u109 109) u112 112),(R u16 Z1609 16),(R u16 Z1609 16)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6873 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3593⟩,⟨⟨(R u4 Z973 4),(R Z5235 u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1865,Z6050,Z1865,Z1865⟩,⟨(R u117 Z2743 117),Z7244,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3808⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4447 u96 96),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1165,(R Z5592 u96 96),Z1165,Z1165⟩,⟨(R u57 Z2095 57),Z6486,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3074 u64 64),Z7637,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4979 u96 96),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1473,(R Z5691 u112 112),Z1473,Z1473⟩,⟨Z2362,Z6702,Z2362,Z2362⟩,⟨Z3357,Z7783,Z3357,Z3357⟩⟩,⟨⟨Z747,(R Z5115 u96 96),Z747,Z747⟩,⟨Z1706,(R Z5841 u112 112),Z1706,Z1706⟩,⟨Z2634,Z6923,Z2634,Z2634⟩,Z3642⟩,⟨⟨(R u68 Z1012 68),(R Z5261 u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1939,Z6170,Z1939,Z1939⟩,⟨(R u53 Z2762 53),Z7290,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4595 u112 112),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1191,(R Z5619 u96 96),Z1191,Z1191⟩,⟨Z2194,Z6546,Z2194,Z2194⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7672 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u16 (R u4 Z551 4) 16),Z5003,(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,⟨Z1515,(R Z5729 u109 109),Z1515,Z1515⟩,⟨Z2411,Z6775,Z2411,Z2411⟩,⟨Z3471,Z7820,Z3471,Z3471⟩⟩,⟨⟨(R u16 (R u14 Z770 14) 16),Z5136,(R u16 (R u14 Z770 14) 16),(R u16 (R u14 Z770 14) 16)⟩,⟨Z1787,(R Z5859 u120 120),Z1787,Z1787⟩,⟨Z2677,Z7005,Z2677,Z2677⟩,Z3692⟩,⟨⟨(R u117 Z1069 117),(R Z5296 u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1974,Z6254,Z1974,Z1974⟩,⟨(R u53 Z2819 53),Z7349,(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3886⟩⟩,⟨⟨⟨Z264,(R Z4663 u112 112),Z264,Z264⟩,⟨(R u57 Z1254 57),(R (R Z5636 u96 96) u112 112),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2233,Z6602,Z2233,Z2233⟩,⟨Z3211,(R Z7696 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R (R (R Z648 u73 73) u78 78) u109 109),(R Z5035 u109 109),(R (R (R Z648 u73 73) u78 78) u109 109),(R (R (R Z648 u73 73) u78 78) u109 109)⟩,⟨Z1568,(R Z5791 u109 109),Z1568,Z1568⟩,⟨(R (R Z2450 u109 109) u112 112),Z6835,(R (R Z2450 u109 109) u112 112),(R (R Z2450 u109 109) u112 112)⟩,⟨Z3538,Z7844,Z3538,Z3538⟩⟩,⟨⟨Z897,(R Z5176 u112 112),Z897,Z897⟩,⟨(R u4 Z1831 4),Z5994,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2721 53),Z7177,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3758⟩,⟨⟨Z1114,(R Z5519 u96 96),Z1114,Z1114⟩,⟨Z2012,Z6350,Z2012,Z2012⟩,⟨(R Z2881 u64 64),Z7381,(R Z2881 u64 64),(R Z2881 u64 64)⟩,(R Z4096 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4393 u112 112),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1141,(R (R Z5568 u112 112) u120 120),Z1141,Z1141⟩,⟨Z2050,(R Z6446 u64 64),Z2050,Z2050⟩,⟨(R u57 Z2947 57),(R Z7530 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z332,Z4923,Z332,Z332⟩,⟨(R Z1420 u26 26),Z5662,(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨Z2316,(R Z6672 u64 64),Z2316,Z2316⟩,⟨(R (R (R Z3315 u96 96) u112 112) u120 120),Z7756,(R (R (R Z3315 u96 96) u112 112) u120 120),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R u16 Z713 16),(R Z5066 u112 112),(R u16 Z713 16),(R u16 Z713 16)⟩,⟨Z1617,(R (R Z5821 u109 109) u112 112),Z1617,Z1617⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6879,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3613⟩,⟨⟨(R u4 Z982 4),(R (R Z5240 u96 96) u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1885 53),Z6066,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2748 117),(R Z7256 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3827⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4459 u96 96),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1175,(R Z5597 u96 96),Z1175,Z1175⟩,⟨(R u106 Z2163 106),Z6502,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨Z3098,Z7643,Z3098,Z3098⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4984 u96 96) u112 112),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1496 u89 89),Z5695,(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨(R u106 Z2391 106),(R Z6712 u64 64),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3384,Z7791,Z3384,Z3384⟩⟩,⟨⟨Z751,(R (R Z5120 u96 96) u112 112),Z751,Z751⟩,⟨(R Z1738 u42 42),(R Z5845 u112 112),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2646,(R Z6931 u64 64),Z2646,Z2646⟩,Z3651⟩,⟨⟨Z1023,Z5265,Z1023,Z1023⟩,⟨Z1949,Z6202,Z1949,Z1949⟩,⟨(R u117 Z2786 117),(R Z7319 u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z208 65),Z4612,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1200,(R Z5624 u96 96),Z1200,Z1200⟩,⟨Z2210,Z6556,Z2210,Z2210⟩,⟨(R Z3180 u64 64),(R Z7677 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u16 (R u4 Z564 4) 16),(R Z5008 u120 120),(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,⟨(R u90 Z1533 90),(R Z5733 u112 112),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2415,Z6798,Z2415,Z2415⟩,⟨Z3491,(R Z7831 u64 64),Z3491,Z3491⟩⟩,⟨⟨(R u16 (R u14 Z774 14) 16),(R Z5157 u109 109),(R u16 (R u14 Z774 14) 16),(R u16 (R u14 Z774 14) 16)⟩,⟨Z1802,Z5866,Z1802,Z1802⟩,⟨Z2690,Z7018,Z2690,Z2690⟩,Z3725⟩,⟨⟨Z1088,Z5306,Z1088,Z1088⟩,⟨Z1981,Z6266,Z1981,Z1981⟩,⟨(R u117 Z2843 117),Z7357,(R u117 Z2843 117),(R u117 Z2843 117)⟩,(R Z3958 u120 120)⟩⟩,⟨⟨⟨(R (R Z279 u66 66) u78 78),(R Z4671 u112 112),(R (R Z279 u66 66) u78 78),(R (R Z279 u66 66) u78 78)⟩,⟨(R u90 (R u74 Z1331 74) 90),(R Z5640 u96 96),(R u90 (R u74 Z1331 74) 90),(R u90 (R u74 Z1331 74) 90)⟩,⟨(R Z2240 u123 123),Z6618,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R Z3234 u64 64),(R Z7704 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u16 (R u14 Z655 14) 16),(R Z5039 u112 112),(R u16 (R u14 Z655 14) 16),(R u16 (R u14 Z655 14) 16)⟩,⟨(R u91 Z1591 91),(R Z5796 u112 112),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2455,Z6843,Z2455,Z2455⟩,⟨Z3545,Z7849,Z3545,Z3545⟩⟩,⟨⟨(R u90 Z908 90),Z5186,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u4 Z1837 4),Z6010,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2728 53),Z7183,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3763⟩,⟨⟨Z1118,(R Z5525 u112 112),Z1118,Z1118⟩,⟨Z2020,Z6370,Z2020,Z2020⟩,⟨(R u57 Z2914 57),(R Z7387 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4176 u120 120),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1124,Z5539,Z1124,Z1124⟩,⟨Z2025,Z6388,Z2025,Z2025⟩,⟨(R u57 Z2920 57),(R Z7394 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z304,Z4727,Z304,Z304⟩,⟨(R (R u91 (R Z1389 u89 89) 91) u123 123),(R Z5646 u96 96),(R (R u91 (R Z1389 u89 89) 91) u123 123),(R (R u91 (R Z1389 u89 89) 91) u123 123)⟩,⟨(R Z2263 u42 42),Z6634,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3247,Z7728,Z3247,Z3247⟩⟩,⟨⟨(R u16 (R u14 Z667 14) 16),Z5044,(R u16 (R u14 Z667 14) 16),(R u16 (R u14 Z667 14) 16)⟩,⟨(R u91 Z1596 91),(R Z5801 u112 112),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u16 Z2463 16),Z6852,(R u16 Z2463 16),(R u16 Z2463 16)⟩,Z3582⟩,⟨⟨(R u91 Z948 91),Z5224,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u68 Z1854 68),Z6022,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2736 53),Z7220,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3789⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4428 u96 96),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1157,(R Z5583 u120 120),Z1157,Z1157⟩,⟨Z2060,Z6462,Z2060,Z2060⟩,⟨(R u57 Z3002 57),Z7574,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4933 u120 120),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1450,(R (R Z5683 u109 109) u120 120),Z1450,Z1450⟩,⟨Z2348,(R Z6686 u64 64),Z2348,Z2348⟩,⟨Z3337,Z7763,Z3337,Z3337⟩⟩,⟨⟨Z720,(R Z5102 u96 96),Z720,Z720⟩,⟨Z1659,(R (R Z5833 u109 109) u120 120),Z1659,Z1659⟩,⟨Z2599,Z6905,Z2599,Z2599⟩,Z3619⟩,⟨⟨(R u4 Z990 4),(R Z5245 u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1907 117),Z6086,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2753,(R Z7264 u64 64),Z2753,Z2753⟩,Z3832⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4520,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1180,(R Z5603 u96 96),Z1180,Z1180⟩,⟨(R u106 (R u74 Z2171 74) 106),Z6526,(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,⟨(R Z3103 u123 123),(R Z7651 u64 64),(R Z3103 u123 123),(R Z3103 u123 123)⟩⟩,⟨⟨(R Z514 u27 27),(R Z4989 u96 96),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1502,(R Z5717 u109 109),Z1502,Z1502⟩,⟨Z2404,Z6761,Z2404,Z2404⟩,⟨Z3425,Z7805,Z3425,Z3425⟩⟩,⟨⟨(R Z756 u80 80),(R Z5126 u96 96),(R Z756 u80 80),(R Z756 u80 80)⟩,⟨Z1750,(R Z5850 u112 112),Z1750,Z1750⟩,⟨(R Z2663 u123 123),Z6976,(R Z2663 u123 123),(R Z2663 u123 123)⟩,Z3682⟩,⟨⟨(R u117 Z1056 117),(R (R Z5285 u109 109) u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1964,Z6220,Z1964,Z1964⟩,⟨Z2806,Z7334,Z2806,Z2806⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z219 65),(R (R Z4636 u109 109) u120 120),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1229 u96 96),(R (R Z5629 u96 96) u109 109),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2219,(R Z6568 u64 64),Z2219,Z2219⟩,⟨Z3199,Z7683,Z3199,Z3199⟩⟩,⟨⟨(R u14 Z605 14),(R Z5025 u120 120),(R u14 Z605 14),(R u14 Z605 14)⟩,⟨Z1555,Z5740,Z1555,Z1555⟩,⟨Z2421,Z6819,Z2421,Z2421⟩,⟨Z3505,(R Z7836 u64 64),Z3505,Z3505⟩⟩,⟨⟨(R Z859 u89 89),(R (R Z5168 u109 109) u120 120),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨Z1815,Z5966,Z1815,Z1815⟩,⟨Z2707,Z7027,Z2707,Z2707⟩,Z3733⟩,⟨⟨Z1101,(R Z5512 u96 96),Z1101,Z1101⟩,⟨Z1998,Z6278,Z1998,Z1998⟩,⟨(R u117 Z2848 117),Z7364,(R u117 Z2848 117),(R u117 Z2848 117)⟩,(R Z4071 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4228 u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1128,Z5557,Z1128,Z1128⟩,⟨Z2029,(R Z6400 u64 64),Z2029,Z2029⟩,⟨(R u57 Z2927 57),Z7508,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z321,Z4909,Z321,Z321⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R Z5650 u96 96),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R Z2268 u42 42),(R Z6650 u64 64),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R Z3260 u123 123),Z7739,(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨(R u16 Z706 16),(R Z5053 u120 120),(R u16 Z706 16),(R u16 Z706 16)⟩,⟨(R Z1603 u96 96),(R Z5812 u120 120),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u16 Z2472 16),Z6869,(R u16 Z2472 16),(R u16 Z2472 16)⟩,Z3587⟩,⟨⟨(R u91 Z961 91),Z5229,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u68 Z1862 68),Z6038,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2740 117),Z7235,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3801⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4441 u96 96) u112 112),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1162,(R Z5589 u96 96),Z1162,Z1162⟩,⟨(R (R Z2081 u112 112) u120 120),Z6478,(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨Z3052,(R Z7604 u64 64),Z3052,Z3052⟩⟩,⟨⟨(R u4 Z347 4),(R Z4975 u120 120),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1470,(R Z5688 u112 112),Z1470,Z1470⟩,⟨Z2356,Z6694,Z2356,Z2356⟩,⟨Z3352,(R Z7768 u64 64),Z3352,Z3352⟩⟩,⟨⟨Z744,(R Z5108 u112 112),Z744,Z744⟩,⟨(R u65 Z1698 65),(R Z5838 u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2610 u122 122),(R Z6916 u64 64),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3637⟩,⟨⟨(R u68 Z1006 68),(R Z5251 u112 112),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1928,Z6094,Z1928,Z1928⟩,⟨(R u53 Z2757 53),Z7281,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3859⟩⟩,⟨⟨⟨(R (R u68 (R Z174 u66 66) 68) u76 76),Z4552,(R (R u68 (R Z174 u66 66) 68) u76 76),(R (R u68 (R Z174 u66 66) 68) u76 76)⟩,⟨Z1184,(R Z5607 u96 96),Z1184,Z1184⟩,⟨(R u106 (R u74 Z2180 74) 106),Z6536,(R u106 (R u74 Z2180 74) 106),(R u106 (R u74 Z2180 74) 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7658,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z519 u27 27),(R Z4995 u112 112),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1509,Z5724,Z1509,Z1509⟩,⟨Z2408,Z6769,Z2408,Z2408⟩,⟨Z3451,Z7812,Z3451,Z3451⟩⟩,⟨⟨(R u16 Z765 16),Z5133,(R u16 Z765 16),(R u16 Z765 16)⟩,⟨Z1773,Z5855,Z1773,Z1773⟩,⟨Z2668,Z6985,Z2668,Z2668⟩,Z3689⟩,⟨⟨(R u117 Z1064 117),(R Z5293 u112 112),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1971,Z6238,Z1971,Z1971⟩,⟨(R u53 Z2810 53),(R Z7342 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3883⟩⟩,⟨⟨⟨(R u14 Z248 14),(R Z4656 u112 112),(R u14 Z248 14),(R u14 Z248 14)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z5633 u96 96) u112 112),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2226,Z6588,Z2226,Z2226⟩,⟨(R Z3206 u122 122),(R Z7687 u64 64),(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨Z639,(R Z5031 u109 109),Z639,Z639⟩,⟨Z1562,(R Z5749 u120 120),Z1562,Z1562⟩,⟨Z2447,Z6826,Z2447,Z2447⟩,⟨Z3533,Z7840,Z3533,Z3533⟩⟩,⟨⟨(R Z888 u26 26),(R Z5173 u112 112),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u4 Z1822 4),Z5982,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2716,(R Z7035 u64 64),Z2716,Z2716⟩,Z3739⟩,⟨⟨Z1108,(R Z5516 u96 96),Z1108,Z1108⟩,⟨Z2008,Z6286,Z2008,Z2008⟩,⟨Z2871,(R Z7369 u64 64),Z2871,Z2871⟩,(R Z4092 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4371 u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1135,(R Z5565 u109 109),Z1135,Z1135⟩,⟨Z2038,Z6434,Z2038,Z2038⟩,⟨(R u121 Z2940 121),Z7518,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z328,(R Z4917 u120 120),Z328,Z328⟩,⟨(R (R Z1417 u26 26) u27 27),(R Z5656 u112 112),(R (R Z1417 u26 26) u27 27),(R (R Z1417 u26 26) u27 27)⟩,⟨(R u106 Z2282 106),Z6662,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R (R Z3312 u96 96) u120 120),(R Z7753 u64 64),(R (R Z3312 u96 96) u120 120),(R (R Z3312 u96 96) u120 120)⟩⟩,⟨⟨(R u16 Z710 16),Z5062,(R u16 Z710 16),(R u16 Z710 16)⟩,⟨Z1611,(R (R Z5818 u109 109) u112 112),Z1611,Z1611⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6874,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3594⟩,⟨⟨(R u4 Z976 4),(R Z5236 u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1871,Z6054,Z1871,Z1871⟩,⟨(R u117 Z2744 117),(R Z7247 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3809⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R Z4453 u96 96) u120 120),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1167,(R Z5593 u96 96),Z1167,Z1167⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6490 u64 64),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3095,Z7639,Z3095,Z3095⟩⟩,⟨⟨(R u68 Z361 68),(R Z4980 u96 96),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1476,(R Z5692 u112 112),Z1476,Z1476⟩,⟨(R u14 Z2363 14),(R Z6706 u64 64),(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨Z3359,Z7784,Z3359,Z3359⟩⟩,⟨⟨Z748,(R Z5116 u96 96),Z748,Z748⟩,⟨Z1712,(R Z5842 u112 112),Z1712,Z1712⟩,⟨Z2635,Z6928,Z2635,Z2635⟩,Z3644⟩,⟨⟨(R u68 Z1013 68),Z5262,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1942,Z6178,Z1942,Z1942⟩,⟨(R u53 Z2763 53),(R Z7291 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4596 u112 112),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1195,(R Z5620 u96 96),Z1195,Z1195⟩,⟨Z2196,Z6550,Z2196,Z2196⟩,⟨Z3158,Z7673,Z3158,Z3158⟩⟩,⟨⟨(R u4 Z554 4),(R Z5004 u109 109),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u14 Z1516 14),(R Z5730 u109 109),(R u14 Z1516 14),(R u14 Z1516 14)⟩,⟨Z2412,Z6776,Z2412,Z2412⟩,⟨Z3472,(R Z7822 u64 64),Z3472,Z3472⟩⟩,⟨⟨(R u16 (R u14 Z771 14) 16),Z5137,(R u16 (R u14 Z771 14) 16),(R u16 (R u14 Z771 14) 16)⟩,⟨Z1788,Z5860,Z1788,Z1788⟩,⟨Z2678,Z7006,Z2678,Z2678⟩,Z3696⟩,⟨⟨Z1070,(R Z5297 u112 112),Z1070,Z1070⟩,⟨Z1975,Z6256,Z1975,Z1975⟩,⟨(R u53 Z2820 53),(R Z7352 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3930⟩⟩,⟨⟨⟨Z270,(R Z4664 u112 112),Z270,Z270⟩,⟨(R u90 Z1325 90),(R (R Z5637 u96 96) u112 112),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨(R Z2236 u123 123),Z6606,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3230,Z7699,Z3230,Z3230⟩⟩,⟨⟨(R (R (R Z650 u73 73) u78 78) u109 109),(R Z5036 u112 112),(R (R (R Z650 u73 73) u78 78) u109 109),(R (R (R Z650 u73 73) u78 78) u109 109)⟩,⟨Z1569,(R (R Z5792 u109 109) u120 120),Z1569,Z1569⟩,⟨(R (R Z2451 u109 109) u112 112),(R Z6838 u64 64),(R (R Z2451 u109 109) u112 112),(R (R Z2451 u109 109) u112 112)⟩,⟨Z3540,(R Z7845 u64 64),Z3540,Z3540⟩⟩,⟨⟨(R u90 Z899 90),(R Z5177 u112 112),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u4 Z1833 4),Z5998,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2722 53),Z7178,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3759⟩,⟨⟨Z1115,(R Z5520 u96 96),Z1115,Z1115⟩,⟨Z2013,Z6354,Z2013,Z2013⟩,⟨(R Z2883 u64 64),Z7384,(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4395 u112 112),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1146,(R Z5569 u112 112),Z1146,Z1146⟩,⟨Z2052,Z6450,Z2052,Z2052⟩,⟨(R u57 Z2948 57),Z7540,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z333,(R Z4924 u96 96),Z333,Z333⟩,⟨(R u91 (R u90 Z1422 90) 91),(R Z5673 u112 112),(R u91 (R u90 Z1422 90) 91),(R u91 (R u90 Z1422 90) 91)⟩,⟨Z2318,Z6674,Z2318,Z2318⟩,⟨(R (R (R Z3316 u96 96) u112 112) u120 120),(R Z7758 u64 64),(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R u16 Z714 16),Z5067,(R u16 Z714 16),(R u16 Z714 16)⟩,⟨(R u16 Z1618 16),(R (R Z5822 u109 109) u112 112),(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨Z2576,(R Z6880 u64 64),Z2576,Z2576⟩,Z3614⟩,⟨⟨(R u4 Z984 4),(R Z5241 u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 Z1888 53),Z6070,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2749 117),Z7259,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3828⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4484 u109 109),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1176,(R Z5599 u96 96),Z1176,Z1176⟩,⟨(R u106 Z2164 106),Z6510,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R (R Z3099 u122 122) u123 123),Z7646,(R (R Z3099 u122 122) u123 123),(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4985 u96 96),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1497,(R Z5698 u120 120),Z1497,Z1497⟩,⟨(R (R (R Z2398 u78 78) u109 109) u112 112),Z6719,(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R (R Z2398 u78 78) u109 109) u112 112)⟩,⟨Z3385,(R Z7793 u64 64),Z3385,Z3385⟩⟩,⟨⟨(R Z752 u80 80),(R Z5121 u96 96),(R Z752 u80 80),(R Z752 u80 80)⟩,⟨(R u106 Z1743 106),(R Z5846 u112 112),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2649,(R Z6958 u64 64),Z2649,Z2649⟩,Z3671⟩,⟨⟨(R u53 Z1027 53),(R Z5277 u109 109),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1952,Z6206,Z1952,Z1952⟩,⟨(R u117 Z2787 117),Z7328,(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z212 65),Z4620,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1203,(R (R (R Z5625 u96 96) u109 109) u112 112),Z1203,Z1203⟩,⟨Z2212,Z6558,Z2212,Z2212⟩,⟨(R Z3181 u64 64),Z7678,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u4 Z566 4),Z5011,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1535,(R (R Z5734 u112 112) u120 120),Z1535,Z1535⟩,⟨Z2416,Z6802,Z2416,Z2416⟩,⟨Z3495,(R Z7832 u64 64),Z3495,Z3495⟩⟩,⟨⟨(R u16 Z783 16),(R Z5158 u112 112),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1803,Z5867,Z1803,Z1803⟩,⟨Z2692,(R Z7021 u64 64),Z2692,Z2692⟩,Z3727⟩,⟨⟨Z1090,(R Z5308 u120 120),Z1090,Z1090⟩,⟨Z1982,Z6270,Z1982,Z1982⟩,⟨(R u117 Z2844 117),Z7358,(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z4052⟩⟩,⟨⟨⟨(R (R Z280 u66 66) u78 78),(R Z4672 u112 112),(R (R Z280 u66 66) u78 78),(R (R Z280 u66 66) u78 78)⟩,⟨(R (R u90 (R Z1336 u89 89) 90) u122 122),(R Z5642 u96 96),(R (R u90 (R Z1336 u89 89) 90) u122 122),(R (R u90 (R Z1336 u89 89) 90) u122 122)⟩,⟨(R Z2241 u123 123),Z6622,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R Z3235 u64 64),Z7719,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u16 (R u14 Z656 14) 16),(R Z5040 u112 112),(R u16 (R u14 Z656 14) 16),(R u16 (R u14 Z656 14) 16)⟩,⟨(R u91 Z1592 91),(R Z5797 u112 112),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2456,Z6844,Z2456,Z2456⟩,⟨Z3546,(R Z7850 u64 64),Z3546,Z3546⟩⟩,⟨⟨(R Z913 u66 66),(R Z5188 u120 120),(R Z913 u66 66),(R Z913 u66 66)⟩,⟨(R u4 Z1838 4),Z6014,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2729 53),Z7184,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3778⟩,⟨⟨Z1119,(R Z5528 u120 120),Z1119,Z1119⟩,⟨Z2021,Z6374,Z2021,Z2021⟩,⟨(R u57 Z2916 57),Z7388,(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z4120⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4201 u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1125,(R Z5551 u109 109),Z1125,Z1125⟩,⟨Z2026,Z6390,Z2026,Z2026⟩,⟨(R u57 Z2921 57),Z7395,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z306,Z4732,Z306,Z306⟩,⟨(R (R u91 (R Z1390 u89 89) 91) u123 123),(R (R Z5647 u96 96) u120 120),(R (R u91 (R Z1390 u89 89) 91) u123 123),(R (R u91 (R Z1390 u89 89) 91) u123 123)⟩,⟨(R Z2264 u42 42),Z6638,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3257,(R Z7729 u64 64),Z3257,Z3257⟩⟩,⟨⟨(R u16 (R u14 Z668 14) 16),Z5045,(R u16 (R u14 Z668 14) 16),(R u16 (R u14 Z668 14) 16)⟩,⟨(R u91 Z1597 91),Z5804,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2465,(R Z6855 u64 64),Z2465,Z2465⟩,Z3583⟩,⟨⟨(R u91 Z954 91),Z5226,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u68 Z1857 68),(R Z6026 u64 64),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2737 117),(R Z7226 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3791⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4436 u96 96),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1158,Z5584,Z1158,Z1158⟩,⟨(R (R Z2077 u112 112) u120 120),Z6466,(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨(R u57 Z3010 57),Z7593,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z341 4),Z4936,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1458,(R Z5685 u109 109),Z1458,Z1458⟩,⟨Z2350,(R Z6688 u64 64),Z2350,Z2350⟩,⟨Z3339,Z7764,Z3339,Z3339⟩⟩,⟨⟨Z721,Z5103,Z721,Z721⟩,⟨(R u1 Z1663 1),(R (R Z5834 u109 109) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2602,Z6908,Z2602,Z2602⟩,Z3620⟩,⟨⟨(R u68 Z999 68),(R Z5246 u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1909 117),Z6088,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2754 53),Z7272,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3833⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4528 u112 112),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1181,(R (R Z5604 u96 96) u120 120),Z1181,Z1181⟩,⟨(R u106 Z2173 106),(R Z6530 u64 64),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7654,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z515,(R Z4990 u96 96),Z515,Z515⟩,⟨(R u14 Z1503 14),(R Z5718 u112 112),(R u14 Z1503 14),(R u14 Z1503 14)⟩,⟨Z2405,(R Z6763 u64 64),Z2405,Z2405⟩,⟨Z3427,Z7806,Z3427,Z3427⟩⟩,⟨⟨(R u16 (R u14 Z759 14) 16),Z5127,(R u16 (R u14 Z759 14) 16),(R u16 (R u14 Z759 14) 16)⟩,⟨(R u106 Z1755 106),(R Z5851 u112 112),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R Z2665 u123 123),Z6978,(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3683⟩,⟨⟨(R u117 Z1058 117),(R Z5286 u109 109),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1965,Z6222,Z1965,Z1965⟩,⟨(R u53 Z2807 53),Z7339,(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3880⟩⟩,⟨⟨⟨Z225,(R Z4639 u109 109),Z225,Z225⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R Z5630 u96 96) u109 109),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2220,Z6570,Z2220,Z2220⟩,⟨Z3200,(R Z7684 u64 64),Z3200,Z3200⟩⟩,⟨⟨(R u14 Z607 14),Z5028,(R u14 Z607 14),(R u14 Z607 14)⟩,⟨Z1556,Z5745,Z1556,Z1556⟩,⟨Z2444,Z6820,Z2444,Z2444⟩,⟨Z3527,Z7837,Z3527,Z3527⟩⟩,⟨⟨Z864,(R Z5170 u109 109),Z864,Z864⟩,⟨Z1816,Z5974,Z1816,Z1816⟩,⟨(R Z2713 u120 120),Z7028,(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3735⟩,⟨⟨Z1103,(R (R Z5513 u96 96) u109 109),Z1103,Z1103⟩,⟨Z2001,Z6280,Z2001,Z2001⟩,⟨(R Z2857 u120 120),Z7365,(R Z2857 u120 120),(R Z2857 u120 120)⟩,(R Z4072 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4240 u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1129,(R (R Z5559 u109 109) u112 112),Z1129,Z1129⟩,⟨Z2030,Z6402,Z2030,Z2030⟩,⟨(R u57 Z2928 57),Z7509,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z322,Z4912,Z322,Z322⟩,⟨Z1394,(R Z5651 u96 96),Z1394,Z1394⟩,⟨(R u106 Z2270 106),Z6654,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R Z3263 u123 123),(R Z7740 u64 64),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨(R u16 Z707 16),Z5059,(R u16 Z707 16),(R u16 Z707 16)⟩,⟨Z1607,(R Z5813 u120 120),Z1607,Z1607⟩,⟨(R Z2475 u64 64),Z6870,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3589⟩,⟨⟨Z966,(R Z5231 u120 120),Z966,Z966⟩,⟨(R u68 Z1863 68),Z6040,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2741 117),(R Z7237 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3803⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4443 u96 96) u112 112),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1163,(R (R Z5590 u96 96) u109 109),Z1163,Z1163⟩,⟨(R (R Z2082 u112 112) u120 120),Z6480,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨Z3072,Z7620,Z3072,Z3072⟩⟩,⟨⟨(R u16 (R u4 Z351 4) 16),Z4977,(R u16 (R u4 Z351 4) 16),(R u16 (R u4 Z351 4) 16)⟩,⟨Z1471,(R (R Z5689 u112 112) u120 120),Z1471,Z1471⟩,⟨(R u14 Z2357 14),(R Z6698 u64 64),(R u14 Z2357 14),(R u14 Z2357 14)⟩,⟨Z3353,Z7779,Z3353,Z3353⟩⟩,⟨⟨Z745,(R Z5111 u120 120),Z745,Z745⟩,⟨(R u65 Z1700 65),(R (R Z5839 u112 112) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2611 u122 122),Z6920,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3639⟩,⟨⟨(R u68 Z1008 68),Z5252,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1935,(R Z6098 u64 64),Z1935,Z1935⟩,⟨(R u53 Z2758 53),Z7287,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3860⟩⟩,⟨⟨⟨Z175,(R Z4592 u109 109),Z175,Z175⟩,⟨Z1185,(R (R Z5617 u96 96) u109 109),Z1185,Z1185⟩,⟨(R (R u106 Z2183 106) u122 122),Z6538,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7659 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u91 Z538 91),(R Z4998 u120 120),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R u14 Z1510 14),(R (R Z5725 u109 109) u112 112),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨Z2409,Z6773,Z2409,Z2409⟩,⟨Z3469,(R Z7814 u64 64),Z3469,Z3469⟩⟩,⟨⟨(R u16 Z766 16),(R Z5134 u120 120),(R u16 Z766 16),(R u16 Z766 16)⟩,⟨Z1776,Z5856,Z1776,Z1776⟩,⟨Z2671,(R Z6991 u64 64),Z2671,Z2671⟩,Z3690⟩,⟨⟨(R u117 Z1065 117),(R (R Z5294 u112 112) u120 120),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1972,Z6246,Z1972,Z1972⟩,⟨(R u53 Z2817 53),Z7343,(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3884⟩⟩,⟨⟨⟨Z251,(R (R Z4660 u112 112) u120 120),Z251,Z251⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R (R Z5634 u96 96) u112 112) u120 120),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2228,Z6594,Z2228,Z2228⟩,⟨(R Z3207 u122 122),Z7691,(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨(R (R Z646 u73 73) u78 78),(R (R Z5032 u109 109) u120 120),(R (R Z646 u73 73) u78 78),(R (R Z646 u73 73) u78 78)⟩,⟨Z1563,(R (R Z5789 u109 109) u112 112),Z1563,Z1563⟩,⟨(R (R Z2448 u109 109) u112 112),(R Z6828 u64 64),(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,⟨Z3534,(R Z7841 u64 64),Z3534,Z3534⟩⟩,⟨⟨(R Z890 u26 26),(R (R Z5174 u112 112) u120 120),(R Z890 u26 26),(R Z890 u26 26)⟩,⟨(R u4 Z1827 4),Z5986,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2717 u120 120),(R Z7036 u64 64),(R Z2717 u120 120),(R Z2717 u120 120)⟩,Z3741⟩,⟨⟨Z1110,(R (R Z5517 u96 96) u120 120),Z1110,Z1110⟩,⟨Z2010,(R Z6290 u64 64),Z2010,Z2010⟩,⟨Z2878,Z7373,Z2878,Z2878⟩,(R Z4093 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4372 u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1137,(R Z5566 u112 112),Z1137,Z1137⟩,⟨Z2044,Z6436,Z2044,Z2044⟩,⟨(R u121 Z2942 121),Z7527,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z329,Z4919,Z329,Z329⟩,⟨(R (R Z1418 u26 26) u27 27),Z5657,(R (R Z1418 u26 26) u27 27),(R (R Z1418 u26 26) u27 27)⟩,⟨(R (R Z2293 u76 76) u112 112),Z6666,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨(R (R Z3313 u96 96) u112 112),Z7754,(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨(R u16 Z711 16),Z5064,(R u16 Z711 16),(R u16 Z711 16)⟩,⟨(R u16 Z1612 16),(R (R (R Z5819 u109 109) u112 112) u120 120),(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6877 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3595⟩,⟨⟨(R u4 Z978 4),(R Z5238 u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1874 53),Z6058,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2745 117),Z7253,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3823⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z4455 u96 96) u120 120),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1169,(R (R Z5594 u96 96) u120 120),Z1169,Z1169⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6492 u64 64),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3096,Z7640,Z3096,Z3096⟩⟩,⟨⟨(R u68 Z366 68),(R Z4982 u96 96),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1481,Z5693,Z1481,Z1481⟩,⟨(R u14 Z2364 14),(R Z6708 u64 64),(R u14 Z2364 14),(R u14 Z2364 14)⟩,⟨Z3373,Z7785,Z3373,Z3373⟩⟩,⟨⟨Z749,(R Z5118 u96 96),Z749,Z749⟩,⟨(R Z1734 u42 42),(R (R Z5843 u112 112) u120 120),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2639,Z6929,Z2639,Z2639⟩,Z3647⟩,⟨⟨(R u68 Z1015 68),Z5263,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1945,Z6182,Z1945,Z1945⟩,⟨(R u117 Z2784 117),(R Z7292 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4600,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1197,(R (R Z5621 u96 96) u120 120),Z1197,Z1197⟩,⟨Z2198,Z6553,Z2198,Z2198⟩,⟨Z3175,Z7674,Z3175,Z3175⟩⟩,⟨⟨(R u4 Z555 4),(R Z5005 u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u14 Z1520 14),(R Z5731 u109 109),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨Z2413,Z6777,Z2413,Z2413⟩,⟨Z3488,Z7824,Z3488,Z3488⟩⟩,⟨⟨(R u16 (R u14 Z772 14) 16),(R Z5141 u112 112),(R u16 (R u14 Z772 14) 16),(R u16 (R u14 Z772 14) 16)⟩,⟨Z1789,Z5861,Z1789,Z1789⟩,⟨Z2679,(R Z7008 u64 64),Z2679,Z2679⟩,Z3719⟩,⟨⟨Z1076,Z5298,Z1076,Z1076⟩,⟨Z1976,Z6260,Z1976,Z1976⟩,⟨(R u53 Z2821 53),Z7353,(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3950⟩⟩,⟨⟨⟨(R (R Z275 u66 66) u78 78),(R Z4668 u112 112),(R (R Z275 u66 66) u78 78),(R (R Z275 u66 66) u78 78)⟩,⟨(R u90 (R u74 Z1326 74) 90),(R Z5638 u96 96),(R u90 (R u74 Z1326 74) 90),(R u90 (R u74 Z1326 74) 90)⟩,⟨(R Z2238 u123 123),Z6610,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R Z3232 u64 64),Z7701,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R Z651 u73 73) u109 109),(R Z5037 u112 112),(R (R Z651 u73 73) u109 109),(R (R Z651 u73 73) u109 109)⟩,⟨Z1573,(R Z5794 u109 109),Z1573,Z1573⟩,⟨(R Z2452 u112 112),Z6839,(R Z2452 u112 112),(R Z2452 u112 112)⟩,⟨Z3542,(R Z7847 u64 64),Z3542,Z3542⟩⟩,⟨⟨(R u90 Z901 90),(R Z5179 u120 120),(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R u4 Z1834 4),Z6002,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2724 53),Z7179,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3761⟩,⟨⟨Z1116,Z5521,Z1116,Z1116⟩,⟨Z2016,Z6358,Z2016,Z2016⟩,⟨(R Z2884 u64 64),Z7385,(R Z2884 u64 64),(R Z2884 u64 64)⟩,(R Z4108 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4396 u112 112),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1151,(R Z5570 u112 112),Z1151,Z1151⟩,⟨Z2055,Z6454,Z2055,Z2055⟩,⟨(R u57 Z2951 57),Z7541,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z334,(R Z4929 u109 109),Z334,Z334⟩,⟨(R u91 (R u90 Z1424 90) 91),(R (R Z5680 u109 109) u112 112),(R u91 (R u90 Z1424 90) 91),(R u91 (R u90 Z1424 90) 91)⟩,⟨Z2319,Z6676,Z2319,Z2319⟩,⟨Z3317,Z7759,Z3317,Z3317⟩⟩,⟨⟨(R u16 Z715 16),Z5070,(R u16 Z715 16),(R u16 Z715 16)⟩,⟨(R u16 Z1620 16),(R Z5825 u109 109),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨Z2581,(R Z6882 u64 64),Z2581,Z2581⟩,Z3615⟩,⟨⟨(R u4 Z986 4),(R Z5242 u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1891 53),Z6074,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2750 117),Z7260,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3829⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4492,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1177,(R (R Z5600 u96 96) u109 109),Z1177,Z1177⟩,⟨(R u106 (R u74 Z2166 74) 106),Z6514,(R u106 (R u74 Z2166 74) 106),(R u106 (R u74 Z2166 74) 106)⟩,⟨(R (R Z3100 u122 122) u123 123),Z7648,(R (R Z3100 u122 122) u123 123),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4986 u96 96),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1498 u89 89),Z5699,(R Z1498 u89 89),(R Z1498 u89 89)⟩,⟨Z2401,(R Z6730 u64 64),Z2401,Z2401⟩,⟨Z3388,(R Z7795 u64 64),Z3388,Z3388⟩⟩,⟨⟨(R Z753 u80 80),(R (R Z5123 u96 96) u120 120),(R Z753 u80 80),(R Z753 u80 80)⟩,⟨Z1744,(R (R Z5847 u112 112) u120 120),Z1744,Z1744⟩,⟨Z2658,Z6967,Z2658,Z2658⟩,Z3672⟩,⟨⟨(R u53 Z1032 53),(R Z5278 u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1954,Z6210,Z1954,Z1954⟩,⟨(R u117 Z2788 117),(R Z7331 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z4621 u109 109) u112 112),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1207,(R (R Z5626 u96 96) u109 109),Z1207,Z1207⟩,⟨Z2215,Z6560,Z2215,Z2215⟩,⟨(R Z3182 u64 64),Z7679,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z599,(R Z5021 u109 109),Z599,Z599⟩,⟨(R u90 Z1544 90),(R Z5735 u112 112),(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨Z2417,Z6803,Z2417,Z2417⟩,⟨Z3498,Z7833,Z3498,Z3498⟩⟩,⟨⟨(R u1 Z814 1),(R Z5161 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1808,(R Z5869 u120 120),Z1808,Z1808⟩,⟨Z2694,Z7022,Z2694,Z2694⟩,Z3729⟩,⟨⟨Z1093,(R Z5309 u120 120),Z1093,Z1093⟩,⟨Z1984,Z6272,Z1984,Z1984⟩,⟨(R u117 Z2845 117),Z7359,(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z4056⟩⟩,⟨⟨⟨Z281,Z4676,Z281,Z281⟩,⟨(R u91 Z1372 91),(R (R Z5643 u96 96) u120 120),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2242,(R Z6626 u64 64),Z2242,Z2242⟩,⟨Z3237,(R Z7722 u64 64),Z3237,Z3237⟩⟩,⟨⟨(R u14 Z660 14),(R Z5041 u112 112),(R u14 Z660 14),(R u14 Z660 14)⟩,⟨Z1593,(R (R Z5798 u112 112) u120 120),Z1593,Z1593⟩,⟨(R u16 Z2458 16),Z6845,(R u16 Z2458 16),(R u16 Z2458 16)⟩,⟨Z3547,(R Z7851 u64 64),Z3547,Z3547⟩⟩,⟨⟨Z917,(R Z5189 u120 120),Z917,Z917⟩,⟨(R u68 Z1848 68),Z6016,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2731 53),Z7185,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3780⟩,⟨⟨Z1121,(R Z5535 u112 112),Z1121,Z1121⟩,⟨Z2022,Z6378,Z2022,Z2022⟩,⟨(R u57 Z2917 57),(R Z7391 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z4124⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30600 ok30600)
