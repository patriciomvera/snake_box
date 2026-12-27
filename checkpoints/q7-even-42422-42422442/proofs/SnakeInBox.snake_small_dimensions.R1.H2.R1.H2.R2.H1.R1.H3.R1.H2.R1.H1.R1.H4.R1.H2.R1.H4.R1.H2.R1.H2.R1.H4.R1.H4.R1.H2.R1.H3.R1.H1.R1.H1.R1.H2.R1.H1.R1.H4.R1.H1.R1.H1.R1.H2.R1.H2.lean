import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
private def s37168 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342661) (lf 57349) (lf 57349)) (node (lf 8191210140077751713934) (lf 92368640737296) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 46734412161093) (lf 7822230227550390878248) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676933) (lf 8560036922513145774088) (lf 15906676933) (lf 15906676933))) (node (node (lf 79791760605869320014209028) (lf 3416479) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 31338833174537) (lf 8264916047727113371672) (lf 31338833174537) (lf 31338833174537)) (node (lf 13893197963) (lf 109963645616186) (lf 13893197963) (lf 13893197963)) (node (lf 16980484269) (lf 11141382182) (lf 16980484269) (lf 16980484269))) (node (node (lf 927828394321764490) (lf 774706001822973982) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 102816485367955) (lf 810742494416699420) (lf 102816485367955) (lf 102816485367955)) (node (lf 729159) (lf 7600959383852160712768) (lf 729159) (lf 729159)) (node (lf 8389615675) (lf 1098971775351849002) (lf 8389615675) (lf 8389615675))) (node (node (lf 12282159251) (lf 918841538447507508) (lf 12282159251) (lf 12282159251)) (node (lf 35737953542185) (lf 7822176178857304195102) (lf 35737953542185) (lf 35737953542185)) (node (lf 6510321749) (lf 1044957720103157796) (lf 6510321749) (lf 6510321749)) (lf 3473689))) (node (node (node (lf 1335443) (lf 3473749) (lf 1335443) (lf 1335443)) (node (lf 319523) (lf 109960827043856) (lf 319523) (lf 319523)) (node (lf 8412634141899923931268) (lf 7379562412976084877352) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911047) (lf 130851011411976) (lf 16040911047) (lf 16040911047))) (node (node (lf 7379382255801213173892) (lf 878301992559493136) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128104447385737) (lf 8264952076524132401176) (lf 128104447385737) (lf 128104447385737)) (node (lf 1062970472097464516) (lf 116561923440716) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1958121) (lf 1310800) (lf 1958121) (lf 1958121))) (node (node (lf 87970662170760) (lf 878307491728326696) (lf 87970662170760) (lf 87970662170760)) (node (lf 64324987412517) (lf 864790088797028380) (lf 64324987412517) (lf 64324987412517)) (node (lf 1826967) (lf 1004392885984198664) (lf 1826967) (lf 1826967)) (node (lf 16980599029) (lf 655408) (lf 16980599029) (lf 16980599029))) (node (node (lf 88520954929289) (lf 954870335869190202) (lf 88520954929289) (lf 88520954929289)) (node (lf 105015911276699) (lf 138549069316126) (lf 105015911276699) (lf 105015911276699)) (node (lf 1135030266232471756) (lf 122608297689136) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3195173))) (node (node (node (lf 1613957) (lf 3539297) (lf 1613957) (lf 1613957)) (node (lf 125905692598437) (lf 711652306021744664) (lf 125905692598437) (lf 125905692598437)) (node (lf 57729259987013) (lf 100067101294636) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638012073) (lf 9530114062) (lf 15638012073) (lf 15638012073))) (node (node (lf 11476885643) (lf 878301993096364056) (lf 11476885643) (lf 11476885643)) (node (lf 8633913990596238000266) (lf 9298023787849274884120) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 53331750412365) (lf 7527136372163099492404) (lf 53331750412365) (lf 53331750412365)) (node (lf 8389566565) (lf 1044925280483147812) (lf 8389566565) (lf 8389566565))) (node (node (lf 29139004465157) (lf 12215148598) (lf 29139004465157) (lf 29139004465157)) (node (lf 1098977826827436180) (lf 900822184887795740) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15101272277) (lf 14966439950) (lf 15101272277) (lf 15101272277)) (node (lf 3162371) (lf 16375513144) (lf 3162371) (lf 3162371))) (node (node (lf 2080595987) (lf 954875282128011340) (lf 2080595987) (lf 2080595987)) (node (lf 4362592311) (lf 7084387480700872769566) (lf 4362592311) (lf 4362592311)) (node (lf 942181) (lf 15570985064) (lf 942181) (lf 942181)) (lf 3178801))) (node (node (node (lf 11208351879) (lf 3162479) (lf 11208351879) (lf 11208351879)) (node (lf 127005875314855) (lf 6715326495137909162008) (lf 127005875314855) (lf 127005875314855)) (node (lf 119310502109321) (lf 105565196386356) (lf 119310502109321) (lf 119310502109321)) (node (lf 15772246187) (lf 97866467393556) (lf 15772246187) (lf 15772246187))) (node (node (lf 43431850270731) (lf 107214597963804) (lf 43431850270731) (lf 43431850270731)) (node (lf 35737416572945) (lf 918821190502694940) (lf 35737416572945) (lf 35737416572945)) (node (lf 1728659) (lf 7379562420672666271798) (lf 1728659) (lf 1728659)) (node (lf 1135041812513849524) (lf 11140464678) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 954862087049461892) (lf 14227767331) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 135802505322663) (lf 1135017065582231580) (lf 135802505322663) (lf 135802505322663)) (node (lf 1827037) (lf 14966587448) (lf 1827037) (lf 1827037)) (node (lf 3358987) (lf 134155988795496) (lf 3358987) (lf 3358987))) (node (node (lf 1288046537603203086) (lf 9297843639466133225488) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 1581121) (lf 94569274638376) (lf 1581121) (lf 1581121)) (node (lf 1990819) (lf 738678308946083848) (lf 1990819) (lf 1990819)) (lf 3522875)))) (node (node (node (node (lf 1106053) (lf 3457353) (lf 1106053) (lf 1106053)) (node (lf 106113677910161) (lf 7379454313390888255504) (lf 106113677910161) (lf 106113677910161)) (node (lf 97926681079912863791333380) (lf 7084369471799921393704) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369543845) (lf 9127198728) (lf 15369543845) (lf 15369543845))) (node (node (lf 92919001325703) (lf 3359103) (lf 92919001325703) (lf 92919001325703)) (node (lf 26940786647049) (lf 105563317338136) (lf 26940786647049) (lf 26940786647049)) (node (lf 59928551710789) (lf 123157785346106) (lf 59928551710789) (lf 59928551710789)) (node (lf 130307497500845) (lf 1310768) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 26939175854089) (lf 878300893987373086) (lf 26939175854089) (lf 26939175854089)) (node (lf 133603213631667) (lf 12080021532) (lf 133603213631667) (lf 133603213631667)) (node (lf 581655) (lf 7822338327135587500096) (lf 581655) (lf 581655)) (node (lf 16980599027) (lf 127554758180906) (lf 16980599027) (lf 16980599027))) (node (node (lf 6715326495144419672198) (lf 1008913530995081268) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3825639465) (lf 6641602572536254922782) (lf 3825639465) (lf 3825639465)) (node (lf 6241820749) (lf 14966636582) (lf 6241820749) (lf 6241820749)) (lf 3391773))) (node (node (node (lf 1409359877) (lf 3408215) (lf 1409359877) (lf 1409359877)) (node (lf 1368227) (lf 138548129792016) (lf 1368227) (lf 1368227)) (node (lf 5302198343) (lf 8265006128515753967656) (lf 5302198343) (lf 5302198343)) (node (lf 9076870068535266164902) (lf 81373390077966) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7379454317793767399556) (lf 918841536031588368) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 127554691580040) (lf 7822239225953552613400) (lf 127554691580040) (lf 127554691580040)) (node (lf 61028197523471) (lf 123159127523406) (lf 61028197523471) (lf 61028197523471)) (node (lf 8255332403) (lf 16375873652) (lf 8255332403) (lf 8255332403))) (node (node (lf 10134659219) (lf 1008898681950502947) (lf 10134659219) (lf 10134659219)) (node (lf 64325255864341) (lf 954862082686615580) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076798002143725928598) (lf 14161084424) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16980549853) (lf 16375513136) (lf 16980549853) (lf 16980549853))) (node (node (lf 119307817394313) (lf 900827140743299136) (lf 119307817394313) (lf 119307817394313)) (node (lf 102816351084699) (lf 7379508364282998194206) (lf 102816351084699) (lf 102816351084699)) (node (lf 1843297) (lf 1826872) (lf 1843297) (lf 1843297)) (lf 3326245))) (node (node (node (lf 1105927) (lf 3260771) (lf 1105927) (lf 1105927)) (node (lf 125906229502117) (lf 810731499300290584) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535120437257) (lf 112161729380396) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315742763) (lf 134149948997646) (lf 7315742763) (lf 7315742763))) (node (node (lf 13758734475) (lf 918841536568459288) (lf 13758734475) (lf 13758734475)) (node (lf 59926672416811) (lf 8265060162915189489688) (lf 59926672416811) (lf 59926672416811)) (node (lf 53331750412305) (lf 9298023803242437673012) (lf 53331750412305) (lf 53331750412305)) (node (lf 7852564533) (lf 11006312484) (lf 7852564533) (lf 7852564533))) (node (node (lf 83418980840614172431630340) (lf 12483584058) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 34638441930791) (lf 1008908577555300380) (lf 34638441930791) (lf 34638441930791)) (node (lf 15101272217) (lf 1062972117136277518) (lf 15101272217) (lf 15101272217)) (node (lf 3260675) (lf 12751339582) (lf 3260675) (lf 3260675))) (node (node (lf 10671579275) (lf 1008922877850550356) (lf 10671579275) (lf 10671579275)) (node (lf 4228341791) (lf 7379562407478526738462) (lf 4228341791) (lf 4228341791)) (node (lf 1925349) (lf 15973736558) (lf 1925349) (lf 1925349)) (lf 3162419))) (node (node (node (lf 7305658333200028598407) (lf 3252619) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1035927981128999074) (lf 8264852997332330070040) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 972888033719779464) (lf 116560312827956) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 68726792233005) (lf 81369229623316) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9961593097067841052682) (lf 105557613084700) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 1369129474381414416) (lf 11274616860) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 102762089264516544363790356) (lf 8265006136212335362102) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577880247) (lf 801731996895559718) (lf 16577880247) (lf 16577880247))) (node (node (lf 1677910023) (lf 15033172003) (lf 1677910023) (lf 1677910023)) (node (lf 1107986125593821334) (lf 1008919572671741980) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1810587) (lf 10738098256) (lf 1810587) (lf 1810587)) (node (lf 3326223) (lf 8560172060188781084734) (lf 3326223) (lf 3326223))) (node (node (lf 10551816850382935736334) (lf 9663905808) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 175926223028280) (lf 105564391079976) (lf 175926223028280) (lf 175926223028280)) (node (lf 7852597349) (lf 10738532360) (lf 7852597349) (lf 7852597349)) (lf 3277119)))) (node (node (node (node (lf 1597573) (lf 3457357) (lf 1597573) (lf 1597573)) (node (lf 123705863905425) (lf 6641602564839673528336) (lf 123705863905425) (lf 123705863905425)) (node (lf 125907840344261) (lf 8264961092519480180776) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047274567) (lf 9127264264) (lf 7047274567) (lf 7047274567))) (node (node (lf 92918464454789) (lf 3473791) (lf 92918464454789) (lf 92918464454789)) (node (lf 57727112224777) (lf 116558433779736) (lf 57727112224777) (lf 57727112224777)) (node (lf 12249052440094493458500) (lf 113262583201856) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 7449960527) (lf 129753110380592) (lf 7449960527) (lf 7449960527))) (node (node (lf 1225005488064806920) (lf 918841536971112478) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 8929043885775664726162) (lf 13422362652) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1777863) (lf 9298086860234290741312) (lf 1777863) (lf 1777863)) (node (lf 16846250171) (lf 11945787440) (lf 16846250171) (lf 16846250171))) (node (node (lf 31337759285257) (lf 864791194952532022) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362543129) (lf 98966650126366) (lf 4362543129) (lf 4362543129)) (node (lf 6241755165) (lf 14966669354) (lf 6241755165) (lf 6241755165)) (lf 3522845))) (node (node (node (lf 4630683653) (lf 3490139) (lf 4630683653) (lf 4630683653)) (node (lf 29140078370853) (lf 6863008529720864587792) (lf 29140078370853) (lf 29140078370853)) (node (lf 13893181639) (lf 7600977385056530694184) (lf 13893181639) (lf 13893181639)) (node (lf 7047028777) (lf 91268994875406) (lf 7047028777) (lf 7047028777))) (node (node (lf 9814001136677396004875) (lf 107212584484888) (lf 9814001136677396004875) (lf 9814001136677396004875)) (node (lf 10994736881380184383522) (lf 7379535382582227583000) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 113813078204559) (lf 138553498501216) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846348531) (lf 747687701855387684) (lf 16846348531) (lf 16846348531))) (node (node (lf 7748434236364146507923) (lf 11544059948) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 99517816152213) (lf 864791188308672540) (lf 99517816152213) (lf 99517816152213)) (node (lf 729173) (lf 1004410478170505224) (lf 729173) (lf 729173)) (node (lf 25636585534) (lf 129754318340146) (lf 25636585534) (lf 25636585534))) (node (node (lf 972861642219094152) (lf 1008911880586788928) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1126004372998078618) (lf 9297969747952281223198) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 193520556802128) (lf 127558314950712) (lf 193520556802128) (lf 193520556802128)) (lf 3309863))) (node (node (node (lf 4764852231) (lf 3211625) (lf 4764852231) (lf 4764852231)) (node (lf 8412526037914533249156) (lf 900803493189877784) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 99135164195684672269221896) (lf 7379508371979579588652) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040960235) (lf 1098966279941685268) (lf 16040960235) (lf 16040960235))) (node (node (lf 13758734469) (lf 107212987154460) (lf 13758734469) (lf 13758734469)) (node (lf 11611234469) (lf 9298167903037351002136) (lf 11611234469) (lf 11611234469)) (node (lf 53331750363153) (lf 7822338320538517733428) (lf 53331750363153) (lf 53331750363153)) (node (lf 139104664576181) (lf 1098968476816965668) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 117110136283283) (lf 12886237248) (lf 117110136283283) (lf 117110136283283)) (node (lf 11437260579666835947542) (lf 927847081589604380) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 1007709) (lf 1004407180440879124) (lf 1007709) (lf 1007709)) (node (lf 3350935) (lf 13153992772) (lf 3350935) (lf 3350935))) (node (node (lf 837756402512576650) (lf 1135030259721961507) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 106115691405471) (lf 9298023791147809767454) (lf 106115691405471) (lf 106115691405471)) (node (lf 1925351) (lf 1062972120357503038) (lf 1925351) (lf 1925351)) (lf 3506485))) (node (node (node (lf 22541666230281) (lf 3449251) (lf 22541666230281) (lf 22541666230281)) (node (lf 1384489) (lf 6715371531134182948888) (lf 1384489) (lf 1384489)) (node (lf 1044953874296242312) (lf 105565330604086) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 15906726093) (lf 129752305074196) (lf 15906726093) (lf 15906726093))) (node (node (lf 87420906365063) (lf 113260637044764) (lf 87420906365063) (lf 87420906365063)) (node (lf 32439284441139) (lf 864783491727163420) (lf 32439284441139) (lf 32439284441139)) (node (lf 134705007206597) (lf 9298167919530025418806) (lf 134705007206597) (lf 134705007206597)) (node (lf 206715971502168) (lf 1044926379994841126) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 2080563207) (lf 16912449571) (lf 2080563207) (lf 2080563207)) (node (lf 31339772813353) (lf 1135030259721961500) (lf 31339772813353) (lf 31339772813353)) (node (lf 1728715) (lf 134151156957267) (lf 1728715) (lf 1728715)) (lf 3457297)) (node (node (lf 88521357582479) (lf 1008885487810871312) (lf 88521357582479) (lf 88521357582479)) (node (lf 12953575585) (lf 116559507521576) (lf 12953575585) (lf 12953575585)) (node (lf 7315693637) (lf 6125057697579801018376) (lf 7315693637) (lf 7315693637)) (lf 3408193)))) (node (node (node (node (lf 1597575) (lf 3211601) (lf 1597575) (lf 1597575)) (node (lf 1008911880453079192) (lf 98965710602256) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 125908377247941) (lf 7600896320263237877800) (lf 125908377247941) (lf 125908377247941)) (node (lf 16577798375) (lf 107761266884616) (lf 16577798375) (lf 16577798375))) (node (node (lf 110511187435657) (lf 107212047613968) (lf 110511187435657) (lf 110511187435657)) (node (lf 57728185999369) (lf 6862999526919656341528) (lf 57728185999369) (lf 57728185999369)) (node (lf 15906480331) (lf 113263120072776) (lf 15906480331) (lf 15906480331)) (node (lf 16040911055) (lf 107762877497400) (lf 16040911055) (lf 16040911055))) (node (node (lf 9731956873) (lf 11275624488) (lf 9731956873) (lf 9731956873)) (node (lf 31339638579237) (lf 15033171996) (lf 31339638579237) (lf 31339638579237)) (node (lf 2023635) (lf 9298167931624653324364) (lf 2023635) (lf 2023635)) (node (lf 1711436586065756268) (lf 127550328602672) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 84628054252196339615170568) (lf 954870335600754742) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 11585104751532957909018) (lf 109961766567966) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16980386013) (lf 14965735472) (lf 16980386013) (lf 16980386013)) (lf 3473695))) (node (node (node (lf 11074084997) (lf 3440993) (lf 11074084997) (lf 11074084997)) (node (lf 88255274414891845003001860) (lf 9297996761853464100880) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13893165191) (lf 8265096200508301541416) (lf 13893165191) (lf 13893165191)) (node (lf 128108608430249) (lf 855761998687174670) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1663115) (lf 10201096216) (lf 1663115) (lf 1663115)) (node (lf 129205167022219) (lf 7379562404179991855128) (lf 129205167022219) (lf 129205167022219)) (node (lf 1071978770998050958) (lf 8264961099116549947444) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 2007157) (lf 90163711967268) (lf 2007157) (lf 2007157))) (node (node (lf 15944596496389) (lf 12080930868) (lf 15944596496389) (lf 15944596496389)) (node (lf 99517749035156) (lf 954863182198259740) (lf 99517749035156) (lf 99517749035156)) (node (lf 6510288921) (lf 116009215311886) (lf 6510288921) (lf 6510288921)) (node (lf 2072769) (lf 655416) (lf 2072769) (lf 2072769))) (node (node (lf 2080612379) (lf 927851487487967304) (lf 2080612379) (lf 2080612379)) (node (lf 1564735) (lf 7600878300367170224158) (lf 1564735) (lf 1564735)) (node (lf 15101272225) (lf 14966882372) (lf 15101272225) (lf 15101272225)) (lf 3244331))) (node (node (node (lf 10134560903) (lf 3178861) (lf 10134560903) (lf 10134560903)) (node (lf 10847144912192706764834) (lf 1134990677302804504) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 128106595147973) (lf 8265069181109560524844) (lf 128106595147973) (lf 128106595147973)) (node (lf 16846282987) (lf 765693304271880212) (lf 16846282987) (lf 16846282987))) (node (node (lf 112161729888388) (lf 1597468) (lf 112161729888388) (lf 112161729888388)) (node (lf 129753983303844) (lf 810734797835190300) (lf 129753983303844) (lf 129753983303844)) (node (lf 942163) (lf 9298113875234985246772) (lf 942163) (lf 942163)) (node (lf 139104664330421) (lf 127554355527716) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 117110136283269) (lf 13423370312) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015642841239) (lf 918844280247222300) (lf 105015642841239) (lf 105015642841239)) (node (lf 1007691) (lf 122606956314666) (lf 1007691) (lf 1007691)) (node (lf 3211529) (lf 15570108496) (lf 3211529) (lf 3211529))) (node (node (lf 156136825397274) (lf 83572547584016) (lf 156136825397274) (lf 156136825397274)) (node (lf 864796144299327646) (lf 9298077834343338311710) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1990891) (lf 1071986468652433516) (lf 1990891) (lf 1990891)) (lf 3506487))) (node (node (node (lf 79790579942186610048679940) (lf 3187075) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57727112241189) (lf 9297915701458217795608) (lf 57727112241189) (lf 57727112241189)) (node (lf 13893214411) (lf 116560447045686) (lf 13893214411) (lf 13893214411)) (node (lf 16980484325) (lf 90170691551268) (lf 16980484325) (lf 16980484325))) (node (node (lf 113810124955783) (lf 123158389325852) (lf 113810124955783) (lf 113810124955783)) (node (lf 92487031319405306755432466) (lf 954855485616750620) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8117540287063797563540) (lf 8265096210403906191418) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 206715166064696) (lf 11408900138) (lf 206715166064696) (lf 206715166064696))) (node (node (lf 10671562903) (lf 819754099167117364) (lf 10671562903) (lf 10671562903)) (node (lf 4362543159) (lf 6862945487022662680606) (lf 4362543159) (lf 4362543159)) (node (lf 1663131) (lf 122606552809508) (lf 1663131) (lf 1663131)) (lf 3277077)) (node (node (lf 8191075032088930599054) (lf 86871082516496) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1614019) (lf 6862999535715749363752) (lf 1614019) (lf 1614019)) (node (lf 16443580645) (lf 8560027915313891016712) (lf 16443580645) (lf 16443580645)) (lf 3522881))))) (node (node (node (node (node (lf 90117) (lf 3375433) (lf 90117) (lf 90117)) (node (lf 88521357598865) (lf 6715371526736136437776) (lf 88521357598865) (lf 88521357598865)) (node (lf 55531042054213) (lf 8264952085320225423400) (lf 55531042054213) (lf 55531042054213)) (node (lf 15906676901) (lf 765686707202113544) (lf 15906676901) (lf 15906676901))) (node (node (lf 84122371432583) (lf 3441021) (lf 84122371432583) (lf 84122371432583)) (node (lf 57728185999399) (lf 98966247473176) (lf 57728185999399) (lf 57728185999399)) (node (lf 15772246155) (lf 112162668904506) (lf 15772246155) (lf 15772246155)) (node (lf 15906480301) (lf 91270203179046) (lf 15906480301) (lf 15906480301))) (node (node (lf 927828394321764486) (lf 10940039198) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 133603213615283) (lf 837764092583575580) (lf 133603213615283) (lf 133603213615283)) (node (lf 729111) (lf 7822320312737077985344) (lf 729111) (lf 729111)) (node (lf 1007731) (lf 104465013653546) (lf 1007731) (lf 1007731))) (node (node (lf 10671546503) (lf 954862082686615587) (lf 10671546503) (lf 10671546503)) (node (lf 35737953542169) (lf 8264898036627138740254) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510321741) (lf 122606686961702) (lf 6510321741) (lf 6510321741)) (lf 3490073))) (node (node (node (lf 1597587) (lf 3490133) (lf 1597587) (lf 1597587)) (node (lf 352291) (lf 113259361976336) (lf 352291) (lf 352291)) (node (lf 8412670170696942895236) (lf 7527136365566029725736) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040911015) (lf 7231979435594699227144) (lf 16040911015) (lf 16040911015))) (node (node (lf 7379454313395251101828) (lf 864780748316999696) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 92919873962120) (lf 9297969744653746339864) (lf 92919873962120) (lf 92919873962120)) (node (lf 1695823) (lf 123158993305676) (lf 1695823) (lf 1695823)) (node (lf 1941737) (lf 15570567272) (lf 1941737) (lf 1941737))) (node (node (lf 1204243) (lf 900827139132686376) (lf 1204243) (lf 1204243)) (node (lf 64324987412501) (lf 900818886352863260) (lf 64324987412501) (lf 64324987412501)) (node (lf 2023623) (lf 116007603929096) (lf 2023623) (lf 2023623)) (node (lf 16980599021) (lf 15570108464) (lf 16980599021) (lf 16980599021))) (node (node (lf 88520954912905) (lf 1008913531397734458) (lf 88520954912905) (lf 88520954912905)) (node (lf 138001528610995) (lf 6715425577628246376478) (lf 138001528610995) (lf 138001528610995)) (node (lf 1843423) (lf 127558314950704) (lf 1843423) (lf 1843423)) (lf 3227941))) (node (node (node (lf 11074183301) (lf 3162467) (lf 11074183301) (lf 11074183301)) (node (lf 99517145063557) (lf 756688302966538264) (lf 99517145063557) (lf 99517145063557)) (node (lf 40136939708425) (lf 102266124582956) (lf 40136939708425) (lf 40136939708425)) (node (lf 1049465172316979368) (lf 127552879132686) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 13624500363) (lf 878304192119652376) (lf 13624500363) (lf 13624500363)) (node (lf 1053944578863022218) (lf 7527172385566955733016) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 44535523155985) (lf 7600923348458071916596) (lf 44535523155985) (lf 44535523155985)) (node (lf 8389566549) (lf 801730897383931940) (lf 8389566549) (lf 8389566549))) (node (node (lf 46731190509573) (lf 12214362166) (lf 46731190509573) (lf 46731190509573)) (node (lf 134152566636692) (lf 918836583665713180) (lf 134152566636692) (lf 134152566636692)) (node (lf 14564368585) (lf 1004407180038225934) (lf 14564368585) (lf 14564368585)) (node (lf 3187075) (lf 127550328799288) (lf 3187075) (lf 3187075))) (node (node (lf 2080595979) (lf 954875284275494988) (lf 2080595979) (lf 2080595979)) (node (lf 4362592287) (lf 7822257243650597011486) (lf 4362592287) (lf 4362592287)) (node (lf 876647) (lf 15571083368) (lf 876647) (lf 876647)) (lf 3211569))) (node (node (node (lf 13355835527) (lf 3285391) (lf 13355835527) (lf 13355835527)) (node (lf 127004935774343) (lf 6862900447727854010392) (lf 127004935774343) (lf 127004935774343)) (node (lf 128106595131529) (lf 109963242962996) (lf 128106595131529) (lf 128106595131529)) (node (lf 9224444023324234301610) (lf 801722102901522452) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 43432789811215) (lf 107214866432028) (lf 43432789811215) (lf 43432789811215)) (node (lf 11215908654132547092496) (lf 954849988058529820) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1744981) (lf 7527136373262611120182) (lf 1744981) (lf 1744981)) (node (lf 1103514964915290292) (lf 855775192826642470) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 954862087250813060) (lf 14228414548) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 855784546461073558) (lf 954875276826345500) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1810643) (lf 1728672) (lf 1810643) (lf 1810643)) (node (lf 3162383) (lf 130857722298476) (lf 3162383) (lf 3162383))) (node (node (lf 1288063580369010710) (lf 711647907975233552) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 35738356228145) (lf 98967321215016) (lf 35738356228145) (lf 35738356228145)) (node (lf 8929278100447367282850) (lf 747685508200841224) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3162431)))) (node (node (node (node (lf 1138821) (lf 3539273) (lf 1138821) (lf 1138821)) (node (lf 123705863954577) (lf 7600815242275805528080) (lf 123705863954577) (lf 123705863954577)) (node (lf 97926681115941660810297348) (lf 7527091329569755938856) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9003074085041038983332) (lf 855758700152225800) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 110511187370119) (lf 3383707) (lf 110511187370119) (lf 110511187370119)) (node (lf 57727649128485) (lf 109961363914776) (lf 57727649128485) (lf 57727649128485)) (node (lf 59928820162629) (lf 138550948364346) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127393965) (lf 107762877497392) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 44531361898505) (lf 819741997224189982) (lf 44531361898505) (lf 44531361898505)) (node (lf 133603213598867) (lf 12214255644) (lf 133603213598867) (lf 133603213598867)) (node (lf 1540279456575832086) (lf 9298077853035035983936) (lf 1540279456575832086) (lf 1540279456575832086)) (node (lf 16980599019) (lf 129753781469226) (lf 16980599019) (lf 16980599019))) (node (node (lf 1253401) (lf 1135006073083625524) (lf 1253401) (lf 1253401)) (node (lf 3825639449) (lf 6715389548831227346974) (lf 3825639449) (lf 3825639449)) (node (lf 8389369941) (lf 1044957720237375526) (lf 8389369941) (lf 8389369941)) (lf 3440925))) (node (node (node (lf 2483101701) (lf 3424599) (lf 2483101701) (lf 2483101701)) (node (lf 1400995) (lf 6715425569931664982032) (lf 1400995) (lf 1400995)) (node (lf 4899528711) (lf 7527172394363048755240) (lf 4899528711) (lf 4899528711)) (node (lf 1908841) (lf 87970460073998) (lf 1908841) (lf 1908841))) (node (node (lf 1138699) (lf 1008895936393117712) (lf 1138699) (lf 1138699)) (node (lf 127554691563656) (lf 8264961083723387158552) (lf 127554691563656) (lf 127554691563656)) (node (lf 12322785372643846045710) (lf 138552290541646) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 16577896691) (lf 1044939577892864062) (lf 16577896691) (lf 16577896691))) (node (node (lf 10403094675) (lf 1008898681950724136) (lf 10403094675) (lf 10403094675)) (node (lf 64324987297813) (lf 1008905279020367900) (lf 64324987297813) (lf 64324987297813)) (node (lf 1777753) (lf 14966390792) (lf 1777753) (lf 1777753)) (node (lf 16980484317) (lf 11945836594) (lf 16980484317) (lf 16980484317))) (node (node (lf 720660063086346376) (lf 918841539252813888) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 138001260109995) (lf 7527082316872943042590) (lf 138001260109995) (lf 138001260109995)) (node (lf 1585320401323098192) (lf 116011227922488) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3162407))) (node (node (node (lf 1006706695) (lf 3309923) (lf 1006706695) (lf 1006706695)) (node (lf 6641602578041397330052) (lf 819738698689249304) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 57729259970569) (lf 116559775957036) (lf 57729259970569) (lf 57729259970569)) (node (lf 8255299691) (lf 855761999895183374) (lf 8255299691) (lf 8255299691))) (node (node (lf 11611021445) (lf 954870333587488792) (lf 11611021445) (lf 11611021445)) (node (lf 59926403964965) (lf 9298077831044803428376) (lf 59926403964965) (lf 59926403964965)) (node (lf 53331750395977) (lf 7822320306140008218676) (lf 53331750395977) (lf 53331750395977)) (node (lf 7852433461) (lf 855774093315080228) (lf 7852433461) (lf 7852433461))) (node (node (lf 83418980840616371454885892) (lf 12482797626) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 34638441930775) (lf 1135009369000722460) (lf 34638441930775) (lf 34638441930775)) (node (lf 14564270233) (lf 1004396185324437524) (lf 14564270233) (lf 14564270233)) (node (lf 3285391) (lf 127556100358206) (lf 3285391) (lf 3285391))) (node (node (lf 12550660251) (lf 1135023662652096547) (lf 12550660251) (lf 12550660251)) (node (lf 4228309023) (lf 7527136360068471586846) (lf 4228309023) (lf 4228309023)) (node (lf 1990885) (lf 16376291444) (lf 1990885) (lf 1990885)) (lf 3195187))) (node (node (node (lf 1122313) (lf 3375481) (lf 1122313) (lf 1122313)) (node (lf 1035920284480454790) (lf 9297870665461944008728) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1044945627757707400) (lf 123157382692916) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13429788191944845590572) (lf 1098959680723943444) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 9961593097067841052678) (lf 107215269134364) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 1369129474381381648) (lf 810740295393411100) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 102762974726248130400632852) (lf 9298059833138968330294) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577781943) (lf 11140530214) (lf 16577781943) (lf 16577781943))) (node (node (lf 3691192343) (lf 15033720928) (lf 3691192343) (lf 3691192343)) (node (lf 1107989974220062870) (lf 1135020364117164060) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1827019) (lf 14161281104) (lf 1827019) (lf 1827019)) (node (lf 3375377) (lf 1044939574134571070) (lf 3375377) (lf 3375377))) (node (node (lf 88521357615255) (lf 810727101253779472) (lf 88521357615255) (lf 88521357615255)) (node (lf 175926223028272) (lf 109962437656616) (lf 175926223028272) (lf 175926223028272)) (node (lf 7047258181) (lf 882793497022201864) (lf 7047258181) (lf 7047258181)) (lf 3326271)))) (node (node (node (node (lf 1138823) (lf 3490125) (lf 1138823) (lf 1138823)) (node (lf 123708011454617) (lf 6715389541134645952528) (lf 123708011454617) (lf 123708011454617)) (node (lf 112713432342661) (lf 9297978760649094119464) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047274535) (lf 855758700152291336) (lf 7047274535) (lf 7047274535))) (node (node (lf 92919001325701) (lf 3506559) (lf 92919001325701) (lf 92919001325701)) (node (lf 31339370061833) (lf 123155503644696) (lf 31339370061833) (lf 31339370061833)) (node (lf 12249124504285802504266) (lf 116561118134336) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 7449927759) (lf 11946688562) (lf 7449927759) (lf 7449927759))) (node (node (lf 1225023080250851336) (lf 954852741804097566) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 8929061900174174208146) (lf 13690830876) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 2023641) (lf 8265096213702441074752) (lf 2023641) (lf 2023641)) (node (lf 1135045111048913082) (lf 458800) (lf 1135045111048913082) (lf 1135045111048913082))) (node (node (lf 10330428896601853558792) (lf 878307492667850806) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 3825541145) (lf 100066161770526) (lf 3825541145) (lf 3825541145)) (node (lf 8389369885) (lf 1004410480452206634) (lf 8389369885) (lf 8389369885)) (lf 3359007))) (node (node (node (lf 4630814725) (lf 3318163) (lf 4630814725) (lf 4630814725)) (node (lf 88253503491431971867082756) (lf 7084369458605781860368) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15503794375) (lf 8265060171711282511912) (lf 15503794375) (lf 15503794375)) (node (lf 13282128667113555558440) (lf 78069084061710) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1171595) (lf 878294296514854936) (lf 1171595) (lf 1171595)) (node (lf 10994736873683535806474) (lf 7822257240352062128152) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 131405532684431) (lf 7084369478396991160372) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577880243) (lf 747687703466000420) (lf 16577880243) (lf 16577880243))) (node (node (lf 1220629) (lf 13087637548) (lf 1220629) (lf 1220629)) (node (lf 134702322573477) (lf 900819985864507420) (lf 134702322573477) (lf 134702322573477)) (node (lf 5973385241) (lf 1044957718224109576) (lf 5973385241) (lf 5973385241)) (node (lf 25636487230) (lf 134152364916786) (lf 25636487230) (lf 25636487230))) (node (node (lf 972865490711134344) (lf 1008913531800387648) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1126004372998013082) (lf 6863008537417445982238) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 193520556769360) (lf 14161526846) (lf 193520556769360) (lf 193520556769360)) (lf 3326247))) (node (node (node (lf 4765048839) (lf 3228009) (lf 4765048839) (lf 4765048839)) (node (lf 8412526040113556504708) (lf 918817891967795224) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99135754527523827993837576) (lf 7527082324569524437036) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16846266603) (lf 90169885884436) (lf 16846266603) (lf 16846266603))) (node (node (lf 94567664795780) (lf 92369915805724) (lf 94567664795780) (lf 94567664795780)) (node (lf 130303739125925) (lf 756691601501437980) (lf 130303739125925) (lf 130303739125925)) (node (lf 12396576851988690042896) (lf 8265060178308352278580) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 134706483601589) (lf 104464611000356) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 99516071190661) (lf 12885450816) (lf 99516071190661) (lf 99516071190661)) (node (lf 11437233557518980268054) (lf 954868679756480540) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 761883) (lf 1062972117538930708) (lf 761883) (lf 761883)) (node (lf 3547567) (lf 127556503011396) (lf 3547567) (lf 3547567))) (node (node (lf 156132597514260) (lf 1135030264486920288) (lf 156132597514260) (lf 156132597514260)) (node (lf 106115691372703) (lf 7822320294045380313118) (lf 106115691372703) (lf 106115691372703)) (node (lf 1990887) (lf 1071979319612260414) (lf 1990887) (lf 1990887)) (lf 3522869))) (node (node (node (lf 40133852274697) (lf 3473785) (lf 40133852274697) (lf 40133852274697)) (node (lf 26940786663461) (lf 7084306412609045069848) (lf 26940786663461) (lf 26940786663461)) (node (lf 1663051) (lf 109963377180726) (lf 1663051) (lf 1663051)) (node (lf 15906726061) (lf 134150351650836) (lf 15906726061) (lf 15906726061))) (node (node (lf 113809185431687) (lf 116559171977244) (lf 113809185431687) (lf 113809185431687)) (node (lf 63225878454323) (lf 900812289282998300) (lf 63225878454323) (lf 63225878454323)) (node (lf 134705007206549) (lf 7822284280641524072506) (lf 134705007206549) (lf 134705007206549)) (node (lf 206715971502136) (lf 107763280150566) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 3691241495) (lf 16912769148) (lf 3691241495) (lf 3691241495)) (node (lf 31339772813337) (lf 92369580261406) (lf 31339772813337) (lf 31339772813337)) (node (lf 2056403) (lf 1004393987374891044) (lf 2056403) (lf 2056403)) (lf 3490065)) (node (node (lf 105014166282391) (lf 1134986279256293392) (lf 105014166282391) (lf 105014166282391)) (node (lf 12953567392) (lf 123156577386536) (lf 12953567392) (lf 12953567392)) (node (lf 7315693605) (lf 738665108900970504) (lf 7315693605) (lf 7315693605)) (lf 3440961)))) (node (node (node (node (lf 1204363) (lf 3375445) (lf 1204363) (lf 1204363)) (node (lf 1008911880453079184) (lf 100065222246416) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 117111747289221) (lf 7822257249148155150376) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638257863) (lf 9127460872) (lf 15638257863) (lf 15638257863))) (node (node (lf 110512261177481) (lf 878294295977984016) (lf 110512261177481) (lf 110512261177481)) (node (lf 92919941079177) (lf 7084360455804573614104) (lf 92919941079177) (lf 92919941079177)) (node (lf 14832738501) (lf 116561655005256) (lf 14832738501) (lf 14832738501)) (node (lf 131407344877774) (lf 134151156957240) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 10805715087) (lf 810740302842593320) (lf 10805715087) (lf 10805715087)) (node (lf 31339638579221) (lf 16912449564) (lf 31339638579221) (lf 31339638579221)) (node (lf 1728663) (lf 9298113889528636407886) (lf 1728663) (lf 1728663)) (node (lf 1711436586065756252) (lf 134148203675696) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 10330573028832560988168) (lf 1008913531129298998) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 11585104751532957843482) (lf 112160789856286) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 14832804045) (lf 1728560) (lf 14832804045) (lf 14832804045)) (lf 3490079))) (node (node (node (lf 13221568645) (lf 3473761) (lf 13221568645) (lf 13221568645)) (node (lf 88255274414894044026257412) (lf 7379562399781945344016) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15503777927) (lf 9298113868637915480104) (lf 15503777927) (lf 15503777927)) (node (lf 15638241481) (lf 78070694739982) (lf 15638241481) (lf 15638241481))) (node (node (lf 10403045515) (lf 13087473688) (lf 10403045515) (lf 10403045515)) (node (lf 837764100167843978) (lf 7527136356769936703512) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1071978770998018190) (lf 9297978767246163886132) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8389566579) (lf 11006246948) (lf 8389566579) (lf 8389566579))) (node (node (lf 29139004497941) (lf 12080144436) (lf 29139004497941) (lf 29139004497941)) (node (lf 134152566751396) (lf 1008906378532012060) (lf 134152566751396) (lf 134152566751396)) (node (lf 729161) (lf 122606285078542) (lf 729161) (lf 729161)) (node (lf 16980385985) (lf 15570108472) (lf 16980385985) (lf 16980385985))) (node (node (lf 1946378259) (lf 954873085252239432) (lf 1946378259) (lf 1946378259)) (node (lf 35738356244511) (lf 7822239229252087496734) (lf 35738356244511) (lf 35738356244511)) (node (lf 1013431976714764448) (lf 680016) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3309867))) (node (node (node (lf 11208302727) (lf 3195245) (lf 11208302727) (lf 11208302727)) (node (lf 10847144904496058220550) (lf 6198817661073102192664) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 110514274869385) (lf 9298086849239174463532) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943819) (lf 93468420816916) (lf 16040943819) (lf 16040943819))) (node (node (lf 112161729937540) (lf 98966985670684) (lf 112161729937540) (lf 112161729937540)) (node (lf 35737416605737) (lf 819741997224149020) (lf 35737416605737) (lf 35737416605737)) (node (lf 1745107) (lf 9298167918430513791028) (lf 1745107) (lf 1745107)) (node (lf 134705544077493) (lf 129753378816036) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 810731505810817156) (lf 13691805772) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 135802505322675) (lf 927851479636181020) (lf 135802505322675) (lf 135802505322675)) (node (lf 614427) (lf 14161281072) (lf 614427) (lf 614427)) (node (lf 3227913) (lf 15838576720) (lf 3227913) (lf 3227913))) (node (node (lf 1279072873654468628) (lf 6862873421732043227152) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 105565935583390) (lf 8265096195010743402526) (lf 105565935583390) (lf 105565935583390)) (node (lf 1925315) (lf 1099008066416705644) (lf 1925315) (lf 1925315)) (lf 3522871))) (node (node (node (lf 79791760605864921497911300) (lf 3219847) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 31339370061863) (lf 94568200896536) (lf 31339370061863) (lf 31339370061863)) (node (lf 15772262603) (lf 123157516910646) (lf 15772262603) (lf 15772262603)) (node (lf 15906676941) (lf 1044925284241702948) (lf 15906676941) (lf 15906676941))) (node (node (lf 711647915559436422) (lf 138549404860444) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 102816619602099) (lf 1008898681950502940) (lf 102816619602099) (lf 102816619602099)) (node (lf 9003002018649834406036) (lf 9298113878533520130106) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2056315) (lf 801734195918815274) (lf 2056315) (lf 2056315))) (node (node (lf 10268893319) (lf 864790095440904244) (lf 10268893319) (lf 10268893319)) (node (lf 31339772715033) (lf 7379454321087469649950) (lf 31339772715033) (lf 31339772715033)) (node (lf 2056347) (lf 14161313828) (lf 2056347) (lf 2056347)) (lf 3375385)) (node (node (lf 8191210140627843104918) (lf 6715326490739862650896) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1630403) (lf 7084360464600666636328) (lf 1630403) (lf 1630403)) (node (lf 15638241477) (lf 747672308155727880) (lf 15638241477) (lf 15638241477)) (lf 3547567))))) (node (node (node (node (node (lf 90119) (lf 3408201) (lf 90119) (lf 90119)) (node (lf 106113677910169) (lf 6862945479326081286160) (lf 106113677910169) (lf 106113677910169)) (node (lf 55531042086981) (lf 9297969753449839362088) (lf 55531042086981) (lf 55531042086981)) (node (lf 16443547845) (lf 93467615510536) (lf 16443547845) (lf 16443547845))) (node (node (lf 92918464454791) (lf 3506557) (lf 92918464454791) (lf 92918464454791)) (node (lf 57727112241161) (lf 100065759117336) (lf 57727112241161) (lf 57727112241161)) (node (lf 1679437) (lf 113262180548666) (lf 1679437) (lf 1679437)) (node (lf 139104127590605) (lf 11409817642) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 927828394254614662) (lf 13087522846) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 133602810945683) (lf 927836086473162780) (lf 133602810945683) (lf 133602810945683)) (node (lf 680007) (lf 8265042170506912530496) (lf 680007) (lf 680007)) (node (lf 1007723) (lf 107763548586026) (lf 1007723) (lf 1007723))) (node (node (lf 12282224791) (lf 954870335466537012) (lf 12282224791) (lf 12282224791)) (node (lf 4362543157) (lf 9297915704756752678942) (lf 4362543157) (lf 4362543157)) (node (lf 8389402717) (lf 122606687027238) (lf 8389402717) (lf 8389402717)) (lf 3522841))) (node (node (node (lf 7158066364012550996100) (lf 3539285) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 417827) (lf 116557896908816) (lf 417827) (lf 417827)) (node (lf 8412670172895966150788) (lf 7600923341861002149928) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577781927) (lf 855758701360300040) (lf 16577781927) (lf 16577781927))) (node (node (lf 7379454317793297612932) (lf 878307490117713936) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 127554691580068) (lf 7084369463003828371480) (lf 127554691580068) (lf 127554691580068)) (node (lf 61028331806735) (lf 138552156323916) (lf 61028331806735) (lf 61028331806735)) (node (lf 15973843176) (lf 15839002732) (lf 15973843176) (lf 15973843176))) (node (node (lf 3422724115) (lf 918841537642201128) (lf 3422724115) (lf 3422724115)) (node (lf 31339638464533) (lf 918833285130780700) (lf 31339638464533) (lf 31339638464533)) (node (lf 1630359) (lf 122604673695752) (lf 1630359) (lf 1630359)) (node (lf 139105067245805) (lf 15838576688) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 119307817394325) (lf 1135014320964337722) (lf 119307817394325) (lf 119307817394325)) (node (lf 105015911211163) (lf 6862999530218191224862) (lf 105015911211163) (lf 105015911211163)) (node (lf 1827023) (lf 14161428530) (lf 1827023) (lf 1827023)) (lf 3260709))) (node (node (node (lf 13221666949) (lf 3195235) (lf 13221666949) (lf 13221666949)) (node (lf 125906229469349) (lf 774702701744455704) (lf 125906229469349) (lf 125906229469349)) (node (lf 57729259986953) (lf 105564659515436) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925227) (lf 129751902421006) (lf 1925227) (lf 1925227))) (node (node (lf 11611021451) (lf 878307490654584856) (lf 11611021451) (lf 11611021451)) (node (lf 1417261) (lf 8265042148516679974936) (lf 1417261) (lf 1417261)) (node (lf 53331750412361) (lf 7822284277342989189172) (lf 53331750412361) (lf 53331750412361)) (node (lf 8389566517) (lf 97867541135396) (lf 8389566517) (lf 8389566517))) (node (node (lf 46732801187861) (lf 13087719478) (lf 46732801187861) (lf 46732801187861)) (node (lf 1499191) (lf 927843783054671900) (lf 1499191) (lf 1499191)) (node (lf 14564368537) (lf 1004410478573158414) (lf 14564368537) (lf 14564368537)) (node (lf 3227907) (lf 130849266335800) (lf 3227907) (lf 3227907))) (node (node (lf 3959676955) (lf 1008918479804039244) (lf 3959676955) (lf 3959676955)) (node (lf 34638576148511) (lf 8264979101420431556638) (lf 34638576148511) (lf 34638576148511)) (node (lf 106994141370981130044981282) (lf 15839420524) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3244337))) (node (node (node (lf 11208417415) (lf 3342703) (lf 11208417415) (lf 11208417415)) (node (lf 127005875298439) (lf 7084261376612771282968) (lf 127005875298439) (lf 127005875298439)) (node (lf 128107668906121) (lf 112162266251316) (lf 128107668906121) (lf 128107668906121)) (node (lf 1941613) (lf 9932570644) (lf 1941613) (lf 1941613))) (node (node (lf 43432789794827) (lf 105557411520540) (lf 43432789794827) (lf 43432789794827)) (node (lf 1369129474381414440) (lf 1008893184392282140) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 64327135043605) (lf 7600923349557583544374) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298262528114529304756) (lf 91264834207782) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1237015) (lf 14227767363) (lf 1237015) (lf 1237015)) (node (lf 1107989974220161190) (lf 1135019264605519900) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1810635) (lf 1826976) (lf 1810635) (lf 1810635)) (node (lf 3244303) (lf 134156257230956) (lf 3244303) (lf 3244303))) (node (node (lf 1288063580369010702) (lf 756683904920027152) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 1441187619047669808) (lf 100066832859176) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1876069) (lf 87970057420808) (lf 1876069) (lf 1876069)) (lf 3211583)))) (node (node (node (node (lf 1204357) (lf 3391821) (lf 1204357) (lf 1204357)) (node (lf 123708011454623) (lf 8264898028930557345808) (lf 123708011454623) (lf 123708011454623)) (node (lf 97926681115943859833552900) (lf 7600878305864728363048) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892455) (lf 1044909887320358920) (lf 1892455) (lf 1892455))) (node (node (lf 110512261111943) (lf 3408255) (lf 110512261111943) (lf 110512261111943)) (node (lf 31338833158153) (lf 112160387203096) (lf 31338833158153) (lf 31338833158153)) (node (lf 59929625501773) (lf 109964048269376) (lf 59929625501773) (lf 59929625501773)) (node (lf 9298226494919463764140) (lf 10738073648) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 44533509398543) (lf 819744752982736926) (lf 44533509398543) (lf 44533509398543)) (node (lf 6863008549520194945170) (lf 12482723868) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1777875) (lf 7822347334334842257472) (lf 1777875) (lf 1777875)) (node (lf 16980598971) (lf 134151828045866) (lf 16980598971) (lf 16980598971))) (node (node (lf 31337759301653) (lf 1135014320561684532) (lf 31337759301653) (lf 31337759301653)) (node (lf 35737953443865) (lf 7600833264370896437278) (lf 35737953443865) (lf 35737953443865)) (node (lf 6241820701) (lf 1062972118746890278) (lf 6241820701) (lf 6241820701)) (lf 3473693))) (node (node (node (lf 4630585349) (lf 3359067) (lf 4630585349) (lf 4630585349)) (node (lf 1466531) (lf 7084360451406527102992) (lf 1466531) (lf 1466531)) (node (lf 6912860231) (lf 7600959370658021179432) (lf 6912860231) (lf 6912860231)) (node (lf 7047274569) (lf 10738581518) (lf 7047274569) (lf 7047274569))) (node (node (lf 2885804043) (lf 1008913528579162128) (lf 2885804043) (lf 2885804043)) (node (lf 1400875) (lf 9297978751853001097240) (lf 1400875) (lf 1400875)) (node (lf 12322920480632667160590) (lf 123159530176596) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16846332147) (lf 107762877595716) (lf 16846332147) (lf 16846332147))) (node (node (lf 12013707411) (lf 1008913530189774888) (lf 12013707411) (lf 12013707411)) (node (lf 11363716797751741530132) (lf 1135006070465789980) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 6510288981) (lf 855758701561626632) (lf 6510288981) (lf 6510288981)) (node (lf 1139548161054703836) (lf 97861904039986) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 7969714099905612644488) (lf 954868685058244672) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 855786745484361882) (lf 7822230222052832739358) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1585320401323098192) (lf 5570691128) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3211559))) (node (node (node (lf 2617319431) (lf 3342691) (lf 2617319431) (lf 2617319431)) (node (lf 8412526040113757855906) (lf 837753097467166744) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 57729796874249) (lf 123156845821996) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449960491) (lf 87970862792724) (lf 7449960491) (lf 7449960491))) (node (node (lf 13758505093) (lf 1008913529116033048) (lf 13758505093) (lf 13758505093)) (node (lf 59926672416805) (lf 8265096191712208519192) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535388905489) (lf 8265042163909842763828) (lf 44535388905489) (lf 44535388905489)) (node (lf 68727329169461) (lf 90165322645540) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 99516071190675) (lf 13087752250) (lf 99516071190675) (lf 99516071190675)) (node (lf 34638307680295) (lf 900825483422728220) (lf 34638307680295) (lf 34638307680295)) (node (lf 1008925627771322520) (lf 14161182740) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3293443) (lf 129755123646526) (lf 3293443) (lf 3293443))) (node (node (lf 12550627475) (lf 1135023662652096579) (lf 12550627475) (lf 12550627475)) (node (lf 11732417495893935570974) (lf 7822284265248361283614) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 1876163) (lf 16376389748) (lf 1876163) (lf 1876163)) (lf 3277107))) (node (node (node (lf 13745036271623) (lf 3408249) (lf 13745036271623) (lf 13745036271623)) (node (lf 8486322021408760414342) (lf 92369177608216) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8560262138234951729288) (lf 138550545711156) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13429720636300764741676) (lf 104463537258516) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 87420906365067) (lf 109964249595932) (lf 87420906365067) (lf 87420906365067)) (node (lf 11215908654132547092496) (lf 819747494782369820) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 134705007239381) (lf 9298077847537477845046) (lf 134705007239381) (lf 134705007239381)) (node (lf 135805928259766) (lf 855775192826708006) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 2080563219) (lf 15033172035) (lf 2080563219) (lf 2080563219)) (node (lf 9076653868811560468630) (lf 1008922871206674460) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056415) (lf 14966587472) (lf 2056415) (lf 2056415)) (lf 3408145)) (node (node (lf 88521357615247) (lf 837748699420655632) (lf 88521357615247) (lf 88521357615247)) (node (lf 1441187619047669808) (lf 112161460944936) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7047258149) (lf 1044923083607834632) (lf 7047258149) (lf 7047258149)) (lf 3350935)))) (node (node (node (node (lf 1204359) (lf 3359055) (lf 1204359) (lf 1204359)) (node (lf 864779649745617040) (lf 8264916043329066860560) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 125908377215173) (lf 7084387486198430908456) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449927719) (lf 1044909887320424456) (lf 7449927719) (lf 7449927719))) (node (node (lf 110511187370117) (lf 3539327) (lf 110511187370117) (lf 110511187370117)) (node (lf 57728186064937) (lf 138548666662936) (lf 57728186064937) (lf 57728186064937)) (node (lf 12249124504285601153092) (lf 123158187999296) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1648378493627318350) (lf 1310776) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 1225023082331250702) (lf 954870333990141982) (lf 1225023082331250702) (lf 1225023082331250702)) (node (lf 8929061901273685835922) (lf 13825064988) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1777815) (lf 9298113881832055013440) (lf 1777815) (lf 1777815)) (node (lf 2072701) (lf 104457765847088) (lf 2072701) (lf 2072701))) (node (node (lf 10330573011789929414664) (lf 900827140072210486) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1531963) (lf 102265185058846) (lf 1531963) (lf 1531963)) (node (lf 15101305045) (lf 1099000916034355242) (lf 15101305045) (lf 15101305045)) (lf 3408159))) (node (node (node (lf 1122437) (lf 3375457) (lf 1122437) (lf 1122437)) (node (lf 88255274414894044227608610) (lf 9297978747454954586128) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 13490512007) (lf 8265069178910537269288) (lf 13490512007) (lf 13490512007)) (node (lf 15638257865) (lf 9529851918) (lf 15638257865) (lf 15638257865))) (node (node (lf 1269899) (lf 10200834072) (lf 1269899) (lf 1269899)) (node (lf 102815948431499) (lf 8264979098121896673304) (lf 102815948431499) (lf 102815948431499)) (node (lf 1071978770998051014) (lf 7527091336166825705524) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16846315699) (lf 8560036937906308562980) (lf 16846315699) (lf 16846315699))) (node (node (lf 15944596496403) (lf 900827139401121836) (lf 15944596496403) (lf 15944596496403)) (node (lf 134702322573461) (lf 918834384642424860) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510288969) (lf 1062972116733624328) (lf 6510288969) (lf 6510288969)) (node (lf 210014909087806) (lf 12751192120) (lf 210014909087806) (lf 210014909087806))) (node (node (lf 972865490711117960) (lf 1135014321366990912) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1126002723126591642) (lf 7084369466302363254814) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15101305049) (lf 14966833214) (lf 15101305049) (lf 15101305049)) (lf 3162411))) (node (node (node (lf 79187223900077411688054791) (lf 3309929) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 1368103) (lf 954846689523630104) (lf 1368103) (lf 1368103)) (node (lf 99135754527527676485877768) (lf 7822230229749414133804) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906726091) (lf 738671708118220820) (lf 15906726091) (lf 15906726091))) (node (node (lf 112159850840196) (lf 94568939094044) (lf 112159850840196) (lf 112159850840196)) (node (lf 15906218155) (lf 774706000279355420) (lf 15906218155) (lf 15906218155)) (node (lf 12396644407632368042000) (lf 9298077846437966217268) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 139104664461525) (lf 107763145932836) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 117108257235077) (lf 13087801408) (lf 117108257235077) (lf 117108257235077)) (node (lf 11437260579666835849238) (lf 1008911876090232860) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 1007699) (lf 116009618112550) (lf 1007699) (lf 1007699)) (node (lf 3358983) (lf 129755526299716) (lf 3358983) (lf 3358983))) (node (node (lf 1279072873654468628) (lf 684626310076760080) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 105015911309471) (lf 8265042151815214858270) (lf 105015911309471) (lf 105015911309471)) (node (lf 1892547) (lf 1062972120760156228) (lf 1892547) (lf 1892547)) (lf 3359031))) (node (node (node (lf 40134926016521) (lf 3506553) (lf 40134926016521) (lf 40134926016521)) (node (lf 31338833174565) (lf 7527028270378879615000) (lf 31338833174565) (lf 31338833174565)) (node (lf 5302231115) (lf 112162400469046) (lf 5302231115) (lf 5302231115)) (node (lf 139104127639757) (lf 90170691289124) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 113810124972175) (lf 116561319460892) (lf 113810124972175) (lf 113810124972175)) (node (lf 63225878470707) (lf 918826688060915740) (lf 63225878470707) (lf 63225878470707)) (node (lf 134704470204565) (lf 8265006138411358617658) (lf 134704470204565) (lf 134704470204565)) (node (lf 206715971371064) (lf 11140726822) (lf 206715971371064) (lf 206715971371064))) (node (node (lf 3691175943) (lf 16912449603) (lf 3691175943) (lf 3691175943)) (node (lf 3825655861) (lf 6641584558137745408030) (lf 3825655861) (lf 3825655861)) (node (lf 1728667) (lf 116009482977316) (lf 1728667) (lf 1728667)) (lf 3522833)) (node (node (lf 105014166282383) (lf 6198817656675055681552) (lf 105014166282383) (lf 105014166282383)) (node (lf 565315) (lf 138549740404776) (lf 565315) (lf 565315)) (node (lf 7852564517) (lf 738665109437841416) (lf 7852564517) (lf 7852564517)) (lf 3473729)))) (node (node (node (node (lf 1335435) (lf 3391829) (lf 1335435) (lf 1335435)) (node (lf 1008911880453030032) (lf 102264245534736) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 8412670172896167502018) (lf 8264979106917989695528) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638257831) (lf 127552476479496) (lf 15638257831) (lf 15638257831))) (node (node (lf 110512261243017) (lf 13087408144) (lf 110512261243017) (lf 110512261243017)) (node (lf 128104447402149) (lf 7379508360984463310872) (lf 128104447402149) (lf 128104447402149)) (node (lf 15906480325) (lf 123158724870216) (lf 15906480325) (lf 15906480325)) (node (lf 16040960233) (lf 12751994942) (lf 16040960233) (lf 16040960233))) (node (node (lf 88520417992841) (lf 878301994170105896) (lf 88520417992841) (lf 88520417992841)) (node (lf 64325255864371) (lf 819754091852234780) (lf 64325255864371) (lf 64325255864371)) (node (lf 1827015) (lf 9298167936022699835476) (lf 1827015) (lf 1827015)) (node (lf 1711436586065690716) (lf 12751192112) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 10330573028832560971784) (lf 1135014320695902262) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 11585104749883086422042) (lf 116558836432926) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 16980353237) (lf 1826864) (lf 16980353237) (lf 16980353237)) (lf 3522847))) (node (node (node (lf 1220741) (lf 3490145) (lf 1220741) (lf 1220741)) (node (lf 99517413531813) (lf 7527136352371890192400) (lf 99517413531813) (lf 99517413531813)) (node (lf 8486430125394151096454) (lf 9298167911833444024360) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638241449) (lf 104463134605326) (lf 15638241449) (lf 15638241449))) (node (node (lf 11476787339) (lf 810737553325326360) (lf 11476787339) (lf 11476787339)) (node (lf 1053944578930204834) (lf 7822284261949826400280) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 8781650092016033906830) (lf 8264979113515059462196) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7852679253) (lf 855774093315014692) (lf 7852679253) (lf 7852679253))) (node (node (lf 46731190542357) (lf 13087703092) (lf 46731190542357) (lf 46731190542357)) (node (lf 134152566751380) (lf 1135007169977434140) (lf 134152566751380) (lf 134152566751380)) (node (lf 5973286937) (lf 116008006647822) (lf 5973286937) (lf 5973286937)) (node (lf 1843393) (lf 15838576696) (lf 1843393) (lf 1843393))) (node (node (lf 1946378251) (lf 1135017070347386952) (lf 1946378251) (lf 1946378251)) (node (lf 4362592315) (lf 8264961087021922041886) (lf 4362592315) (lf 4362592315)) (node (lf 843877) (lf 1728592) (lf 843877) (lf 843877)) (lf 3326251))) (node (node (node (lf 13355786375) (lf 3244397) (lf 13355786375) (lf 13355786375)) (node (lf 88859811120682653817520134) (lf 86871619387416) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128106595147913) (lf 100067638165556) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943787) (lf 9002776801278559600660) (lf 16040943787) (lf 16040943787))) (node (node (lf 1171471) (lf 107214463729692) (lf 1171471) (lf 1171471)) (node (lf 26941055115281) (lf 837756396002066460) (lf 26941055115281) (lf 26941055115281)) (node (lf 1728707) (lf 7084387493895012302902) (lf 1728707) (lf 1728707)) (node (lf 1135041812513980628) (lf 134151425392676) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 954846693886673028) (lf 13825761358) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 135801968418983) (lf 954873077803057180) (lf 135801968418983) (lf 135801968418983)) (node (lf 1007643) (lf 10738098232) (lf 1007643) (lf 1007643)) (node (lf 3293449) (lf 15972810832) (lf 3293449) (lf 3293449))) (node (node (lf 156136825397268) (lf 7084234350616960499728) (lf 156136825397268) (lf 156136825397268)) (node (lf 105565935550622) (lf 9298113863140357341214) (lf 105565935550622) (lf 105565935550622)) (node (lf 1925283) (lf 720654014831771656) (lf 1925283) (lf 1925283)) (lf 3359035))) (node (node (node (lf 79791760605869319544422404) (lf 3375485) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 26940786663433) (lf 6641602569237720039448) (lf 26940786663433) (lf 26940786663433)) (node (lf 13758980235) (lf 138550679928886) (lf 13758980235) (lf 13758980235)) (node (lf 15906676909) (lf 91270202916902) (lf 15906676909) (lf 15906676909))) (node (node (lf 7600770206283894702214) (lf 138551552344092) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 100617462112403) (lf 1134999473395925020) (lf 100617462112403) (lf 100617462112403)) (node (lf 9002984002601856041108) (lf 9298167921729048674362) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1024123) (lf 9002812842170206535722) (lf 1024123) (lf 1024123))) (node (node (lf 12282175639) (lf 878307492533633076) (lf 12282175639) (lf 12282175639)) (node (lf 3825655849) (lf 7527028273677414498334) (lf 3825655849) (lf 3825655849)) (node (lf 9224371956932425629850) (lf 14966620196) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3408153)) (node (node (lf 8191210140627843104910) (lf 8264852992934283558928) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1663171) (lf 7379508369780556333096) (lf 1663171) (lf 1663171)) (node (lf 15638241445) (lf 747672308692598792) (lf 15638241445) (lf 15638241445)) (lf 3195205))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3424585) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 123705863954585) (lf 7084306408210998558736) (lf 123705863954585) (lf 123705863954585)) (node (lf 46734412128261) (lf 6863008542915004121128) (lf 46734412128261) (lf 46734412128261)) (node (lf 16443547813) (lf 74770549178376) (lf 16443547813) (lf 16443547813))) (node (node (lf 110510650499207) (lf 3539325) (lf 110510650499207) (lf 110510650499207)) (node (lf 31339370061861) (lf 102264782405656) (lf 31339370061861) (lf 31339370061861)) (node (lf 59928820162635) (lf 116560715481146) (lf 59928820162635) (lf 59928820162635)) (node (lf 139104127590573) (lf 10737877040) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1187857) (lf 810737553727979550) (lf 1187857) (lf 1187857)) (node (lf 102816619585683) (lf 1008900880973791260) (lf 102816619585683) (lf 102816619585683)) (node (lf 679959) (lf 9298059838636526469184) (lf 679959) (lf 679959)) (node (lf 1007675) (lf 11409162282) (lf 1007675) (lf 1007675))) (node (node (lf 12282159239) (lf 1008905283517022260) (lf 12282159239) (lf 12282159239)) (node (lf 31339638497305) (lf 94568603549726) (lf 31339638497305) (lf 31339638497305)) (node (lf 6510321693) (lf 14161330214) (lf 6510321693) (lf 6510321693)) (lf 3375389))) (node (node (node (lf 1089541) (lf 3359063) (lf 1089541) (lf 1089541)) (node (lf 1351843) (lf 123154966773776) (lf 1351843) (lf 1351843)) (node (lf 1630279) (lf 7822284270745919422504) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 8560145008904202862600) (lf 15503777959) (lf 15503777959))) (node (node (lf 7379454317793767399558) (lf 900827137522073616) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1044928033423917192) (lf 7527091320773662916632) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 61028197556295) (lf 116562057658446) (lf 61028197556295) (lf 61028197556295)) (node (lf 7852679219) (lf 15973220462) (lf 7852679219) (lf 7852679219))) (node (node (lf 3422740499) (lf 954870334661230632) (lf 3422740499) (lf 3422740499)) (node (lf 64325255864357) (lf 927840484519739420) (lf 64325255864357) (lf 64325255864357)) (node (lf 2023575) (lf 122604673761288) (lf 2023575) (lf 2023575)) (node (lf 16980549869) (lf 15972810800) (lf 16980549869) (lf 16980549869))) (node (node (lf 119307280490633) (lf 900825489529700416) (lf 119307280490633) (lf 119307280490633)) (node (lf 138001528610987) (lf 7084360459103108497438) (lf 138001528610987) (lf 138001528610987)) (node (lf 1826975) (lf 1728568) (lf 1826975) (lf 1826975)) (lf 3309861))) (node (node (node (lf 13221798021) (lf 3228003) (lf 13221798021) (lf 13221798021)) (node (lf 99517413499013) (lf 10200776728) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729796874309) (lf 109962706092076) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449976939) (lf 130851414065166) (lf 7449976939) (lf 7449976939))) (node (node (lf 13758505099) (lf 900827138058944536) (lf 13758505099) (lf 13758505099)) (node (lf 26941055131685) (lf 9298059816646293913624) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535523123217) (lf 8265006135112823734324) (lf 44535523123217) (lf 44535523123217)) (node (lf 7852564565) (lf 801730898994544676) (lf 7852564565) (lf 7852564565))) (node (node (lf 83417800140907063963435012) (lf 12482723875) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 31339772796967) (lf 954865381221548060) (lf 31339772796967) (lf 31339772796967)) (node (lf 15101272265) (lf 122605076611086) (lf 15101272265) (lf 15101272265)) (node (lf 3252619) (lf 1099005860212703288) (lf 3252619) (lf 3252619))) (node (node (lf 10671579283) (lf 1135019269370642508) (lf 10671579283) (lf 10671579283)) (node (lf 4228341815) (lf 9297996769550045495326) (lf 4228341815) (lf 4228341815)) (node (lf 1892581) (lf 15839518828) (lf 1892581) (lf 1892581)) (lf 3309873))) (node (node (node (lf 13356032135) (lf 3482023) (lf 13356032135) (lf 13356032135)) (node (lf 819747502366670982) (lf 7526983234382605828120) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1044953874296258756) (lf 113261777895476) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 68726792478765) (lf 855765297222058004) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 9961593089371192508422) (lf 105564055535644) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1369121227708629008) (lf 1134993975837704220) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 102762974726248130400632900) (lf 7822284278442500816950) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1135041811574325428) (lf 1044926379994775590) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 2080579607) (lf 14228676692) (lf 2080579607) (lf 2080579607)) (node (lf 1107989974220161174) (lf 954876376337989660) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 2056413) (lf 122608298491966) (lf 2056413) (lf 2056413)) (node (lf 3293455) (lf 882809985938522174) (lf 3293455) (lf 3293455))) (node (node (lf 1288063580368977934) (lf 774698303697944592) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1441187619047669808) (lf 102265856147496) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7315726437) (lf 87970057486344) (lf 7315726437) (lf 7315726437)) (lf 3244351)))) (node (node (node (node (lf 1335429) (lf 3440973) (lf 1335429) (lf 1335429)) (node (lf 106113677861009) (lf 94567664025616) (lf 106113677861009) (lf 106113677861009)) (node (lf 117111747322053) (lf 7822239234749645635624) (lf 117111747322053) (lf 117111747322053)) (node (lf 7449944167) (lf 801715504221143048) (lf 7449944167) (lf 7449944167))) (node (node (lf 84122371432581) (lf 3441023) (lf 84122371432581) (lf 84122371432581)) (node (lf 57728185999397) (lf 113259898847256) (lf 57728185999397) (lf 57728185999397)) (node (lf 100344827939109294114947140) (lf 112163071557696) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1957999) (lf 127554087092272) (lf 1957999) (lf 1957999))) (node (node (lf 44533509398537) (lf 819741998096760862) (lf 44533509398537) (lf 44533509398537)) (node (lf 8929061901273753084066) (lf 12885426204) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1827033) (lf 8265069192104676802624) (lf 1827033) (lf 1827033)) (node (lf 16846315707) (lf 97860293378096) (lf 16846315707) (lf 16846315707))) (node (node (lf 31337759301641) (lf 878304194132918326) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362543145) (lf 8264916051025648255006) (lf 4362543145) (lf 4362543145)) (node (lf 8389369933) (lf 14161362986) (lf 8389369933) (lf 8389369933)) (lf 3490077))) (node (node (node (lf 2483200005) (lf 3391835) (lf 2483200005) (lf 2483200005)) (node (lf 1351717) (lf 9297969740255699828752) (lf 1351717) (lf 1351717)) (node (lf 5302181895) (lf 9298059825442386935848) (lf 5302181895) (lf 5302181895)) (node (lf 7047274537) (lf 90169483231246) (lf 7047274537) (lf 7047274537))) (node (node (lf 5033287691) (lf 1135014318145765392) (lf 5033287691) (lf 5033287691)) (node (lf 10994520700901422022666) (lf 7084387477402337886232) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 131405532717255) (lf 138552693194836) (lf 131405532717255) (lf 131405532717255)) (node (lf 16443662515) (lf 747687701318516772) (lf 16443662515) (lf 16443662515))) (node (node (lf 12013756563) (lf 1134999476013858856) (lf 12013756563) (lf 12013756563)) (node (lf 11363716797751741415444) (lf 837769590141796380) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 5973385289) (lf 1004407179635572744) (lf 5973385289) (lf 5973385289)) (node (lf 25636585582) (lf 104465550524466) (lf 25636585582) (lf 25636585582))) (node (node (lf 972865490711134356) (lf 954870336271843392) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1126004372998078634) (lf 8264952079822667284510) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 193520556802136) (lf 14160625720) (lf 193520556802136) (lf 193520556802136)) (lf 3227943))) (node (node (node (lf 2617368583) (lf 3178857) (lf 2617368583) (lf 2617368583)) (node (lf 8412490009117514285188) (lf 864774695634042904) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 99135754527527676485877828) (lf 138550008840236) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7181262891) (lf 10738630676) (lf 7181262891) (lf 7181262891))) (node (node (lf 13758734481) (lf 1135014318682636312) (lf 13758734481) (lf 13758734481)) (node (lf 1351139264859291684) (lf 9298113859841822457880) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 53331750395921) (lf 9298059832039456702516) (lf 53331750395921) (lf 53331750395921)) (node (lf 139104664576213) (lf 1044925280483213348) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 117108257235091) (lf 12885426211) (lf 117108257235091) (lf 117108257235091)) (node (lf 11437260579666835947558) (lf 918839882200645660) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 761931) (lf 14966489108) (lf 761931) (lf 761931)) (node (lf 3326211) (lf 134153170223166) (lf 3326211) (lf 3326211))) (node (node (lf 12550627467) (lf 1135023667417153620) (lf 12550627467) (lf 12550627467)) (node (lf 106115691405495) (lf 8265006123018195828766) (lf 106115691405495) (lf 106115691405495)) (node (lf 1876131) (lf 1044957721847988286) (lf 1876131) (lf 1876131)) (lf 3326259))) (node (node (node (lf 13745036271621) (lf 3424633) (lf 13745036271621) (lf 13745036271621)) (node (lf 1035927981061849222) (lf 6641584554839210524696) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1044953874296258696) (lf 102266795671606) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16980484331) (lf 9932767252) (lf 16980484331) (lf 16980484331))) (node (node (lf 113809185431691) (lf 112163272884252) (lf 113809185431691) (lf 113809185431691)) (node (lf 1466419) (lf 837761893560287260) (lf 1466419) (lf 1466419)) (node (lf 134704738771141) (lf 8265096208204882935862) (lf 134704738771141) (lf 134704738771141)) (node (lf 7852597305) (lf 91264834273318) (lf 7852597305) (lf 7852597305))) (node (node (lf 3691175955) (lf 15033983072) (lf 3691175955) (lf 3691175955)) (node (lf 35737953558581) (lf 1135023662652096540) (lf 35737953558581) (lf 35737953558581)) (node (lf 1826971) (lf 129756533358700) (lf 1826971) (lf 1826971)) (lf 3440913)) (node (node (lf 105014166282395) (lf 900799095143366672) (lf 105014166282395) (lf 105014166282395)) (node (lf 175926222979120) (lf 113260972589096) (lf 175926222979120) (lf 175926222979120)) (node (lf 7852630117) (lf 1098966279136378888) (lf 7852630117) (lf 7852630117)) (lf 3375425)))) (node (node (node (node (lf 1335431) (lf 3457359) (lf 1335431) (lf 1335431)) (node (lf 1008894837821472912) (lf 9297933711458680799248) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 117111478853765) (lf 7527109343968265453608) (lf 117111478853765) (lf 117111478853765)) (node (lf 6912794663) (lf 104462731952136) (lf 6912794663) (lf 6912794663))) (node (node (lf 92919001391241) (lf 878285499884830736) (lf 92919001391241) (lf 92919001391241)) (node (lf 57727649128457) (lf 6715425574329711493144) (lf 57727649128457) (lf 57727649128457)) (node (lf 13758980293) (lf 138551351017536) (lf 13758980293) (lf 13758980293)) (node (lf 16040943823) (lf 104464342564920) (lf 16040943823) (lf 16040943823))) (node (node (lf 1225023082331250696) (lf 1135014319085289502) (lf 1225023082331250696) (lf 1225023082331250696)) (node (lf 1482805) (lf 14227767324) (lf 1482805) (lf 1482805)) (node (lf 1728711) (lf 8265096218100487585864) (lf 1728711) (lf 1728711)) (node (lf 14020088513050675347548) (lf 5369167920) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10330573028832560988180) (lf 918841538581725238) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 34638576115755) (lf 105563719991326) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101305037) (lf 14160429104) (lf 15101305037) (lf 15101305037)) (lf 3440927))) (node (node (node (lf 10000343173) (lf 3408225) (lf 10000343173) (lf 10000343173)) (node (lf 88255274378863047984037892) (lf 8264979093723850162192) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15503843527) (lf 9298086847040151207976) (lf 15503843527) (lf 15503843527)) (node (lf 15638257833) (lf 9529917454) (lf 15638257833) (lf 15638257833))) (node (node (lf 1400971) (lf 10939990040) (lf 1400971) (lf 1400971)) (node (lf 129205167038635) (lf 9297996766251510611992) (lf 129205167038635) (lf 129205167038635)) (node (lf 999912930287337614) (lf 7822239241346715402292) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 9224480056519836713138) (lf 93469494558756) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 46731190509587) (lf 12080021539) (lf 46731190509587) (lf 46731190509587)) (node (lf 134702322458773) (lf 927841584031383580) (lf 134702322458773) (lf 134702322458773)) (node (lf 794713) (lf 1071931485487521800) (lf 794713) (lf 794713)) (node (lf 2072801) (lf 13153894456) (lf 2072801) (lf 2072801))) (node (node (lf 1269787) (lf 918844288233209928) (lf 1269787) (lf 1269787)) (node (lf 9224227823600260169882) (lf 7379517371482252951582) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101304993) (lf 14161576004) (lf 15101304993) (lf 15101304993)) (lf 3195179))) (node (node (node (lf 9597689991) (lf 3342697) (lf 9597689991) (lf 9597689991)) (node (lf 10846928731713944436742) (lf 1008889885857382424) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 99135754527527676485861384) (lf 8264961094718503436332) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15906726059) (lf 6567806583544469602324) (lf 15906726059) (lf 15906726059))) (node (node (lf 112161729937546) (lf 1335324) (lf 112161729937546) (lf 112161729937546)) (node (lf 15906218149) (lf 10603446300) (lf 15906218149) (lf 15906218149)) (node (lf 696403) (lf 8265096207105371308084) (lf 696403) (lf 696403)) (node (lf 139104664461493) (lf 11006509092) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 117110136316053) (lf 13423108168) (lf 117110136316053) (lf 117110136316053)) (node (lf 105015642841255) (lf 1135012667535654940) (lf 105015642841255) (lf 105015642841255)) (node (lf 679963) (lf 122606687879206) (lf 679963) (lf 679963)) (node (lf 3178761) (lf 130855037943876) (lf 3178761) (lf 3178761))) (node (node (lf 1279072873654468628) (lf 5829855753602429288464) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 105565935583414) (lf 9298059819944828796958) (lf 105565935583414) (lf 105565935583414)) (node (lf 1892515) (lf 1062977070374420584) (lf 1892515) (lf 1892515)) (lf 3424567))) (node (node (node (lf 40134926082057) (lf 3539321) (lf 40134926082057) (lf 40134926082057)) (node (lf 22542605918217) (lf 8264898033328603856920) (lf 22542605918217) (lf 22542605918217)) (node (lf 5167996939) (lf 113261912113206) (lf 5167996939) (lf 5167996939)) (node (lf 139104127639725) (lf 11007164452) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 113810124955787) (lf 123156241842204) (lf 113810124955787) (lf 113810124955787)) (node (lf 92487031301390908245950482) (lf 927833887449874460) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9003002018649834406084) (lf 9298077849736501100602) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1693417238545760312) (lf 129753513033766) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 10268893331) (lf 16913031292) (lf 10268893331) (lf 10268893331)) (node (lf 35737953558553) (lf 6715371534432717832222) (lf 35737953558553) (lf 35737953558553)) (node (lf 2056395) (lf 122606552743972) (lf 2056395) (lf 2056395)) (lf 3178773)) (node (node (lf 105014032031887) (lf 6346391609265000529936) (lf 105014032031887) (lf 105014032031887)) (node (lf 581699) (lf 6715425583125804515368) (lf 581699) (lf 581699)) (node (lf 6778560549) (lf 90169080578056) (lf 6778560549) (lf 6778560549)) (lf 3506497)))) (node (node (node (node (lf 1597579) (lf 3424597) (lf 1597579) (lf 1597579)) (node (lf 303139) (lf 105562780467216) (lf 303139) (lf 303139)) (node (lf 7822338331541218279556) (lf 9297996775047603634216) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16577847527) (lf 129751499767816) (lf 16577847527) (lf 16577847527))) (node (node (lf 6198790635083801870468) (lf 878300893047848976) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104447402121) (lf 7822230218754297856024) (lf 128104447402121) (lf 128104447402121)) (node (lf 15906611405) (lf 138551887888456) (lf 15906611405) (lf 15906611405)) (node (lf 1958125) (lf 13154648132) (lf 1958125) (lf 1958125))) (node (node (lf 10805715081) (lf 864783498371137576) (lf 10805715081) (lf 10805715081)) (node (lf 29140480991253) (lf 837768490630152220) (lf 29140480991253) (lf 29140480991253)) (node (lf 2023647) (lf 122605076635662) (lf 2023647) (lf 2023647)) (node (lf 1711436585663037532) (lf 13153894448) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 88520954929301) (lf 878307492936286266) (lf 88520954929301) (lf 88520954929301)) (node (lf 105015911276715) (lf 123155906297886) (lf 105015911276715) (lf 105015911276715)) (node (lf 16980353229) (lf 116011227922480) (lf 16980353229) (lf 16980353229)) (lf 3178789))) (node (node (node (lf 1351813) (lf 3514795) (lf 1351813) (lf 1351813)) (node (lf 95119098552453) (lf 7600923328666862616592) (lf 95119098552453) (lf 95119098552453)) (node (lf 1646665) (lf 98967589650476) (lf 1646665) (lf 1646665)) (node (lf 128108474212521) (lf 107761669537806) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 13624270987) (lf 878300893584719896) (lf 13624270987) (lf 13624270987)) (node (lf 1053936882281627786) (lf 8265006119719660945432) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 44535523156041) (lf 7379562419573154644020) (lf 44535523156041) (lf 44535523156041)) (node (lf 7852679221) (lf 90165322580004) (lf 7852679221) (lf 7852679221))) (node (node (lf 46732801155093) (lf 12214255651) (lf 46732801155093) (lf 46732801155093)) (node (lf 1098977826827436180) (lf 864793387331960860) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 729113) (lf 14161133582) (lf 729113) (lf 729113)) (node (lf 16913268928) (lf 15972810808) (lf 16913268928) (lf 16913268928))) (node (node (lf 3959660571) (lf 927853686511222860) (lf 3959660571) (lf 3959660571)) (node (lf 35738356211743) (lf 9297978755151535980574) (lf 35738356211743) (lf 35738356211743)) (node (lf 876645) (lf 1826896) (lf 876645) (lf 876645)) (lf 3506477))) (node (node (node (lf 10134610055) (lf 3342701) (lf 10134610055) (lf 10134610055)) (node (lf 100616656707719) (lf 6641539518842936737816) (lf 100616656707719) (lf 100616656707719)) (node (lf 128107668906181) (lf 102266661453876) (lf 128107668906181) (lf 128107668906181)) (node (lf 16846250155) (lf 9932505108) (lf 16846250155) (lf 16846250155))) (node (node (lf 17043571204107) (lf 100066497314844) (lf 17043571204107) (lf 17043571204107)) (node (lf 35737416605713) (lf 864777994168942620) (lf 35737416605713) (lf 35737416605713)) (node (lf 1990867) (lf 8264979114614571089974) (lf 1990867) (lf 1990867)) (node (lf 1135041812513980596) (lf 91263223595046) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 954862087250813074) (lf 13826023502) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 105015642742935) (lf 1008916274136809500) (lf 105015642742935) (lf 105015642742935)) (node (lf 12765696388744587329562) (lf 14161281080) (lf 12765696388744587329562) (lf 12765696388744587329562)) (node (lf 3326217) (lf 129757942218856) (lf 3326217) (lf 3326217))) (node (node (lf 1302559) (lf 8264825971336519286800) (lf 1302559) (lf 1302559)) (node (lf 105015844192414) (lf 9298167906335885885470) (lf 105015844192414) (lf 105015844192414)) (node (lf 1990851) (lf 78074452492296) (lf 1990851) (lf 1990851)) (lf 3391803))) (node (node (node (lf 79791760605869320014209030) (lf 3391869) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 57727649128487) (lf 6862963498122637312024) (lf 57727649128487) (lf 57727649128487)) (node (lf 15772278987) (lf 105565599039546) (lf 15772278987) (lf 15772278987)) (node (lf 16980484301) (lf 91270202982438) (lf 16980484301) (lf 16980484301))) (node (node (lf 927820697673220230) (lf 774706000279396382) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 133602945179827) (lf 11543085084) (lf 133602945179827) (lf 133602945179827)) (node (lf 9003002017000365523092) (lf 7527172407557188288576) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8389615723) (lf 11408965674) (lf 8389615723) (lf 8389615723))) (node (node (lf 10671546515) (lf 900827139937992756) (lf 10671546515) (lf 10671546515)) (node (lf 3825655833) (lf 7600815249972386922526) (lf 3825655833) (lf 3825655833)) (node (lf 1810525) (lf 1004407181514620964) (lf 1810525) (lf 1810525)) (lf 3424537)) (node (node (lf 8191210140627843072142) (lf 9297870661063897497616) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1613893) (lf 7527082322370501181480) (lf 1613893) (lf 1613893)) (node (lf 16443613413) (lf 91268592222216) (lf 16443613413) (lf 16443613413)) (lf 3227973))))))
set_option maxRecDepth 524288 in
private def p37168 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x71c01251298dfa444e8898f76a24f0f447c151259116222486451238b0e430282dc4db20b544868608167223f21040f1879d8ff61e7288ece951d520c9c73b511b8b2e16ea3ebc8710fad44662c385392182065c88bc839222b21c43bf51139f1a431a844d08903c5444637e90bca21f142c3bd888b104d1e4e3f787f7111620fc3c9883d03c644362a985aea17b0f0485e90c8a10b421444450ff8b0e43fa875d0eb0f25434601e815b003603623cdc79b21a20faa885c0f5096d442626d859b09f5441e26d84faa20b103c27b510389b613da880c83f10790c36096830ca1ff14e486ad0d50b5d43f60df81d6a1f7075c87cc7890ef942060dc81672102078a87bcf93032d02a60c184350a51029e0538009015143d609e909b89ae426a879c2fb075943c6380871aa1df0bec1d850ed86e60d42875c88b106943a62d383d321cf06140fd50e58b5e438e41a90e19116437e4448730a1bb164c86150db907e1e3c0eb50d9839203b40fc50a38a66135c85147db8ff61f6a86bcf7921ab0fa4869c83d21a320fc3fb50a582660ce240ed0a51039433e41a90cd91162222865c2fb06cd43261e08730a157051485550c787961cc2862c3d5030a3e0a861c3c3213d430629c85aea17f1cc485ec889111642ee3f783e8a1730714380817305e20f141cc87df11021e540f150b7886211ba85ac88110fd42ce1dd81c503c542c6441881f09d542be411883f110a1c6a856c81d100b2204402481f90e2207a855c58d2153135c29684eb214f3ef47bc50a591022232851c4eb032e428640e88810ef9427e37e9083213b21fc440888d0e61426e7db84eaa1331c6c2d78fb19f6221fa84bc17d035d42562ae871aa1271ae438d5091907e1e6a3c4c8810f11423e37a908d907a20fc43a508b877e3e14844c3e9210f1e4c842c88b0fdd420e37e871aa103075c83fc79320fb222c3c3507b82f23e0a241c4830af93fbe2d18feea0f307240fd4237806608da83bc59b081e13e283ac3910a7e066a7cec4811f3941ce05b8ff0a0e301ec3d5c7ab10f21d5a313c6270c4a14a281dc2290c4e40ea837c5d90bba04bc189506d807a0362835c875107e1e0a834c0b701a511662fd84590c85419e32b80b705aa0b0282cc2e310bf217c3d043498692185482c50378c3a40da06dc0c10af9035e06b800b01b5419632b82bca0bf08b482f50638c0a1b7a830c64d20b9017e07d805f0a51417e09683351ff1417605682b2a0b7165427d5059843e09d412c5057817a0afa82ac57d1ee6125c06c5053801203ea828d01d0f3d413e06c904d8932127c2be504b886611ba824c12d208f00f40ad5045893615f2821c6190bc5410621a8024a07f1394634503d8a8614a2339c6730bc540ee033826c9f8b01147e2485390d2214a81cc1cf039a009281bc06104dd40d63dc87471fd91d063a08006a067018415f85d104dd40c60e683b0a05f197c2be502da0260baa212c3f9093a10923e4c8790f9140ae0cd87538ea61e12814c6470c1e19ac2e2885910f2210a813c3f9084940960338528a04719ac172902190be216a80fc06104d5217e43d87c28ea31d4442f501d90f21eaa80dc227008e182412847af90b219b23a3c7470f5d40662e2875110991ed61fd80630966188421e47438f6a1d0c80bc7c105c9195632986550af9405617290138f5621e43e050118bc6009413285e3004a1bac807c18706d5403611386070d5e094c0068310a0171abc36f50098f5a1ede43d87b6a00f0024005826b0ba20afa3e6c657057d1d2e3a587cca00b0fe402386090841400e1fc80470c12108a800c8790f693ffe3d687cb90f61f2a7fec51506d53fee2a5846e8fff21a43ff4ff98d5e0c4a7fbc227008e18241274ff590ba1e8e43487a2847717cc017823a9fe7198406182c0908f1d1c42385c49fe3197415f4fef8b2a15042dd4fed8446013c12d4feb91161e4a081c50b0f2e21c441541018202004c0814fe98d5e0ccc3714fe7871e0de41c88a709fcb0df41c98aa49fc70134309825a9fc31abc2fc86dc9fbf188c328869a9fbb1be47edc3ed10de21c43f94fd990e63f5e43388089fab168c2a385ba9f47168c26d85410a513e7e2d18fa288bf16947cf445988be11642944fd38cbe0afa7e8c5290afa3f3e35886ec9f9b0ed47e5c7110e1e178a7e4cf8704023f1e0e4802488e310cc21a826e88d711c4288846a9f8b0fe427a860508493f0e32d86590af93f062a581b09f7f152c0d94fbd906e3eee440881c9f7316342748fb783aa1e2e40f88710f153ed62c381d50b5a3ece3c48fb1910220da7d7c47509213eb624084bc9f5710c47d4c64108dd3e9e0ab81b09f4b16942188fa388f212da7d0c5a31f3f10c425d4f9d8862168c25b4f9b8e1a1cb27ccc47909413e5e6fd8e07050638327cac65d05853e4e3c9888b0ef53e460e2870703ca3e3e3988f8d8f3620fc4494f8b837e0e620dac6610af906ae0da851503552066224840909aa0ebe3fe887b10310eb61d7857b07593e26324866a9f0f05fc0e382008d0b0e141f446758cea1a142f14f8583723dea33bc6770d0e178a7c1c1cb03f53e0617883509eff02742364f7d8a7e0dfc37a4f7b877e3dda7bcc52d0b0216ba7bbc17303c53dd62c184cf092116ae29c85aa9ee702d405c857c9ee304b41884f6f843e08da7b6c03d01a9) (ReplayFast.packedGroup 6 0x1bd2917c035013d48b62c286fd23f948ae0b5835489ef136c36a84f6a45316942188528a44f0ca41958ec8a44b06bc0d9814f22b943662d390d8a4470f540c28366a1631b3485852218c56119a88dc5a32235487e2c990fca42b1b3490a521d837244a2409c885107e204a858c4d70b2642c290dc82311092016402880ca1631c6c0a290b0a43342b4227483da18220f441f887523d51e0e03b8782a42f03b40788024a2d314fc2c99168a3d714fc1c991eaa42b164c8df52138a4a11ba8fec53723f948461be86f4a41f1c0484c520d86ca1c6a404d0fb03251e0e26d853f072618c490586f90a1221cc43a8867107e20243c1845303260ffc09984f8a41714fc1c980770c62066c83586f8a413081c0d752078b2e1282902c5790cc5480e10390c4a403168c103907aa3ff1bf42c986c523fb21fc38d51fb90da1bc28fcc15722e147de0b381e2a3eb163409e90fca3e713148e250df844e437a8f8c133032547be0999106a3db04cc0d75085a10a0f9a8f5c6310df147a638587090bc5479e2b4857b0e59201e4388806a3cb445c0c9466f8cf219ba3bfc77f10e21fcc1f4480ba3920f923c2c78508a21fec40547918ff61e42093cc45024e2f848f28c428cdf19bc2f151e5871e459e3839166a3c71be4870886aa3c314dc2c390e58e0e0ef487251dfa11a1be28eec707078e1cc28edc5870e0e06fc1e491d9a1ca140c7c7513b8e0e0f1c89d51d7838e3f1a8eac5370e0e0f24872510b8b4e10c488551d386fa1be28e8c63100ea100422b49018a8a24028e7c1150526044a8e6c0cd004913a626b84e8a14704ec2c686cb2145472e2c6813d2145049e39b8126a3931e243f851c7871e0fb28e2c42908a9470e2c881d4a137163484d51c1844e0cea8dfc145213546f60a281d6a3570cec8d5833c824f049c626474d800e20cc3a651bb8b0e06e489049018db224027f8c22b1fe146e60b38196a29b136c2ce914c824f049c6229141107a20fc3fb8be1071e46de1e183e8a36b026409051b380e2066a8d8c2fb067546be1e58f76a35b135c09984eaa357010c12751a9877245128d3c13303a946962a58099024202cc06c8041007a11a48a8c52503591e067eb8780824f1cdc0934823907e208a3bac7fb0ee920564458814a28b1c3487747cd806a034a0cec22b0f99064e0ce8503032520ee2ae855103ad1dae264858708ea41dc3b587711116219c40a883b095614042d651398a060d52882c4d70a620514365858d09d5434e26d9104a0ef130c08a4f9789b641da776c7f907dd3b8e1e083e89d974504869868498af0b845074c4784ee381a27bc41509ed2e2e7058ee304ee3af2509c5332289240626d859d22710d3e0bc85a7040607e40d981af01da0d3a444cee705323e5a1a7c14d22b9049e6228127170e2f841c7870d03960ec41d9822d05de0d3c8c790c505f602f4444821d023a0afc2e4824d11ff3c4c70882891d9122261018a0f189a213617087d5871e1f3e8a0883d107e1fdc1f7434f869e0f04620434f97c20e3c1a787cf18ae2a0429f816b06a21f5444587ef10d61dec1f686f9052e066a3e7c38f0a6e450441e883f0fee21d41f686f9052e09fc1458e131dda3b2c02d826d0072171c127434f8b4e41ec1018c4d071e14dc8a08835107a222c41f87d50fee21d41f686f905c209fc1a78a12824f049c1ea8b86824f0ee45f0838f072a311c47f8901171e2e2c29b9141106a20f4445883f0faa22243fb88750e621a141f686f50df21c0c38285e90c5e09fc2e28127109a1fb43e74c4787722f841c781cb188e313487f8a7a988f0ee45f08c4704064542623c17917c2169c0fc8c4722a30e3c5078c4d05c2378e8a89140988f03c45f0838f126231341338537228220f441f87f710ea0fb437c8631052e09fc62380991bc5468e0b58353050a066a8d0c67f0b3e1cb28cfc1672111467609e81d6a167136c89c487f8dea0d961b2887ea10f0eec0b383e9210e42ca8cdc593027644bc87c8196a3330f247c7517b8a7e45ea8cbc53f0b26135c09e86c309d646568af86f4a3271bf48c6516989ae04f48b4519182b20544012518f8b4e06140e58200a31b1b1484c518b837e44ba8c4c5250a460d9a8c3c59d0e59461623c857ca30714dc7bc86cb211d46060a98024a2ff161437e90e4a2fb1574398517b832e41ac37a4365910221b21b1c3630a4e0d928bcc78f107e22128bbc58d027a059c85151758e0245ce362871a9f1f3e3c0f1517182fa45be2a281aea2db159c2b483b0a2d7135c8b4c6c309d513ee26d86d909f543162d390c4a2cf0ef485f516583c6421c1f65163a10a0faa873c5690ac2439a8b0c0991f7d457e7dd886ca2bb023c0418024a2b71b2c37a50998a6e161484c47df91021f7a8acc88b0fa9455e866886aa2ab10a4413c88b104e142a8a9c2ef06a1454686983eca29f1574863514d8a8a13ea3fcc7fb0ff1452e448881790ce205a8a4c13d0d86428a8a3c1330d720cf28a2c13d032d44a61e59128a2871b1437a4f8186ea3e028a0c537227f161c2d7513d8e0e0f1c8724127869e0d5409382f8a2770bc47c5513982ae13ea89bc2fb067944d626f857ca2673dcc01251318dfa431a897c13b03ad437e2fe824ca0fb075c83e90dea25b41f444451278b4e449a895c5a707a644ac02b81fea257169c1e990e920f2)) (q (ReplayFast.packedGroup 6 0x5f40d95313886212d2988d0d91f714c3e044817b03594c3641b92658f1242d4932530b8ab2124a984c8330de14c1e0dc81d6a60b11d43b053038082107a293c527035d4c060208605084549b62c0852d099610049365273a4e613aa97fc06104dd4bf631891d28f5f20b43d752fb8c621bc297cc09703554bde04b81b2a5eb0c2435b52f38a2214940d852f18c8211ac155804525df182481352ed86723f841a152eb8a1212aa974c3c5038a3dda973c62b0de14b9602d82a4a5c74ae43be52e18f12075296fc16b06fe284a96ec5770e594b6e347872ea5b30f248fb52d78082108296ad21b0e2d4b4e82e82aaa3a3474427552d1900e1142948c53d0d7213fc1ff845725221142967c03b01414b3606e8200a597124c964c8110f1949560e29254a58f015c05052c581424b0e00a815a8f33205c3cc52c18dfa49f295fd1e90af946b635c91aca57b0e2c37a52bb8942010421152b98b221e2440681d50ab6124295bc03d01a54ad68508192a56744143659194a56311ec25052af8dd20bfc35b52ad9fd643348a7d14f235d4aae2f192a988fe1a5c25a52a7911a42d491252a38a7e4a8a952c1cb05f6463c1d883ad0e22415a951c38b23fd4a8637e872ea53f0eac2be529da18e455c7be474f89ae11bc235842707fe1d3c7dd84e6a0d74a24835928ca537072c10052998036056a94bc5d30db942b685684e6a4bf060492f5295817a3fc2949d28920d63df293ec3cb24fa431a948c5090dde066a947c7070e6147be35c91eea51b0dfc37c528b886212da944c16b06fe066a943c42909554a164148850a5071454100528188f615f293fc0b301b13f8e0c38fe2a4fb224c84881e69f6f164c09e8fb722d149ee0b381b903c149e67de84e6a4ef161c2d781b9106a3fac0f05275a0fe0782939cfbb106e16ba938c811104149be2c086cb249d49b62748fbb106e16b290cc589080248642744805889e2014247526b82fe0092934c6fd0e61499e0fc81cb07ad499641d871aa4c70ee4399526191061c6a92fc2fd0261497630284208dcf11e425a46e18dce172c370525b8a664966361858b24af465427552558e0e0f147c75059a0b23dba929c475095549462f68f6ea49f16b47de84eaa49b05fc098524b8c4609ba924c3b90401491e27f9005068520ae3a6882aa48b11144135237906614fc37c52258b2643c28fec53f027a45a48e8d0a10329403e12f900e8eef02dc06c47418e821dda8dfc0470c12094a8d1cfeb106a16ca89ec4450df144be31582aa8b57161c2d5512b85f60d8a87ac045084142a62188466a0cb0dec91b505d806e00ec27c503380ba14a2803c6b9026613f27f2c04309f93f8e0c080249f930dec8d14fb98a8a489240cc3f510313e462c291fc9dc716348df4c57830a44aa445c58d21e922062d38fc890f7135c7dc48798a5e4742438c581215121be1bc8ee290d314dc89e48678b2644ba432c3c91f21218e16d8c56846f17dc11b48618b26420a054c5a70151216e115903290af08ac832484b84424172424c38f1fc921161428fe2907f08ac803423b843e08ea3fdc5451f4d095e110825685ef089417b42f9844a0be212dc22104b5096611082588567088c15942af84460aba158c223056110261fa840888170fd4205440d87ea103211ac21f046913ae26b84ea89cf135c2734239843e08e2119c21f04651f863fd87e08fa71fec3e9455f907e157a3b9c83f0ee51e3e41f878e8e8b21a43a2475b90d21d6a414c87b10511ff643d87fc8f4321ec3d0484390f6216a408c86710211dc643387708a1721c4285483390e221ba3aac8810ea92036440880c8ec3222c3b040b1911602c202ac88b00a91f7644587dc8fdb1fb443248318fda215a400c7ed10011d9e41987668ebb20cc3ae47e990c61fa23bcc8630ef120b643c882c8e8321e43a0482f90f221823f1c8790fc51d8e43c87628b8b21242e2482d90861712415c84b0b8920a642285c48abf20c42af4761905a157a3aac82f0abd142e415850a8e9f20a428540b18ec202c202ac75500a9001e3a780068e931d2400347458e8a001a8ccc707038a466212ec22104b9490e00d8312a1a7150c2cd90d2a48305e40fd44f78b3a13da83cc5a720f10c36116830ca0f7169c83d5037845240da830c22320c1415e1159056a03f08a480f5073845641ca7f4c6071fd13fe61168ff8a01b0ccc8064471845211c27e9c22b1fa53eb62d28fac9f2b08ac7ca4253844e094a128c22704a110761fc841c88470fe421146b789be1ada098c4e102610936113824c849f089c127424b844e092a136c22904d909be114826e857708ac15d45bb8b4616ea135c22904d509a6114826884cf08a413344ff89b613fa27cc4db09f113f626d84fc883f0fe420f442187f2108225bc5a5096d10f61fd843c858708ac16142bd84560af2160c22b05810afe11582be8973169425c44b58b4a12d225dc5a5097512f62d284bc862708b41894315845a0c52188c22d06210c3e116830e9ee308b47b841ff8b4e07fa0fcc5a703f13e0e2d38f8283f7169c0fd41fd8b4e07f291fc5472235463e1ea918ea0cf08ac8334ff384563fca7c3c5a71f0d48f60bb81aca3a313348e842018b4e080291dc4330a5148e62ad84aaa46f05ac29c819b222e16aa91ac5391ef240ae8158840a46743640125231a2ae) (q (ReplayFast.packedGroup 6 0x6141e9820903fd1bde31886f6a91b15140478155035943562c390d4a91702dc1615489807617ec2318420a90f0b4401f80d89bf30e241ba838b14e109de13b8ecf1d6a0a046fc427784ee09d41468e0084ef385413b8ef0a90b16742cf9026a8cb003c00e80d29bf737ec6f8c28b04fe0a5c6f84dfba8ca0a4413c8dfaa8cb51946f95053a0a60352a41c00d01a952067848ed9058e3c8aa3fc343025a0c52a3ec00b00360572a3dc009002a0572a3cc01f00220362a3bc2450dae0ceaa3acf1d1da60b347a654738c06093a927c52d249d51c63ba8840a8df181c126432f8d960cbaa36c03f049551ae7b992b68fa73ecc0ec432fa20a051441287d3065d51a6049946781120092a32c2851d5d518e9b1918aa8c3006c0b0545f9ee65064069545da8ba0dfc1ba8a82a8bb2a141c58c5ca8b7180c12652ff807a05820eec62325fd074e0e9855303b9516629b85aea8af160c2d654558e4215f2a29c0f901ee0092a28c041289f02cc06a544d816e0352a25c53909a201cc2d9911725114a169428632a89308a411382a6a88f010c27f54458086011c27c5443a3be16b2a20c5cf001e17840ad86df220d50e635c908ca743103c9ee535782e614dc1e593a10e834d5c2d7414b805247dc0f385570372070c0e0804b0a16052c1fb874099ab16142c18cd4a73720cc88a94389f2f150c8698f970d7204cc9cd4225844208941a9543f8a8642daa1ec5850b5950ee29f8196a87314fc7be91ef032d50de2a0859528561abc7b8942ca86b1abca19c5ff0dbd50c62a085952853440ca149106a85f072c10b542d8dbe181427c542ba20e440c0969429808a056aa13c5670ad20eca7c6c3cb1f1a46ba9f2c6fd0dea455c397510f8c4e09ba696c16b0a7e10a403993e51a5a443aa12cf87284608044408579087212daa11c525030612dca10c4810049507e376861908dd50762a18f96a83718ac37c5419807a010427c5217a802485c7e3d40103fe07f40c18fc6a82f02440428024a77f00fc9df5415816603fa667d3dd199d504e04d8120a82318cc41887a8a81f1c1c9e0540d8aee1282a05c3d103960ec2a04c1cb03f942367be908d22454de60b39378a80f10e407984b6a80b176437153dd81364f72a01ce931c9e0c7c73b5401838e05fc0fd53ff8d9a21c29fec58124e549360e3924ca713059c9c4432d89d60bc419653fb8c6601ec42ac75d10a94fe60b59388a7ef071c2be53f582d644629f9c0b727e300d406a52b38d7245ea7c0c53125651f667c087d925d14fbe2a38fa8a7db1104273526b830649aa89dd13b0fbe22348ee53eb8a8e11ba9f4c6c323294f9e0dc91f6a7cb14fc0399288a7c701ac2345195a32a139a7c0c1731f011f6684887d8a7c31b149074f81878a3e029cbc585272d42be2c586c30fa342bc275432d8fa20cb29efc6690e394f76320846aa72f1b149cb53db8d8a1b0c66b53d9858e0b3478553d785963c929eac5d30dc54f4e02193d18c0e094a9e7d3cf17260f2463753cf878e0f2c5ca53c38a6e4f0a9e6c68105b143de0b390f723ed4f2e0229026a79315442d753c78e664f1686785aca78714c429f8acc8c37186c30c8528a74b4e9475453c1a1c616b29dfc60305ae094a9dec58124ad4eee0b58196a7731b2c2c49256a76f100427453b5a436420a9d9c3cb18f14ec637e86c525394ebe36292318dfa48c439853ad8dea42342d653ab90661be29d4c3b11fa60eb29d3c00b057d49c62009270a74b3a4c1908e76a7470b540ce53a18aa64e7e2a88f8ea73b0adc2f147db8fb6225292cc53124b14e6e0b5917a8fa3208c3e853999efa455c8ee539790fe45d29cac7b70f854e4e0df93918b2607627dac5371f694c9e2c38537264d4c1e2c393068f270efc0b9879307d14e3e2c391411f664c1a9c6c09d02fa3efa9c5c36306620a8a9aad35508cd4e2609d9118a70f0f2c8dd535b82764d6a9c2c67f1f31427637e83c9213a48929c1c3cf05f645b29c0c78903b14dfe1e58c409f7b3ef4882537d872601c40c941638b3e19fc250415f82c600340af537b899e3ed29bcc13d22314dde36186f4a6eb187413753738d861c6a9b8d225216a1e529b7cf49021a3c729b6d0b50e354dae09d838b22314da601f80d2a6cf02f4012485b817a216a003d01900da001a9b2c3d32549496e09e925a905320a43f283cca4b70dfc92d53639f66448a9b0c38b23054d7e35786e2a6bb0954154535b86e6065a8d9c39323654d6635c88331ef94d5e9568834a6ab00ec813535387fa15f29a8c6070db94d3e2c085ac9f1b3e34399534d8cc20afa9a5c3b32693198406182bea197145428983cf21954d1e3ec87d721224d16447914ea687072c8a253418c0618fe01f82528c7318e431f85e2a67f42347be533d9072445441a915902d6065c0cd813300d60cf4154933b85de09541a947ff8ffe102296cc1c525b141960389064a673180421051af837246ba99bc1b903c54cd621e8528a4ab05cc92a52718b123ebc93884e6a667139c8afd15f0de14cc63808760a65f201c285845502ca4c5a996c7871fd62054975d2eb03c14cae2e986de9f8b027432085491f5211ac7e292f28fc30e643f08886a6534c1c993cfb30b5d4c9643a9323a20216ba990c6ad0dbd4c7e05980d2a63b0dd437a531b90661bd298cc52308dd4c5e03581b2a62b) (ReplayFast.packedGroup 6 0xf842d38d928e8f30ec1f080b70e8d12366ca8c3b1b6a53c41f085a30a42169c28794e3023e046ca798025007a1232a79c51d0a42169c034825f07b936566da83e10ade168c29085a70602365409854f18ade15b4a77c22d04560ed2a76c0b7274553ae33185e2a943013ca50484584422112a74d1450e7d34c622684471a6136d61f085a707b636d2a73c2c71af9539600780d8a9c70f847f654e19b8e36741668d7c9b033604a5dc03f049e180c3038b7ca8e700fca394db587c252ec6da54df816e0aeaa6ec5fd29b700fc127464d823e086a158c64d0561536630e8268a9af1a9c17c45c18b8236d2a6ac013057d534e2fc8642a9a31a3c3524d858b46169c6c2821aa00317f480054cf8b4614842d3850f091940061508db18072093a6d1c6a105491d0e2b6856f076a1d0c6ed4d9385f60f7261dcc3b1b69361604b82189af301ec3ae87a69aef2b9c5b893571679349e2d185a7023e085a690cd271a4235dc1468d249a430a4c1438d209a4f36646bc82891a4d360e6c28d991b060a0c6d14d8b86620da26c2cd8b1b0a09fc6d84d8b84f60a546c54d8d8d021cb25e4cbcd08022f2269dc0e31a7517062d390011b2640042d38bb50792337217bc5c105ed34ae6958d8ca99b188c13454c780c2099a699d4cd298e34caa66c297052636c2a5dcd2b0b4e3634a6094baa9972e5c64880e3143d5326323866ca97736a45cb83c1172536a61e183cb18e134ae2d383bd07862e52001c0031a563674a5d8da8a98f0a5414b8d26a98b2b5ca61d1d5161953062b7856d21dd36266be8d9d04e636226b9cd811ae6530c6cc8275051a53026b9cd8104e235dc6bc827b052635cca5c8d20a98709c4139828705123614a5c8d26a98309c46c08d8329723492a5fc05b04d552f602d8266a97709ec6c442e9a72a0ba2695c2711b3a36a414982951a56370ca5cc05b296f187413554b596e62fcc57491bb14d952ce9ab8ad2a963012c03c541196e60f2c5f25051a0a230aa61dcc3b1b394d3e2d3839f07b54b0629a8d02a1c716148ea50018b4e2ece1e183c1077a2eca7f6c5a30b4e086a7a3c5350e81376e2b7856d0a3e14842d383b106d20f726ecc26b0032178a5bec56d0ac21cb45be4dd78dfa47626eac26506d136560a682189b270f2c1e38bc09b1b169c6a9cc7f07922e5a6a5c3db06cd35260268a049a8b016c69ac62304d50ace05682b29a3f169c1ed4c198b4a169c60c4c37820e0402171d01d04b1000e16282e31b3a0c5c0018c37058a0b8c6ce831700060b941f085a30b4e086c6b24c3b87c636a261bc10705cd30ce2f6860f282208d2606c60f0c65179608380d48007087c16287c50f821e8c8008237046608d4001802b005e17942df85ed0bea17cc60682d50566364c6a58d95093a13d49e54c0d981a375a615c04f14091d1e2d3874707b9306608c8100982f2f9c1e48b72981b34d46a98ddb1baa13d4a4a4b7f809e096a5bec5a30e7d281630a825a8e8f1d1c1ed4a03816603f2171c2e31af927d6027861304b51d0e2d285c38cba52c227dc0bd1f290b8e16882e2891b06c410c42e39b3a359411e85a505c6170c24684fb13ea1d0c4328747140a033c08d8c171a8e130460c47478ade15b43a349f5a6ae13ee2d285a716fe27d4067811b09f62df23a1c5a514063034067811b181613ee2608d46891b170c17182d71aca08f412482470b46169c2b0850f17062834067811b18662bec6a48d1f1a8e122c243848d03723514813874318220f2c7bb87950f121d540ea86fd026613ec61e47438b4e168c5c1856f0ada21943a38c1c8b870b8c2e188650e85306e29b85b2981f14b49a7474385ae08f42b7856d0b4615843a18c1d076a0bec1998c110e5a05cc9608c3c8e870b5c11e856f0ada1d0c1dc83b317cd1d1e17d83b48e8716943a18c1909921d1c60f85850dfa438c2d847478b4a3064264856d0ac21cb436c8c1b0a6e1604796855d27811d0e2d2856f0ada158428783b505f60cc4199872d220e1d0c61b8c13187613240b9852d269e43ac0f347438dfa45fc281852d24fa303a2e1c5a7047a2dca171cd65047a0b8c08f8a010b4a169c5b980e317dd0b8e6c880ad05ae359416285a518560f843a181071e8e0b8c32285c30c9219343e28dd90e8e3fb46c694b18c461a6a3a1cd651b2230ac1f080ad05ae08f41628a01021234d43248743056530ae2d185a704360b5c11e82490b46169c06782190a3a148428781b102ae4f2c2348dc71a5636fc6dc8449091630aaa57c75b0f89528e31988310f653d1ea5182e29b0336046d88d99051635e278dc3251db936066c08da3051e35da6c0c287052a3602768ced11e8e0a2c78d54ad867613d419c54ab80563dbaa54c06700c212daa53cff50cd95296802842100760aaaa51d39505655286173901304b5527e2de85c30cd92006400875ea93b04ec1c39118a3471524108911a9e5b038c26491a303c9270e21484c5095527064e189c100493b1e2a48213035d39a635783109cab39547348ecd063e3cb2731c0350232513a72ace551cc60c947634e5586320c6c72a549b8d3210dc25a54998b3611e433d94978832128295fc59f257d525623185fb0076108a3c5c4eb0f16470aa49c535098a16b205dc12b01760092a1ec5352879524629a85b2a053179c814511f8a02142488f85aca91f)))) (q (q (ReplayFast.packedGroup 6 0x55565c7823d25cb4b94050555387924a3aaa8c5c704dd553e29b85af107220cc95e554d8dfa4f02244d0b51f76163c29886c309ce122447952798996100493c85acaa97181c36f5549a19a49a2a7ac38b29e9491e92391068913122438b52478a86491aaa3c05b04dd551699086df06120ec2aa1c4cb278150162e49404aa83089c19c553f8a7e066c37c806b0c560aa2a9ec6070e5954ee1e4940ea22f46e488b90c0aa73059c8cc553787d242243f8855d216a45caa9ac009001603eaa99c547216d54c61e195290a063f7285dc3c32176549e7f590cd2a4d54be16f83eeaa5b0f0c844855d217d4c2e2a8930aa1770e4485d552b8dd610dc7d1552987860fb48b287ef0aba4382a93c3c32a4b1cc42ae91f6aa470ef48429420a2fb3fac866917d03c9548629f83910df1547ea8f86c50d863312a8fccc90d963452a8ec23d0545546e1fd84dd0a51546606280cb004948f62a2814f2479545e1809512aa2b17242e88642aa2705dc09845278a26149aa88c6a3277e0aaaa87c22d04520da2a86cf1f1e52139472f51518a224542a85c43500d137361e183bd174935fe04c8dcd1afd542623784692a0f17ec813515b8a62456a856c88d0fbe0e62479c4d70b121d5246fc8f311ea00923a5c8e111be0092227d0ad089d17160ab92f881031d2c2e2407f80fe000404055058b1e540e362909ea6630714998550182fa4bdaa7fc34306721abc18a51958a76162420086cb232953f604e81aaa9f70ef42c494f98d86427aa7bc6c5240d53d629f813f277153ce28885baa9e3433441385550e61539e2dd85110a2a12dca71c57903f14ede2c493b69bb308a46ec46f786fa1bdaa67c5870e814ef629b93bca97716440ec535b82d64d6a8d9c53f23654a4e29f9292a0d714fc835527d82e649f2937c53724dd48662979218a49f16049274f1b86523c6a9ebc2c727ad4a3629f928ca51314fc944488b8c0a222aa58c6fd2191521e05b9486a68702f415d423787aa4d0a10fc21f046d4b560bc92d493cf15044f353d3866e4f4a27bc54309ed508638383bd0e6145262c991489d8f05f4763508b86f2422a9d1c531215d374e0a28dd2a3b31bf41e191d89aa30e643ef888d1aa14dfe25d84b908725082582c2fb048a090c58252d5840a449a81ec4db2079485629285151f51481e43f9082a31705f404e87faa243017422d843c9a4334841a150afa42a15748584fed8396169c386859f0af93dfe0e581f89bb7080c0bc81b321b245726e9c5810a5a4ca26e8c4751385373e79e8f65064e3b6a6e4cf3d063a3d924c6cdc9130a1b0c4c64dcd8baa173462c86429b931b2c36289ce9b8709ac1b447d18d9a1f426dcc52d215d36d644690b50e2d36861dc83f29b2b15042ca91029b230fe41fe92069b0b0fe42ef85cd0a8a13e488181570dbd27de36189f69b0316049e042779bf609da6bfc3f907f6152c2364d5187921cc26a1c011003e058c06c4d3b874a15f2697d48b05b1349e2a583f907f6316e3208f7e937f1c342be49b9937e130426589b8937f26fc26289b682c70fe41fe816298b30fe41fd80991863152c2344c198b021f4c60745ab8b563ecc8c54b8f847a0aaa5c6c39128752c161b1825f04c240e47e583b0942f08f419d40ef81de120425b49f78b164b5427549e78b2a13e2445c4f508451e9e004815a8e3f14cc44547198e32154438f47a1a246433c8ee4743800635cc5be8be10b4614842d3850f0f420ee46188d810f4e1d0c0d98c1913ee279c50a49f7877216942d389f7142e2e3462d8d271609285e2d38d3b170d27de2d285a30b4e2e3c69d8c5893cf279c4fb8a171a4f161c0dc8dd6986715442ae91209863170439c87a10772000c5be85a3189e29ec62687c38a7e45fa3d3c7a107e217023d0cd7316fa17041f98c33007a349c618848d00060c5c2d185a71b4234bc6bf802b04661e9c3d0875d0f86354498f82171a86062c08494b09aa3041c1764c33986635cc5be848d062e36146d08d7f1ba23544172885f047536165be8c309b031ce42e04c338b821ce42e083f3000635cc5be8be11866349c35182aa9a4f068c6934c339ae62df418b85610a1e0d0c2ff8d7d09f2506424e86a30d3e108421f8c311afe374c6198dce9afb0d0c2ff8d2186721abc36e4b7d8d6e02dc9d194e08d6f3674a738d90884b010430084248b8336742e08d7d0006123462285c1058e5384a768d908b8334846b285c11b0a533a2e0c3310d6e15bc2b6851f0a420ed468f85c08d6f0cdc00186b710ae2df235bc51f0ada0cc419b86b71a420914113856f0b4e0ec45be86571b02007c2f18ddb04c20f726c0c003033917061b385c09a9f353c6e684e51b7134c66898bcd26ae339a690c003297530ee4b989770bc530d60718ca89863000c2d38b8726fe0f24a608c428e8f0cc41d847438a42143c97b448d9aca0f847f687431b9212341f080030a3a143c08f811b1b7e35042528c3b0e8e11bc3518003091a047c28e850f1b7e046c6a087431b9212941f08c3b0e8e11bca6e94e117c11d1e2d285a3186a2f84616874709963fdc618849d29c130ee69094dd1b011d1e2d2856b0b46158461a8c2d099634c461884a10d46370a3a1c48d1b6a0f8400187430d421a7c6c08b7d17c20ccca70448d8e8e12342ed8db5000615bc2b68c3b057e0ed261dcc3b1b6a) (ReplayFast.packedGroup 6 0x165ca7986e6ac8b06e40f181d702ca47b2b21c391150558ee2a485baac331b847545537a07215f2a7bc4191b294b469688838a9eb1b842bb8567264210642ff84a0a75b164c0eb532f8b0a16ba996c53727594c6e0728ca4a32b1b141c283e90fe620cc83195370aa64222831c5030de93e8627c9063220d2d761458ea281cb46545ae858f01ca4c6c7d0530b8cd24c2cb0f531b8b1e06e48ec8c6a81cb3fbc0724fa1965614dc2d78fa1106947268bc81d8a32b2d742c786c5218543ee0718475265a076266ccae905c227a25aecc6d16ba2c6c5b7c3c31d952d760728fef19611b268e483ee890f04cc0d640e5ac761b240728b6f16ba06e466c8cd7199614ec4c1858f02960f0c37e960f2186273454f8f8f111a223c37785490a0e142485a8755265e121c38e4cd98dc22dbc1c286c51d352d762c78b5d165214ec65b4b6f8d9233645b7859103720f0c3428e51a7021fc2364c6c90d86437437086c90d8603947288b230802586440d8fa1a19a583a728c6c3070a3a6a364c0e50d9231b4726c5310d96590a364cb61165a0e148ca40e581ca1b246344c01a1f62e32072c0e502be300436186e11ca2591c68dcb09027a2a0a65bc38529ed30066008b2d154604f41c88e4c980314c4a7a86cb2c862962072c0e52c8a1b24594908b196e4e3460089cd8786272e37e90be8d93039437081418d8a3aa2072d6451a3a33645b7859103720e144e589cd07864c6ca9683e9217e1afc364816d02e21fbc3f88705219a3e848be87890e66346c0eb869301ca05044155645ac8a592436190dd16115926b229647870a162429894f6ac8b58fc63683852635590e0dc8ee2952f0de41c28391152d59061df82f8ac7f1b2c636563d871e0b841f652538982494ab1dc3e12c7316a439f47938a6e0de43c956378ec211d46804c01871e0e146005635997e0e246105633880258629edc3c327b558c65168375146512ae23a84aaac3314c42c484e69b5f21dc3fc83e89b2f05ecad94d3d9b5e365c0868d3ca7b754a4281961299b758649ed8cdaac5f1bac91d562d871e0de4608562b85c22fcab14d05d0361589e0be81b0ac4b01ac0d5513d8a1620cc89e531b878654b41f4850326361fcab11c17d2c4302747e0561f8b1e4f7ab0ec58f21e1586e3189332ac330c5c9ed86cb1a39585e36b86d10bc5574e23a80e309554cce2989332873307141e487072ba61cc4446888f0fbe20cc378831d073158561c291669f4343348be8fa10e65584e7ed86f49f5f130c7d756119f9615f2b07c3c324d1583617d8a16ac171b0c6da481390261252255c4c3095557e6afc8494ac131b143618c68a0b7150482d56078a8e10c4234560584920b62820c3fb2081580e1c5837f196558061ff89e6abff1504a0c95b6a6ab10c42a393552a6557f62ae872eabf71fcc1f655cd872214fc1e195cc9f4303743478fa0abf30ffc0e1c6b91b29070632086a4828f01440e081c30e921de40a3555786f21bd27ffc23d2b611a9e2c7955685f30e4441991150fae4a347be8b8d20ea0d441aa86a7024a0be47ff8844810b021401255f78f5a1f2c17c4d93876a364c1d955f5877e059caf983e88f630efc63d474d8e9a1ec20a5c39102ce14fc1e186fd0e625494447889310d61dec84886f520ea065c361814a8d0f1b54343872c8cf31b5433c872cabe714fc3f787f322b220cc88a83511efa0c8c0cb559fab3e1d5a042cfe304be021407995f1887201a2af7c5cf0bc21b7a1ddcc9507763222af6c077033557ae01f9570a657171c99555e99d923cac18f8e648fc31f8487855e78b9a177c36f55e58c460aa2af1c5d50bbe1bb4a8d5037854640dc15555e18baa09aa92bc53124ad577e05995daabbb0b441da55db80ae03eaaecc36b06c61ba418955d786fa3072aead0cd0e654bbe02392eeaba71c1c1e491e2aba3010c12855cfa68e0f2c1a855cd8dea21aca92cfeb219a5492ae5c1332ad537be0c88deeab93010caba55c7847a0d0aa3fd47f067557162e485cb0e25570e0968312ab831bac1b455bfa00a3652adec6ab0dbe171c37655bb8d661bb2adcc26704d2019431355b78a82416c92e89e6ab6b09ac03283668187030c16155b3886a40f2ad8c0852b5f097c15155ad879631eaad5c22d060e4042ad4c3c90796337aad3c6d9248d56961cf82d8873b0bbc1ce55a3825a0ec2ad0c53122d5567e80e8256ab3b0e4c53e559b8c060942accc5130a2a0d9aacbc37f22f5558e28a851306d2543cab155958d5a1c4aac9c16722f556462e485d90dbd563e07184aaab1b059c1c5917aab17015c04f4db58dfa36d2aa3c5c90bb21b721adc2a52a8e0aaa1acc35b06b214a26dacdb524d15626287857cab0f1abcaa555858bfe180427f4d178a6214ec68b556faade44c2ac1d50f22b9560621a846e9f57150c7d5557f8d8a553aabec06b024155ee15a9562aaf31304a2b52f181364bc2abbc375275d55d63018252aae70ad41d955718c0e0942ab7c489111955b61e48c8897ab482c5ea46178bfe1b72040c35106aa0be430b8080a68b1e5c9a2556b86fe20cc3eb8f7d06a21ae4ab4c2ef0679559e3cb9115236555962d284312079558e12f8024aac3455c934555f87be0fca847c6c5211d4b9697282aaaabb14dc2c186cb24f1556e7d890f0aab3552443e55578e024f7a7fec5131ff9)) (q (ReplayFast.packedGroup 6 0x1fe48db568389f2497488353ab8e9e1cdc9d58bf32d065a1e8a088370f12161cb42c1b903b15a0e57493ab83c214ec318838f07864eac1f45323a6461fda9d5d3ab0fe54c968f186f90aa24c92b40d1df228159fe33f8f9a8ceb19d4396565d870a0e3c1c88a6e83c30784ab7c7370e9d07860f0956f2cba59faa09c0990c8251242a5809928263ea40599040acff152c04c81df262a1ec41ee8e9caa2f0534a8b5677995a59ce7268c6aace333bc7268cb8acbb55bc0f0965d0786450441a8feb03720264ad381e4abeb14dcafa565d8132152c98a9637a6ae2c2ab0dc54b283155be64e81e12ade025c74a838f17d557d63f787f72793433488093c8aafb0e148c1556f83c206ac099938f1621472e3f8878910752dbe875914083c31d3c0f085991faa42ec54543bb8d72416a0f0c1e11526078429f839107760f0c58c8c6b037204ec87b4ac399461e248e143bb8e9e07841dd83c3072214fc1ca8b1903722dbc56190f718f604cc89b4b6f82ce1ae436c91cb19590eee0f08a9303c20eec1c88167210e2dbc84453098d9e4bd27bdc27d1a912dbe0dc8b4883c34eb40f083c315063b2c52341e1a75a07843a78b6f106a21043fc83c322fa46dc1c78f7aa30f0f8c7444f7b81ba504c5364b6f8a6e45047bc85af14aa160c36c90d314a52b16116822b07592b0e7bd8797072257d4abe4a9d8db2461a0f0c1e1193a2a2c7bc8839222a059c1c88a13162107860f08ac326124eb45b78a9c83c30784561d0bb1589078664d874f0b3a1b64ab79309228220d441b88391fd61e2488a81e10722586c561867f1f36476c558561b837252ea0f0c1b91516059c0f055a781ba0482ab7c5370a7e2b129f5c59d2b4d4c269d68a508e9f1d3cb3951c58b0e06e404c91a7035945ae09981aa9f6f468c64a4d6980c200923a7cfb70e9e468c39f4921a80e40e23a7c0e50e9e323a439c23d2cb91d3e39f8fb70b1e59fc072887319261b0c298874f124210042739333103618ac31890cd1ad206e48b580970552048415580b303ba4714a8886a4a38b596cb3b516baade30226b4d13116611d3e29886c30a92163c04c874f037235a443686fd091135a604c86f10c56458429293ea8e9f14c43618b3102e644c43a7888f0c564c22490cb4d19c206e4ab748738e7e3edc2a485bb0aca163cb3f80e502fa54046b4887322c2248429d968322d6100437e90b1266618c45fd516b984e33147ebc38923fd2486b1a8b4d1a0614c4b384873aa0205f42c781df262a425c035808f01060264099814d2c6e14ec439916b080220847eb961b238a5a0499986311242247c012561b885212fc22851c5ac363092439c53b135e26b461380250c625a043788d0d10e612fc7eb91c4ad072d4c57884012c3558de2c781df169a340c4d489a70372135c298916b004a1bf440d96812c6d35a639f8fb70a9254040be85bb0aca163cb3f80e503be1b0ca8f8b53135e26b46139315212e06e437e806b011e020c04c814d1a06009429d86312d02343423a84bf238a200c6b48760ad0303bca4d852304d60da41b582fb07b555be37e956eacff3fbc39f567d8c0217fc881567b82664c1a659ccbf17f63a5c6595671a3fe32fa7dbcfb72ce11e063c091c4acf300f40ae4fb781ca3edc64b50f9a1f246e2b3ac5932ce959de11e80d8acdf166c2be4fb7acde06e407296771fde3edc649567781ca58e464a56758cd252ec8bc871cace7039464b567181ca2a22b37c0e5161d59b69b19392acc7598c43a566ba612223ab26c3892c99560e0be81ab0a4e560ab33d269103a260ab31d1010295597e34792a0a41f1b0c907564fa2624db69b6888ca71b1b4c95751178b0a445a9bbc05700494bf629893769d2f14ec97e41479ca20faa072c0e5028e597c1f080e50786077c1ee8e9681cb598c0a380e52c9e47e49c694fd0a92425c09996652ccd59a6200887aaccf32946578c9f1636100429881b910f559962a4911aa25b44b487e564f828e593c74a53c9a7921cc2a8bc1cd2a2d598e0a38e952cc30e3c5fa565f86f231f2b2ec09703660aac151817b26e9596e049965982a606aab2bc1471961593e1c88a94ac8b32ac0718a28ac831734012557d82ce59020f0c1e103360374abe55a1883213fa0a3c14729fb0f8439f414781ca0c5cb27818b0a92583c446888f11261e247dd883321225914b2b84d70a62162c36195a109ce051c37886f502660e3c84b81af02ca142c576844129fa2ccab2bc5492c1e22343c48893212259147f78b16ac8b0f0c2c99644828f1b0c2c5853109ae0de41df81732aae4fa492c886b07ea00c47f59159104e3dec0f38225028d594e15a83b4ac9f593c1c889ccac9f583c44687892c9e3fbcb29565585be0faab29ca552ca306e49c8564f8b161b0c861552780c203ea964d41901a91e6e3cd81e2959f11d4964849081cb2b3c0728c6ca75b14dc1e181672a4e30cc54fc835221a3e3a072c3e101ca1cfa0a5c537265d039656780e50296152488d85492c1e22343c489cd06f232d40be81af02662c940dc93ac9307162cad0414b959e3fbc0a586c321ba5734524414b9306052c54f4acf87c22b3c39f564d8c621bca98dc2e107dd2b3e98d85972c763fbcb268acea637593498d4acfa1762b3c7268a58ac9b0e144e6564b8a2e15f2b24c58b21e1591e099938ea9e7) (q (ReplayFast.packedGroup 6 0xffc24b8399084e10a47db4453898a4b44a4943998a761bcc7ec8452834f55bc6778097196614ec613874f08ae058c0798cb30a76167c0f080cf018e033459088e715e23114125863104620e6459f870d034e2d442d28479280e009481c9688834f131473c40f3aade115c8d181e1192a55bc07981a70e9e115c65981e102c619fc04b853b0b3e031c67385870b5e20e441996a72a2e3e6c8ae86b9123e1bdc4c84ce782c6025c59888e719ce45744359517219a477459f40f3aade115c8d196a32ade32cc29d80f322d63ab2079c457019a031c0f081a70e9e55bc0b18901196614ec5988b5311ce05cc26b8581223e0534012812101e62d4421496712925447e0d5956e834f55bc22b91a303c2069c64a4fb7896e343a0d3ccb30a76069c613c5870b5e20dc3c49684834f0784ab7874f1202115c5a9858111ce23ac6778cb30a76309c28881a711d6031c08c95832a2e497c59f85792a7612dc2628b5099df55bc22b81e11f6e33bcab781ab026632cc29d8eac9f7b467c4464ead8b0e4ca2684d15f09d532ceab7969d19661d3c22b867f234607846778c9503c255bc2a580990e9e115c2cf85370b0e5a9c2d78f9b10721ae441986f10c56484c8b04cb3aade05f48b0969c984f4c5484b808f01060534063802488af115c0f0874f0e6e32524d6c51b02f644ca4bdc4370a51115e4bd85a9184e26b4ab781e108ae32cc6848b4f1a073ef47bc4cb383c255bc2d489ad184e25ec22b955d1925308e31883890df1115e29b8cc1198a132c2c1926d080216b4099883925f2201c5fd86312c4a115a4bdc53703c225ecb58897b2ade1d3c2ce85a9184e26b429b81e10996160c2d688351fd6308c65981b92ade025c2a281b302ca36a40f14cb38a6e1d045984c23907220cc41b87890a8a10fc29b8cb318461ae48838133260e339eb578b309847593498e8c0892f755bc2a285a9184e26b429b81e12a0225ec6608c23169e18c41c4968092f7160c29b81e12ade16a4613874f02fa1514a8089ad12f6132c2d688370f12339c1c481af2cf62bc2673c5370b5a20e441988370f12167437c932d0c621ae46818af092f755bc0f0897b12fa2fec3188ce7084e10a47dc80ef1985339e29b84cb0b0616b441c88070a8a4c5c22a4c2783c232544d68c272ade339c04c854b035606cc2929509008a11a2673c53703c2339cb588ce72ade1d3c2ce961b013248f4a09956f18b2160c3a7859d2c36026491e84db0a9614dc0f081b30a4214940bd846f0c5618d475696a70b5e1c3441c91331066247c8e989909d5b55bc62c874f0b3a586c27b8099247a136c0f088e723d244ca673d56f0a9614dc0f0817d19ce2d3c2c385af106e1e248e24ce78b0655bc04c854b02fa06b40998537265233ba613c53703c2309c6738ce1299e2d32613c1e119fe32fc29b956f0e9e025cb1a8c2719fe160c29b859d0a8a2d342d7883710721e2441986f50d72340eb3d910699cf078467f8ce71a06078465f86cb0b0614dcab781ab026649ca673d56f02fa078467f85830a6e15140d68b4d02664ca2613cd03277205145a649ad83c23254b5481e1191e55bc3a78901087e5aac047841f012e020c035853b03c2132c2c196ad03723ab420094cf0a7616b441c8807135e26b46738c272a7618c46798455207246a488f56ad8a76160c26585ad1072201c04b806b12022d4c20096ad08ad5aae0f096ab191d5ac667194cf169d5aae29d8583099616b441b87892ade1d3c48081e1035604cc98396aaad5f3a5c57856ad8c622bc2b55c133169e49b45a956a983c232546778537299e0784ab7969d0132152c98a8c70ad4f14dca6791db19b95a8e0f08c94ad3305dc0a681acaadf5a64ab781e12d463252b52c13d09d55a8e67796a18b0e06e43e99122a147059c1c590a2ad3f003c010815aad3b0784646569b86fe4e6c9a2569983c22a22b4acf7301b15a4635c86f4acef04f493656718a1620e2ad3d10709fe150c80253ab883613fa8cfc7df073535766ae8a7307122a6a6aec38b07262fea165c2cb1d09350e1bf8c0899df07845874487870a31aa0f0c1e1233e350c9d5874f19de1cdc8458097037235741e1908907d205943fb9101228259c42a28487239533be0f093ab233e350ca8092f90a9233ba8e5d0bf23960fa29c7c04302c135761c292f92c8e32e2677c54502664e3cb3b41e183c2350c9d5919f012e357497c81330e9e24049c796910e6e4e3c0dc87b119de16340eb95a70f0d5a46a80854903be44f4386896f2d2144f6b4a8e949abb14ec0b983791f0a379c6ae913d0f2d467e3a78737233e0e4454996871a8546de2f98234a33f350c8db83c3152606e48cf569786f20e44555501387222a12445c0451115350e9d58e952026025c1c283790e9e1cdc6a18b1d165654041e1854516523de441a95a7ab4e45f26a1c74f27563a541bc90130e6e077cb4b870d1a8623e4b488b3a9a874eac74a874f2d2e1c34809890103c20de497c813303be350cb488b3924da21c459a86b92cff167cb3f4d4391ea49b46a180cf11dd5a5e74a81df2d2b461c1ed8e9cad270e445235691aa2e596ca8082fb2ac6073c05b8d92ad1f57d41f4568d8dea4f2643593c910e9292e9ab8a4aa0271d3c80987371631404e9d68a4684af0b9c8098256ad171fb43d9568989c215f28dbd1411082) (ReplayFast.packedGroup 6 0x34142638d0e9e67004c00580a29dbb39dc74482731d010cae1958e531dba0c8c762432b865639841908e7286570cac18f8f328f77004c005809e8beb17d4195802f04711d9e056906101ce1d9c3dd571b8bda08e2b6ad4511cc611a29ddc377277559662fd8642ac37152c8208025011611a2a0ad21722ba59629d2c0f52e0d4ad602b9414a4eb071c0fc462585f644ac1b38625203d48f695a93b6959f164482d8d9502660ffc56781d2a36b05ec10180f103f1409e04c854b0b36103ca0e961b08d2053c06390409aff0cd47b84b638bf21b7a483c015003603fa46dc12b03a121ce46d820f0132152c48396bd1f7e06ac0bb80cb10e60582483c9071afe409c0bd81772a311e6e2c085830b0e2d8a366c6cd0f35409e1079160920f236c10780cf0b9e003c81380990a963efc292846891b7083c04c923d236a0374b8d8fbf03565b540b2813302ae4e94483927511b54e962f0822b044e173c11682d90d021b7c9d2571b841e48f47f7896aae33089c11482a2a47b31641078099247a54640bd9160ae2f0b643968f9b0e160b0aa21c537288549d60dc9275260d5c561058fd4a8e35b4c08ad47102295c4e849905aae232fcc16d8c4ca01317ac225807f10021022157c2af20120962b87cfb3243d02ee0d981af00ae00dc05d5641844e5904128570d80725c2e2fe8250ae13177c008831302c2149c1b3570782f243640fc8121038e45720f4c1c502e60f140f45705866e5742b81c0bd05855c068c8905aadff20943c881d2adfb015c05096fb801603fab7cc075099a386a0c7c53d0a12063c22a50b38a8a42cab7bc54328310ae61e796f505f60eb41b183390676098412f91910db61b4c15c85e2adeb0f3c58256f3989a31049ab8b86ade3197c1604d6d9e663b7418c8f409ad735ac6b6857c9dd30bc41b88ee8addf3cf41a38f30addb306cb75d0cf28415ba637e83c32dcf5aac1f556e58d865732b71c53f07221bd2b70c5930f1242d490f83bb21e15b7e3c3887d243e48941ddc133077550b62a2859b285a44227d8cfb124495b7632b865307655b6e25a84b9087203eab6cceb91d9e09fc75853358c4e4cd2b6bc65f05795b560bc82051f7d5b4e2c184cf0b615b462c19304a2c7458ca1056cf8256056ab66c20702f2499c771475587c203ca282c41309421a8c01a846a894f14142538754ad97448cb64c8370f12161cb63c1bf03b1539e07a94e7041615942b484b72d6314940fc514b906a4334a10883902d60f0417c44ad83ce0794284855b0aba12b48a587349dc705e410381fe8f3706fc77143bf877e05cc0dc879a9893312439b96b11fde312ab62cc490b2a166462596b1ad625b0e39e8c44ad63313c361853101ca53ec5c38c43218a5ac4620434f869e071c6ed56c187720ef47c18c42a69b463c2d384db0afa02fc9a683b2a72f14dc9cb56bf827a43dab5ec20f2a015aee0b3936aad734ba4875d0eb02955ade2c38868a6a34d4419e56b58e72313ab59c6c321315ac6aab9157296156d61b185d30dd256d291cc3c322f914062649239106a1402a73c20b29cd49ce0e69272a2d714b48b552f58dd24bd268bc5371a2d4ede29793b681871984061539b86fe4e6a582c22716091e2e2c6878aa8bf136ca2f54418042510297dc53b25f54af629f92bca3b316148ec4f9786fe3e5aa11c17f2845474629991d0903300b440c564b88f6198aaadc5852ab64cba96dc0dd084e4b6c25e558fa19a554a3ccc4790e1a53bc33f964b184e1cb4302874e8a03038c26496ad0b66154c2a7850103ca1e64ac75527817a549ab57c13310e152462689490ad5b13242d89239106915ae2b58528ad5743843f746e58c0e1b92b54c6fd06de42f23e8c5850a5a1f42b53c5fd2d47010c129569da7a6572439655a1a7a2568412955ab861256aab44c6fd0e395a16880932e86f701c41bd56818a72059c1e587411866154c7c751178a72445a1bdc37b0335592e38886972c0548e640a8feb01c6079c0f285092471580e2d284792c961b9aa92d60315360dd455253c98a6e4f2254fcc3302ce14dca928a9eacf7545435256718c3e1bb2b12c63b2c49593611e8338a5db4bb415556358b0a45d2b12c6350bc55846b118c80a6a713749a9558383460aa29a8d351067155beaea8834aa8328eca09c4c91a014ee67b28f0d05923ca251fc4d1098a28fa994c17d1a954c5e2e685df0dc54bae0449626a5a3161484152b389be1b8a939c3072a25497e1169540a45b022c7e052138d161cb28e2c6cb263946a60b38b8ca33f161499791859f621c728b5c58109cd457e16f82e117c144d603581b0a23f0e2c7ecc6c524593ede37b83fb0dcd39e632084669a2711e425c46f789b6169423c949b0ded33be2d2918499cf132407188151fd615742ac92ea9967106c27c4c278b4a11e4a4d8f990cf619c41cc4c0bab9620e25aad41d21a626c609992b290a318cc20487fd10a1264623d82be91cf11e4989474f8b4a526c1cc432f8992160c2d688351fd6205419746f7a932584222bc4792936169421892a9073219ec2088f988733178c7e59134865f11d407192ea83c310dc25d41a787260dfc60540f38e9e0784ab784572346167c65980f319de069c6638097234630a41c48631136226cc03580cf018e04645aa8c4522ba08c41978d130a8a053c88484f90d72))))) (q (q (q (ReplayFast.packedGroup 6 0x2576104817921b2458439a97d712ba0f4cb8380f122c25f5c4ae8fb9023206ac099803d004a053497084c518e6326cbdd8c62a5c331dc65397bb18cd25764ab84c512b91cd60bc820907a20ee4a7380f503f206dc2bc81c7096e12e428883fb0d1e06bc6ed8133129225ac46b87070b0e1cd4970888cafb318c48f157d792b213144af57d5807202929bac2a326ea0aaabe9d12314f55f460df870721595f3ea8b8024af9b0f1c3edc7db23b957ce3f983792be55f2e237846b08264102b62c13b0b1a5b12be4c13b2f8d09d613a8f188e131b4438457c7870a472abe2c39122cd5f0e09991a8a1db15e425047db8fb643b2922c16b251a491494450ed82d60bc487657c18dd25efe1848366a70b4e14b694fb3ada63ecc0e957bd82ae13f2bddc6cb06ea4ef2b4dc1672d355ee60b9934706a95ede0dc9088af6b0e148ad57b3877a458abd8c391232d4a1636386bd2509155e2ab850aaf5f51149e856bf8b5224c299ac229044e0a92812c3912d7d3c3e8129334889f14bc20084bf0852113a761cec304e63c3a83fc1b9260e41fc0f153f789c24fdabd6c0cd2e3d4e167d994ba836b06d41db4ee581665b6a75fc59f270935fe3578d7e9d673acc78b8eef04e63b32759cee51d7e09ec7594ee584ea0a1c7724df59c0e37f41398df49bcf379ca5e8e7e8627174c375831306cd4b1601b92c4af5702cc7b652f7841e4bdabd4c09704355e9e778828b1dbd5e963c494ba883f011420f56bf837214ccb5f57a3a98e0482bd0c53926b55e7e29c837b82d60dea37bc59b0ded3f1e13494c704ce17540048fc6af3b007c01181d126a55e6e10690c4a1f7164487d519b8372059c8cd5799837243dabcbd6db02015e563ad8078af2712dc34d505580824152bc8c5fb25ad37ae0c88dea80fb0644014807caf1f1514881578d9d0a0b2474454a3a946211212ec04d0c260a1412e578b81425e2600980d2a9af0494a6b42cb85963a92bc3c5d90d195e1616280d6abe757cc17c5783842203ca364c6c903a557ce0b595f2af03080c86c91b52eff596c0125093847a0bec1d8833b0df6424abbecff709f95dee10590c4aef3055c82d539b82d64e6abbbc3c32ba901be446928e800f01bc0035447808e511abbad26b0a51153e29b84c50a9e270c40a8817106a22442d685510e615dce26496ec8a9f14dc2ac854f27815dc61708be2a55f14c4918c6c324611c2638492aea67f4cfca2c53df8b264f7a08ac58705be0452274c13d09d15dbe1e191baaadf55bc89155f98d864ff238cc78d0f222044443871d0e321564afc576d84120fcabb5d4bb0aba587aabfc5932afd4a7e1d4929ead4b1634b5257698722418c5c65261903e1574930576790da1e24bb2c13b03a55d8e01a80a12ec3004c06a519d8b1a4672943c4c7250d4a4626384290f0a064a7d7c5911f5d063e948813303260654377818eaebf16742be51d9837247628bcd17910c15d760e58179040607eabadc17904063dfa499c1b912655d668e49082a4e314ec3619270aeaf024c0d8575589a24f0208ac1150b6143ee0dc84c321f557ee88a95faaea7438440d57518c0e0eb4199900a9dc705e477157058c0e5c12ba7c22d04520d8aba6c59b081e1282a7cc58b29f15b9e37e96e69f7f02747df574b871a48f609e8077247947968f285aeae935bd48d856c58d960e2c92b56c3879e0fca7f9cff30cae036c16056c18d8a4af2b1fc13320b555861bc90bc989b022407f4c49989a31229ecc22d04560eda9c0c4df06254d360bc81f8989331245d851f1817e03fa626c6c50d962f72624c6c31759283eb04963f195d0e5e63f8b97078a31c21a6c397069a31ba4d6c177135924c66268c49126229ec1038213170e2bfc62281b90e6e313c2c98933ac1e4e044464931989a2bfc49892a3126524c661f8c4927b22e1c1068c4512623104b9789338e6e313a498d3d9170e31241068c4507222bfc8b38c430396082c50785b7126624c411b83d5189e465c37e859318964d348f8912b04c23f2c36d94f701ad47c65f0915f00e20fbc3f887f3216a44548f89712a7b342ecb614c4998924f6453d911b0e7a14542a08737188a312c62780e507222e1c97e96c12ac14f662a485bb0a92446cb6253d78a920844a804eb79d6e4f649eb8ef89d6f3aec76d82c91d6d5d1e07a948ea4371b0c912921b13055d168948cb0ae8707240fc5741acd6554a18ac00d06295cfe1e883d306295cf6b9e8e6486430c8418e83271d890c8676483211e555cf69138f40ae7704b47b883cf06255ce601290392ae546f62c691bca5db024c0a9824325d9354638381c507923542b9bc707078e42b617890ad23b93e2e3808f8aae6b14dc8bf57338d72218219fd22502660bbc35c833eae5f1bf4b955281a502178a771c2070a925cbc771573180ce09aab97c0bb03f51f8638087e0a1cb14dc872572d82f6022c7df419782d60dfc0cb572b86ee42f2b94c391217d5c9e33d85e288a714d42148452ae4b4174b4156d18b2a4174adb54578192034401251878982515cb6888349d3b3a7481ad1871d29212e81a884aab0b561427f9107093a150c96b57238c3a407aa75c4dd09be15c42b994eaae43393c75483291d295c7e2fd842285671924159571d89161124204565988c65962828d0510471288e08684a51445499e93383dc9a0b) (ReplayFast.packedGroup 6 0x2446496896e902324b44b78811114e270446c91db0e72244448b97d1241e24524e0c9c10332229a4e0d707114d2046008801f102124b639e88a691a3232c36188ce914f229c4aa88d112bd249636191fa91a32494468892d0a8622ec4e09141106e1e248fa896693830044011801f003243c446f492da3c222c41c8853707f20fec1de92212649234649688d0936f0fe400883fb0032151c73c97bc925b24b4be288cc925b1cdcbe295da91a30fe400883fb003223e445885471cf20e44234809f210e2344b8a8597138223ba492cc5926c6249447c8737126a23f44db88ee924b349c62c9363284222343c481bf22ce0e3c49694bb126a24929b1d1e12ee622624e2c47513894586101817922c10d961b292fca1e316048724923a6c647d2479c593243e1e4444390f0914f25544af8923114e23cc46c49c1936e1cdc47e49b7a842223485a83f90022008c00f801929f6163c84181c311bd23ce0088023003e006493c873711e626dcaed91a3277a271c4e0979d877a53e2aedc8cf0b26576a4dbc5df072a176c39b87130b460fe40c589b70b2e3644bce86a304165f6e74f8ea3088e3a82479d7c50e6e164438381bf2bb64ef423a9421111a23cc4b355db87f2233c1de8957213e070c46552cb88023eba93cc011003e24d406a516388ea12fc2c892cb297526debe288c8926b0fe400883fd003e49e2453c92312aa0fe41fe88ed037e5f6c45383bd2842458c44682df0f1224d4a5d95db136d5f6e1de97db04225f1446357db8e6e3fbc4de89571375248e4ac895512be25bc29a97db2dd655e2459c92311655f6e4af896f098a5f6c4ad85db0bbe17542e6816318755f6ea1e88370f124e4c46c57d18b363612bdec09f08d15eee341974caeab082c39b8fef136a465c4d75753827a486ab86c20b1fdd47ee38d90b523f549e62cb9279094139e61fc83fb0a8e39e293cc68301a5248e0398071124535b62969278921313144534321864235b2280c989113e14044845707803e0064102817901fe07fa408c48501a91e363c688111f5d5bee38694a2ac93218429f887eabf3086407255db8b2e1a0c25055cba5fa1b0c43690b52c91565e2a284f8a947169c0e59352a81f14dcafc53bd8b2a3612986c5452f794b36150970c85970b2c73b52a798b226e28f9c5730ada14a27fac53523e519ae32385f30cd63fd4a55523183b2044c8d5c1b7259916ae2c385aaa33714fc1c5919aa1f343e40e951a78b3a440a339c67d0ce545be891813b2619455e0fa95daa15b055ca0e4fbf8a6e14c465641998e7a06626c0cb111626100458b4c9b80125bea5f5c811092121ee09e887a8e6b0dfc918437186e229b40398bea86e301c403a8a8a83330fc41e883b90332322439c9735191506661b8817907a60ee40cc8c7b16321c1c0df8735195a42b46058c6a8e6b1cd44abd2690d864a9a0ccc17903320f4c1dc87390e0e3a5464d8fbf12ae27a458d8b110a6e1614baa4c9b92ae2c2c1be8ae89817055c8b748458e0e21124abc587108b1cc4867945886e30f4c39c83708fb70ee4b9a437186e231ec549837f1d290dc61dc83712e6a2a521b8c53907720dc48bf8c0a86e35cd463e432d82d6565a0ccc3710e7a0f446448707065a0f4c63d816b12d225b43ed83b90a7e0dfc39891e3275e22344478c6b0fbe42d441991150fae3df41aa8b190d821aec3098593037e1c741cd864920321ecc42295cb03311f6e1b8873d0e690cb619683710e7a2a4a1b8c95706e20cb41e883b90fb62a1c54197d1065a291c3edc95706e20f4464d8b0907a20dc44ab8c9b07721f6c5864c9ba24620e43d091152f42317a4abc32d07a20ee44ab858519362a1c934888d0f121f7c6c086b9148e06fc761cf8b05de25726c0d269111a42d49128a469937255c1b883b906fe05ac2c2853724d21bf444791e3278220cc88a87d72ad61bd41aa81330d82184c0cc844d050a528a4abc3710e720cb41dc8a9512ae2c6a605c7a1163525768d3833c92af05ac1bf91231816446248cd1c123550dc619683d3150a0f44637870707721cc4449910122462c2a196c3d107a60ee41b88c9b065a24644ab8c6f128a1c1c298834f0a92360463d4957865a0dc41e883b912ae1604296940f27821bf439c8c8a92af05e4104916107a21cf46448c9d06e21cf410491dd111e20cc74b8bf312ba4be248cc32d02f208248b0837107a20f4c1dc89411292255c46b87070a5e16348ee93c1111e25ac41985491d2e4bdc48c4c9b86e20f441e98c9b18de317c29886cb06ea2c340a291ff277a322c39d8c8899370dc41e983b9193631743838b0b2ea6441264dcc9b1d863ba639e8c6a9d870dc464d8b090b1a21a264dc3710a6247748ab91c486e35c1c104817921b20f441dc832d193614d41b88c870e0e4f042c38b1686e308240bc90d907a20f4c1dc85a709b652342a292f7035e06ccadc8157029e0c3404196412f763ee44a08949123224e477482f106e23b0abddc945129a2364be8893c993745844ab89591f72326ab83c20902f2436439e896b12de4b867dc8cac995314ec8ff495d877204ccb3387358e7232c2110c2210c2a4062196c1790412458486c83d107a61cd439e895d18f625ac4b78c89193a32a4b838fb9097e03c408c8cad194606ac29780cd02662c64012858d029a31ac1ba86cb0659)) (q (ReplayFast.packedGroup 6 0x23244b34747914e274a2d9c747132a16cc8bb474ba78626343a588111392273c4c2858722dd20464ca90a313111d2e46688cb1a0622fa3a3d36313911d1609a87448b670dfc4cd450185be5ba2196c32d0e722552196c73723c21c340e1895f07fa13744b78537065a12341e193ad0a0206dc2a9855d037215f4b5693c1116222642cf92a68a03257c0e1896f078614dc796889d23c2257c0e1896f065a4eb49ab83c30a6e3cb40b1850105f60f840ef80f30432240462c92a70b6620dc3c48fbb12b61d1c3a594bb11e91d2e9db91472c651d1ea5d88ec8a03238445088c1254e240460c8998865b25bc19693ad0786077c332867f0e8e23740dc85008e8f0e14b4745018a02237445f898118b2458c4bf432d87864f2429b870d0022008c00f8019065a167449e83851d96460c46f432d8e5a1ae437a838512790c469ab8944838720440e1831113461cdc0e18811065a0c444d188e3118626943a389a12f621cf44cf47479022070c19683111346238c461853f07f2365435c887f10220c440e189a3065a230c482839106fe267c4c7820d1381070e3a38905003e00640e190c5118e463a39ac6c327c9070e44d8905065a070c39e88c5132623ac1bf97548387257c482832d0e6a145440881c32236004400f80d4838705940e589bf041607cc47781c3119e23041bc9110838724241c8853f07f20044011801f0032265c3a597b110fe070c4cc4997ad520f04a5882f9111d24260088019115e26741e089b7014234b44de48ef841a072c4df83f9118a26d44c988eb06fe45244d789e713623652463c20b01fd1cd648281cb137e0cb42d395e30a56151c2a0889b118e449c7c188c5136a264c4d783b90e69231e105820d114a23144da8993135e26a4475807302d647f244dc32d07c224140e589bf17190cb648285a702f20cb43a385492406578a3a3c31112dd0cb648283111022268c40881790b4e1524a8d82070bbe17543768737134a4ef44d085bb21ce0ee4a7c4311920a23bc408831125aa2532188c811129a0c4429b895f003e00641e889ab04120cb43a385b3106a20e488a80ff231e4a6c4638165085214dc41384d712cd1d1e2648908865b26ac104801f003239e44be89ab04120f440e583110b4e0fe400f801901fe4a6c28a93fd0e8e226c88184f90d720cb445d489b80220064050859b1372386c00c85d504de00440508eb326ea226a3a3c9270ace45b43a3833309f9249e881833709f12476198833309fd22a60ad84fe86234784188889787a25db2188c91d23c20f440e585df0046007c00c8897115226343868310915325f42a193fc912f225c48e86b923c214dc4af83f90022008c00f80191f62249c2a190d309fa440c099857f115216b441c8833222a37444dd89970e95374629b8197114122a626484c11151249e48e895f124e13242608a251152058c36188ae924f24740088023003e006449388df0d861ce447e4927a3c23ec444b891d224620e488a8927144a4b7c4504927a24620e488a88330b0e3ec4008801f0e7223244cc9065251a4a24493862b00d62e3c06948c98d864b7c4ce4897923a225c46488cb0d863742464c6b907f2150c86984fd1162349c464491da3c247144be854327fa22ec1e883f30a86169c008801f04123ec47be832d283a0352196c133066e578c0b2891d065a238248ec5372246423488c8839072620cc88a891d032a1bc4035912e9efb150c29b83f90022008c00f801921a613f488181330afe16bc41c88331efa1d2c45089979f66265a9fec3f90022008c0ad95e709f947168f0895f1176471410493fd1f624d8a9fec537132a3de441c8fb110663df447051c58a6e43149b18581132a4714470889906fe132499653639332423447a51c5a24e14541e8940907f20fec08c84689ba31ce446749ab87a20fca4cac13d27f923be48291e10b5223bc39f897d8b3a5bea477c8ef29461becb7d89772d66259a477d63912aa0ff426e8fed11de256c29b895f0022008c00f80192af220d440a897d128a463c06e8dd1132a26ac46f4995846e265445d89672d8a24f24cac54b12b125f64af85372af221043fc886e91df4d8c4af85370b52169c0088023003e00642d0897d132a23bc46f9579107220cc4d595e311c205e48e2914b116126ae11b957d11b926564b39141106e3eec8828839222a265411b893c932b169caf1816502f2265445d497d8a6e169c4d588eb135e55e441b88391f764454882897d046e578c0b28179132a23129b1c5a907fa1374803cfed0e7d2e362ed85df0baa173461d895511765cbc4a249bb9efa401c0cb4995827a4b7c5c68992918f26ec476899525be231a459c2fb26a121fe43f886086cb1b0c1b28860913722cc44d49bf8b460ff426e8599137d488645d8c5912b137ce14a828f1be50c461d88e79062147d60999134a3c320444a650f1827a4eea843c4e51ce13ec600f80191cf303fc8c74d2782663eca4e0c3d307e524b609986b911e524462ed85df0baa173461d48a78d862722408c92d12de204445388d90e725b2c467814b122220da48bc7892d8d24463c4939290232364488881123b62412408c8a7102224441078c590bb6177c2ea85cd122e0f4c87387391b0a5f5c4ac8967187650f43618fb0922f257c4088c591222161c4ac84c50a6e251438383c72781) (q (ReplayFast.packedGroup 6 0x2e623d5c0790f5635227b7c5ed05223dba804c59b19dd3ede164810905664e541734fb18db6441a7d4c52b1f424f0a7bec5770ace525a7a0c38b1cc937266e48f309e5b06fc2c991c92449212e309884a9e570c9cae183209e371504a144ef199364c7a773c00925853ad63c794ba9d6709841b54eaf828a04ec55e4e7980164a6270ad54b2b7d3806787836c9beb46d49194dd18c4e0db26c8c5370d8a598c98e42f186e60bc209fc13f16a517ee2fd85f9220535c641b91409adb0e2ca1d4d5d8b0e518a69dc00d014534b61c88aa29a2b14dc86a4d098d8a45cc44188332579339e2a08fa099671b141c28f4098b315147d04c3b82f2081c0fd41d78b261bec2b38789216a075c8f7871a98470b845fa4c1b85b23adc6274c198c0617fc1934b8d84820b6434480d496c713849c049f588f24aea178c2f11e5508ee2f994a704751d3626f84db13e9013e027874c93eb1c9c36e49cf84fe27d24e6c00b05852726152827517c1271e1ab924a938b0a6ca5f49bf84f60d1c12cc61504b126f608e958a9373145c286846e936f136c270938e84f317b413c86130c6526d621f80a69367012c084807a9363136c27080371361137601a84dd09c202cc9bb49b1834605724d1c4db09c259e24d0cd4d032234a2269c50d2b11102620483af09a5267630a8c2b12ef5a2c34a496fa00a5c14881496784920cea4adc38f06f22dda4aac54b013a42da258c5a50a2e12c42be494d817a03ea4a2c83323d50c9eb9e8f1b1ca60c9c739493d9a0e100468a4905802a006c07d43a7874e34ea46cc6e920852276096815c8bbf007c00c80fb096d176e46c897712aa0ff407e83fb096e25644b785db0bbe17542e689a31876058c4ad84cf0996227491080f5275a241246cc95912de25dc4aa80fd07f60ff425a868f096e03742ed85df0baa17344ce8c3b02c6256c2c185370b5a20d486692390e6650843978905078225342ae80f5128a25f411b889d11b2259c49e814526f526764ac896f01fa0fec1fe84b50d1e26724bbc0fd07f60ff425a868f12b225bc4bb89a0933b161429b93c5254125de07e83fd07f612dc4bb80f5120a03744ac896f0bb6177c2ea85cd134630ec0b1895b0996267491049a392b225bc07e83fd07f612d434785372542224c880913f11b125de07e83fb07fa12d4347895912de227429b89a3099e256c0b18977265e26be86792a0934725644b780fd07f60ff425a868f1343306c39c883512ee433495049598e6e03f41fd83fd096a1a3c2e689770dfa4a84446888f1f7642d441989a112ce1b0c2c587170cca364429886f112b618ac4cf935512b1268607e83fb07fa12d434789772542223c88a883307f236544f393bd0e7a1ae409988bb2ed225524cfc6c32c65267629c816724ee23621cbcbb3072d266e01690088f33167c3cc49998a6e4c9246fc58b11bd26562968994832f14fc0cb49978b265a222c4c0bd22ad113e2c4844e89d314cc27449938a825b424c7c5f12e3926361ba93969313160c6b6440d8bee1032159c2c90565261619194d693030464aef497f8a665a924afc6ab16c5232638788c881cb1c54072491185ae51ca484d01f0ba2415a040c509010123d60b5956a91df5d3c808479982c61e62476c59b1f6d23ae2988d0891bf14c49f448d18b365682467c53b184523360b995ce9197026c7d448c98dd24c22463d65d1ab923162ca95fe8cf3167433c440d80661032461d37125d123062679470917f163c3c490b52976074c2ae81332e2522c60bc948d242d22be01a931e914f1c3c97a48a187ae06641ef489f8be63dba444c27d04f637d2141c59b19650a06140828311120a541498e0085070a046fe8edf052e3bc2140c281050609f413f8e1485070a0470382851e310a0613d82830502383213ac89f04ea5b6413d82831d81227e44f97a7050e0a3c773489f9d623abc14a8eb484eb09cc13c82748fab4d0c3ea489b8a9602540d647d583fa072415d4747830a57622d9cbd10d862f32196c52d21610c460b0802502f63ee20e1c58d0286075207ec5cd0baa177c2ed832d1876070c46c80fd062247644aa432f85b61f52188c32d0bb6177c2ea85cd18760c4407e89548623070c19688d906220cbc4e690dd07222342197c1c311b20cb407e8311065e0fe46ca86b921b90cbe0ef95f913650c460e1832d11b203f41fc83111366274c1e190dd232a1ae43a3930d13110c460e180fd2f0649e207ec1c311b20cb44af873d0b660c4419780fc8e9705f42a292f6865f176c2ef85d50b9a30ec0dc820f065e464c49e432fabce274c4c485930dfa4e8c36289c9210635c4be8887d138a1d8207ec32d062216cc39e88d90386077c4af801f003203f419789d3115a2624071874a865f0cbc4579193113d0cbe0dc9141106a14dc1978ce7127a340c8c689c72fa2273a188c311065a070c46c81b922522442188d1e1065a16cc44c873d13360c440e148998bb6177c00f85d50b9a0f3c895938305f636141d686dd1bb2204617d8a17057d1d2e18b86c52bce39222d9c1c323c20cb446c873d037216cc18889d32252266a2d9c8bb0b661d2c488919b12791d2e1fc90cb270613e4099896f0a7e3ab22d9c8110e9616cc45d474b8022008c0ae85df11661d2a2d9d3c30b652046008802302ba177c4c688d10e8e22cc8a08839222a) (ReplayFast.packedGroup 6 0x463c135816117f629cc5788c291aba30523fbc26d02c230245fd8a7315e230a41b793f8871b463c7fc8dc282c309d414080392b3502160fe808f010a058410480f50d2a539c1c086a11a2612e422f84bb0aca144421c843729a650a40af832719820e34115951926910e3675b82d918aa2f8453e8b0118a25d2c6294381807e5c2a0b0c1fd023e5c6407a80850c7a1a540b0829d199618fa0b0c0f502c20b1475b934920e612e20b0c08501ea1a5431581fd0412023ca73816101961a849bf4161988a30fc1c08a81160e0584be4438194f60e0c4cc8161878205848c78c40810b07f410480f50d2a0e043528699071a021436fc11f05550e360fe811f01ea1a540fe820907020aaca738227071a1cfa042c0f5044e0214303918f03963f2c73495dd238916ae116822706550e36042803f1f3600942b29406810b03d4113803f284a02141eb438183fa082404780f50d2a539c46a86a50d2e261c113901b019e262c7ca811f019657aca8c8ccb08d650940ad940727ca0ee42b283572b4e0e34788831d0b561b7c3fb83830702290a3fbcdc91c223cec71b82971f6d1b7e1c286df1cc90e365fc8cc10fee0e345414cc196422a6c6608cc7197e59dc662498b83fa23543528697130e089c07a8695231e4f9408f8cca930f03d434a82d91a5e047c115918f27ca332a46ac11f278a1a9434c907304d651b413b8eb717c104fe757813f149d1b7e8b3922c83fb03d4666808f01ea1a54a73939711aa14940c284b70aca15dc2bc81fd29de0ee41eb873902b6173c2f086df044e08b47d4832b130e45fc4c548d581ea1a549cb93a7011e07e42bc910b044e08a46d18017014a0482047c0f50d2a539c10181792eb64e9c0fc81ff0af212dc0479397033215e425b808f0a22501c7ca92672a02590446a93cd0e7d235639f869f1d6e049c46a408f811e523497f9150999b00d40904a718d2a505c090436f999a0e0c1b78a70999b30241b98a72999703d40659519284657c23fbc7f719ae33346698b2b247a2a823fbc3e90fee44043cd90d70b62332c2658cd0a7cb533481d84baa78b501c23c938098072fdc5378bfb15d6300c9d6d14b228116ae64a8c7f15122c3c6468c8f099616aa5fccbf914de2bacb658c02a3cb14e48f253a781ea12e425d85792d614e5e07a80252846538ca03535381fa16949a953958ad20ed25ffc4db28325a525fecc0317fa132c5ff5371a6e23b5a376c6ab0dd94e3e10792f8a703002400980d8a6ef013430993faa577144428986288fdb0ed42bc92bb20711da638683b48d2b0ff495d45bf8eca1da43d187ed047216f62de85bf0d294dc678382c71e414d8e73b93559d0a0b1c744533187f60ff425a80fca0630c04818532787f60ff497a80fca64b56a45de83c717894c5e32e869aa6131c34b6b5249816e492297ac4b525d34a549a484b6a5874e9c12752bd9d923bfc1638f12a5770fec25b80fca54f4344ac25299803a539294bd56d173d49e63038251053a089c98b94051fd23f8c46c83689e233c4c72f831b1e21499600d800d01b1492e13a94b4a49300d406c524389b65d7a0b0cc43187e2bfc53d8d5d12610086007802102c148ce00a800902c10b2e05b82caa45b051409d8ab29e035d3cba380fd242d3bf6ba789409df7151472b4e5d81ea12e268dcd1b18d1396623c949a9caf16748df97af234d0ca62ce84fe864705f40d8851306cd0c7618e8e591e020c8c77d431d863a397418d8efc863b0ca418e8e56a4435ebc8815213953e2922906c12f03a1413e006812f209d47f6313861b04e947be00d800d01a547ae0b3949ca3c3002ca3051c9834600dc0ad42c1a4860b0275ec28d1d794716303863ea23b146c28c8366a1f30a7486f50b98072092a7d6c38b027614fc87c4ecf8b8e4a5a6bfc07114a130e67678d7f18725c840068e689e33006ca414d7f9d9e5cec6bf85cb2ba24472767ce951d260c6418e831b1d5239dcb828e4e98735c84ab88c389d8303dc7d64c399d2a39dc1928e4e980f1c34495c59f242524a62c3932703b1230e29b931c8e8f172c1284313a80206140ff87470626407a3d7cbe5078e2f9a327c59d1f351846107808f035517be0bd922c85eb0bd414682931d810bd678c82891d9d07a62f787ae815f0dd48ff405196e62f9c5f2871503be42e457d8c070b2624a449583c500a230e40f4908114ee055c05741e9878a04cc057c8c30d724ba43ca87df2ad23e2a028c593078a0714380817309ae14c4361921b244a47ec3f08143026e21f444282f51fd61f749988827104607a41cd864f015e014430884e70bd620aa85cd6b917c9301e6038c0517ee2dd45fc81c52251301e8e290b9180e2de457785930d8a1bf4b2750b9a1722bb45bb859322ea563c43e50b9a17244ec56951c5983e2e143ec8c12a3070f3c8bbc20f07e545cea3481aaa28f161c0ec9655022a06dc8a351638aba4dca6b8d0431ae1455e35c81332085451e06e924892ab19044aa5111906e5b4a86ad109190530062c98c00a19f162c37e83910d86483497e48f5a22a23d409981969017202c0ec489d82be227419d50b1857e4d2415e81cf0af9428e1c78aeca0cb3dcc8365057a3225072821c59324c93f9e19995709c5702f407f4ddd9c5604340878ddc9c5737940858e2a9a87350c7f38a729a873f9c6a150118786)))) (q (q (ReplayFast.packedGroup 6 0x54bc16f87f10fe622f43c490b5106644540ec81d32d1254840dd81bd0272199c307800680d3080ca80851125f2025c0be90d92cb6053490b9563004a0d5c07880689cfb42ec5ce4e7392f203cc5ce4dc3aef632b266bd7c5190d306604285289813077c10a80e4959b25e46494a6f88fe198a4bccb17159a25e460c8a6e97b70a5c8e94acd94de25e466b8ca1159a30240dc918317b53476374836699b708f4669d44d05b13346059812094df321c5668a6f19a1332e0a9861094df25e45e18a6e97b74e145124bc3840a2702566c73d195929be39c8c870e7a2f0c5378acc9787334c68e4acd99ae3284665859117b60f24aa9909d111a1ae466d87890fbe3b0a4bcc73d12f12ace219869a94fb0024bb04a6f837206fc5e1497992f22c5a4c3c21707e525e639c8a91130e25e45378cac930f2a446568979130e370c5598c7892f32a4466b8dc3130e25e453e90c5041228946508c6902763eca53eccd71b86261c5668979a18a08240c2918f07a24d9417d8625047a25e419c4987952229f44c38cac94fb32b453e8b9d1b860f3c17d8e672312335c6508cad0a7206e40b3927701ba1a5425b8ca7098239cc5f895b5072622cc09991189ce70becb7a833902663ed2733c5770af20ec271dd0b50f125daa6e1cdc30e7232ba6e4c2091381370e58b8c87195a335c6508a910b1e448c6ddc917106d368e79e82cd1d91335e39e8da28fab1f54bc6491b87a65d3c48d4b6d83320fca566cb6d159a057c3708cdb19ae04ec7394da3890a32b4679c98b162d315e16f81469317262c62b858721ca324a669d1db17b9315e4c58739228220dc3c48c5699a35adc63c4ccba3b62e72554c6471551315e9c98cae9317262c58b4c5584064312414c6930d221b0435d88289317262c6434c5182f241e4bbf498b931632846288c5718a9331e338972698ab331c0be85871996324c62a82fb173a32bc0e590c5231e0f549119141040644ac8c486eb106a20dc4208a25203e43343c490b50ff2424c9508c4b0d1e451c26486e7194d33361c283ee9997324c5ce90c5046e14dc8a0820318d220e44208a25070a20cc3fc952f0dea312c35c8c06998f324c6638caf198a5cd2663c59f0cfe3e6c35c8c79198a4f2429b9556977731e4b548cae975b2eec5d696a917b933161e08c7898af31446508c9318ae324c2cf867f1f361ae429b9141106a20e441986f10c565344bbb4cc18cfe167cbd684a098af47646574c5193164b545ce8c51079e05f462b82fb06ce1ba439c96471165315e39c8c55995e1bf48c68c6898a34b546048b9c98334b545ce4c09a6ae31e2344c5e30d1258124c5c98b162d2aa630781e89317321c55485a90e7e2aa4548898b1942302411b867f1926448c41a8837107243343c48c6902760e0c91b883b0c5653443974c09955230245484c1582760e0c7334c0999265dbc5ce4aa99552321a5fec837227d2aa639c8a91131632841e78aa9030a43148c7820917fa0bec9c1936524460eb41b182b70c4a1ba405e8061102203fc36e86050bfe3e625feccaf0b0e31a4b04916e95531ce45488ca1173a448c41a8feb24f6059c8668539195e4a8434780dd1a26329c25484a51b76209a3a2c1390e8929f66348b9d224620dc3c481b910ce32ba4c5caa914fa2a444c58c7917fa2c5a601c0c723992ff66579123106a4334a588c929317321c4c58c7897f31eec3e6498b93162c5a25ec4bd0a4a4a6a4c5ca911566262a5fbc16b06fe54fa559c3d1158a448c41c9115106614e4846837f251a4a2435c862b267a2fc4bcf8297050a28941048fc71cf9262e4c58a909553328439c8a7d15522c5a46ac3c106ee14e446a4aa9955231e418b8ab3275a33ca583c70304fa57dc6a44ab38b3e19fca1c8f9a95532aa45598abd0b3e16a433f8f9b27861ae41bc83c12d1929f653e8b1692df0f0429c83e912de5caa53eca9114df31e48918839222a5e8463449879316261c5dd498bad022e724c3d3b3237525e69b283cf21e60ad47b648d591aa0fb44b7c5512645001e415800702d241d248dc2070a924c5462b80371d8d23568648377210922f695083911dda22523fbd1ed243d06b61b781ac871b0f4c90b435f86be0d84787436fa00a249a189d44525a507f68628312835b51144b795712b4d05862a4820702f206b2047c59719dd021603185170afa12c48f8402781ea023c0fe8085004e411c9df816106de1a7c07a86951a2612e49bf847f019630643468727064d0dbe2d5811f001e512434e8d132bde1a0406c4161810a4efc013808501ea1a540b0818506de0a94151869d282e12ec291950e86df03d401380850d2a08a4a0b951082c3009c07a81e1010a023c34a81610452505c155869d097610e41374161854a0a8c315806b282e25e483588bc804f03d404281fd0412023c34a94e70fee0e3482380270d3a53340b088d506de300a013c0f5208e082434a94e71a26117c25d903b11aa1a8c0b0836f17ee246c5fe8a6f06ee4dfc7668f431c763bbc7a280270bda41421b7c32706de39a4af4438d811e07f404282090719235611388d52b35078634c81e091ab516c01c8cca871b03d48c7818529ce1a8c34f84b9097615942888523087210dc135838d02c250a45fc815f0e7e0c9c340945a8fef023c0fe8085041203d4a7386a30d3e12ec21c84370fee) (q (ReplayFast.packedGroup 6 0x44645634c01952e103437f905b0d72135441989e118022ab465d9119182927861f083dc8dff0f842a093fd0b2a510451c820b0dfe507496986ff283a04cc86981cb286e36bc77546ff84160f842a093fd0b2a510451c86ff07aa27848c746ff8396082c1f0854127fa1654a208a39286e1bfc0998daf1dd64ecc78d4eeba9ea0ec26d7c3b9158f2a5c8e546ff952e50dc20681cb0a821654a2093fd0b46279c82d8283249a106435c932b2b2256f451a926b004a3e8c0318201077236bc26ad6e30dea14ec563440d87c215049fe8595288228e424285a909c61bfc21f941d081e434c7758215020e0ebe9d088c72e0a3b2479c8f3709aa0ebc2064eeb87c215049fe8595288228e437f941d04163bac969c3d50f4e463a775c3e10a824ff42ca944114721bfc775941c94731bdc2bd81cb2876085237fca3928c21bfc775c20b0a82165477583b9276650640ad4eeb952e272a37fd461039628e454b94370b2615042ca944127fa168c26d89e720b60a0c92684190d724cacac895bd146a4b4c93580251f461a6c890806304020ee41f487f10fe642d4419871b0de61bfc79c8eeb1e7e384471b8285133b12944ce546194722a5c88c89ca9c03190c13a4a398b2a1504a2093fd1472082c0e583d5231e1bdc4f0c9e10f4f39e49d987a701fd27862ca85a313ce416c4f084192656564451a4a398b2a1504a2093fd07c2085451c943b0af61bda51cc3e1042a15042ca944127fa168c26d8a391c0250ac78d88a729ee07340c08dd1287b0d7cae088d49ba306d43758dd09c0304cc2a0859528824ff42d184db0d724cacac884f529ea410c067888d216228bc1dc9268945f28bc1d68309198d28e62a0859528824ff42d184db13ce416c673828308324cacac886e90d5e28d44f08fe306be0da251ac1cf08fa0e62517c5950a821284a0c8e67060e056a4f0c5950a82168c26d905b19ce0a0c37486af1fc63802178c9e1146a28bc1788a38a6470f0c1c297c70d0a5edc8d4c1330fe6140c82d88332d213e161bc838518b928ae1bc838514552e96a1e9420925b06eca0e90d3125a04cc35c8ba5264646a2654c385195130063cb8f85174106ee1c886c5037604ec2ae9043180221b4831545b82665804248544d8db653daa24c073098e045aa1ed0cd2dbd0c06180924ca1bb50e43f8507d8b2606e41e190dd0dfa1ae482d813320f949ce0a79272a877136c23c808f280e073460154398b261e2485a92772e25508e33f9409a7fe5d32537c697056e29ba4bdc5a50dd625ea9ffc47d283a103c0a7961aa7f71b64ae341b59f9606d42f153f98b2a416c78d942b02520da29f4c2111fdd4f96512938513154f7e09d838322de472a409c6692cea4f7c2ad8812a77723cc5ca507f82aa0a0a5fed30720fe1e242818bfca767241c7c35323a0861df284ac789216a4254a5d5281ada62c1c7d9883707fe04cc85a973309f92c1eb699385106e156c4068f7491ab3f2c94041d789b6156c23981d70af90dde20b84fc8337448c41c9115106a43348ac853907820ddc0b588d526460d54864956f06a2066c09a8b06804f03bc01353ad877a321a9d3cc8b1aba31b27f2d1bf1fc94e5e20a84fc925b507449690d2a6470ddc9fa52d381fa169c114926b1e1d47d68fa8110a4ef04cc0e952678a2a4a6a930c21102f24364a7380fd22ba00940a98160a47b49d40134d8d8ad215ec6c64fa98d0205e4a8b870d039653bc11e8fa905b241ec10082b5206e06a401a80572bc600927d4c23d1f5148b611e8a170672585c0a98637004a022415552198352189a850d0a10675376617d90f306c6566488e82b70c4e37626eac2b7056a178c01286eb1ba9329e17d90f322da0d8cacc911d056e189c65349678dae259a8f8d7a92c4d47660a982470671473690e8c7aa35f025cb1343e5ae220f928d6d21d150945be1e18b9ea2a30f0463d50858782286a1f5c3c1028e42141f5514b944e0b7c498513f8bb6009280cc6910d264062892c0f52eb544661f083c11b522e4a885d09306d128c61e083bd146143c60bd8083036525be1bb896e8fef22343c487f6a1af276cb978a3093eb165c4fa50bb98ae5afa852c23d142e42868d68338a12714a431397308e3f163438f50858fde15748925075878214cc1bb95fa8eff0f043bf471f8e3e49844bf5051877a322a81dc3bd19113f1e1e08a84830f061c7f190392ca513ae9da84ea82e709841524103a35e05cc08145338a6643c23bfc13d0a661dfa297c52f2cd10cfe3c487df067d3ed627284949f530b641cf90a503a93d162e3863d06b53d0e21484bf24313c460a997569427163450990a109d13aa67278e9f09ca3aa2777c1832a153bb601a8ecd9e660352761c38105b13abeaf582d899af138c66b433fa16a0cfa73ec28d1d75370e0288c3c99e705149ff4cd7828a346a3bfc3770efe4eea653c7092c2e19bc7cd433f9f160cfc90f4a9195222b3473e8a911d5e2b3466b8dc312f232b46799141106a20547618c79218a463c11b80dd18d24dac2849253043a03d46534ec39072445429f935b22953abe5668cd71b8625e439f4dc38e6e16a429f839112c2259465786fd2e5e4a8c43f972918f231a435c83b91b860bec512800718960eb4168833a99af2b3466b8a90917b1a0c35241bb8b263422003c3910a7e21fc36086bb0b26) (ReplayFast.packedGroup 6 0x164ca814007800e3fba206c0b725910d7e645961518d906d61bc8a84800f001c1af93e9145206d434280070eda055c4f383ff06be15042068c7d2c4e01ac3f6838f1026462c6458c9f2f664664ac788650a761424401810d08a1204e60f8c232f651fb68b38c8a881b495464541b5800e1db40ab89e70b2a42cc36986db06be4ef42a081b506f20e3c63e817d2c4e41744b98bf523164bac20684208f4f1bac1d741b5836a1a123b6c35f0d0a4c8c6364719a08211ba342c35f000e081c5d0435f800e081c83e8ba5172a001c9de835f040e164c2ca90b30d72427c1dc91190b2a42cc36986db02ae15042d184db02fa0bec56296272256374482e805b20710d7e83e8007040e4fa44fc907d000e081c1af838517210d7e37e907d000e081c9de854109b60d7c37e90bf0b26168c2d491190dfe240c498817d0d8a47fc841853b10fa220c4438b99219a20cc3fc962f25421bcc666868f0c560b843528b730d0619cc7e288a689ab1abc62c440d85f616542a085a309b640e43b686f72879023e7b992c8800f023c0038a952f8a322a047c08f081a0e4426a80071741023e047820b0d0a1c648c7895906da1b6ca288d948e33513449a836c8d0b001c63e840d0b2a15049cd87f310dd10360038a94836b0f0ca9691cb23520fa2003c08f036a1034003907d082f5f145ca400784160e4429f887f0d72416c0ac81331b2a5f142c985a91296251c50e80071262105c2078c83117e21b444681d30df24a843428718882f287429f85950a8232043c1807317ce064c11e875325ca21dca0d440d836a1bf41788731111a5b8454341b5811e06d4206853f0722164c2ca85410dfa41f4b97887f2e522e4c48189590d720ee46ca88a707fe1e9c5cd8813170e43cc15b82b51022105c5b947a7a0b6056445383b912b2240c2ca85410b46136ca2690d30eda40443c18b72882f1e0c80884150bc615042d184db2c4a10cc233962f082e3f8a3b6c2fb06c6098412f903911a9103604781b5081a14fc1c8887f0d723654105876d28a2463a3b6c53f072221fc35c905b02665cbc2c98c75117e074c436888d0e32548495086858cca18aca68440d8a7e0e4443f86b920b604cc6ca83ff07f21bf4b94972f04165134869836d07c225046399085147201cc9488c7686db072c2ca85410b46136c17d818507aa2b146e881f38e1e4e320dac1b520fa29720dac20b03e60db44ec838f0dfa55840e585950b46136c4ac8a8d116e2a1453688bf05f60f548c7922306c61db444680dd0dd61ba412f9269036a0f8c36d90772e0203dc547436d8dfa42fc1dc85950a823f1c8c790f3017a4b220f9c20b0dfa558449a944d03e649a4a1c888c83e7072c2ca85410b46136c1dc8fc71dfa07cc17d81850da637421afd0dd2a5d07ce0e588b7150a0bec0c2835e811f07cc0478685081a1e9cbe28cf720a20db23d3d167156d1a1634281bb2f8a317a342c2f10b260d6484f96e10d8a2a62178c3bd150d07ce0f9840d05e21a145d084d58a7e06e4ae683c30d7258fc87b42f1811e16542a0820b05e21ae426a905a8d0b07cc54a42f183e60bc21b6c40d06da42fc3f8855d2f490bc62068a950a7e1bd4bb38c6c83e70bc40f986850d8a272c37fc3c317211a1617881f32c920bc40f989cb07862972178c5950a82023c10582f109ab39e4964435f914e37421acc88d24d10bc60e5859520b6339c38786af0d560bc44e583b907610bc69118a96811f0d6404782f1081a0d7c099916723960f0c5e3435f85e210341ac905b283a414435c835e881b0e14696435f86da1fcc41984d485e3023c1ac81f306be04cc4e582f10d8a3732178c2f111e624b483e8a6286bf023c0f9905b283a1ae44e590110a7621fa0f9c385072241f452f408f86b2023c09981f320a20d7c1b6c3e90d0a34b21afc7ef0fe243343c4883b0e610bc6479904310da1df4bb48a9919522ac20f9c54106b2082c047813303e60bc40c2859509b60d7c35c942b1e36071c9d9836d19dd0ebe29186e925550db68c4836725521ba4389435f91e6410c436877d2ed22a1a178c3b913960e14b2141f3811e3b9c73c813304160d642a0859528824ff4a1b8a971e720d7c56382f1077207ca1afc541152e3ce47738e79026616544e583b9146207ce0f98e1120ba027c962926b1102190420790a90f4d07ce08786c8811f16542a0944127fa168c26d89e720b6339c141941d29ea1abc355924d011e06147d181f303de125c2be41f3830a0db40338f0f004a03dc440408fa0b6165467386af0d5653d499586b9283a150414189e704160d6454b8f39011e0bc426a88770ff20fbc086810f1c6e4b1c708408f952e023c79a96491f8d023e79c820b09b60ee40f981f503de0fa47d18e37011e1fc489096e11c22042c86b4359890a16a427183e10dfe08540838359087e507420783af21a50d661f086ff042a10342a093fd0b2a51046008c1506b20d7c2ca85410b46136ca158f1b114e53dc0e681811ba10d7e73c85950a8251049fe932b2b2213d406782bf145d0d667738e79042a15049fe8595288228e42d184db06be04141ac8f1b114e53dc0e688d50dd64fe21acc5950a82168c26d932b2b2253d421e80cf06b20afca0c87ec982b16542a0944127fa168c4f3905b08324cacac88a35019e12748e282bf1835300637f8c010266))) (q (ReplayFast.packedGroup 6 0x1fbc8669269196126ee06e925292eb47d40e949719d120b1416393411ced258e3778f22919b0b7c513487781ae166ca2f480b980e31d23fbd4692a391ece2cd90b28eff08f4152477383460aaa3a9c0dd118119e62a2859d0cf226ea364c6b91256328a363c00718f51af61c283791971192e0038c6a877f0de463d439bac56289a1a7d109200906d633f86a4828f0f8400381b504321b1c0a341b5800e06d435e8a92836b169c0a3839b000e072c0da83d5231e037407a8a930a6e450441a883710722a3c40a8fbb10660d3c541838523fe441437a8a9515221ae438684db0b3a15f4239934913860edc545854328550d3e1f082f1846e1cfa0dacfc7069e57d40da4147828e0bc48a088370f12161c325414785e2001c1cd8a8113be29a416f81b90786051cb2a85512d550bc61cd86c90b0e450487288410ff20efc53f89db05e25952364c00707c208741cd8a8113be0b7cbd98ab5218a5a5c55590bd07d715441f5464b83b206e452e439b8c960e6c35ec58721ca2a1a1cdc64b000e2ad40df96150e0e50841de9167154222341c787890fbe29dc1cd823d055a4e4c9e68ad08c97001c1f0864b04321af4363c0f314b91af61a7914110821fe441c8833106e3eec2c385370c961b1c364870d14ba276435e868107862a0c54e963d05f62a448528a6c8d9329744018a948d8f0d3c8a0883514ba4ab4542464b8396001c1f0834f0a6e450441c88330c960f5435e94e915051af61c291ff22b61bd454a86a995221ae4327c6810c9d192e1a79141107220cc41a90cd0a6e3f1cb9a87330d1e2a1454a868106f21be4299c62b0d490efe1a7914110821fe400383e1043a43140dacfc703690d3e0038a9285f305642cd93aa836b06d41f4425b800e53f2112cd9114c1070e35c933280a7135c1e181b906f23e344669113077e192c354805282e316342c88ca082db0c0c50b41418a6605ac3bd8a1322b20fd411282f882070b7c40540078e6e001a06fc58d14c5001e1a7880307c2037cbc183c3000e2ac454840df81be040c2c6834f1006322c037c91700dd037e1a7880314520d3c1e181b90206163440190bb01be0e3c29886c902820bec5fa90a5142e593440d86b9026657548be878b0d1e0374b228d13194905061a78803028231b206fc34f1006459c645834f100628a41a783c30206163436488030372050463690bb05f625c44ba80df18461dfcb2686b90266495a081c007145e0d3a06fc3c3037254a49ed953107da05b40b886bd0d8e1fbc3f890cd2baa45f43c487310c1e037c0e187051055014e7c689ad0c2a4d1441985310dea1be408186c704fe0fdc02982210f66096a364c34f100631f4845834e88830f042c685312c263f741f686bd0fde1fc48668789101a4324399855d0ab240a47da91c2885b081cb3242f9827a0e442c692572f8a14c41e0907525be05ac17c877b0ea653c4509888f22b221dc864873306aa1be4382860f04fe11021a7c42d0a920d3c0038caf1742163410386c92406425c645813314551b262a48207223605e41f096cd1cc606ca216c6c9000e2a442c68531069e05045d0897112ea2a54a73820b027a0e44be28cab24ae322c8628c7d078241d496f816b05f21dec3a994f1111e456443b8429085a1cc41aa928d0e0a09fc94246c9800e2a442c6834f02821dcc5148c6d152a04f41c897c524ae322c35c86c90eff0b7c611960d2d7d110622092848ee7001c548834f152a1dfc63e434f8ee61fdc10885490282001c2dd856914624f5c1b294e7187603f41dc94f912c60d3c6344365973a0d9454cc38f16e528c62a482110b7615a41f08a3107ae30ec5d994f9173928c651894f90772480488c4a31973a152410885bb0ad246d44b18a3118d11fde0038a912f6253e41788a991f8d1dce5638b81068a05f43b985db0fee53e41dc83bd1dfa3b8c5ca47f78a92001c5ce8c87040e1fdca1047739702480c4fc92030a921bf42c98007173a14c41b286c329f247ec1c7886109d60f8c5b9888502661dcc41196272c46139c0358b99088e045a5c0c6fd000e2e04ab08c792f3a31ba5c0c6fd000e558463c8b9316a753e41dc9200958f1bf42c98007152214c41b286c32f6253e48fd838f10c213ac1dc82f11f8e0f8c536888519ae276452e918f05f61dcc41180dd2312139c088806b08964fbc5454ab79fb63a5a558d02515292a66bbd8a5c94c704f41c8925694bf331c2504a398ce608f415a82d88d930e4409e86c89463545c93041418e6e001c0a08e4d145f200c657414182820e140038f81144a2a4439b8b9d0a9208442dd85692346328461d83b92a0a32ba0a0c737000e0e147c08a912c2a0c5c3708a31040e28bc0a08cfa94630e147c08a91062e31245ee8bad23fe218429d8885110e2f4c3c787f903a6333409982e12c462e02517c007070a3e045489203177528ae896942093974e741d949bb8bc61bac60c40078e6e001a458c203116126b61e597b8931f28acb184959a6624dfa49ac5e7299124ce08d931e925b00ac7b748af823222ba3a6c5ff0e9916261999586823b04742c444e98b1a13a2481c02d131d23ce4bc8b52917f151483f42f982d60be243fc53f2489063e29d818e8047008cb8448138a7e26ea401c59312651fb629089ac8c4b0f3c312406f879201ba3b6c4bf24e11a161bc901288a3) (q (ReplayFast.packedGroup 6 0x4b449b986b9275a1514940815721a90efe8a08835219a1cc41afc55d106e1e242c381d8867f167c33f8ebf11ce4c04396410383ae0de405f800707c2040c1af83b9067d0d7e08180bf2a2e072c0eb8379071e05e4b9a85db06be08dc4a08be52f02286a1afca2918aa31f2081c1cb03ae0de41c780bf228221043ba88370f1205e4083835f07720f8c94d80dd1182096c11b870d020631d41d9859f017a0efc9a484d312e90efe11e8799189a40da1afc1d706f20e3c05f914110821fe441b8789106a43342c385a72e6a1cc4b2a855d06be08dc5f28fa918810d7e2ed8c4f12e62fd43648c7c83af02fc2c390e502f2075c1af8d1507720f042ed8a1d129231bc10190d90fee50521afc1d7228220e441985370dea1ae437c862b017e161c87287cf05c20b7c5f38c43047a571c15581a31d29075e05f800707c2075c68a83b907820cfebae82f11435075e3e79141107220cc29b86f50d7202fc17082df1a2a0f0412d8715046e040c62081151a4e571a08acc7d1016310205fc58721ca02fc1c28c5f017e0e1419f8c5514320cfc05f83d52e9e463c06e8c5503960e148a08835219a05e42d3811507c65dc416f85db03ae1cc461f8c6d0aba1bec9c28db307620ecc6328309056e110433c4115867e02fc1ea974f231e03740e5838f070a45044208775106e1e240bc85a70bb62f8c0eb8c6d118231941af8c3f022a25d4268854b18c50d7e38683d52e9e31548c781cb07620ecc18482b70cf2366c22041d78bb6450441b90b5106a205496896090d72136c2a29281114e3194869859b18c6440c0eb89c30832319c4bd88d4817f161c87280bf18be02fc8a08839106614dc37a86b9106e1e247658f8123fe4eb41af85450b3a0c4e93b9106817f0cfc62a80bf1432450441c88330a6e1bd435c87cf05be30fc1898c07024e31942ce8b07207e3eca189c9371276450441c88330a6e1bd437c8837216a20d48668c6d141e4a844cb86bb0a8a4a0455440bf867e0f5462a918f077e5d3c86281cb228220e441985370dea1ae437c862b0b4e3e048ff85db07ca289451484db0a8a49cc2ce870d220e15f41899583017e35a21f2d14110821fe466685371f020cfc62a83bf107220cc37a86b9218a1be4315800707c20b7c39f83e5189615142ce8e570ee6441a1f2c70d0bb6450441c88330a6e1bd435f91ff1f020f54ba786b9114e31548c781cb0df220d48668da707660adc34084411e7a4f944b08965205257f21dfc3bf17c6213450c43bfa28220e441985370dea1ae442087f91f0247fc66683bf14022894514859d024e218a1dfc84d1846457c3278bf0867f0cfc8a088410ff2161c872886f18dd0cfe7c2914110821fe41df833f10de0fbc16f8a1a877f450442087f92eba0ee41f4433fa28220e441985370dea1ae468a83c1188231747c091ff198a193c63e41278d023e6a081c3c117c9005e0a38179000e005c1628103067e080c86c8c5512d240ec4b58c89284222543fc812718d601a4b8891c717e5049e003896b070a049a19fc10302f2001c1f088cd2f6632248c780dd05e2001c4668a2718d60e147c08ccd195a1fc43fa85450f121dc44ba4103858a05e400383e122a2040c1eb833f040625a4a0081ff01e225ac63d8c8906f244eca108c6b112a31443fc83e4867f040c00388cd2f663222081c00722a20b140bc81cb0206545c19f820321b225a48da896b18f600941bc81532cb6226cb888bf3156e327219fc00722a2233463d837907d642fa081c00702f21af4081820321b225a44b58c6b024f3e049704103800e1af48a888cd07ce1fbc86687310aba15440818a26802f051c0038127067e245c455903b115a080c8b091f91a2e25a400b8c89193a2fcc3838631071e478a00bc20302f243643fb83bf002e01a24b4c0fd01ea1a52456c007028e049c51348ab82f2169c17d918f18aa0f548959599223a285445688ab0c4e1b2480f4917867e049c0bc800707c2454448b83d70bb624c44b58c7b1912289c45883790e0e508410190d9195a22540ff9401242e457429887f92cb6091c8f183e717e6531c6f84917867e049c0bc80070396545c2ed893112d6289c10190d92eb646d41df802517e6531c1238edc877f025cb2d971900490cfe0938179000e176c4b58c6b144e0e147c0820321b24b82093c007024e0efc19f8901046e32b4644858d2842245c4464487847a4f3405b84868fef053417e924c890f08f43fb835704be460419c433f890e0e3c09383bf000e24c42ed896b17e632c411e86c920763224934833f11191b260bc951705f60f54acc8363075a3c44abd4487824e0efc003916704b608dc64443bf800e121c1df46798e1a24ac3cc86e31fd238ac31e8061054911060bc85a70cf10efe00391671912049c12d81790b4e072c8c783d512621c349ec8107000e0ecc1d882b70612176c6358f811b4e19e46564127800e0efc4989167000e3224515812704b6001c8a885db03961c34a779517047a05e42d38f45279a0ad415b922d06060e7c2f1907b253636ac31b903724321dfa093ca2b000e041c1cd89db1202001c083839b13b64544b168c7b07c2049c003810707360fb43f790cd0e621bec93487f31066001c4b68969195a14c422086c90de9276e8a8962d13b60fb2515c0070d7a454485f855d1427154472883e893b7) (ReplayFast.packedGroup 6 0x2e8476381330d8a4eea12dc21302fa0f4c48d93bd004508ee0038b97000e325c103854908a20ee487385ba83771cf400b40df8376037c1e7821307e5037e90180de8377005cbcd8a5c80a7014c0dd8c7b18d644ec64441bb8376014c54981d7a5aa2e7a0ddc0530337001c64a405380a61cf4003819b03762ed45e0913b174d06ee1eb8007187606dc6388c7f2e6e31820cdc007155e2a6c89d8aa4822b164c84f410386ea3e02029c73d002e014c06fc007172d014e90083b9085a001c6478c61192e1644362909506b1005e5448007802e001c0b381b907220f0c844400781be001c00b818b07c2014c10c8391206a43fa06fc1d700a7014c06f8103228220dc3c48587062e005c1c890ff077204540c280170316001c1f0819b036e07620cdc1fb062608020a0c6eb1d65045600b97c5033631ba081c1030396001c1f082f1228221043fc801707220fbc16f90ff07720cbc41c9115106e3eec2c3848d022a062c12d870d07664d249218a91027a4b7c274923723ca286c5f283ff08964f746394103872a0c5c08a8017000e0f840cd82f11881037e029823b000e0f841788395002e001c63d91510281014e06f83e701be014c1f48b9080a7005c8a0811507d2014c00383e10316431410e8c3f065e0f540e585a7107220cc12d870d17c654840dd9141106e3eec2c380170722062c5488d1b09d247941ff844b27ba318a029c05318b9037e00b800701be4f7c5d740df802e062c00380df14560efc081870d07aa072c08a85a703774d2c9214115802e0e6cbb7801706ca105c00383e504b60e6c0dd8d8d228220e42c38365022a005c1c8818b038658348a28a91077204f491b8de323ca0a5ca5a439b87d60f0c1f583e1000e005c0c58365043203cc0b381b907ca096c29f83912f3240948b2813315224fec1cd43eb86ca075a1f2c3e507d20f941b2801707221bfc68a43e9a28220dc3c49765002d0f96003836522de005c1c88c6b0276472a06fca9101be1b2c635436584b61a0408a818506ca0f940dd91e707d20fac1dc81fb023608021f5c017228220e441995210c5620d486694d10e650fa600b83e52282096c1b286810376479c41b8789106a433408a81850316001c1f0821d03f60ee4398855d0df62a748ce8a9087cb096c08a8365046e08ee003823b002d0d9608a80170316001c1f0836507ca0f9e00b91412f8a20dc3c4976518bd0f961f08007002e062c08a8365077f001c81d8017000e5f14be48cbc86cb463c86283138236087211dd7c51911045600b97c5022906ee00b818b0d721b644ca8a90828305ac1c895f307d1045612d81bb028208ec63782c50e2a005c1c89141107220cc29f86f50d720454a90862b0e1a20dc7dd858703161a0454e8a91027a13a493691e507fe31cc035846a84770c5c0cd801682830c5c12d80170722062c0038c8918f6050454881c38db2193a0ddc0170316096c29f83911456450441c883300a6317463786f526c21aa20a3c2411e89040e00b800718d606ec658405392de005e0299687002d02fe17d90a4802f014c8a096eb002d01a63778870802f005c5ca8069028e02fc00383e1020605f417d81c307725d3c89595990bb6097c788903929d1070e0348053228220dc7dd8789106a43342c38537002e051cb9a87310aba070c480823b170e176c5ce8c57297627e42208b9a84770beca3b8709120205f4a8b823d214a47649e68915122637520e1c0171741040e00b911900a6450442087f9002e0fa41bc8b92817f005c5ca8069091a014c00b8147017e0d140be82fb02060ee48958efd223a56642ed8b730c4e0cbca5f8b870362329c0ab83651741040e029914110821fe400b8a9907d102fe029914110821fe400b911912b60fa2034c069037224a4029406f8a8a47c48b8406980d201bc0299141106e3eec8828385107220cc3c48537002e051c5ce86f50a8a167435c831280df005c5c88053070a14dc00b91ff174101a600b8b9080a7040c0a383e700d2025c1df80bf00a605f43fd800707d616340378c8880a7200c00384191202014c92a8c7a80a7001c66f805319f1040e1df810307ce051c05f80690bb6025c1f282fb28ee24040dc800707d614c42c684410476107464e81c31945110617d95170b3e19fc0638f9b0d72426c09991af0672090cab141c3880214bc7a88e19026611340e1913682db1b440b64419800e422c6784069802e001c1f0821b00d20f8489e4069802e001c1f0821b07ce051c1df841900d21104003914b1d111106b06823d0e1a545c74e93cd0e5208ac1d29353090d01a600383e100d1106600b800707c2086c4f08e9c877f0efc1c2864a87d7001c65643e7877e0e3c0038bf2877f0efc05f43e59006001c65843bf878606e450990be86bf0a74352423ba5e2588a081c103017d075e0038b9e8207422c36340bf800e005c5cf40698436595c5cf4017828e005c2c390e5017e075c1c78379020608ec2ed8a1d12922f9c0348c6e8477040c0eb8379071e450442087f9106e1e242c390e502f22f9c637823b1886451c0e984d10266584211dc3bf020602fc0eb83e520a2161c872838f17ce0f8c1dc8317228221043ba88370f1220d48668179047a0d7c39782c50b0e1a0475d8d2f1e4a191433581d30476133c918435f86be45021f2d141106e42d42c390e50dfa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cb494863800e218a635c007162531a61e5957698c71a7c9984c599b52315e0dc8f8e98a3433c58b4c4d800e2b5a625d4f9162d312685a961e9877163c65044eb8a621b0c2c584ea98470e4400391671619306e39b8c18909321246a14c19800e2c6a60ac3c315ad23ce54888f2980f162c9b94c01a9f229525f8c007148d2f7625d84b90a2215942dd4bd3800e2ba25e7c00716212f262c586c30a62481a496c44d1af224b25e3c43f0c852e9e18d8ba6976b171c5da4bbb8c060b5c3464bb58ba21a32169c65705a6180c9614bb382324ad25d7d1ef03a12eb67828e5b09ca3c323d8c7b1179d2e9e7ac8e1b08963d425d2c17f24e9215e32b8ba510ad0af61e782bc974b1c34858437386e601e25cec6ab2a952e0616894de8ecf12943b3496592ca3c8c78982991c1125864b08ebb1c120a447914aa5924a2a947044b598b8e1724a6a826a960f08647524ac780125e22561c2c5057d2ae608f93f0956f40b47bd4ab1816e0b449b44aa186fe2a82557c0731bd12aa62f8848b0cd92a965098f2092d725ac7444a99943e001c4f44a8180b240ca53fc11f1d4929ce16280d294c715a48764a61827e2a6a518c497208928be64a8007163126864d08da680bf278402f430fa8fe0c3a426c47929510dc61b8884d13b10c6e18d8f53089a3862515c4c118590c6e22384491c390c6618c8ec50636394a18cc319064a3982510c26904ce171c004824e835b15040d64a15aa8e3b3c34d4a13821638d24e6d571139a3aba0d4c1a9034214a2507ccd9161d200e4018b56940f1c4caca95c50d6a0cf431f4a05858a0af24f0c5a72ee92776935820093b7187c34d49d38b8e1a6a4e5c6b123e5267627d865d01865e4a492c9251c3604346ef4997854a188c1ad496b92d638b21f7c3ef055526467f1836881c7038c56b405180a22bf24c1c2c91e9925de323899c92eb043c75049739b9636dc2728d4c92db40547bd496b821237a24b2c9651c3a0a4c79d4965852e0a54708496192c237dc14b8ed892c30a2c1448e1c823b3d3408e8ea492b70e9ca6f4941887e108242ac44b10a9249608781091c8103ee08380fa8c2b18544bb8d4890bf217c48b489f853e5c8a42ec2d120e50b9e0fa898084e70434a5082e72042527a000c273059a17cca64885910ba40743d18a050002227a490c0611c55246e2458b5890ab00b42f589b310aa303248bc10905cd245630092d6922709c4b9148cd93ca290c0398af2915b163c37e8d088f631ec41e58ce8915700d4ac5489b961e218e1de8b0c90c3277455c807514e5213651080771401038e4f480e316292096523837f1615202e837857c90071b0c47947f5818640ba3e7c65f0e251df637e89248ee3001c2c885931a151cee0798bd08e3f2f245e541db8b1a260c412881f0f22220c8b181da8833152420c46bf8b265d6220cc1792411008e0fe802318d61cec17841d7858a3e6c39696f11d6d008e01181d703fa1afc0c5815f0b3a0b1420c87230e4e4a9c01e849d09325b3c26991a68dff056cb6795a2883307f40eb818b02be167473c8023058a434401e96cf08325a747be96a28d935e347524419858a538475b899124861c34b784313806a5e2a0fec1d703fa0c4c63543ef806a4b92189c3130d92075c0fe86bf07de0e2c20c83b90e3e00f44e9818b2d3e485c37f471f84121bfe7d68bde8d7f075c09d86bf1cc91b260eb813b0046062c1628f410d8f39e495b43138626075a0fec73d000e318439e81fc8d7f0e2c0eb46a992f2478415d86bf27a6572435446bfaa223ada35ed0b90496010c0d546a98d964ee233cd46f1fca092a335cd732125193e10490c483ff083c0ff464b8b965e1a2a8c6fd26e513562a291bf2f5e5e3a246c479124233ba243cedb06323cc220bd1792ca107fe0638fb902ee05ec601419b917e502205dc0bb03fd008e498819b1dd20fbc01181d703361cf4243813b03be4a5c20b4487996204ec0b381b92b1a35b435c877d180e2b0a1f7c0232336075a0cdc1d707de066a20bc16703724e7c84043ef800e318439b81fc87cf06e4ba28c7a83af0fbc01181d707ce59cc4bc43e787de008c0eb84170e72121c63581b919621b141f388610b36221475a8ca2890f31acad6841906ea31ea20ec5450839110681c80251f9655ca20ec4d5220d106674a83f11e69105e0eb8a9287df066c0ebc73703ad0fae1e59112811f136c04743e9800e32420ebc0230e7a0bc400381d7002e325c0dc800707d60fa4a8f8861110a1e3ca5d91bd19410fa62ca83e887d7001c0dc83eb2a3e2184442878f237a324a1f5c59707d306e41f3c59308a21b141dc886101be221409990da87cb563cb6f41d7800e325c0dc8007225231c2011c0230e72075c011432f865e281c03b8a3a865f01cc0388c2080470cbc39e802318d50efe7e589ca875f0664bb6402380460cbc39e92a319610e6e361871e86cb001c6494359800e325a197c023062707f4178425b8dd20c24911423ba736223a0fec0072546325a011c0230e72008c0ebc737033506ee1d7956481bf15140be8c59220e1ba4357836680a71b0c08a402380a6037c0dd8a9303362e7c0be820507a643a4ba790e7280241e40fe81ff03ae008c97f917283af15146c280ba83772a4c0eb819a81bf037c0dd823b05e2096c5c842f1800e318211dc23b04b6) (ReplayFast.packedGroup 6 0x189429c83d1158a072c2c38007254208841628897016205ac99f837f251a4a240cb86b906e204cc2ed8f9706ee150c9cd916d284e0bbc15a8fc906a627745008bed12da1d4a058c14b106a43349509735106e3eec8b4897910720f4429c911510660e540ef800714360f345f2893f12864df43f287e9072625148d98139026a1edc37a8c7302ca05a415886b921a64a6c3a48c7501ba06f423b80b08443060c0a588371f7645a44bc8839222a20cc406805507a218947328587112e088499f928d2512065c35c862b00d60dc40998f9706ee35cc2a1824f102642dc6fd83ff17de28047d78bec844320e488a8a1b17ca310403891b302ca08820c1c05507a2199c0a588410eea20dc85a880d0f1220d486688152eda09c429b8ac5000e1bf4950868f117618bc3f388b9116a27644a38a8d099e38ec53d8e6100d6044c08b80dd05ca4a6c3e2851502ca14940c18493151e3b0425e845f23221594b924493899e161c7d786930d2211d42548493104e17c426c8846928f01541e88ac503961bdc547939125a2074c2ad86b90266434c8848a8b0a2a39d44e147e7829620dc85a8007180e23ca333c53700aa189445d83d11cca1bf40a58837107220cc33396b312f22a1453692111d2e474c35c8a8b0c56434c5468e3b0fce29ea429c4cf0a6e23045ed81128fcf0f4456281cb07e60a0413a87bb048e1f3e4de89dc8e8b328441b4667912e0152317c05507a22b1438a800726ca583415c825b0d7223ccb5788b28857090c1a1422190821dd441b878927220b748d5811080ab3c3c317966d00aa3bf2036c23d06860cec099812d05fe19cc16c80b72cf2268c01e87cf0186075406a81b72cdd01563178055047a0b147a08dc9068a3c3cb36912310821dd441c8833106e42d47dd8835219a14e413881df0b0e001c8b486fd25425cd44bc868f079a1f9c3f188530f820b9403686b90e2e1bc43158c0d087e0fba036c5db047a37241e9818502825d3c1a1833b1ede056417f8c850ce6336c8699449190101567a083d3030a0d14787966d224620dc85a8fbb0f1220d486681df0b0e001c4a5894718865cd48b486fd254236bc9c883cd12f2074c968871d190606dc0de87e70fd61ae436086bb0cce434c10087450442320406e816900da10ac02a4f419b923d047874f6f847a37241e9818502825d3c1a1833b02a2056417f867319b60b6468980f91b71287641b814a8f5f174c2ec835b0d4634ba317c62f1e1e448c41c9115143a59b4b9a87af2f3e31ba50ecf0f2cda0664bb68a1c8c5f3c3c1e9976d1e8259b431747c3899e045a317d1231072445441988371f760f4cba78185068a14e42d381df0b0e001c2ed894b128e2f9c41e916907264df43e18c8112f21bd437c8133079a150c26d86b90d821aec31787e72c5e0cf46b9884705fe19142f14f41acda287278dc7010e6222344aec7890fbe42d44ae4f0f829620dc3c485872d8e2a1a780cefb18f93bf66378efba24614e484686b91d8f20e4419837f251a18ac99e4d858b0a361268bc5451a2d25b613e896c975f02d45d74ec587fa3b1a0b1c1631d893bae34a94249db30dfc9154a97952e54920d6c5950359215614b8854981b179c6064a6f8e2229ba747d3c5158d37561048e8e904725e441148ab823222aa48ac9011df50fde24e8914862308ac6ea408187ee02020adc31102b528d600e8a3498730c5c61c4ecb8036413a763c8bf27fd3b1645f9422850b0a149bb4eb384064e92604c3e11811021628e80849d1f0f4c7804ce78b2a339a444c25511110de6003837897f32fe47034e7581ba4a6a4aec1bf1f16420c17786b912b918960c28625231d39861e8823d26ea40dc7304e65a98e099c730c1832535110e26b813d09d2209c22181949caf2b9c09e8a6a9ca714fc1c995ec98af2ad45e2816718ad02ee0bc80bb2481394690e8cde9683063c5a04e4d92f238ae37e96b283d31aec0f44e198d361a923eac2c50fa9378e52e852d1bc537c65de93e715550e36104838c9bc704f46f14de5841e47e26f1d70f265d37360bc8c0a9b9714b49604db984564d9c4404db3827a2a4a571c4d1099e33fa3c9cae30f262ce2227c631089d36be71d91108f671ae436187b29b5704cc0ab921b12f136a609981571b7225e23d9c7b312f11f4e2c987d302950be635c86c305f225e20c7c073031d0dde2a18376831f13440c74d8da41e25e26c2d185029535ce2a1939697d7171c9ea48219042156c5f54d6d9ada233403a8a509adb062c03888cc9a931bf43838b4a8fe71fcca974a6189c6001c09e8a609a87001c6474d2da76a139a68dc53f02760e2cbcc4d1783465c923f8c7f12a5d3456099942c9a23071459f4b6b96d6001c6884bd197a2001c5734cfb80ba3e7a61dc58b1875312667d80a08fe331243f84d09821a289267dc05900ba3e8a628c00718a11b9e34791890dcd33e6982881a9897001c6254cf7829a544a66cc00716192f360038b08883304cc20c437986f2428a4c9c5a313ce264c22d903c93df001c58b4823979a001c571477d9476001c4f7418d89ae162c5e486c309d6301c3be818d10fa2214413882327d9335e5e48978999b0e2c6614cc581e6299265ec1b9178132be56c837515b532b66f28e8f052239d2654c7071f79329e51286cb1459328685a8c06990f0f241e58b2e98f3)) (q (ReplayFast.packedGroup 6 0x56c003895101fa056c00b80070926040a110c69304410b962a2914d234e04cc1ff92b88387151427c83ff0719040e00b8453085e070c89281028387056c0038a25145a329c8554103802e45840ad80070206289451683530385040e0ad8017000e5d6cbae8c5501ba0ee41b282e50a9e32fc0818ce088a7056c00b8007085e114c00b842f094e056c25e9161153112f607e80172a2e072c0ad8007097a054c50f84d982f2080c6fa44bd800e161c0ad8237002e32346489493153231c441c820310664be474b8be8894f16a40ad873e892b161c0038c91191e2fa4264876b0226473c14b9442879b42b41e64493943e05e4101931086cb056c1b243e982b60fa2229d125143d10be003815b06ee31fa1e6c54b02c6434c76294f52f7621da1c6d13508a50dde2c38dbb22810d4e51f954086a305e498842e5800e330c0818ce484ab001c0ad8c8c83d308b48e041c3828a49ba0b4c6fd02d1056e00b820516d902be3d786dd28fd0156004801502b5009e11685cf044e178436e833a802f001c02a80af002e448c01385390385009e2d4802700aa087486280af002e001c0f4401780aa005a057c055015d06f601f80d480ab1ce402a418397ee095476c417f8482178a02ac18302fe448c41b87892eca0154636418382fe55fc1a88377072a05fc8918839222a20cc41b8fbb106a43348ac853900aa45a495089790306517462e838d27ea1be437a816b28965e7c2f4860f2a7e18cc12a884f06a61f244c24183a24620d486692a12e6a24e449b85db12761bf40e58395107220cc41b90b50a72077c2c38007068a463c1e680dd0fca1fac3f188430f82060c1728c650dee06f463342e5a24621043ba8007099e2304089807105c9060e49c89370bb624ec2c38daf210631940c186f718cd0e3662e979f17c50dde0bf957f004e015450c435186a201549d3817e86a305fc02a957f2cda317a196c4db201105fe39c817e84431a444158175085e142a0bfca9523260d420b4c745228101b66818978804f05fc013800702d201b429c9123038720e488a822082ff061401380550b4e01b40bf81cb231e0f544b480dd01ea0bc40e1870d224620e44198835102a14e419693611522490c23989c30b3a232426d870d27b2161c0038c8d2a9e13dc2a186b928563742196c70d000e333437a915b0d7234342ce9243024e4d2a0e1c0072afe325a0bfc02700da001c0f48169804e02be02a82f080db001c544802780aa0824057806d004e449c0b2936a804f448c41c91150a724d6c6ae802718dd01b602a80af004e08244d5806c804f448c41b878904121ce432790e9036e009c6ae88671915009e10490e9036e523c06e83d30c9e009c39c9123106a433440a88370386161c62f893b126e31b43838d8525421f5432384a70d26494c0b440af86a20cb439c8a85152a14dc057402786ee14940bf802686ef03d486c923c865b25a41a887390c9e5d1c547820907a6439c2c388b7152a2a1c1c686fd065a45d44bc88852dee4404a498a8a86a301545414221a6b631c20f4cd5d18fd070e6428d5d18cd01b662e87a118bd0156249822106ee08dc03691231072445402a81c303d22a42194c9691149088624981cb00aa169c2c384a900da448c41a883722b243343c4880d2c721c341108a9109b61b642ce8a9d248659fc332885708e61da41d983b905de1b64194816b06fe0d42194c00719c61cc424a855d07fe0754099832889530f54952449380da015400391232d9231fa1bbc0552c7108868918839222a07a600392df18e101b600b80558e7207a403680551e020dda036c1e91b920f4cba78185044201542d3858706ee14e48918835106e20e486687891f7620cc03690f3231e44ac17d80bf056a0184b26897908ef176c8c8406d85fe0504ba7823d05ba11dc4d2867300da178c16c86b90cba1bc40e0862b07dd11de17f81412e9e08f4383872f0bb61a3c339806d03821ae497383ee84431ce402a81e906ee3c042c39365224620dc3c4822086ef015454a42ff85fe347216ec5c904920ac633e8d2e83d31ce402a858703d20f443128e65152a516441c8833222a2fd409c8c7c83d30ac40f48055152a322c8918839222a20cc41a90cd0a72161c0df87070e5e28a45fa868f23660e4c41e85070df2327c3b0862b117a11cc6529313230e32aa158c8971b921ce402a8c7d0b0e21a464541e980aa5ad40f483d100aa0fcc1048739152a28a45fa839305ba01c45fc41e980aa07a439c9123106e1e242c38221ad8e322a0f4c739152906f60c18717126a1bc20c1c6c10d7640620b4d09903d23612058cff7123901560c1805507a202c489188371f7645a44bc8efb02d20b144208775106a4334bb68271072a077cb9a92a1037a1a3c730806b0442001c50d83cd18ea1f8c80b87c284430f4456281cb11da03f41e88ac503961bdc06480d1176627720dec6fd00aa060c058816907a2448c41b90b51f7620d4866976d0a722b140e5858721e658348c7912b0c5e02fc35c8921002225e439787170d1e19944768cda82d30f4489188371f7620d48668ac50396077c9b291691df625e462092a12e6a42d40038e3b25a21b0435d83950bb60f3449f894318ea1fac37b901918ed04e6944806b251a18ac14040b18306052c41b8fbb22d225e441c9115106620d4866915900aa) (q (ReplayFast.packedGroup 6 0x50c0a5883703860f3c17d836321e62b141f9842b264e0ae441f8b59049e24648ab8338885f0e4c88b442b879e2b1400c82b902361a5200cc2fb06c610ac00c95e0885743cc15b82b505f607cc2028339067605640a886db11dd101687982b529822b1412382491fc63762201c3cf05f6399c8798ac52706033c99383e905723fdca5643e9a9da12821c6c09d26b905d682f8ff902ea06c21bbc01717350d2e10b83298fb60fca110cba91fae2dea0a1c3772d0e050a0e1c73902d105d600a8d3a82d325e40b48dd312f205a4679822082d301b40b48c6c80db25e4296816900da005c2c38ba102df1d0463e406d82de05d417d83cf02fa0bfc9a88133079e43cc036810705f625e443886b915620cea0bfcc7325f62f920bac1691916476c0ba416982d225e20bac0171742005c6c68b9482df05bc0ba897900da16a400b8107042e5b0c202417592f205bc7bc8175152a25e47bc8175241e2a1a0bac8370f1206e48ce416f82de25e403685a9002e041c10b96c30386161c4bc852d002e16bc41b8fbb22d229720b7c979002e05d45ca406d92f2340c03641458b3e19d2036c06d028a2862036c06d0e7225e4194814502de3de441b852d299e0d2c65d416f8e7225e4194814502fe0f3c8bb8f791072445441b8fbb106a14b41c6937922d213a41c9816f07fe333c602438d86962a8a1b2d4cf18b90ca60a2806d065105164bc817f07d20d940a28403079e05f417f8739116604cca078a28828b0fa40a24365871a0d94201ca1b0a5a533a1f4c17f12f2100c7bc883503721ce41f4820f23060fcc1dc8feb1eee43349348c7c87d3100c39c89790b0e0fa4202cf79106e3eec29694cf18fa45a454243e9879e0fa2201c7390806083c1f983b90809101e475862b19a204846b482a8880b005cb9a8ba0880725e420183b9079e5cd40e1440392f2005c2c383e903861b0c4ca8a5c87d325e429682fb219644aca60911d0b5e20dc7dd80bf214256d4459947b008609ac0ae81810c4d0e362d48017066f085cb6142d385a627147cd83372c4d0d9600b85a9042e275c09e912310725b0c88a819713f502fe17d90a1079e43cc05f8353a64e5bd2172c039006e0d0a0e1c017038505fe0bf82e512f10d2e85a85870aa10b9639c8e2b191505fe8ed873902fe25e400b852d17421b345c8417fa3b61ce44bc801702fe0b9400b820f07e60f7c00b8ba1041e05f41f983b9037e25e42c387011b521b0c9c781ab0a4e1f8404182ef06d20cf4196cecf04d50ca600b8b9085cb483c4ff4221802e2e820e1ce5714d62efc1bf93f482ff005c0bac175124629aa0bac0171bc505be0b38442828b005c4fc4143802e2e5209bc67314de05fa081c5450ff63c44a3340e1865a10e48eb4017802e169c2c3842f0396050c2a580e10206129c386859d248611cc09b96d3099e20dc406849107fe349c27c4137802e10bc0e5814301c2129c09b870d29de058a081c0e1002e10bc0ad8007094e25f44a8849281c3056c0038c93002e050c0708955028a040c7bc88410eea20e441988371f7620d4866842f094e05e40ad800717d24414630823718e2214c06e845f25361a3c9314145828a04de0ad8d4281c3056c0038c9302063de441b8fbb101a20d486688390a5a135c2538145028610bc00b817902b6001c6488c8f129e254c7d79105080a101c630823718e205bc06e80e125360ee439887330aba1c0c9bd8137044105be0ad8007191e20dc4068c911f5e0ffc4208775106a205400b854b095612542138c5a828b050c21784a7028a167cb7d81cb02b6001c4a88456828b10bc0a18103090a262c7bc88371f76129c0a28839106614b400b817902b6001c8828c61046e59fc63886b9249e4844099962117d105160ad800709923242081c15b000e25440814143885e0ca40a1814502de001c0ad8ae302ea14d40e1425587aa2b120e1c5870b6220e44198837002e151426d81cb02f2056c2d3800712a2176c64784a705ca1c3448086b90daa1b3c9218c6108fe4c742f1897b18e105d62c3800702b62b8c2d88839106620dc00b854509b6072c0bc85a71352269c67f84a705ca1c3448086b90daa1b3c9218cbf08fe14dc2f1931d12f633820b7c4db08f23fb42534145885e005c194817902b6001c6e5816f15c6051494d83b904aa161c2d78837101a001c6498c8f08023dd42ac93c0828b001c0ad832902de10bc0a185871b9616bc41c880704aa005c0ad800712a2176c6498c8f028a21e44c4926d2a2e2fa435c81330856514a0a2c0071926323c630814524d905be2178143094e072c3cc41438652056c083800706a6129c0a1859d002e161c2d888370f1205e41f48c8d24ee070a0a1c15b000e372c2c38329020e0d4c2d88837101a324c0a183e9000e32349658c8e8287135c194815b020e001c1a984a70b0e16c441c8833106e3eec41a842f220a0fa44a78953191a31848aa82372cfe31c435c817502de493c37a84e70de2050c1a584030c5a153c9e393c101c21a44381882a865310bc0e5801702b6161c0038365224a0ca44518a3b094e040c37b8535120228f451684cb0b5a20dc41c8833071a463c519931d0d720b921c6c58702b6001c00b9125147614d40e588a30dee28f426585ad106e1c342d3859d1202151426d8179096214a417286b90daa4cb43d3898e86cb) (ReplayFast.packedGroup 6 0x345463242dd83760b740a185ee85bb06ec2f783e70376085c1f881c3228214dc41c883306ca0b745c98c7d0b861a4a16ec54509b6474c16e862b297a34ccadc436587e20d941be83890a6e2e4c2e18c5c86cb450441c88330a6e070c2a284db1b3256e416e8b930a6e170c1b242dda3a6484431586b909ee09d20ddc73d16322c6c1f3837b10f2085c1e989e92e9e06142d385850cea291c29c932f106a20e440a90cd106644542ed87a1072620f495091b326fa0b7497e86f50df22c443478509026625e435c862b117a136c2a18b13248e58bc2b481bb040226ec58a4675842e189433a86cc90f30dec1f3820515ae2c6c43c879d2e6a2c6243ccb190b0a176c0a58537106e20e47dd88330e8e2c243fdc38922851f4e2c294c28f3b0f245864747879e12ac00c82fb080a42844bc437b8e7a2c2c3a38b19163627a40a58537107244541bd8a468e8f0f9c102887915ad0f9e45d87d32d860f9c1f983b907a62ba40a18a6d116e4f9c3ce88950e8e4a3c60f47478e8e210c5f347d38e7a22ec4e087d311760f9cb61814307e6008c1dc88c10ff633f4568953917bd1fee47c87fb10862f123fdc1b90ff523e64218ab4918328dc4ef953913f91f4e39e88bb138223e4460891d00e20e4c3e9892315ca54e45a447d38fa62d2a491c58508a62b5a48ec9ed13c627cc87189f091f35b0c45d48c187ce291a366ca4907121b3245dc73d118223e41f988bb07e60f442ae48f991820f9c47c80172822246429c91bb22fe2e1248cc01714b6124c53c48f991822ba2477c3cb173d238600b8a5d09262a52460c3e7118223bc4708aab07263a52477c37d1d2923860a18b0a918326ac46083f307722384471c8e311db2ef48e68cf091c7161c29b973502de2efa470c37d0bde3a1c29b9141107220cc37c8bdb04fe379a460cb1907e60ee4b9a8b1a9177066402848b58b0a5312451c14319611f963f28afb2e6a2bf21f3c73d11462f0c45183e707e622ec0a18c8919620ee445a917112ae25e245dcb1b077222ec58c90e315ad22ee5a49735169522e60a18c88916f2de45c28ad30b263c6c0fe48b59b5607f2452c1990175228e1f388a107e501466e1814300a1210e2c98f1a87cf5b0c96a873d07e60ee41f38843170a5cd45c14843a5aa1cf41f383f30772210c5df97351779210e96a88430a8a136c39e83e707e60ee41be8d611d0e56e473f827f13322e7a1f3c3f3077221e461c83e711465cd48e648a399e232ec29b85c287cf06e47bb8feb106a45041f34879ac6e2c6227bc34f09ed210eb61884312f24b541f983b90e7a211c43392af06fa2b6c0b48bbc90871cf41f983b91085219e2ac81690ab9210e4bc884302d20f9a421c53116325cd442148578796286a429cf9d27e1211e5ef81c315cd210e2c0816e907f1b0cb3592689057569419d48138ae647a431089e08563172412082b08ff7059c8d98f9303c51fae47c88e311c2263447e47e99ca22f123f3c14300451f960a18bf28fc7005c01147e195ca495459d47db96922cbc9ab8adc8fab007400782270456035434182d88fa72b9c96c81672acd1f261e483c715b51dae3b58b0a8f872cf459697cd14b11ede0a187a08f5f2d2c7ec8b1e8f432c3458d93e116111dae1e38b0c8ec315e42b4875385ae12822a7ccad0a9e378414b8e7a8e93161c8f245598ab22bea39ac5310e691d1e8cd8be28e8b16a4011472f8b5207f2383c8332d811b362c28a490a6e423ca2c46c1935e450235dcae714b25a0459e469383721bf4894918d18b904e609c8b988d230f2c5854675a23e2c22333c537275d18be8c98be28bdf0f9c5cf45c38b0e05fc0b745b1a3262e422d6ca9523d631b22aecb8318222bec90e8c3c8ab352cc576455183fa2c621b2d141107220cc2c3853702de14dc37a86c50a6e0d92283c0370dfd007e00f855089ef151428384f68aa3004c005801b08e5153e656828b051237b218fced3063e3cba293cb3b14ae4ec45b84197a5c6065a112c017044a14e400b85870b5e20e4419822502764fd4b608bbe844b08945354507a0365c14ab884f9001a39a48b644f78a8a406cbc784fd22da05543a38f70830f2b14120823f0b122e74990818706cd13a6155863d097905ce35181730ce512f656286a10d4618dc99885e3077e3f2c258c2b7240912ae18495b4894f170ca548d34892b1e2450e449383721f4a123c15724be151417d93831132589c19c8fb1057236c20bfc3630386055c92f81430a8a136c00184a7095605fcae3823d2c9a1b4c12383b9073e0b643418a7d26ea4fc400f8a390c6e0a9488781650929091e0e181572b8e1ae411e80030a8a136c1f98537029620e441986f10c561dfc5c7835b0342189a0bfc1b902fe0ee4249417f8386050c1b181570956136c2a283f3069e487400195b9029620e441988351fd614dc35c84b10342578c0bf8be525ce09d20bfc14b107220cc35c925f2a2e091cba882b5004a17bc0bf44b18a6e005c0d88165266e50449738280869f545c0ab854521664c341a1833d0ace0fe4123834f0bde11ca255c3cf05f6593400c44a78386083c60583f302ca0ee424ad0eb266d110e1a184430679124e2c38dd686c75a841b191ac827304e42a195b888e72b14b9c44538a72059c81590c0869f0cc41a784fc88870cc4bbe43638286005c2d483cf130e)))) (q (q (ReplayFast.packedGroup 6 0xc42008c739002103f629f838b275d01c62d783f310720ee447a401987120df45d140118e7a149c00888a309d20044293801900e203f44519517079e0bec87988992e9e44ac8ec957a81fb149c00884b101fa01c4008821707e60ee41f38cf117be2b4447a934487cf01c400c80fd042e0fcc1dc8527002214dc47185c31df629aa07ec4f701f901c6293872f00e203f6008845480e30fecb618071042e00446588017163501c61fd801119624b5400c96c3079e00441f3816901fa01c463643e7879e00640be81412d865d3c0088271058a0f8447e8b2d00e20f9c4bc86e104821b2c45385e30ce612f43228f291ec23d942f3902288ab228c58d43fb802211541fd452780222c6a22ac455002213dc3f3854511f623f46bb8205114913de00892d51aee32c42c392d5002205be5d0853702dd0fee1fd84e9802213a41dc83d11962004458d88e123762e82274c01107e6085c58d84b182b632c21fdc3fb02861f0c5a54455802232c41fec1c316350fee0118b70877f1fd4161430d86420c34193439d94920dfc58e437ba0061d4a1a7ce6707d20eb21a5cb1d07962b6217fc08d2b0106ee7e59039004a0ec418583be82ff14c441f40118e7a00420b9c3271611044e42b89f88023044c00c817f047a00440a181bb069606141e982ff2e9e32241a78c6302e50d3e38081bf047a0b641568f2d27261ae43c3833b0fba0e721a5c11302fe00440a185ef0226004445c41bb822600440bf8143030f4a5c42188b8802305fc00c818725aa0f441a5912b219643cc12d918f04be0ad407f81bb0b9a00441fc84b083770f4487982b52256097c8c780ff04c20becb26960d27062b140e581bb0c0a309c7b6434b82fe00640c3811302b63984035814725aa072c11e8c7b0696176c54981bb02d60dfc94486b90c6e1dec50b82a522b24cea1a5d2931525061e0bf8019030e0f3cb6182fb22565d3c879821723b2097c15a80fd2f9d061e0898019030e085c1f983b92e6a23b48e6818314d1061e00c811302fe061c1dc823d0b26051c1a581572b8e0ce435c839f05b219946da434b9a4204ccb338978830f05fc00c83f3069600640bf811312f208f40a38d210266068c5c7862b030d0d2e1f9800309b615141a786db0da612f45c7877f0112068488741878b261b0c475417f82261f9c089837b003205fcb618113042e008c1e781c301fa14dc0c385b081fb0fec1fe85df01f9061e0c3832d82663ab20c3c54524e6589c06f92eb0126159c239407187ce01c40c388a680e31514939817d02820f9c1208071097a097cac192ea82ff044c0bf8022830749a44478833222a1f5c0c1417f8226005c8c9817f0d262e8a0bfc017243a2e42089cb1902fe006419684f7069606141e982ff148e14fc99788410eea20e44038835219a13a437e87d5047a4a8434789e90bb605cc16c81c107de030c588862b09a201cc7fa845502264b6c58a44f780320cb40bf84e9178622d2274c7d5047a0f3c17d960d2196593435c813310e225e40ab82b903e652b436d815901fa12c625e90a92aa905fe00c832d047a12c4274817f16922cec52b83c723ba05ac1bf9399111e1ae43eb9153067505fe0bf84e98962006419680af0fb61f842588019065a02bc2c284e8815f08f41028dcd056202ba274c7db0f922112258cb19096205fe19680190b0a516429b8b0b02fe291a258cb1925aa5cd43488ad6865b2c6419687a0871b5564b1a432d865a2c2496a814b107220ccb608a46865b2c641c687d306590e361c696c3042e0064b61814b106e42d441a90cd079e05f40a087d50b0a1bf495085db16121a3c36283e70e2e09040c386651f96229c2f184b1077d0f9e0be83e70dc249cc27482ab012602240d184730ace037a274c63d12be5efc25e43e7914e0c9c0d184e8871b00641f38b3b15ca2cac89883cb18d2149c1ba888f0a761f5c5af91390c820e32220ccaf0ccd0f9e58585851b2214dc3a08ad884270d0c096833a82ff20e49ac8ec680e32b14120823f088100660388bf50e7a13dc038821300e2006460b87e4803301c40bf84f717e60f3c0e180190c5d05fe0388bf500e22f940bf83e700e213dc106921d16e505fe038817f03160f9c10b84f70427056c5f9417f80e20f9c0bf821314d905fe03883e709ee1894038817f16e51896102815b14ed05fe0388bf317ca05fc6c88be289ef01c45744405939a34ba196cae515ce2b64172d3e115b90b76202947b065a0cea038c73d00e106ee1e88ac51f960efc181940a80e306ec16e815b196206ec16e815b07ce08142c982e509ee2a4c1c9919712f2289c0388c89037e20247088133014e1eeca0e93f085cb06ec16e815b05ca322401185ef908614261e38c7a85cb1f540dd815b07ce08141e8942f1cca2a4c1bd8a2700e2176c63d906b252618ac35c828105ca1eec3e744f782b61894011437b82b6008a1b2c14d05fa4d4216ec36503760b7494b80231912210c65842dd85ba0f3c1f3821706ca12ac0be81bb0046000c17d912b21e622646ec91d91cce101433e84a719a60cec2fc88bc86cb0b741f382170376050c1e781c300320d942d88ba086cb06ec8a08839106614dc0a183cf038600640dc836518da0e2446786f50d7228a464f90d3270a32921b2c1bb0372450441b878902860f3c0e180190956464c50c9385260e) (q (ReplayFast.packedGroup 6 0x49949c090d1016e009402085c30b9a14ac2a18ffd265e187441b94d30f1238ec19381d983b206e45d545cd89f213f42b485f92a89170e352868f0d81141e33285b0895718042ff967d0ace141c27e4181ae9e1c542cd81811d6e031c06693271fc65f042558fa12b320eac1d4934909a512ae7e986fe83035d3c38a869f2662060428a95991ffa5f041838cc704ca300a0c0c4ab0b365d3ca198cc70dd606022d8c6fd1b09066e0cd85ad8006035a0cdc7150b52066c10b859b079e05f4be083e70006149e45f85270aa341a475b4527a86612743804371881e11a20cdc7150336000c1b886c728390dc638a819b014e0dc46f4419b879e5d3c0be85452fa25f04293819b2866434a293c17d262a06bc0018f33256d1486a6f8eb688833fdc493442ba9be520216ec58905b90f16521911f15d50edebe988370f1230fc1aa813b14f50e3618497c1076e14848584355a60e20ec8c68b8885bb511c4544221a2da162427e8fe50dfd061e8df922082df0e24ace4139a0e63ada057cb01223e2912038c1431606475456a40198a7214d4528401182aa58a2001c0030e721cf465880110e7a006400180af00e204e46e481868273004400c80af079e5b0cba7912b21e60ad409c8fff04c2032c08f811b171e1a5431e81ba827300641e782fb1cce0044b61842b21e644ac39c91830956129c459933105b902be05783af002102be057818b02de01c42c9800300321cf431240af82de01c400180190e7a004409c976d077223e400880192eda0ee439c873d041205bc0388003015e37344bc8843255e575c66f416f80e2000c39e877b02de088447791cd1779088637e862f0e6105be3bd813980e2000c39e86750dfa0064008873d041e21cc1aa83f3077231ec398888f10662fcc74b8c9c80e30884001c011000608244e0877b0efd000e00180110e7201c40a18b4b15ce071400c81392aa60f24449875322022964107887323f22d844bc80cf181e132c5b2413980061ce4038814315ce2d2c00c8b3d078a04e42938a588273004409c807180320044001873900e216c40b48587085605ba038c01900061cf439c96c3071a16c42c385370bbe01c463e438d8e7200641f983b900062c6c0b487491815000e001814311690ca629685850d861bf441f92691b6a4f044468fbb09ce111c48d4139841e557a001c58500321cf4008800323065b0c1e782fb085644ac8798e6712f24f0c7bc88371f76429425393310e8d000e00c8329071a124c00185c314b9000e39c849302d214dc52e86671726052c41c91151066161441e84db0032000c09c438dac6e2b5a194c011041e0ca21aac23d012e40dc090401980320b9639e87390aa1006639c801918da0064172801709262e42172cb0900331ce41aa8143163600441aa814308820b9400c80cb1ba9006600c835502861dac29b838d275e0e2c526444186aa050c00c879d153e291a1aac01923261ce43bd85b117421ce4b5d8a948033004400c8097019e1ce41aa8cd510e65c649c781330882050c58f8b23165a237459285ad24da0ee41e4897911622b62220c0110e720d548c192d508822cb465d85cd176111060088739041e0fcc1dc92d523060d540678cd510e616b43498bab08822ea22d6cb23164a110629b86fd2a850d56008873906aa050c00c820f012e21ccb8c80cf08822d2c5b08b6511fa14dc2c1955d099625e4a9d835115cd11060088019271e04cc37e84412d7a15143e889788883004439c80cf10e60d540a1873d0fd616b43b580110e72006410780972e324e3c09984412cce0d444bc45ad8dfa161464385ad0fb20dd43d7435580221ce400c820f07e60ee496a83550b6205a42a292f70e9305945d081b916de078a2d8c73916350d560088739041e0fcc1dc918325aa0d54228844086ab004400c820f07e60ee49c7813317fa16140088019041e025c439938f019e460c0a390f507e60ee4099818b04e2041c16283e10dfa599c4bc854525ee05942d690c706ea223c3eb8f131c223cdc1aa82ed009a00b4bca87c48b5b2ccc59a85372a85088639e8b18803300643dd873903f900663dd80110e72050c00c9183044231b48a08839106614dc39c801709d20e2446786f90c5616b45358bd702761d240358291052e11ac80d8eb884431eec24980170b61006639c87bb0e7a006411080170bbe0894636422180321eec2498017172214dc6fc91fe803300443dd820f07e6006439c80170a6e30e45d894cf19750066008820f0f760fcc1dc8873002e30e4110869300322dd2110c537002e1a4c37e82212fb22dd23ddc73d16322ba439c8b1b16121e860a58839106614dc3fd444195ce110456c479594ee3074a9c8b828eff2284bb644f791de31ea1a5c34b09ed1dee44b8010839f073c15a87688ea7059c6198f8e8e83292c5204181a85250ac0c083668e5f2a8465c47018b365e3a312d3250c4919d6534921d1555199ea08917e8c5f224c84893e7173d18963f4895d0f2a22348ee8df08bdf13840c082fd2215177e5688aad14d6173629b94ce8b873bec5c945278a6e23d43cb8839221a3dda27bcad924262caa274c9192d762e12112c38b2712089225ec6ff09fd12c64bc81c31ef220d456b90cd1fd6453c58543fb848208fcad543e78a8a406ca2295712f1d0df60be97c105f643cca8b896723b2) (ReplayFast.packedGroup 6 0x240426d801f122a00941b58369016258bc30d8529139210ec05f839f058102fe2eb85d50a8a167426d8eb707ee5e3c27c8725029e44ca058c6eb02fa136c2a2802506d20dac6c480ab17c218dc4e440aba9c21adc1cf9066804b1bac31382610cd62df45f0401f8dd6174c0be85451202167426d8681003e3e6c8a6872d2b8615b43138368803f02fc2d3868100061bac2ea85d30b8e02bc0be8901003e0d9c1b4826107b63abc9398310803f02fc2b686810baa17442e380af120200941308357080a007cad540258d021bac2eb85d50ba617440be854512020dac01286372c4a3b0c1cf905f02ea06c408f9170804b1bac0be836b017e000c34085a7058a18342eb85d5015e0d144808d83269e0f6c757839524e60aa404b8089004a02c40558d57055e356205fc0af09b615140be86eb0a5210ec34085d70baa174405f82d9016e0094939948a817f136c2a2817d0dd614a421d86270c36175c2ea85d3120216741f383690552025c05f814f2b86515c386808e817f05f426d85450dd614a421d962f0bae1754057859d09f25a0c24b9457025e5152058c737043502be2ce817d0021024646d904c80e31ce400c814301ad006639c83cf0006024400c90f306a602c400cc019163601c400c864f017e31b454a9123027620dc3c493071741024600c80710c9e02fc1e780030b52024417d90cb270646240588ff7015e05a44bc884714b22bf42c08167107a0e4c5b093e3246902c61e782fb223a4e0ca6090f3000601c419c833b02661ae44388979080605640b74091803202fc00180910302006405f80910006313c63680b1033902fe8c180708123024457e4071800616a4038936502b60cdc1e782fb223a4e0ca60912b21e6432c480817d12f2189c29685811ef220dc7dd80bf05a642820adc07100064d942d48337000601c400c824707f901c639c807081bf3aa44bc407180e2035e00c8b1a80e3005c2d48071066d02c61c38a948123005c2748c0480e3006400196b50e720f3c0be97c10386000c038819b237e552c38080d680e3000c0e1854505ea0f3c00c81c32d86000c2a2867902fa037c00881a30aa21a8c4b08bf48023151400840199c9a000c00c80910162372403883cf21e62b140b9815a80e3000c2c2807082b702440018be1003202c46e48de5079e0bec9c180af067204cc0ad8ad5085e29120adc00309262e1a058c091000602c40ad8afe8163024400c85850e2a000c2d4807100060f3c1238986812302446e480190122000c9b2815b1786291c0a58839222a201c41b90b525a202c43538b130d72434c2cd89e9031e2c42058c14b106e42d496886b910724454403858513da2934b4486691686166c8698b40815f110405895988123006404880af1169067678981931d921a8c1458f3a815f000c1e790f3158a02bc0b9d327057102be1e7938305f6530487987150006091c86584db08820ce40ac80af080605beb4a80b71fa502be1e785a9130d024600c800302860f3c86582fb27062b14048892708820fe415c409186760ce435c81331ae1006600180190122050c58193e1160102460b7801902e6000c048874b076e02ba048c01900062bfc00c8173079e000c04883b682df00640b9800317c205bc0c0d0b921be25920b9c00302b64b54057416f80320f3c0b983f30006083c5f0816f1d923c4c144811f1c2105ce00c800317c2000c00c8173079e16a41f98217012305f4be085450e2a0604048942c8303464c6299281142105ce3d08b00812304cc24a83548033006438a87b680331c5400183cf01224b548c78019237e05cc18382dd252a0674352417380060f3c33c824b049a00242e3826b1ff90066048918f0396193c0c285a7079e136c0018ac50032050412d81731d6e035c2cd813882e71a7c35193310556331c7314139817a4d247e9857c8033024412d918f25aa193c0ad83cf000616b400c8eb7263e242401e8ffd050500662c287150cca50ccb4490d3110a0064b424091800616a40c08091027246fcb6183c5042e4f7400c932f106e42d458486c525a104e60c082910b525b0c10b95b101220f3cba7871500060764a7081391d6e4cc405b93491fa60afc1c6959121a205ca0ecc5a9042e1a8c36f4091800602441e283cf0e2a06740ec82210a564cbc41b8e3b23263192110d1bf030e159c1104307a37e43e431e8ffd2d46173216ec3ad284e0c1c16e41d9a37e166c25091c5007e15dc25e419d800646fc1e79575001600340ce83ad284e0b72048c3c50b525b0c10b81812b620f3cba785850e2a000c04894e102723adc08f9331016e4d2415582bf1fa618f43209591071a434496b832709fa14ac99788370f1238ec0ec438d89b6166c0669536812356c4ba785850e2a199434f86a326620a941558261012240e41c696dd0d1a12ac295932f106e42d4b44438dae9e136c2cd867b0ce2331c7e5838c878b060400185452d7a0a4426a82f58ac2159c43b4291879e06040be97c10e2a066e2a296bd0006149c06b4181800651b42e18507078a1b341c981810327368c78941818336141c2e183c50d9a0e4c95e8539265e20e488a83cf0b0a1c5400186a30cae060434685ff1da2064c17a829705223ae20c9c19308a6489c56c45c3a306066a283c00328da066cb61820f079e5d3c2c28715000606042838eb728f2))) (q (ReplayFast.packedGroup 6 0xae21b1c5db2e010d462ed96248697176c22b43298bb60e6217cc5db0e9d0b4e2ed86f68597176ca8c428b8bb63f8a133c5db160908ee2ed92be844b176c81c420f8bb618e20ffc5db23d106762ed915c8333176c7e5418f8bb622020c0c5db1f9905a62ed867680db176c2f14055875e1cf4010805500e201b42ef849314b901b6010805500e21d0202ac05300aa1cf4010807100da1bf40b4834b22461b046c288390d1e199441986a50c564a3462e416980a601b40c0816915ae1bf489186c11b0a20e43478665106614cc94641698bb6161437e807107c22b6c486890f1216050c0b4839509b6166cb9a86c11b0a426434786650d720be48698bb70d4a20f45bb86370c7a3f2c246882917710606029806d004201c454f83630d2101b601080710d7601b41bf8c7c80db450441c9115106620d40b485370dea1be435c90d300da2f5c5df887f251211346d6406d82d2450441c88330a6e1bd435c90d30df220d42c3968102ce114c675844d088a36b441340558042447c03882250d75014e39e805500da34645b2801700a501b6036873d194501b602a86fd047600840c0818f00da2b820c7c0210dfa08ec1bb818180e25a0459a8363196901b600b8b1280ab1cf40108ac91596294c0388017154e487453340539a322d945ec8071270e33b2028c58b2c15009e39e8b190e7a1ce41f98021004e2b440cc8bdf2a723a5467e837f079e33c2013c3f303321cf41f983b90042009c1e786fd21c21e1c9c98c56804f164c1f983b907be1bf4aa4887d0e3a000c0ba85930dfa0fcc1dc954910fa1c6c35c87870cca074c09982668043176c1078021012e5c649c783f300a6009c03883df00aa332c0a681810241009e0368021041e0fcc1dc87390e7a009c9c78133165601442e2897880db014c39c873d028632c4107802100a6050c01185c512f20fcc1dc938f0266599a029c20f0042025cb8c938f02660fcc1dc83cf00aa17144bc96670e72008404b9719041e0fcc1e780550b8a4e3c099873d0772332c0a6897900a601b46584053812e014458d85db0b021b0c2034051acce2dc2013c317004e0b4c01040278042083c1f98317012e4e3c00181750e960f3c3544021841e36840288053004e1cf4010897924d20a2c57d819d15d50146010805312f2162c028820f07e60ee43d9909e8043063c11682270042055c19c418f8bb607fc028405380a21cf439c8027187a24bc57e81690b0e005c8138b8500e230bc7a38c1280a3083c1f980510e7225e41078003234a1cf401383b9031e05a40298c3c831f2bf41948afa80a301440c78545041e000c35e8ccb02ae110c36d824e831f083c001817505960d44836861080a3083c0c785450e7a1ce40138051035e45c40bc855d17ea124c5b9405180061ce4325818f02ae0d947b8805086cb1ce403881fc80a3176c2a28157066e053c6ed800302aa1ce45da820f21e21cf4013805120720a0c2ed83b51f9a159cb3e4351800605d416580d8831f176c39e8739004e083c00188d3234a2bf457d8af506a22bcc0388ad3099614d457683cb031d0a3e2ed8c0284cf0cf41cf86c883b734d4352402783b605f439e873904e2083c0018365004e0a3c1f98ccb1bca099c2d0824f0bfa171cae2938101b209ac05a80b91b06134c2be90970a32362a1b2d18303b5009e2ed81db0e7209c41078003051e0fcc6658de504ce009c12785fd0b8e17242e5860306ca1a946018e8f0d35076e138820f00060a3c1f98ccb04ce093c2fe85c70b92180c0ed85db044e0f7c7598e1883b7176c107828f07e609c413382272a2e000c665824f0bfa2884140915d0c0617242e386071fee4c341dc873d0e7225e4352869b01de144429281af0266076cb338b1a83b701b40ed8cb0851f09c410780030d7a0a3a15fc0030a4205d2147c3f304cf000c0ba8267079e537c16c92bd0d46520414782951d75099e15f809904ce173c2eb82291c010afe10783c905b202dc00182bf0cc2197410781210d4a4d0ca8a92d526265cb408243c98d465e8c13a42678132020c39c80030792006c13382d9057e1974b3d42678d46099c13a43c98bb6020c8ae8c03016e0b643518bb504da09d21e2cbcb000e2b821dbc59b286613fa1c6cb6310150e1e8088c8c8033504400c8bf286cf000ca6f43558d0205d21a9d3cd02e90cde19b8345800e235a19bc02112a10c1e115822d07720eb41de894885b30b6475b8174804308ac113800302ea3adc2e785dd0e721a3424e89390bc250cc2d5969f0e02008217ac56728190bc62ed822b26cd0b561788b0885a7025cb8c8055841e000c9c7809700aa0b4c16a937485bb417cae186b50e590b56aa896a280ab176c009805485a70aa4b5382a285834a8440e899e855f111c7134291852213946f58e98852337bc74d428b8386008a141c2d50eed0936bc68ea512e23a12123c47b0caa128211dc38b0d8a3e42110c3b92f81067637e86cb0b024db20bacaff02ea0674b5f96f283b30f24654928e833b2bfc0038c4500e224c20cdd54728fa0afa0c7c5852a99060610184d903ee485a0bac017126105ceb0795cd111e1ae488a97c320b505be11d94b082b70b247848f0d0dde3bfa09dc59d0d0d035e48f800711a502fe115939c8163005c58440af800e1d5456b402597a62fa200fc6eb0ba61744057817d0a8a) (q (ReplayFast.packedGroup 6 0x90e0068227007e090c34e80ed818e03b221ec20b0e7d090e180824f0bfa1a92076cba514e10036006859f0b2e12143f2400d819e03b4121800d0602071c27080f50b4e173412782470b8e17f470c43018c06093c2d54243844e03c414740ed81e2089c1478301087a1a942fe80ed001a094c06740ed81e203b4180823d0486089c89f81c70b4e138409c823d02361b2221ec0f5087a153411e86a70fcf1a6c32dc6372bc9153621e80cf01ea274c31f443d81e2196c32c87e086371f8c44d4301a77e1a8c33f80ed01e2089c121913f038e10f428686710b56169c24e86a7023641349ee86fb0fce0c6c1808776863714ac33f8665026605442a6873d0fd22f3c18d8ea08fd31fa447989f716ad1fa60038a9113ee325a3f3c14d25f11a76105869c8fcb015439f443d81e210f424f84990fc3169c9fb8227051d10f621e849d27b91a76104873e887b00fc2bb82270fc21a7431b8e5d0fca10f23f0c03f044e1f843f2c0c707311f862d58577044e1f8421e869f1cb91f862b985a70c4e15ec154811f0d4e07e221ec441087a272a3efc5eb088e183c42847dd8bd6112c14247dbacfa16823ebc16723a11f56853916a8fa7037443245278a6e5a32162c2c50a4d034e16280d28a0f0b1428343df858a0f7a0bad64d02e91f4616293088c970b1432547cf858a51b20e7c1cf02e904e61628138827704ec0ba43fb87f605d205fc0bf02e910ae162842a86fb0df40ba4187858a061a2a8c2c50aa11f364158174837706ec0ba42b1856205d20a3c14702e91d863b0817486f70dec0ba47c98faa05d209bc13702e913a6274817489b313640ba47c399a605d2239c47302e9000e001817489530b1425447bb858a2ed2189c2c506251ede16287cc8f670b1492447af858a51923d3c2c5158d0af616282bc8f430b146d8479d858a536a3bfc2c5175d135616284d48ef70b1495b4777858a281a3aac2c512b51d4e1628bfe8e9f22f40ba4127824e05d23a5d1d902e905b60b6817486230c440ba4749ac1a05d23a3c96702e91d0676181748e4b3abc0ba471d858a49fa38dc2c521711c1616292648e070b1494c46f7858a4e0236fc2c525d11b3616292f48d970b1483246c7858a51aa360c2c523891af616293688d530b1485846a7858a22ba34ac2c523dd1a4e1628eca8d230b147f9468d858a537a345c2c512651a265c681748d0f0b147784407880e05d2341d7bb02e91a0616290548cfb0b148df463f858a18fa33cc2c52de119de16296d68ceb5c5c0ba4673858a4d22337c2c511a119ae16293d08cd30b149d44667858a5722327d51d02e90b2e16581748c730b14800462f858a5372312c2c5252918461628ff08c1b0b1498f45e3858a4d0a2f0c2c527a5176e16290d08baf0b1442d45d5858a41b22e7c2c520e517361628ff68b8b0b1480645c3858a3f4a0b4c16902e90b5e16b8174847f08fc0ba4253858a094a168c2d102e903460688174856f0adc0ba40c9819205d211ec23d02e9093e162824e84970b1412542bb858a0aea2d5c68302e91686162868c81b30b1406c4241848205d22c3c67d02e909261248174818b03140ba40cb819605d215ac2b502e9161685281748ac324ac0ba45558d1605d2067c0cf02e914d61e790f28a4f15d42b7857b016a51ac3e681aa81a72b1c0698225016e0eca290d743227d0b1e6c78d9b058e35ea285c1d7016e0b62284d50d175a0b248438f548a0f249c0c341a7834e29d227fca7706fe30420adc3eb2772056c201cf3d0dde3d7a1f5d3b912c63c4a1efd3d30c0e36c40d543cb8a221494291910a85df283400b89e485cb142464441c5800604540ba419b9eb63b5c1668f20830707140ec41359af208e208acea51cee0b34744405580a6015409a86fd05ca1cf4010819b03060bbc1e58731022a223444986c30f1242444bc93e708064e4c55a43cb83360b940c18135075e1cf401083cb080625e41cd8a9287971cf494b42ef85ca060c09a819b075e1cf40108a69073625e41ef813307961bf43988115111a1ae43ef833d05de0bec7c58bc487bf04d40cd8021075e1cf4534839b12f2060c2c986fd05ca0f7c398888d0f12100c87e8bc487bf0b9409a83af0336060c010873d14d20e6c4bc83cb88064a5a0c1c73d026a0ebc1e5802114d22ef40cd837f232e25e40c18b8302d63e5c5ea418380420ebc39e83cb14d204d45de88ef03050f2e09a819b0e7a47320cdc2e50e7a008452b8135075e2b940cd8afb0726059c9058b5f16aa335a0cdc73d11ee008452b80032a722d241e58b3b079e0bec87983df04ce0ae40cd833887970f2c0c141358e7a32c2040d5390372059c29f837f07960fac9569345268e5e642aa87050e0621ac09a850b0dea1be42f4808087f7176c1fd40bf8bb602fa1bec5db06f906ee2ed81ba89fb176c40941378bb604da070c5db01c113a62ed9456828b176c0a244d98bb61a2225ec5db28a5040e2ed810288e7176c23944ab8bb636e205dc5db0175017e2ed805e892b176c4c844938bb62782246c5db13b9115e2ed88d488a7176c3d344458bb6297a221c5db14690db62ed836c8623176c18844418bb6331a21dc5db20ad10be2ed88d8880f176c33944058bb619ba1fec5db282d0fe62ed8ee287bf176cba443c98bb6585a1ccc5db24d50dde2ed87ec86cb176cb7a42b98bb6) (ReplayFast.packedGroup 6 0x325a081c73702023062044c23d011256ba080c1070202001c43880e30b1a49a444a87f92caa032456b9269112a1fe4b1e9655112642444488817111a3eec37e8007232a219493e81e503ce154c0b28503079a23c45938af7168a2cdca8b82fb020616145b343cd83ca156c2d584ad250e1a3c58881c115d1040639e858d02022e5c587873d020e168c4a883cd19261b0c20b41018e7a323439e81072996324408084e68b1b041c39e82151fde1634479861195121b0c32d8b0e8b1b302462644e7898e390216dc3310ccd05ce39b817284a3047c08a423184421d141188a4915d60e4c39e8b2105b63c4a118c7450442094439b84e70e7a231c20d8ec90d721b84118970d14862bc4ae68ad289cf1d1411082510e6e1cf44638ec90462290c57e8af113ca1c1c3f94437864e279c370441b864e0c840af812d2861088639b82510006231c20d83ff086e103c0af86e1064e088459688df16510886370815f000e2a44a8f8220886f033c0018745086e139c46689d500ee1df2273c0cf1ada10de06780a70006231c708441b84a2033c20d80a70006231c24285a900463ce47648f371c2217dc40c88cd089235fa20dc003019e48fc10a8003118e1f8c5078f1284a3165c80d87cf0b5612847cc803f070211ec35289d304a11036483883a865f0cbc43043e59af637141668d9a8617010453940f98e6e038437080af0e7a547c18581d9040e057c47994ed15620c9c07c4221918e0882185c0af01c21cf4a8f9618844339ac1938a61164103e65908cc9153629842c688eb22d218ac40d90cd2cbe1a92070c5410b2a07642068fef0b2a08ac23c83e92932526c20d80f901c2197c0cc8a0501920b0a07cc479293608ac7cf92a90d9a02f407c970303ea06ea0ecc0af0b46088423c949b0e7a076426d85411fde526410a87eb0616004c3fd8439109a10dcb6d8f950a5202fc3508ab10d561acc15382772ef20c845fd430b88f21fac2cb83e908365264a4d822b129a12e432e806d016e44fc7ca814f039a0c2a0ecc0af161e1cdc0578c970442165c23c83e907fe1cdc057859303b216cc41185311a5907662c982210b2e11e41f483ff015e0ab4649921d0d864e8c29881d918e20b542738c7f10360bec866926925420ee43734221815e1cf41108c93015e1cf458780af0e7a2e5c2ca80af0e7a1cdc64786110a9216a40dc8c97243a0f9437e8c7118fe59d40be952b03fa12260ab81f31f6202fa110c73d0e6e02bc64b86110e7a1cdc05786fd172e0884587816502fa3162110c6fd0d8614c42718c8f161e42bc84e921d03720b5463f8c7109121e2c17d888d02664d4411092688fd714940bd894d096d1846057873d042a287c30880bd20a518469f9896a886f19cc30896da86170c2c09842d38d42239a057c43705a6260405e83e1015e11e43f5952715625b6c35087f48fd7046c067862529e502be21b82d3017a414c08d80ae886f10dc33985cf09711a160038173162627a48d18a468aaf059c29f855723ed161e0ab80112b6d10de39b82d310e21a1421b843108721494288800707c208ac58d8ad702e649a40729195148e223444a82d504223eec3fc89e92c7a0094788823d0b6e161c68980c90cba0b0ca8b913e8b0f2c4458987c3133e161c2038b170da61faa438c00718291a1616987371f3e12dc2b2848109761a3c43886a10d091fbe524821113d51a162dd800707c22c6c56b83c32eee46543f78b0902e6291c10889e92c7a009411e8ab9055505ce0038ad7163605cc34248718e6e0b4c2a08549000e1a14523485b81e6290239ace8d1d22122c7454685800e2c6c58b96e515ad0b4e39b8c1905a6152410385bb1fde15a492083b9040e15240038b1702f2162e8f6966685a7001c1698a472f8a2c32169cc1905a61a142c58007162e2c2c1e092ae8b17001c2ca8541148e05be0b78b0a85a7072c115918f017a03e42c582d30e6a215e00383e1148e2c4c45682d48e6b0d8c36d836c8b170f5400383e113de162c2988c79196e1cd446f82d50d1e0ffc17d916d1cce0d3c9898d8083b306e40ec48519c223ce40858e36908f387c70482cd1bed211623c867b05f1210e3699778907b005c578483b8166018489f47df805a1f7a415c04d20e23dea414c2250769209e339857c902b3494691857c90270bec0ba480b85f60ce2404cce9002e2cc2403c7fb006a02823fdc05719f51fd613b82a700491fb66958d668fd71514bc790f5220d1fa635a87128fcb068c10e47e186aa1aaca19469d8caa18042d0465b827a5bfc4bf463f99ea001c5a442438bfa18fa0dacf4d1e060b2478e40ed8ba211ec11d400d819e090c113867f018e00fc1cc80ed023e15343f28609001a06d40ff400d84861f9433e867f001a00fc2a6849707fe089c063839901da047c10187370b3e1ce43f08a9d0e5a00549e190030cb63bbc0e086410e3226e432e84d31fda06dc0f7869d000e005c548887b157d1a7644d869c8fcb090c33f803f0a9a089c063839901da047c2cf84a105ea11ec396865b844e1b041e481b58c6e196c0da454d8b3e173412782f52a79090e0068227048608245d281210a9a03b2121c2430e7e082c88d85150fc903b6006803f044e03b40fc85cd0602298a3f2c00d04165c3491f859703f21a7c80190ec8d3b3bac7818f1d1fbe260a2a6c059051d))))) (q (q (q (ReplayFast.packedGroup 6 0x43475d8e5f064a3c4a080ced71cde0c9479c40e19c5e38a41928e368003017c39e842d010a0384083800f154a028402d8807014e09c40ae805d05a216ac24285a3028207247188e2f1c8a34fc0008e470cba04020e4c10d1eb63b5c77a91b70f3e1ea480e8751293e2dfa0a0c05b0b5612142d18e351d76366c7928ee10be646dc3cf87a9203a1d44615866d1e4e1914080c5b913b62a02053c107014d01760ae85ab010a003c02f873d085a041c16c805d047a029e0538101124a382202ec15d0b56003c02f842d0442050402e89251426382202ec15d0b56017c216822101c20324083868900ba0b620a0c27105b23c847208f5b1e0e2494324829b05423bd44258f5880bb057411e85b9020e017c3e480e101920e642d580850e6e10b405082a100ba4b14352814118922e7482d415d80be10b400780850151038602f842d010a034400780a9820e0c4c5524085815219c433d80e1010a151c02f87370e7a10b408385970b461a543d7849d093211ac23385050f6e145c21981c9209a110422195950d6a434c0ae833d0eee10dc16a40a981c202140078fa500be1cdc39e842d020e02a4352974d0b9e28541f582df11e6184464b40f79b1e366c1648dc481c3021408385970d46190405485050c5e1542054c47d0ce603da042c73700be1cf42168085046203242d58547001e041c2cb85a30f920344070874f0c6a18ec10a81ef0152463c42481e708ae0c0c0c082d10f9a0ce4369947b013e07c4085ce331c0e042c78b40a98b461cdc2cb805f0e7a10b400785470b5603240428231020e1f2406880e10e9e18d410a863b07320f5c0548683087656cc23d842e8153165c216854701a208540f785a30b2e10b42a380d1042a0f5c0548519085e091c231834d10a102a62f7913f02ba02a469082d129d508561cc848d1f0e063c2ba857901521284ba6846302ba3bbc134835d0dd24d42070c10700be1f2406487370e7a10b404285ab01a2003c35080e1091a15e4ba6834d1e26041c0f840e187323e942a3842d020e165c2d181ef01c24104233840f05a61a6c10a8fc285a7041c2d1861f0a5208561a68d9b03e30d2c50741e7909234f2070c01509c2027c7e18ab308dd021606485ab001e3e942a3805f020e165c2d1864105fe1f2406881c1227e0e6427081c71f861a6c4ed923a801f017c083859703e207b400785ab019202143e480d101c2151c32082ff038244fc27089070d323e649148cef0822114c7e740e1801e021402f81f503da07c407041418b2e168c4fa837b0ae211ec4ed852881c3050411e80e08283017c21681070b56034496380c90546079c1f740e180be1cf421681070b56034496387c904820b4c10a8a97028203844fa8907081a5762070c05f085a041c06892c70f92165c2d184db0a8203847e187b50d36114c7d14215842a3842169c0c90e6e0b442cb83b3075a15dc387871107f63dc4673837a842b3c4c0878f3881c316ac352863d0c6e041c3e480c90e6e017c39e842d0b2e168c0f380e105b253ac068823d042a0b8c00a80630926257ca18971f05ea091c1d9842f05a50b8e08380ff037611e425a852306d60b4e54b831b1e92043c78a42158b56032408387c90d4a038406894eb0e6e017c39e842d0b2e0b5410a80ff037611e44fa84b52c06148ca7a836b28562a5c17142158b2e168c00a80631dce124c4af94312e3e0bd412383b300da10bc3598a971c1e085418e40e180be041c2cb85a301c203fc004806305a6128421184db1f463f442be865f085d0b4e2b8847b0186124c03686b31ccd079e31e829d00c20b6407f80e181c227d2088c393232d02162cb805f0e7a1cdc2168085020216e406e82d302221dbc01281e71622251452342d3820e283c0f3c007004a0d345448c8d06561e0c47940858b72041c02f800f0f921cdc39e842d065e034411881f503da07c42cb85a303ce0d04169808508d20dc424b857d0696226c5078d9e85a7017c39e842d020e21242cb85a3010a11a4237849705a615f4206851906d50d0602f873d085a0d041a6c025071e0e4c544434180be041c00787c90e6e1cf421685ab065e07b40fa85772e9a08c40f3834106970cac5484341962e2c6cae58b0c8657001c5449197192d079e064859706960cac3878711120e079a195c0c907660ec481882b706550cbe01a89bc86570c0c0f342e39c1e380c10acdfd069a384a0f3c54706a25f2a007c107001e1832080c107065e001c6b6400f80be07b40078107193503de35e82d8801f017c07b847929361cf408385970c1a003c35e877b0082111426f8cef0d6a1ab41a0832b05a9017e39e8101079a11e408385970e6e08542a4911b03b2079c2d580c901a21f247cc82d9082e5b6c80183e70d42017c7cf8523087213a40a7905b083a53d441483db26520e5c9b78e3c80bf136c2a485a30966241402f883b173a560c82d41e788f20f340ec81e708f2526c2cb86970d3e3e6416c87af0c12400c17184d4882f0f3423c949b0b2e16ac0648f9905b25b6c30490030d2e0b8e421806c842b1cf41718f9f0a22085488d42e381661cf41e684790b2e5e5ca9a869f03b2085430682e305b10f362a38fa508620b4c4c0846e85c73fbc1bd41e79dca344a0c6c6fd0a7a06320f2c2e3109d059604e93ee82072d840038d068203040c39b81010e7a) (ReplayFast.packedGroup 6 0x9b413b8c2c83470b640348727000617fc2d09591016a1a8c39e80d90dee1c1401a81d1055614d413682770ab9067e16c80690e4e08c2048c343016101a616c809100065e14338867b093a127c3d786a329021ce439e82c70d6e4af40eb8343067604cc36387e903320e8c29a83f3042e068c0cf81a50e020aac8fe897900d215720ebd78501620854193870123c21dea0d3c34303e10246110834304421cf40108003058e1adc16c81a706761ce435180910f76192c0eb947f06ae01c415282750f29075e1dc83cf06b609a49254091818e19c404883a3074241320d3c3f3007a088439e802100060b1c35b82d9023e046c9b892bd01c2084c34f87390d46256415582550f761bdc06c826b016a09dc0eb81a702861e520d3c003284e14d434e84ff034e11ac2658a2a84ab1ce4118c48500a902463f48090844302c40108215862e0c84824832683f330d45cf41f1864e02c20f4c33b0161079e7a7816582ca3cd20ebcafb00e215620e4cf5f1c3e0a6479e414f8006053c058947f0bb2192c50282d88343192c30b40db8ce619dc06d82ba831b2f345904173816e2b0a0b7c0012f0902c616a8ee902de02c45c8416fa6ae01c462e41658dde3d2a076c5c901d9057628e83ca82b30c5c79540e3820e038a0aac871161d053e18b830c8283522c16c4139805a1f72081c11b2f55040615e800281cb2b0c00140e183d20cda053d25f066d021611686af00d901ce2ca882280bf001c3c9405183ae19d200ec4e10d25004602887370002017c2a48073010a1654bbc93e90d723fbc103801d002203847e280071a9221c40538731111a42d4b30961d071e2bba070c157108616542a4836f1a2e56dc19c96270629029e00383e1141e4f6ca918adc803b0074964401180be02142ca85492832017c03980850b4600042a485951086545c053801118363fbc0ab8fb109b65a0c112913f01ca10cc31a846f03420382072c199090601b2070c05f010a01cc7f78207223201442c786fd02ae279cbbc86b9108600044c994892ce249a444690b50e2e199435240118a92055c2ca8fb12ef2136c00085a302fa0bec40580110b0e08947e2962f049e12240c040a782ae002400996832082022c6cb9627283d021639b8007010a2c6a047c5672729021602f808518960ee418383f8810b21c437e807300be014439b800707c20004934888d112a42d43fc961f29f2208cbc180e5144a58f457c823d25da1f0c35187731af901ce02f8051000e306c2c7808500e6023c3618531196e2c7c5a990c315b1023e2c7800716522d1c362950521860ee4900882280e7017c2a485950b76165403980511836163c02f8549040e029c047905b13ce1ae408083c32a0a36d4332941901c104060038ad910e25412053c6fd000e1fc4280838515b1023e02f820710e2168c39b805f0a92306c028858f09b6081c0cf80a7020205542ca8073020e001c00092692a0a22543fc963d15d63f143e18e150d5a023a080c6b90cca50d43f08db50a520ee48c49118814f017c0a791c902aa081c0398c1b0a92014400380011b2a32cc56c80e12c1e1a8c99c88912a6611bc40b80a681c3017c1038073020e306c028800700022b641e1960f1122225440b87f92c7a2bac3e1900512aa0594053cb27084e574a042c07300a2306c2c7805f000e53ec1de9505213e2ca435c905b029e3fbc10391c92dce2b643e9892480e7306c02f85490316001c03987ef13d603949f48ad90b762ca40bc85690b160ee49204073800e0f841c28bc9162e4fa454c405f800e1cdc58d805f0002215a02fcbf11846017c0b9970d010a001c12a83d500e5021602f8c1b0a821654003816e80e715042ca836d231e43cc2e48fb10bf61b6c05e881102b20544ac5871915d21e0c588405f9836312c00383c11616001c60d8b1710c613ac09983c30e6e001c17d90cf1482096c9a84051800e2c4c000c00100a201cc39e8a1e80a31cf439b8073192e017c02881670b2e1cf403987370dfa021462c8b31253a200c2a0969a810b01cc02f818b010a23cc1cd873d00e62c3a042c73d00e62c3c02f873d00e64a8c630805100be059c2cb873d01e61bf40dc8f8f077215040ef8073010a2fa4ba780c7023e1afc35c905b06c6097c9c5408587261e0c5aa838680a301cc02f818b00a223cc39e970d00e62e5a028c73d00e61cdc64b85970e7a01cc02f85a3010a029c10581cb019e446c28685151f063dfc1dc81392f1a0142053c39b15bd02162cb873d00e6017c042971515be5d4c5e04085873606345a640738e6e000424286850e6e001c58d80732e1a314402f4073800e00044f4405f8e7a017c0008737090a01cc216868480e71cf402f800700021cdc242807314b21a14105970d2236038428a83b9077a3e0c52640738e7a017c003800113a9017e0008a8923462a62000c05f0e7a10b40428a89010a000491f8fef0e6e017c39e842d11e601cc081839b169901ce7f788f3247e041c0398ea11bd2131c4038b5107362daa042c05f085a0004053808481c3001c60040a7800e48fc0838bcf014e2abc52340a7900e5bf2042c05f0002446c28a81f90af23dfc91f8fef0e7a10b42cb896b015200d42d584a108460ac4053405d9a02001c5ad400f8f4e063a000c05d02ba0214007805f085a041c1688aa500020c5c96280e10202)) (q (ReplayFast.packedGroup 6 0x8b4155863d1fc2402c15f82b926e9040604886af045a000c08082d929c20f9405b820d07560ea456181d788f6075a106c101057d075e2e4857d01da166c36e41018122000c393849f093a040483386b7058e075c82682472b29075e83380690412000c95e80b503da1edc351820d0412000c21582ab03ae2a9417741018006040418a81cb00d1040624e849f012217fc39383f1045a000cb6e80850d461cf44228ecf26561d340d28743066a0bec080941d09f201a495e93712902145410483130442075c17784ff002e132457b4101a0ce0eac8264091861a009c001809109b6166c08083f1042a169c104849d2b0a00f436391030c1a15ec9414215861a085424e8026842b01a4001831901220c34013859b2206143c00180690cae136c3544101861a009c048859b09b6000c5b680690cae1274881850f07e604041cf86b50d210246162873d061a000c04883f3042a53b403492bd07a60c3c18d83052cf20d0a048c30d29da024218dc72f03860e72048c2c5000601a410482150d2a59e4048430f87a20f4c187410187e60e7c080830e858b0c34013849f05890c661d58676858b0c34a768027093a0b1400186b700d20b1c12392d5209a1c8c3f442c58042000c2b4831500d2081416243158af615bc2ba856907521a42186c2d9057e0ea41d580b700060f94a7081a7007a1dec2ea8021113a166c413430783260a4c73e42ff9cf21c048f042e38872089216fc4af0d350b5604b871a84bb0134838825c85a719fc01342cb992a005c58742c3858606fc65e42c39a222b7a15ed06f05850aee5988b3f0fb22b7a158c12b25fd0a661c2837516610a4627d81dd218a549a139c5910a5e4edc200882084d7194c3894269844e08ac16c425b880a1cb212ace491c7e13947144223811a0ce405841f18e1a19e20d1c7210e25068601f854c833f20f461441659a0a1344a094125816e0362046c3192bd1021e75c8c471dbd016e0a0804f8cba194416c404380ae44fa018c031008e136c9778043060200c426d804f292a010c2e682d1044e000c3048d9b1a52016c30e808680b7361c13e8024809f00c402185cd09b64bbc11384e109d2033c00184851372137402d808b009e15d42b985710ac635ac6aa8d391ab635bc6af827b04e5010e0928031008e089c270816500861904154808d016e44fa0b2c1250062136c977822702ca1904154416589c2023427441258a2e143414e829b08dd021e35094ea809f000410e404389b6109407b40319b36369c0188295052609ec6e08d870c3a27146944031833e00c4021804f1ac60b4404381031b1e3edc69f40879a5226c46b1404f80860b5c6e240438a1a010c28b8466808700c402185fd0c82093a018cd9b02ca021c199843f044e068c0d08d8f09ba013c6a68db71a7e37146de80310be20acc24587ff0f71013e11384dd04460b5c4888639053635346db8dc11b4a34fc6c3803107ea0494056804f139d068e286851708d1021e6cd89730346089c27085170a1a11a42338639010d068e11384db0a2e143451284691b7a13740868d3e8343067ca434087810e0b2a0b2c5170a1a0684286851708da17f44db84df09b6146c7e086e309b625cc4d0816483434b34233419f8ae2145c2b1850d094211a4233863905ad05964bc8abd000e29520a7c4db256502964f48a27010301c400b811280a7069c109812d064202c2013c003010200d406c80b92f0a047c35387390d3e12e405293bf1222009c04d80531d4213042658c98814b000cbc28081023e00d43d983f30d461ce432587bb01b2008438286f700d20f4c1e890d92e7e0d6c0a785150a4a029430b9433295a119a040c19f0e722eec00187bb2f0a244439e803f01b202d49df948700421bdc33286a30552334410483f100a609bc03881f10342059404041a18b22163c5b8419f80061c0c39c87bb0c960684bc2819f1b9201a20d0c657050601b401e85ff034d067e00187392f0a1c1435b82c700d2082466883f3024217541e881f7034e53fc0d141898522393a034c00305b201a439381a1033e1eec9958485093e12740d28055031106960ab9596831306840cf82d900d21c9c00187bb0932526c24e932b0d464dc439e82c70d6e069429a82170311075e14c8df28313000c3d3869503120884917854f03ad088615283ef0a86189a0ebca030aba48bc2358ddd1416131450441a58f76174c2e882c70d6e1c4c3bf904c83430b6403485ff0e4e000c16386b70dc21b740d086ad093e08c43638d7c833f000c16c80690e4e0b1c35b819f0346069411882d900061adc16380690e4e1cf40cf81a3034a00842ff86b90cca168432a857f03ae07c4040c3171b6a27445b88ad117be54e40408cfd0a6a33c20f8c3b92dba4a5a0ebc2d900d21c9c39e80030d6e0b1c0cf81a3034a17fc2d087050dee195427684f30afe008435c866500e21bb40c48529084e075c6da83b92dba53fa0ebc53700e215fc35d85af0286177c41a8839284e4cfc7f583b90aae2efa0d2c0032f0a1b4c00187af0881068e2ff943326424134325419f80060b6439e8069058e1adc2b4857b033e1b1c2d6849d2b2e068c10b824c834717fc33880850671067e00182d926e21a8c034869f0e4e1adc0cf80530346132c26080b50af615e42b4800301b21bdc3a98071006a5bdc28882ab096a) (q (ReplayFast.packedGroup 6 0x1f9cad984710cb2271c4148a9d087a352a0e4c06b26b905ce792827100ba041c3208639053a5e4470f8ef71eaa013401686a11ec63d6c7bd844920e102063508f6280ff01740408f2504e2041c176823d0f8a02c43ad807f0c820a8414e97911c3e3bdc79e8f55009a00b41b9825680ff3c94083827105da1f143ad8081047a02c40628241007e01747af80d71c3e01fc21f844b08423d5206bcab91d490206792826904e201740838edb05b202dc06b8f5f0bda05cc82c8033005600bc7aa8e1f1ce2025c04d83fd02322ae420f8ba51fde02020b9c0d71ebe0b6405b8f2500ba1ecc06c81931c3e010472285cf1eaa21547b140d785b23b6c792827100ba041c31e864125ae3d542fb803320b21ecc70f81931c8a3d6c22480a585d652bc4d9407f80fe0e2c79e405d820e00047ad80a51db6033c53f8e1f0056035c040818b1e4a0b6414482050d4205cc320805d0327046c752405d9ec601f46e28dc71c8a344c02584a500f201743ab875d08921d8c3e38f55000a0bac24d849707861d547a64173814a3b6c0678a7f1c3e0b6410286a11ec63c94144807d1eb63a9408d8e451a261294073cc25000e2bda06bc07d03be029476d8a7f1c3e00ac0678f5b020e371479282d901ae0a2408d8e45009608143508f63094a00143b287630b7e1d6c3e0807905d60e0c0c940d7819e000416c81210bc619cc80340a5819e00340008485020e29fc70f80a50b9a3d5431780811ebe062c0e4899a814b29fc70f800d1eb60004242810704e23c9403e8081031602940568f550892266c03f8f5f0eae1a8414e901d1ec63dec77b40ad844e033406380d7015a400a06bc641242a3fecb10814d208102b600089010e7d0296067818b090a041c33e82d50f9e3d5470f8271133605ca040cb0700fb1cf404883f100fa02040528f4c8103020470f8f2500061a9c722810d1eb502067928081021e3d6a040c07d0e7a289c03e80d701220fc40408f4c80fb08b40488f251e7a035c117807d055a041c00183e10236047c1678e451c3e1efc02582930f1e0bac0e987c500520644bca407d820e024479e8f2500060f84785811b023e39147ad8e1f015a012c14982eb0f8a1f043ad876301ce12947b186a11ebe113403e823182b61784738422d8e72000c00c82d9044602dc01e823101b1035e39e8739163616c458c40a995e6001c61040698e4e1784a7686b7058e08b406b85ff0b420004995833504861cfcaca80a900d1090e39385ff045a168424f85e10d8e090c00087270e7d08b639385ff0bb2194c33886cb09e61b7206bd4ed0d46178411687af0486035a116c7270bfe168424f85e129da0b1c35b806d0d5a1b1c1168243875e01a2116c7270bfe1684110c0010e7d035e114933504ea035a0c3c59d2486134c2e081870d6d05ce121867d1ea64efc7af803f049609c47918f59044205cc08d811f1c862e9c70e802d120620044d94221a77e090c7af8f2305922ac47844173807e094c2e481730499069e16c80b70ef6069a10ac2190229083619081e8840b173c35242018512222475841f987323dfa0f2c61f2b75010e01a80b30085078e17482b28183030415e41d78432003410e41cd8ba6172c0ff8560838b00ac49641898a264c620a2c011192d04be453806c8037006c33980db0b8607342be4113a8321542080c441004d03ae1cb889b000e005c40483c70c7d03a60748e251ece112c7b540e981d2388c2268f6881d31124157400581d2001407540f18d9e1b5403640e585b200fc335824302b5037e16c879d0c5e181c0ad40ab81661834078913e81530f441d64091812253b404880b70456000c08a94870d7a121405485e101ca17442ec865f028a0152054c003012202dc08a803f07e603942e4825301520cf41cf868c8153000c08a8091016e0fcc07286610cbe17646b2822b290e358c0eb85690ea9024600186c9004e007424e84851d124d5473b8ea11d263a7c48882711d2a02446f482a105363a8c74085eb088e184c1a381e50c6502461388ea112ea00b422480911d0201341a3959f00f50246224802d04e20a7475185eb0fbe102475384a31fbd0076048812f003200fc11680b5227e000c0db8027003a0b6c24f9585277e25e43d3873d004202a400684b115262c648ce87871fd62e7c0b384f703c502a609782fb1baa0742048c0030032009c00e82db093e561424e8499277e2444116809105f60bf4054897912e615f432a87390eed02a6013849f2b0a1274001850f0b46147c0548013201e4bac1f8897900e21e9c1fe8189152502a62d285a7051e280c6ce8d4f1a8234246df40918e7a00640018027003a0b6c24f958512f200fc048860d023602aa048c6a301521ce404840a98e7202a2055c027093a3aa2054c0030032009c00e82db093e561405593c3093a126433280df07e2085c2d382010a2a146c292857d08ce1bec08080a9233e289a080c1e7014a327c63e8cb128962a52055c0030032009c00e82db093e56144bc849d007e008430686a30d3e344c12a89791d5200841f8820503ce044c0fc81c301c502461188026803b178435783330e4e1b9433e83b68033024435780030032040439383f3015653b403483d12e7e09ac00e4101838a006604883f10202009c00186f72f0a047c39c820d108e082439e947500060afc1838018841b) (ReplayFast.packedGroup 6 0x1ec034800307ca0b6403e80b7001e1d0c0048021000600648b68e670672175425094ad003659e2034c0030032088c034820c80fb01ec00780b100120084001801922da399c03e8321011a057c27a84a10bb5020678a8ebd1c15002600480190006088c1068069007a1542005c07b0759002639e800f0006020439c807b0152181c2c4824f001600240e586688013020400180a90c0e093c004873d001e01ec39c858922da1e842f080d30122173410b81a506464bcc767886704da0a04618864281a71f3c00140a98102000c01f824f0bfa180c0018ab102b5029648886c8810301ec040873d001d02060408365007e0244001868b15620eb4a1383310b8a1cf405290b3220e499c10b40a580062ac41d6801d01020d942e293b9066225e401f822701a61c3c38885092006083c0ad4081807e000c33e93bf0d822ac435e978527720bfc0404071800a396c1648e5e804f3bfc1648f12801f0d9c06b8071014a009c134807b0122000c01f80a900061a2c1048185001d035e001802706ce01ec0da876b0006009c1b3807b036a050c17240a9a52e06d2052c027057d0206284866f12f1009e0018027062e00749df807d811a01a4190402785a601ec03e80b10d3e1a8c33280270286115464493930b261e444439688804f2c6403880270ed6079a013c071161a009c24f849d1222089c00186b900d202044bc86d30a0e5074080852b2576556c14d876b01d22d82040c5810a5a556c4348b3c80fb007400181e900d2088a03dc3f1012101e623c949b01e20cfa033c67f05b101764318d5280870c7c736403b8e7a004450f403783fe1cfa002c07d000a019a017c03f01a2189416c4005800a3c947ad810d1c8a043c70f80011cc500160028f631e4a3d6c0868e45021e387c75282e71e9a09a4021807d005237146e387e50d2a087410d8f3d249a0f8c3508f5f052a067c04e87b502ca06a434b86990d6601b41208f4506ba0a92002c05d00763bdc792805d005e001470f8ab707c2019a002c037000a1a3c31c86a480bb3c9401b8f5b000a00a4086803f0c1a391201dc02f000a1a3c014835f140100de001868f006e387c3528005005e0a84012403780f23c92017cf2504e200bc70f8f3d052a09ec7af94b91ded00be03d8f24805702f40fb83a7077d001676d8f3d000a0a1c7924005800a00ac70f8f3d014a3b6c01480371ce200bc16c803b010217d402e82391eca17dc7aa949509e213bc08940818056387c002889f1dee3b6c3cf901d0692047201dc2d91db600dc738802f000a00ac70f8f3d014a015c7ad80291ebe17b4307971b01621e943d483430ef220c4319843f088e3d5401d860508464b3c17884e30316048c0a440379e7a02047af80d70f3e0b640158e1f006e00140528057113e0bc477b8123025a3cc41a382590f5a02a43e582f681af02047af802b1c3e001479e80a5203a227c77b80b11e7a001406b83351e6226fc79240d781c2084c0214081800a00ac70f8f3d014a3d6c76d862b0bda183c05487a9106218cc20180811ec902a676d86a70469029676d8317090e0c9419b8e71025a010a040c43f088e222c7aa405d9e7a3b6c10f925104663d547af8dcf064a118c02e402b9e4a01e400280b305b201ac347802900563bdca9389210bc6175c33984b5218a12a4288877b2c4e01f407c821c805701e40028edb05123d6c087802b005220ac2248f5500ff010430640799eb6043c0018066800b3b6c7228f2505b201fc70f802b05123d6c2528005122e1f143e087a3105e16f4a5540059e4a391405b800501023cf2002cf5b094a0424025868f005201e43ab8763000a077c51186732db5020601481910ef639c203fce451e4a3d6c34782d900fe344c0148a2280ff02dc06b406780522a62030c43f111501764458e70809b18bc16840498bf20212019c27d009a1eaa014c049005200cca5b81da809329fc01480611e4a3d6c72280670092387c019805d000601fc3508f630976129403d80e680ff387c7aa8f5b08923d7c23582970151017602e86f6809301fc014803303b629fc03f802900ba041c024806700ca387c7af8f25052e371c7ad80811db60b6410281c4810340149778189207901fe0148033296e010479286a11ec63d6c53f8e1f005208a4019801500c2256472284a517de01ee1498f3c80533bdc0b9802904fa3c92014c033020e00a403d843f00fe3d540408f5f089a3d6a040c05d2f2101fe2248f5a80530134016802b00523d5476d8e71203617341988f3d1e623c941a3825680f70134019810700f61d7c418807f1ebe04e413c828504ba3d5476d85e9008e3d947f396ee80ff041c792882b010100ce02e810704e23c9403f8edb014a3d7c31e864125ae3d6c7aa85f7006629fc70f84491d4a046c722804b136604d43ac87fd0816138c18b8f3d1b9e4d7c24340a594fe18ac03f82d91c3e08140c98e4500fe3b6c0158f2504e2217c928407f814a08f403f80b1070a3cf2052c0a502e729fc70f40a5814a08b47aa40a5839205cc02e8107200a10fc35281d31e4a09c42e780a5005208c2116c02d02e63d7c22581c91e4a09c408380a503a7064c72241c980d605cc7af803f1e4a01746e383e1000e072477b8f3d07c63a947a68f5b0d4a11342e781d327ba2c420e9c6a504d24bbc802867d287e06242a188cb242a)))) (q (q (ReplayFast.packedGroup 6 0x15042ca94190456008c210925d0b96035420d80b081ab0d8c0328fa3236259c2050c02302920b62011c00100461654977856501424a2c73196068143000401185650b3201f40798e6309721a3c05094e7023e039410d8219058201ca050c0230aca000401f80f31cc612dc21c85250a221654bc280d51dda028411e91e10b6e06ba079c07d0046000401f85990afe16a407994e7028a1c7408d80e504360864039840100221b0c0a1933303fa18c4080414581e6008c2db812081e7000401f80d50166008c01d85b712d5008e000802301e605120c4c2072c7503ce01180f30292000435287370d1e046c077d4e71fde3f54072807d043608641608822807320749504023804605bc01180f3000200fc0779533007103be08f80ef0b7500e68028ba700f9008e07981490d4a008c000803929ce463c1188025299a0a040c48eec8463008c01c81cb29ce03cc0a486a50d321a5c11380010b46090411f832909020352001c0031a3d0176001805c81d7000c07541d78006075a0c3c003030d08be00182ba845b000c161422980061fb2111c003053108860018d30843f000c1ac418d8006063210ec00310b5086e00183c482ab000c0aa421980062f4210bc003127908560018cc48427000c39d420f80061dc2106c00311350826001871e840b000c2d9406f800601ba0fbc0031b2507ce00185c083d3000c10d41e7800625420edc0030431074e0018d0e8393000c68541c580062aea0e1c003158107060018b3e837b000c66e41b780062cc20dac003169d06b60018b56834b000c474419f800623920cec00307b5064e0018c8e8303000c64a416580062a220a1c00315bd04fe0018b96826f000c532407580060f7201cc0f302921a9434b8023044e00e4120823f00ea12dc17182f880eb008c07981490d4a1a641138039026e09040cc81428073000c07981490d4a1a6434b8023044e000401c84310a8e4a2c23392ef0c12406c03681f306060f74733403981e605243528023007201d4108963a80eb1cdc00880750d321a5c113813f2faa0924a03819900da050e2bc885d030101d6001803f0d321a5c113812110ba084409f8249033201b46c981650af2501a01cc07d01e600e403a8631004901d601d807d000201d40124039800200e47664075800601d470696f905c2323a011c003029200045c080232f0a539c0a14023800603cc0008023031201f480280250c622e9c77694e7023e0f6c02e8eaa831300fca998fd51f3a047c06a4023800608f42d4802300222c3a079c00101e6062c24081bd000603cc0c5847f0af215dc0008189200a01f42fe82270292539c0f0864304e20a84a43806d03020f6c02e8055000a385c7818fb71c79062e35084b881e703cc0008145807e513a079c003031218ac00094e70e6e046c7f780f3078a313456f85b310461c7c2c893328037138400d82d0827f000c0588001035a231c0a288f3027e49620c4c00108623f5435084b50976120401f811b01a90526351814880e31334038418180060ed41d9830907b905ce13b82a700490596181882882930524a99807d07ee2e9a0a4c001006a1a7c07e81491cc63c643e48958829305bc07ec119023e2f72077c0d90a2203ba06dc00308a203f452740ad80062d5c68d8ac0801b000c006867f04410036006856f0aea15a400080ad05b2036c0c08003042904ae2e782d881b702b4006816502e6052401280b501b604ac0ce8307108d036e16c80db0752088a06dc2d90ade15d42b480da82e7000c006857902ca02b416c856f0aea15a400081730312080c2e786a50e7e07040c5850b19820e9c1ec888b00dd062e00180ad28ea05940b98001001a15e40c482030ad206dc352873f0382142c660888b00de21c40aa89290f61062600182d90ade15d42b482190303072c06d4173815a04520b2c00d016a0c2a056c0030b9a19f400680410af615e4000816502e62174364811f015a075a0b9c00300021a9439f81c1153a33020b2c0b514e5052624e82688227000c1104037845256e41459092801b00dc24e80c7022600342e182d8801b000c24e8037018e044c000800d0e7e1c340f8814387b601740da413980061c8439f412383fe009a01bc1231562048c2e68609044e044c0008139000618dc01b41398006044c24e80010e7e04d6390815a825b000c6484123893a01042a84113893a044c1f2811d89b600c480141138006127424b849b0afa170433e94e08133026403e40df847a0a9413080bf01bd04365d3810988d601f204ec09d00f9040611e802481d3072c1ea90ee81cf09d401240e5800603ca070c23d0555037e11e840705b1035e0018c7e81a7000c66c8c7e8153000c54c409180060f5c74e407d979e01f2046c419243501f60018c8c80f7000c10e4071827a09ca034c5952c750096001802480ab3c8470484491e3d00a600182ca804f000c39f4021810a060200ec0030c9900660018c70801f05dc0a681b08017000c5174009961e000e00c8003290e1ce424280550011000e005800301be002c00180e50006002c39c80190e7a003c03d83ad0b12509c11390f306620c0c1228071003a1a9431b8021033201b4b2595a6803b000c00c873d001e01ec1d687390b121a840ad400b8e7a003c00e800a804325e439e80090042000c0148027104a070c6d940198e7a) (q (ReplayFast.packedGroup 6 0x33400d80ab0076031c07780fd0bc202bc081401b814202d401d81f3010e006c061c0a10d9102e605080b50076031c13481a107fa1b2401d81f3010e006a05ac0cd0142031c05c80b501dd02e6050808705b21b0433e82f50e5902d63358114814319fc016803501b20a0c06186031222026c31c94a5277e07cc07980b501721bdc38286a7021a021c39187271ee6061c28d9679014225cc73940c3810e030a086c0db0e05040e10e8007042903f604387d10e5a178497c83de81e7025c3d040e783da07bc0c740db844e08ac03340bd8ba6137c11d40878e56167c043802d017a521c08f86c8817b167cbc240878e561ca40d380870167047c01640878e56045203fc21f1635015610880a88097152c03e4041800e290201fc2a501cd00ee16c803b108e02dc12887b6807701ac01640338402021a017cb15000e04b2016c02d005e010424e83f70c02109426d85430e06036405a80b90066147421980f30d02490c07e4033805a00bc24e978507ee10942a188cb009500c60e9800716d100be01686a3021900b601680a9154a00c4bc2860d005e239c3434031805a02a455280b300fa00c435e819a806300b401880a9154a02cc08786bd108d00c60548aa500fe0152016c031001a012c9ee802c806300cc01886a50c82012a018c12b006600fc018803b25de173433e86091f56150c32081f30d4a412c2e780bd03e6036405a869b004e52147e140bd84d21cdc2ca80d91ee6056c32c81992b2900ee08693dd0c5d00ce0168041200a036a016c07d000a00b40008055059a0b2401d80330206521c76a4033a90e37da016c07d009609c4002810d00aa1a8416680bd000a0b3403e8271020e0464224802d1eba066c14e8f391dea2adc1c88032823301f413881071ea23d5c76a8647053a3bcc55b8615000e131458c41038892521c0cd40bd9bee0a7405e811b1bd1040631a807c81fb165401340f38ace194c0ff87da81df167c0f8872c81ab382406a8f2281cb0aa401240bd9bfe388470d89771bbd029605293628097041c01280bd0236047c077800501ca2594317804d01fa1a84081804b0232382471a80f31df1012e7088e370096040208cc38f0526377c0f18e048207388479382931e7d03f607e8f20820338dc77f87671e7d03f670d82931e7103e601c84cb001503ce025876681cb02f4012811f01c903be48886a312c1039647f80e51cfa3822072c293050e37da05ec0251d12039448886a301790396744802501ca37a407786a51d4609fc6a28e8081df03946f480250d423a9c077804d29723b72077c0050c8e3a8408c8e2d0d923a14067906129121ef474f875115510396744802500d60a5c13e8ea31d02187480f812081b7049416c40d588963c7a061c6b7058e1c8c7b940bd96ba39da057ce951c9e06446f440ad827a1f5a050cba50a41024e218807c80e700342d540718b3a007c12d40538a8e01f201dcf051e0e11242238e051e1218e435182d8807331ac0c9402380020524011805300e200ec16c80af023203f408f868f0e6e00e425b856501dd00e67f794e7086201f410980e50436208c10280392c6501c6038807d020e014c000854708625b544294071887e041c029802302920004038816f1dda024c3e14071887e041cbb14065872a0502029c0bd00fa02b405080af00020194295854911e61cdc029862b00e200eca738073043206b40e481c3042e06e443d407191e601cc038405380a6028403285110d32267439b85150d1e008c00081730b6a16e407781d905223dfa039cc3b0d8601ca032c05300ca145c29185250046168c35081730556424a032c1490046014c05086df01aa032ca7380c30d32267439b82b50d2e02b411585a30d4205cc03280db0dc2182c09740db8d420aac17d84a70ae2399c1b0803680cb01d40ee826f096e01942b88e6703ca14a206ac02300a6000453e86a102e60aac69a40c3817a02b40009302817b02b400084310a8e581c020950880a702b405080230002014c07c8737017a01f42a39607216e18ec9e58d20817b028405e8737015a02bc02981d9031223cc01d8149000201c461d86c30a6601ca05ec0a100a6076407c803b015a02bc1158149000215942b48599096a12e498985110a4a10e405e807d0b6e07ec1dc80d511e6030c038c1ad039201c40e140d582c25a640a9913e818714ec4798533107d01ce99988eb0802071409e81b480a7014c2db80530aca4c4c2cc857f29ce02b405080af02920004072807304120814299933280a703542bb814901421a9431594e7015a02bc000873700a63f54b1d80e5042623cc104820518764cca029c1490e6e028401180d50ce6032c35280c30af2539c05680af04560004108811b11e612ec4ac852500a61b847f0903102620ee40999667035a08640e181712101035625a84b90a22046c2dd40ad80023fbc2a080ad2c0e42dc350845f02365142056c5950e6e15047f780a1015e08ac00080b72832231406c81031eda0784a7393e901aa1a842fd818b09762564061843902a206ec05883b901b602b410c40d58142008c0a486a502e6035415584a681ab02dc7ca80011fde23147b693e929ce040c0f085410b2a506406c8577095e03546ca80f30da61b6c05f40f38a821654a0c90470dfe04a403a83611f45035625780b71f2a00044628f6d27d2) (ReplayFast.packedGroup 6 0x64c0b384bf00ee14f431887811ca501ae012823d00d210a407a801700a6015400380c302ca064c29e859108ea12fc0358acd0a821654046811f011e0b64a0c80c5014a1b6c56740a5800e064c2c88019027e030c11e80171282279c6ca813308ee1b4c151908104be098c05f93ce811f08f4332880507fe365436982a301c21874203408d804a08f4029811f225d01ae034800701ea064c25f801700a601540b28019085204f42008f43011a18ac03580e0811b001c09f816502ce14f43c2819480d300bc011801680c7006405340538032005c0038fef01ea05c409f8193159a029403f805300d6005c0038023005e1b0c0568165011e0264227802480a7001c00c80f50326029403f80171fde2b3401680c50196008c01780a90eda041402980630231011604d8012803301a402280e7002e1cdc03f80070032023492d816481cf005c0a28fef01cd03d6000801681d312f408340e7800e2b3205dc00702c9025e045913e80d3005c04b820700d2001c566808d802e1cdc03f808d16a6034a04bc0170002008c0228007012e02ec82d8d9502660ffc0b28193003200bc26181968177005c0008737041e011435c80170b2a15040008023000e05940c98019005e05ac261847506fe4e6c8bd880f28b5025e0228017000e2a440b2801902d60dfc8a4801e808b02ec2c98097000e05940228acd027a5d4c8b486c301a6206c40f80e9219a220c37d92a10e2e1a3c332853311d5011605d8007002e00040c980450d721b6c1b680d3037e489475a8884808b001c00b80010326008c01785950a82025c0b2905b1b2a011407389410b921804304806501a612a43a487830049039e00b8d9507fe416c09985950a8203dc2dd836d028a034c3c6921e8177007c00b40a58e6e005a04bc185002e001c2a4820723f22b3406180bb0772025a04fc56525b901760bd8150802f001c00b8180806313440184059818e01f2015c59d0e5a1b3c07880bf0cc200ac0ce404d81ea02a201ac0fd0d49004e01280059d1200140b0827d1d0100166f48271009a029408486a30d4209a416c8741006a17f40f9805d000a22ac07c8149013e039c075810100260164a7585290bca044613481232c9613643558131004d03e6026816104e20294084862b019e522401c800b0e6a160c08880f90982057401741119d0609eca21400580ba013408486a304e202943a0862b001614dc088807f120204ec0048029027e533c0028018827714dc003838f162e477c7bc41118e2a009a02ec04d02121a8c13880a50e8218ac39b8fef000205a42dd85670ad2398c03f813b159a04440bf934d03ee0172088c00911e604440b241698002008c39b80e70a9200bc01c807f00221db4479404d809a058476e404d84e20134084416182c2058c489810882c725ac05441158d4604520b0c271297204267448e95052a3a8a039c6a500e60422083c479020d040e29f8833222a1bd41dd91b881472a0429480a30205057604984ba82b718140944151819a14a208cc07d2a0e0462083c093096d028e08380a2813f041c04f40ff820e03fa0a4c1071369048608381e880f7041c03d40a9824202a204dc09b0151026604c80a8819f033c054411b823602a20a2c20b015103d607a80a8818b031405440cb819602a208fc11f0151020e04180a88287080c05440bd81b602f209dc011004d04de31082de826b1ab40d140ed8bba03b2059c01b02d9005e00b80b2815f158c05740c187520302098c01b0399000e0018228824f006c093412f80360d4a096c01b039d04ae00d8554814710fc0514129887e108a03ec46f00f90496233807c823311a403e410f881e01f2086c41300f9040e22d807c81fb190403e409b813601f207bc41500f903ce208807c81df18ec03e40eb88ba01f2073c46500f90366231807c81af118403e408b811601f204ac09500f903562a1807c819b10d403e40c7886601f2036c33700d90106020813681870d140f340b9a2da0d3a05ac70905f6006c3a3831081675a1c053c007027d025e2a487370b1601fa047c097015101be37e801f8e6e01fa002c005004e00248ed80d70e1205f48a08839106620d400d83550a6e077c386837d2a2e0bec1dc81cf0e8e1d2caea83110d1e023c0fb8f9b0aea15e435c832d0cc61bc4053817500da18ac89f815d0dd6099431440058162009c002801f26ae06da00fc01f0036077c8a08d0310720884419859d024e1ae44618018803f077c11680eb045e450441a8feb1eee563c0de4005816200140048d0315990016013801b06aa14dc0ef859d003e001438688c9024e04ec05f8009065a01bc3924005804e007c2a2859d00360d5405883370166001435c91a7229a1cb416e81ff0c120c82059c86b10ea44048a0958f03810016013801b06aa1c5405883370a6e001405981c1034a067cba081831aa247542f386491f120bcc2c18859036a20b40b1862d00f902ce29b81df22823ab441a81331fd601bc012838920c6017499b40ab803607fc0b4872c810f0d5400dc087016e00b400d87b6810f00b405580350036021c16c80f70c7202cc53981351ee502ce05580870ada07cc05940ab8cfe02aa059c6c10e5902be2b8811d094102ae00d9784814311ac06a807c807707ac073401b8166028436480a10036521c08a401b818602e409080a104d2))) (q (ReplayFast.packedGroup 6 0x2168d880d280f7204c0694079824e034a03bc12d01a501ce05f80d280df11cc0694033872a00ca036c0b301a501ae3b480d280d3229c0694063a256034a030d51701a5017613380d280b308dc0694057a31e034a029c70d01a5013e17d80d2808f0e54450401d803a001201dc6d7000500b687980d280270adc069400d819e01dc00680cf002602a431c81148027033c353802c801b033c006802d023e00ec009802c80775f6c04d4013823e004a007c00f03ae08f40094023847a003c00cc0550049003e113800f0032022c011814d09d1008e113800f0032022c06c8099000208f416b84e90c12011c01181f3023a05dc05186a50c3e1824023802303e6047411381231462009c0e391a1003a425c3764019809e1824023812921661ae411e89010002009403f86310a761bc443a91010296002a007c0010c12011c0118227003204a4029800f09d1006600c80470c12008c0f9811d044e015c350807d0a4a03340678a31036600ec0904057803208f40238301009e07cc304811d044e01cc08082d106ee044422c4019808e18240118227019e0174094801900e604040914019808e0b4430480230032089c350865900ae016409a813109b101760ab81ab036205e409040578af6011c0278609004600640f9811d044e19643f495950e2633dc85986b102520174274404f8b2e167c013401980ae545c02780c90c12011c0118227227e05ec0d98019181604a2027c001019e013c0f9811d0242072c5184057819e08f4012800100ab01ec0024053808e1824011817b1f4d013e386811280930b8400440438f36439201bc087004d001e00381548067001c106402b800e2c2a014c0071671007e0038a46802f001c58b4015800e2b5a001c0031cb20004058859f0256006c06780c9002a04043528623002e12840878beb00a2406c138801f00c6057c03d9720803f035c07240178006396400a80c7020204ac04f849717d603540924015800604ac00d80d1019e171c000859f066e00c400a8beb029e04e403483770a8a005c35286370c3a186c1c08d890049005e30f8621003e14a200ac0010036033c01880d10192000c2e3812b066e59fc8d082f5002a406c31b86a50c3e005c27e802300d1005e003820d186e038c0ce8e4a802b59fc00185d302b202c2001c59f02560cdc00181312cfe4684055870b05ea18240a04003802a0004058812b0036033c00186a5002e1a5c018802100520e1479c402182423a8200fc0070b4e30dc0718d46802f04ac00186a50036034400a833701e2056c75f869a8007001c19b85f903fe1a840a780150036034406480cf016204ac00b802102aa00ac0ce800301e201e40a08c3701c649e41118e388007001c2cf819d0036055406480b1025611ecb2584a105a201840218003003d00ae19b85f903fe1a84095801b00560adcb25402b8042005c19b85f903fe1a8400a8bc70036034406480cf009203c403c806d025230dc35580b900ea125414f81628043005c19b85f903fe00040a7801b01a2032406780150b3e02c409585a7073200cc0e58f8303f203b46778021073e03fc01582d124663954018c4c7006100ce00b83370bf207fc3508001029e00545e3801b01a20324095803301e205040149279012100ce2d3801b019e0004058859f02560cdca02847b2c9603b41c684a105a2071c03084ef09d24c3c02940178162000400a85f9029e00cc069801b002e033a019c0070036033c09085a70c561ae40e58fed01da125c02480b907aa088c37988752202524400540158002167c058812b00360cdc00a80ef01fa053c0ff8057009203c403687410d560b4406780c901a20154012804b06ee0e2402780130242169c01b80331c21013eb2c80eb0ad6128200ac12b00360cdc352805701e21a6c2d28ebf08f2041c08680f3010a01b406480bd056201ac067804f002901ae92680e8802b074400a80fa809f04ac02b86a5009e1a6a02bc59f025601aca02404f82561a9402795eb04e2006c06883370f32041c112884d00ae0392027c00701620cdc033804f262e03c43cc80c1074a0ac40e58155008501ae08792b080d301ec7504063813a016202ac007031a057c029c07b2805008e0258545025100260038008803f15f494f920c802f0484b0a8028800f001c3a28016800f005c00080068033025404b4007802e008c00c8063000e064c87d802e8033001c07a8193002e01ac00f8055011a00641ff8d9513ce1ae40998053004a0e4cac9806280a7026c029401980d6015404680a700320e4c012805381fa038200cc0170e6e01fc05292a100a6015403484750b220064003806f0f2e203c24784a5011d029e029801700d61cdc03f80550b22026c012839300de220cb44406f802e007c0378054814b005c00f8055111e01be081806280a7014c08f866500d6015429f8069003201bc34786a50c5603f401283930df221ac4368feb101a11d42c88491094a49ec053406f802e01bc00f873700fe015403484750b220234950888d111e224c3c480630372040c0ea855f0726064469b80250d420382047d27b027d015600b805300aa02ea00fc01700a60154548800702ca006409f81b901ea064c0b88069003e135c8b486fd19f1023603b805280d7014c0358077823e00b2035c0f500d2005c02980550032001c035813f02ca) (q (ReplayFast.packedGroup 5 0xe44001800d2e6a01fc00d8087047a0b6405b85e5007a4fac021807a801b0ee41de83c3005a0174031804f002a097c19c801f030a1fdc0a984aa800b000c002887522025b4c0074005800a001e001800f2da621043fc886f00550016001800f0026133cb6988371082203485a87f9000a00340088007016208f498d80248027000c00784cf2dd9004600086b9000600e426796ed000e021405840078d725ed43628017000e01fa006c5370de9001600d930b00fd000e00680010072000c00880a9000a3a8401284cb013500460048011003221c406e85830006001475080250996024c04d80fd00fa516400e804b106a48e402040118006006400980110006011200cc019005d00762d480030a7200142d78025106a4334399868f006e00d200cc4c100063a82009c4cb1d410046001804c800f167403c40038012003400180110286001cb9a807f0036014c009807500320184065806f0106007411e864f028e098c0368073025d0076afa8379004a0fb44cc827f002a26b40154019802600340088143000e5cd403f93c9000602c47c297b50a4e1ae403c859d00bd004e00c801301610066008817d001a050c003973500fe021c134801b0006018402780cb00ee023489f806b0112479c01286b9071e149a009c0110286001c006973500fe021c134800300a60e14abe85270d7201a4038801680230034008801f12de00aa008c003001a16a40ed811b00ad003e0008038801b0024005c0110015000e00180110011000e00080390012002c2c190e480030004013801b0256032400180d10b3e036c006800f0092009411e80510da200ec01f86a500b6008a007c01d003604ac000800301a207cc2cf80db001a004c007823d0ec2006405784a105ea3e644808377048e027c1e486b91fce186430e810106d200c40144013803a006c09580010192167c06d8003001a014435086b90db21c8419f801300ca0f2408080310042016401440138002003400d812b0006034400e80c90b3e014401f802500aa1c8401d806703e6174423d8013178e0fa4019804b01b2011c98a8121010207bc0fa8a31102a042c1468d74808f53640238b8a807f00ec00186d90256167c06d863701fa0f2409492b0803b006c09580c90006167c06d86a5003a08f4028805b0da200ec011c08b132d0076000800d0256009402a86a50006008c00e808f00b600fc02c94cc811f000400181f30256167c00d800f0ec202bc2508f9901da04dc5d989db03524d32011c00300360034050802312c100a60048fbf0016524441c884110661dd43789557022e112c3ea8028811b02d4069408b81be034a02dc39500b5) (ReplayFast.packedGroup 0 0x12002c0008007000a0e3c01283850162)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37168 : (runProg 6 (evenMask 217) (s37168,get4 s37168 0) p37168).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1957 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2193 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4687 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [40, 46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 30] [40] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 54] [40] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6285 := (m.poolC false [15, 57] [40] 0 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  intro h16 h23 h30 h60 h63 h64 h70 h78 h87 h88 h92 h94 h104 h120 h124 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u59 := (R u63 (R u60 (R u43 Z3005 43) 60) 63)
  have good : Claims4 f s37168 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3641,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z776,(R (R Z4785 u23 23) u87 87),Z776,Z776⟩,⟨Z1742,Z5346,Z1742,Z1742⟩,⟨(R u113 Z2554 113),Z6801,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z167,Z3875,Z167,Z167⟩,⟨Z997,Z4961,Z997,Z997⟩,⟨(R u109 Z1931 109),(R (R Z5533 u23 23) u87 87),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u120 Z2775 120),(R (R (R Z7311 u16 16) u30 30) u94 94),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R Z350 u87 87),Z4195,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1286,(R Z5089 u78 78),Z1286,Z1286⟩,⟨(R u43 Z2212 43),Z5754,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u45 Z3115 45),(R Z7595 u92 92),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u107 Z554 107),Z4440,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1424,Z5202,Z1424,Z1424⟩,⟨(R u45 Z2330 45),Z6332,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3436⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3712,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4817 u23 23) u87 87),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1780,Z5373,Z1780,Z1780⟩,⟨(R u113 Z2613 113),(R (R Z6853 u30 30) u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z189,Z4004,Z189,Z189⟩,⟨Z1031,Z4986,Z1031,Z1031⟩,⟨(R Z1990 u104 104),(R (R Z5560 u23 23) u87 87),(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨(R u128 (R u120 Z2871 120) 128),(R (R (R (R Z7364 u16 16) u30 30) u94 94) u104 104),(R u128 (R u120 Z2871 120) 128),(R u128 (R u120 Z2871 120) 128)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4276,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1316,(R Z5117 u78 78),Z1316,Z1316⟩,⟨(R u107 Z2237 107),Z5972,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u128 Z3185 128),(R (R (R (R Z7654 u30 30) u88 88) u94 94) u104 104),(R u128 Z3185 128),(R u128 Z3185 128)⟩⟩,⟨⟨Z596,Z4532,Z596,Z596⟩,⟨Z1504,(R (R Z5233 u23 23) u87 87),Z1504,Z1504⟩,⟨(R Z2381 u78 78),(R Z6464 u88 88),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3489⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3764,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z922,(R Z4904 u78 78),Z922,Z922⟩,⟨Z1840,(R (R Z5419 u23 23) u87 87),Z1840,Z1840⟩,⟨(R u120 Z2673 120),(R (R (R Z7139 u30 30) u94 94) u104 104),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R u65 Z237 65),Z4076,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1093,Z5019,Z1093,Z1093⟩,⟨Z2051,Z5609,Z2051,Z2051⟩,⟨(R u60 Z2957 60),(R Z7429 u88 88),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z476,(R (R Z4374 u23 23) u87 87),Z476,Z476⟩,⟨(R Z1358 u94 94),(R Z5139 u78 78),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u107 Z2269 107),(R (R Z6136 u30 30) u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3317,(R (R (R Z7739 u30 30) u92 92) u94 94),Z3317,Z3317⟩⟩,⟨⟨(R u45 Z631 45),Z4626,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u63 Z1579 63),Z5258,(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R u49 Z2492 49),(R (R Z6582 u30 30) u94 94),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3818,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z971,Z4925,Z971,Z971⟩,⟨Z1878,(R (R Z5511 u23 23) u87 87),Z1878,Z1878⟩,⟨(R u113 Z2726 113),(R (R Z7239 u30 30) u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z304,(R Z4144 u78 78),Z304,Z304⟩,⟨Z1218,(R Z5065 u78 78),Z1218,Z1218⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5663,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2995 u124 124),(R (R (R Z7503 u30 30) u88 88) u94 94),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4397 u23 23) u87 87),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1404,(R Z5163 u78 78),Z1404,Z1404⟩,⟨(R u109 Z2313 109),(R (R Z6256 u16 16) u92 92),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3361,(R (R Z7789 u30 30) u94 94),Z3361,Z3361⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z4749,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨Z1625,(R (R Z5313 u23 23) u87 87),Z1625,Z1625⟩,⟨(R u113 Z2519 113),(R Z6764 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3656,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z811,Z4790,Z811,Z811⟩,⟨Z1754,Z5353,Z1754,Z1754⟩,⟨(R u113 Z2558 113),(R (R (R Z6820 u30 30) u88 88) u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z175,Z3880,Z175,Z175⟩,⟨Z1001,(R (R Z4969 u23 23) u87 87),Z1001,Z1001⟩,⟨Z1949,(R (R Z5537 u23 23) u87 87),Z1949,Z1949⟩,⟨Z2779,(R (R (R (R Z7334 u16 16) u30 30) u88 88) u94 94),Z2779,Z2779⟩⟩,⟨⟨Z359,Z4204,Z359,Z359⟩,⟨Z1293,(R (R (R Z5102 u23 23) u78 78) u87 87),Z1293,Z1293⟩,⟨(R u43 Z2223 43),Z5762,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u109 Z3137 109),(R (R Z7600 u30 30) u94 94),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z559,Z4452,Z559,Z559⟩,⟨(R u60 Z1428 60),Z5209,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2334 45),(R (R Z6368 u30 30) u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3718,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4824 u23 23) u87 87),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u43 Z1789 43),Z5377,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2626,(R (R Z7044 u30 30) u94 94),Z2626,Z2626⟩⟩,⟨⟨Z193,Z4020,Z193,Z193⟩,⟨(R (R Z1040 u88 88) u92 92),Z4996,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z2015,(R (R Z5567 u23 23) u87 87),Z2015,Z2015⟩,⟨(R u49 Z2911 49),(R (R (R Z7368 u16 16) u30 30) u94 94),(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨(R u65 Z434 65),Z4293,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1323,(R Z5121 u78 78),Z1323,Z1323⟩,⟨(R u107 Z2241 107),(R (R Z5994 u30 30) u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u128 Z3196 128),(R (R (R Z7658 u30 30) u88 88) u94 94),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨Z609,Z4556,Z609,Z609⟩,⟨Z1509,Z5238,Z1509,Z1509⟩,⟨Z2435,(R (R (R Z6536 u30 30) u92 92) u94 94),Z2435,Z2435⟩,Z3496⟩⟩,⟨⟨⟨Z88,Z3771,Z88,Z88⟩,⟨Z927,(R Z4908 u78 78),Z927,Z927⟩,⟨Z1850,(R (R Z5423 u23 23) u87 87),Z1850,Z1850⟩,⟨(R u49 Z2688 49),(R (R Z7143 u30 30) u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u70 Z283 70),Z4092,(R u70 Z283 70),(R u70 Z283 70)⟩,⟨Z1099,Z5031,Z1099,Z1099⟩,⟨Z2058,Z5615,Z2058,Z2058⟩,⟨(R u60 Z2961 60),(R (R (R Z7444 u30 30) u92 92) u94 94),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z483,(R (R Z4378 u23 23) u87 87),Z483,Z483⟩,⟨Z1365,(R Z5143 u78 78),Z1365,Z1365⟩,⟨(R u107 Z2275 107),Z6156,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3323,(R (R (R Z7770 u30 30) u94 94) u104 104),Z3323,Z3323⟩⟩,⟨⟨(R u109 Z659 109),Z4676,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u63 Z1588 63),Z5268,(R u63 Z1588 63),(R u63 Z1588 63)⟩,⟨(R u113 Z2507 113),(R (R Z6592 u30 30) u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3553⟩⟩,⟨⟨⟨Z139,Z3854,Z139,Z139⟩,⟨(R Z984 u87 87),Z4932,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R Z1885 u104 104),(R (R Z5515 u23 23) u87 87),(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨Z2754,(R (R Z7251 u92 92) u104 104),Z2754,Z2754⟩⟩,⟨⟨(R Z324 u23 23),(R Z4151 u78 78),(R Z324 u23 23),(R Z324 u23 23)⟩,⟨(R (R Z1225 u23 23) u56 56),(R (R (R Z5074 u23 23) u78 78) u87 87),(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨Z2177,Z5667,Z2177,Z2177⟩,⟨(R u107 Z3041 107),(R Z7512 u92 92),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u43 Z521 43),(R (R Z4401 u23 23) u87 87),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R Z1410 u92 92),(R Z5173 u78 78),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2317 109),(R (R Z6269 u16 16) u104 104),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3390,Z7798,Z3390,Z3390⟩⟩,⟨⟨(R Z750 u47 47),(R (R (R Z4754 u23 23) u78 78) u87 87),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R Z5330 u23 23) u87 87),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2524 49),(R (R (R Z6770 u16 16) u30 30) u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3675,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z821,Z4800,Z821,Z821⟩,⟨Z1769,Z5358,Z1769,Z1769⟩,⟨(R u49 Z2578 49),(R (R (R Z6839 u30 30) u92 92) u94 94),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z179,Z3884,Z179,Z179⟩,⟨Z1005,(R (R Z4973 u23 23) u87 87),Z1005,Z1005⟩,⟨(R Z1965 u6 6),(R (R Z5544 u23 23) u87 87),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u63 Z2801 63),(R (R Z7339 u16 16) u88 88),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R (R Z374 u6 6) u16 16),Z4224,(R (R Z374 u6 6) u16 16),(R (R Z374 u6 6) u16 16)⟩,⟨Z1304,(R (R (R Z5106 u23 23) u78 78) u87 87),Z1304,Z1304⟩,⟨(R u107 Z2228 107),Z5772,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u109 Z3151 109),(R (R (R Z7634 u30 30) u88 88) u94 94),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z579,Z4474,Z579,Z579⟩,⟨(R u60 Z1432 60),(R (R Z5222 u23 23) u87 87),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2338 45),(R (R Z6416 u30 30) u94 94),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3739,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z894,Z4838,Z894,Z894⟩,⟨(R u107 Z1815 107),Z5390,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u60 Z2648 60),(R (R Z7086 u30 30) u94 94),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R Z218 u6 6),(R Z4052 u78 78),(R Z218 u6 6),(R Z218 u6 6)⟩,⟨(R Z1064 u23 23),Z5003,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z2035,(R (R Z5579 u23 23) u87 87),Z2035,Z2035⟩,⟨(R u113 Z2930 113),(R Z7401 u92 92),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z455,(R (R Z4314 u23 23) u87 87),Z455,Z455⟩,⟨Z1341,(R Z5128 u78 78),Z1341,Z1341⟩,⟨(R u60 (R u43 Z2245 43) 60),Z6004,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨(R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64),(R (R Z7701 u30 30) u94 94),(R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64)⟩⟩,⟨⟨(R Z615 u92 92),Z4570,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R Z1515 u94 94),Z5245,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R Z6552 u92 92),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3794,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z933,(R Z4912 u78 78),Z933,Z933⟩,⟨Z1859,Z5434,Z1859,Z1859⟩,⟨(R u113 Z2708 113),(R Z7186 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u70 Z292 70),(R Z4124 u78 78),(R u70 Z292 70),(R u70 Z292 70)⟩,⟨(R u70 Z1127 70),Z5049,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z2067,Z5626,Z2067,Z2067⟩,⟨Z2979,(R Z7451 u92 92),Z2979,Z2979⟩⟩,⟨⟨Z495,(R (R Z4382 u23 23) u87 87),Z495,Z495⟩,⟨(R Z1383 u59 59),(R Z5150 u78 78),(R Z1383 u59 59),(R Z1383 u59 59)⟩,⟨(R u45 Z2300 45),Z6204,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3328,(R (R (R Z7776 u30 30) u94 94) u104 104),Z3328,Z3328⟩⟩,⟨⟨(R Z665 u78 78),Z4701,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1601,Z5275,Z1601,Z1601⟩,⟨(R u113 Z2511 113),Z6616,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3569⟩⟩,⟨⟨⟨Z158,Z3861,Z158,Z158⟩,⟨Z989,Z4940,Z989,Z989⟩,⟨(R Z1889 u104 104),(R (R Z5522 u23 23) u87 87),(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨(R u120 Z2763 120),(R (R Z7261 u30 30) u94 94),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z331,(R Z4162 u78 78),Z331,Z331⟩,⟨Z1255,(R Z5078 u78 78),Z1255,Z1255⟩,⟨Z2198,Z5700,Z2198,Z2198⟩,⟨(R (R u60 (R Z3073 u59 59) 60) u64 64),(R Z7526 u92 92),(R (R u60 (R Z3073 u59 59) 60) u64 64),(R (R u60 (R Z3073 u59 59) 60) u64 64)⟩⟩,⟨⟨(R u43 Z530 43),(R (R Z4413 u23 23) u87 87),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1415,(R Z5185 u78 78),Z1415,Z1415⟩,⟨(R u109 Z2322 109),(R Z6285 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3395⟩,⟨⟨Z755,(R Z4763 u78 78),Z755,Z755⟩,⟨(R u128 Z1661 128),(R (R Z5334 u23 23) u87 87),(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R u49 Z2528 49),Z6779,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3690,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z826 u78 78),(R (R Z4813 u23 23) u87 87),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1774,Z5366,Z1774,Z1774⟩,⟨(R u113 Z2603 113),(R (R Z6849 u30 30) u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z185,(R Z3980 u78 78),Z185,Z185⟩,⟨Z1009,Z4980,Z1009,Z1009⟩,⟨(R u70 Z1979 70),(R (R Z5552 u23 23) u87 87),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨(R u120 Z2819 120),(R (R Z7355 u16 16) u92 92),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R u70 Z380 70),(R (R Z4258 u23 23) u87 87),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1309,(R (R (R Z5110 u23 23) u78 78) u87 87),Z1309,Z1309⟩,⟨(R u107 Z2233 107),Z5830,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z7647 u88 88) u92 92),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z589,Z4492,Z589,Z589⟩,⟨(R Z1489 u30 30),(R (R Z5226 u23 23) u87 87),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 Z2358 109),(R (R Z6456 u88 88) u92 92),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3760,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z907,Z4857,Z907,Z907⟩,⟨(R u107 Z1828 107),Z5403,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2664,(R Z7129 u92 92),Z2664,Z2664⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R (R Z4067 u23 23) u87 87),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1088,Z5012,Z1088,Z1088⟩,⟨(R Z2046 u104 104),Z5593,(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨Z2946,(R (R Z7424 u88 88) u92 92),Z2946,Z2946⟩⟩,⟨⟨Z470,(R (R Z4370 u23 23) u87 87),Z470,Z470⟩,⟨(R (R Z1354 u92 92) u94 94),(R Z5132 u78 78),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u43 Z2249 43),(R Z6106 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u128 (R u120 Z3305 120) 128),(R (R (R (R Z7735 u30 30) u92 92) u94 94) u104 104),(R u128 (R u120 Z3305 120) 128),(R u128 (R u120 Z3305 120) 128)⟩⟩,⟨⟨(R u45 Z622 45),Z4596,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1572,Z5251,Z1572,Z1572⟩,⟨(R u128 Z2480 128),(R (R Z6576 u30 30) u94 94),(R u128 Z2480 128),(R u128 Z2480 128)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3810,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z958 u23 23),(R Z4919 u78 78),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1866,Z5489,Z1866,Z1866⟩,⟨(R u113 Z2718 113),(R Z7217 u92 92),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R (R u70 Z298 70) u78 78),(R (R (R Z4136 u23 23) u78 78) u87 87),(R (R u70 Z298 70) u78 78),(R (R u70 Z298 70) u78 78)⟩,⟨(R (R Z1143 u88 88) u94 94),(R Z5060 u78 78),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5641,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2991,(R (R Z7456 u30 30) u94 94),Z2991,Z2991⟩⟩,⟨⟨Z505,(R (R Z4388 u23 23) u87 87),Z505,Z505⟩,⟨Z1398,(R Z5157 u78 78),Z1398,Z1398⟩,⟨(R u45 Z2309 45),(R Z6244 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3352,(R (R (R Z7782 u30 30) u94 94) u104 104),Z3352,Z3352⟩⟩,⟨⟨(R (R (R Z695 u6 6) u16 16) u30 30),(R (R Z4737 u23 23) u87 87),(R (R (R Z695 u6 6) u16 16) u30 30),(R (R (R Z695 u6 6) u16 16) u30 30)⟩,⟨(R Z1621 u127 127),Z5290,(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u113 Z2515 113),Z6692,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3578⟩⟩,⟨⟨⟨Z162,Z3866,Z162,Z162⟩,⟨Z993,Z4950,Z993,Z993⟩,⟨(R u109 Z1918 109),(R (R Z5526 u23 23) u87 87),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u120 Z2771 120),(R (R Z7301 u16 16) u104 104),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z344,(R Z4172 u78 78),Z344,Z344⟩,⟨Z1279,(R Z5082 u78 78),Z1279,Z1279⟩,⟨Z2203,Z5738,Z2203,Z2203⟩,⟨(R (R u60 (R Z3077 u59 59) 60) u64 64),(R (R (R Z7569 u30 30) u88 88) u94 94),(R (R u60 (R Z3077 u59 59) 60) u64 64),(R (R u60 (R Z3077 u59 59) 60) u64 64)⟩⟩,⟨⟨(R u107 Z545 107),Z4422,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u60 Z1420 60),Z5197,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2326 109),(R Z6312 u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3417⟩,⟨⟨Z772,(R (R Z4770 u23 23) u87 87),Z772,Z772⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5341,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2550 113),Z6788,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3652,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z808,Z4787,Z808,Z808⟩,⟨Z1745,Z5347,Z1745,Z1745⟩,⟨(R u113 Z2555 113),(R Z6808 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z172,Z3876,Z172,Z172⟩,⟨Z998,(R (R Z4966 u23 23) u87 87),Z998,Z998⟩,⟨(R u109 Z1936 109),(R (R Z5534 u23 23) u87 87),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u120 Z2776 120),(R (R Z7314 u16 16) u104 104),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R Z351 u87 87),(R (R Z4198 u23 23) u87 87),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1287,(R Z5091 u78 78),Z1287,Z1287⟩,⟨(R u43 Z2214 43),Z5755,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u63 (R u45 Z3117 45) 63),(R (R Z7597 u30 30) u94 94),(R u63 (R u45 Z3117 45) 63),(R u63 (R u45 Z3117 45) 63)⟩⟩,⟨⟨(R u107 Z556 107),Z4445,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1425,Z5203,Z1425,Z1425⟩,⟨(R u45 Z2331 45),(R Z6356 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3713,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4819 u23 23) u87 87),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1781,Z5374,Z1781,Z1781⟩,⟨(R u113 Z2614 113),Z6856,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z190,Z4010,Z190,Z190⟩,⟨(R (R Z1036 u88 88) u92 92),Z4989,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1996,(R (R Z5561 u23 23) u87 87),Z1996,Z1996⟩,⟨(R u128 (R u120 Z2877 120) 128),(R (R (R Z7365 u16 16) u30 30) u94 94),(R u128 (R u120 Z2877 120) 128),(R u128 (R u120 Z2877 120) 128)⟩⟩,⟨⟨Z406,Z4280,Z406,Z406⟩,⟨Z1317,(R Z5118 u78 78),Z1317,Z1317⟩,⟨(R u107 Z2238 107),(R Z5982 u88 88),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u128 Z3186 128),(R (R (R Z7655 u30 30) u88 88) u94 94),(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩,⟨⟨Z602,Z4536,Z602,Z602⟩,⟨Z1505,Z5235,Z1505,Z1505⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6476 u88 88),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3765,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z923,(R Z4905 u78 78),Z923,Z923⟩,⟨Z1841,(R (R Z5420 u23 23) u87 87),Z1841,Z1841⟩,⟨(R Z2678 u124 124),(R (R Z7140 u30 30) u94 94),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u65 Z239 65),Z4080,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1094 u87 87),Z5021,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2053,Z5610,Z2053,Z2053⟩,⟨(R u60 Z2958 60),(R Z7434 u92 92),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z477,(R (R Z4375 u23 23) u87 87),Z477,Z477⟩,⟨(R (R Z1359 u92 92) u94 94),(R Z5140 u78 78),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u107 Z2270 107),Z6140,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3318,(R (R Z7754 u92 92) u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u45 Z633 45),Z4628,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u63 Z1582 63),Z5262,(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨(R u49 Z2495 49),(R (R Z6584 u30 30) u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3823,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z972,Z4926,Z972,Z972⟩,⟨Z1879,(R (R Z5512 u23 23) u87 87),Z1879,Z1879⟩,⟨Z2731,(R Z7242 u104 104),Z2731,Z2731⟩⟩,⟨⟨Z309,(R Z4148 u78 78),Z309,Z309⟩,⟨(R Z1222 u23 23),(R Z5067 u78 78),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2155,Z5664,Z2155,Z2155⟩,⟨(R Z2996 u124 124),(R Z7504 u88 88),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4398 u23 23) u87 87),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1407 u92 92),(R Z5166 u78 78),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2314 109),(R (R (R Z6258 u16 16) u30 30) u94 94),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3382,(R (R Z7791 u30 30) u94 94),Z3382,Z3382⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R Z4751 u78 78),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨Z1630,(R (R Z5327 u23 23) u87 87),Z1630,Z1630⟩,⟨(R u113 Z2521 113),(R Z6765 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3606⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3660,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z812,Z4792,Z812,Z812⟩,⟨Z1755,Z5355,Z1755,Z1755⟩,⟨Z2574,(R Z6821 u88 88),Z2574,Z2574⟩⟩,⟨⟨Z176,Z3881,Z176,Z176⟩,⟨Z1002,(R (R Z4970 u23 23) u87 87),Z1002,Z1002⟩,⟨Z1955,(R (R Z5540 u23 23) u87 87),Z1955,Z1955⟩,⟨Z2780,(R (R Z7336 u16 16) u88 88),Z2780,Z2780⟩⟩,⟨⟨Z360,Z4205,Z360,Z360⟩,⟨Z1299,(R (R (R Z5103 u23 23) u78 78) u87 87),Z1299,Z1299⟩,⟨(R (R (R u43 Z2225 43) u47 47) u59 59),Z5766,(R (R (R u43 Z2225 43) u47 47) u59 59),(R (R (R u43 Z2225 43) u47 47) u59 59)⟩,⟨(R u109 Z3139 109),(R (R Z7601 u30 30) u94 94),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z565,Z4462,Z565,Z565⟩,⟨(R u60 Z1429 60),Z5210,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2335 45),Z6384,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3719,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4826,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u43 Z1793 43),Z5382,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨Z2628,(R (R Z7056 u16 16) u88 88),Z2628,Z2628⟩⟩,⟨⟨Z194,Z4030,Z194,Z194⟩,⟨(R (R Z1041 u88 88) u92 92),Z4997,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R Z2018 u47 47),(R (R Z5570 u23 23) u87 87),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨(R u113 Z2921 113),(R Z7372 u16 16),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4295,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1327,(R Z5122 u78 78),Z1327,Z1327⟩,⟨Z2242,(R (R Z5996 u30 30) u94 94),Z2242,Z2242⟩,⟨(R u128 Z3198 128),(R (R (R Z7688 u30 30) u92 92) u94 94),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R Z612 u92 92),Z4560,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1510,Z5239,Z1510,Z1510⟩,⟨(R (R Z2456 u47 47) u64 64),(R Z6538 u92 92),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3773,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z930,(R Z4909 u78 78),Z930,Z930⟩,⟨Z1853,(R (R Z5425 u23 23) u87 87),Z1853,Z1853⟩,⟨(R u49 Z2692 49),(R Z7146 u104 104),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨(R u70 Z285 70),Z4100,(R u70 Z285 70),(R u70 Z285 70)⟩,⟨Z1102,Z5034,Z1102,Z1102⟩,⟨Z2060,Z5619,Z2060,Z2060⟩,⟨(R u60 Z2962 60),(R Z7445 u92 92),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z484,(R (R Z4379 u23 23) u87 87),Z484,Z484⟩,⟨Z1366,(R Z5146 u78 78),Z1366,Z1366⟩,⟨(R u107 Z2277 107),Z6184,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3324,(R (R Z7771 u30 30) u94 94),Z3324,Z3324⟩⟩,⟨⟨(R u109 Z660 109),Z4685,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u63 Z1591 63),Z5269,(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨(R u113 Z2508 113),(R (R Z6594 u30 30) u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3555⟩⟩,⟨⟨⟨Z141,Z3858,Z141,Z141⟩,⟨(R Z985 u87 87),Z4935,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R Z1886 u104 104),(R (R Z5516 u23 23) u87 87),(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨(R Z2756 u56 56),(R Z7255 u92 92),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R Z325 u23 23),(R Z4152 u78 78),(R Z325 u23 23),(R Z325 u23 23)⟩,⟨(R (R Z1226 u23 23) u56 56),(R Z5075 u78 78),(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨Z2178,Z5678,Z2178,Z2178⟩,⟨(R u107 Z3045 107),(R (R (R Z7522 u30 30) u92 92) u94 94),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4402 u23 23) u87 87),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1411 u92 92),(R Z5176 u78 78),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2319 109),(R (R Z6270 u16 16) u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3392,(R Z7803 u104 104),Z3392,Z3392⟩⟩,⟨⟨Z751,(R Z4755 u78 78),Z751,Z751⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z5331 u23 23) u87 87),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2525 49),(R Z6772 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3612⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3677,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z822,Z4801,Z822,Z822⟩,⟨Z1770,Z5361,Z1770,Z1770⟩,⟨(R u49 Z2579 49),(R Z6840 u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z181,Z3885,Z181,Z181⟩,⟨Z1006,(R (R Z4974 u23 23) u87 87),Z1006,Z1006⟩,⟨(R Z1967 u6 6),(R (R Z5545 u23 23) u87 87),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u63 Z2804 63),(R (R (R Z7344 u16 16) u30 30) u94 94),(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R (R Z375 u6 6) u16 16),Z4230,(R (R Z375 u6 6) u16 16),(R (R Z375 u6 6) u16 16)⟩,⟨Z1305,(R (R (R Z5107 u23 23) u78 78) u87 87),Z1305,Z1305⟩,⟨(R u107 Z2229 107),Z5774,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z3153 u127 127),(R (R (R (R Z7643 u30 30) u88 88) u92 92) u94 94),(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩,⟨⟨(R Z586 u16 16),Z4476,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u60 Z1433 60),(R (R Z5223 u23 23) u87 87),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u45 Z2339 45),Z6424,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3756,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z904,Z4839,Z904,Z904⟩,⟨(R u107 Z1818 107),Z5392,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R Z2651 u56 56),(R (R Z7108 u88 88) u92 92),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z4060,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R Z1065 u23 23),Z5006,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2041,Z5588,Z2041,Z2041⟩,⟨(R u113 Z2934 113),(R Z7405 u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z459,(R (R Z4316 u23 23) u87 87),Z459,Z459⟩,⟨Z1342,(R Z5129 u78 78),Z1342,Z1342⟩,⟨(R u43 Z2246 43),Z6012,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R (R u63 (R (R Z3236 u47 47) u59 59) 63) u64 64),(R (R Z7703 u30 30) u94 94),(R (R u63 (R (R Z3236 u47 47) u59 59) 63) u64 64),(R (R u63 (R (R Z3236 u47 47) u59 59) 63) u64 64)⟩⟩,⟨⟨(R Z616 u92 92),Z4572,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R Z1516 u94 94),Z5247,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R Z6570 u30 30) u94 94),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3795,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z934,(R Z4913 u78 78),Z934,Z934⟩,⟨Z1861,Z5435,Z1861,Z1861⟩,⟨(R u113 Z2712 113),(R (R Z7193 u30 30) u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R (R u70 Z294 70) u78 78),(R Z4126 u78 78),(R (R u70 Z294 70) u78 78),(R (R u70 Z294 70) u78 78)⟩,⟨Z1128,(R Z5057 u78 78),Z1128,Z1128⟩,⟨(R Z2072 u56 56),Z5627,(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨Z2982,(R (R Z7453 u30 30) u94 94),Z2982,Z2982⟩⟩,⟨⟨Z499,(R (R Z4383 u23 23) u87 87),Z499,Z499⟩,⟨(R Z1384 u59 59),(R Z5151 u78 78),(R Z1384 u59 59),(R Z1384 u59 59)⟩,⟨(R u45 Z2301 45),Z6220,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3339,(R (R Z7777 u30 30) u94 94),Z3339,Z3339⟩⟩,⟨⟨(R (R (R Z692 u6 6) u16 16) u30 30),Z4704,(R (R (R Z692 u6 6) u16 16) u30 30),(R (R (R Z692 u6 6) u16 16) u30 30)⟩,⟨Z1604,Z5279,Z1604,Z1604⟩,⟨(R u113 Z2512 113),Z6620,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3570⟩⟩,⟨⟨⟨Z159,Z3862,Z159,Z159⟩,⟨Z990,Z4942,Z990,Z990⟩,⟨Z1890,(R (R Z5523 u23 23) u87 87),Z1890,Z1890⟩,⟨(R u120 Z2764 120),(R (R Z7263 u30 30) u94 94),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z333,(R Z4166 u78 78),Z333,Z333⟩,⟨Z1261,(R Z5079 u78 78),Z1261,Z1261⟩,⟨Z2200,Z5711,Z2200,Z2200⟩,⟨(R (R u60 (R Z3074 u59 59) 60) u64 64),(R (R Z7532 u30 30) u94 94),(R (R u60 (R Z3074 u59 59) 60) u64 64),(R (R u60 (R Z3074 u59 59) 60) u64 64)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4414 u23 23) u87 87),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1416,(R (R Z5194 u23 23) u87 87),Z1416,Z1416⟩,⟨(R u109 Z2323 109),Z6296,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3397⟩,⟨⟨Z756,(R Z4766 u78 78),Z756,Z756⟩,⟨(R (R (R Z1672 u88 88) u92 92) u94 94),(R (R Z5335 u23 23) u87 87),(R (R (R Z1672 u88 88) u92 92) u94 94),(R (R (R Z1672 u88 88) u92 92) u94 94)⟩,⟨(R u49 Z2529 49),(R Z6781 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3707,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z827 u78 78),(R (R Z4814 u23 23) u87 87),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1775,Z5367,Z1775,Z1775⟩,⟨(R u113 Z2604 113),(R (R (R Z6850 u30 30) u94 94) u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z186,Z3988,Z186,Z186⟩,⟨Z1018,Z4981,Z1018,Z1018⟩,⟨(R u70 Z1987 70),(R (R Z5553 u23 23) u87 87),(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨(R (R Z2839 u87 87) u127 127),(R (R Z7360 u16 16) u92 92),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨(R u70 Z381 70),Z4262,(R u70 Z381 70),(R u70 Z381 70)⟩,⟨Z1310,(R (R (R Z5113 u23 23) u78 78) u87 87),Z1310,Z1310⟩,⟨(R u107 Z2234 107),Z5841,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R Z3181 u30 30) u64 64),(R (R Z7650 u88 88) u92 92),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R Z590 u16 16),Z4496,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1490 u30 30),(R (R Z5227 u23 23) u87 87),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 Z2360 109),(R (R (R Z6458 u30 30) u88 88) u94 94),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3761,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z908,Z4859,Z908,Z908⟩,⟨(R u107 Z1830 107),Z5406,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u120 Z2666 120),(R (R Z7131 u92 92) u104 104),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z4068 u23 23) u87 87),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1089 u87 87),Z5013,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R Z2047 u104 104),Z5596,(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨(R u60 Z2947 60),(R (R (R Z7425 u30 30) u88 88) u94 94),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z471,(R (R Z4371 u23 23) u87 87),Z471,Z471⟩,⟨(R (R Z1355 u92 92) u94 94),(R Z5133 u78 78),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u60 (R u43 Z2250 43) 60),(R Z6108 u16 16),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨(R u128 Z3306 128),(R (R (R Z7736 u30 30) u92 92) u94 94),(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩,⟨⟨(R u45 Z625 45),Z4600,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1575,Z5252,Z1575,Z1575⟩,⟨(R Z2483 u104 104),(R (R (R Z6577 u30 30) u94 94) u104 104),(R Z2483 u104 104),(R Z2483 u104 104)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3811,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z959 u23 23),Z4921,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1867,Z5492,Z1867,Z1867⟩,⟨(R u113 Z2719 113),(R (R Z7218 u30 30) u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R u70 Z299 70) u78 78),(R Z4138 u78 78),(R (R u70 Z299 70) u78 78),(R (R u70 Z299 70) u78 78)⟩,⟨Z1212,(R Z5061 u78 78),Z1212,Z1212⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5645,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2992,(R (R Z7457 u30 30) u94 94),Z2992,Z2992⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4392 u23 23) u87 87),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1399,(R Z5158 u78 78),Z1399,Z1399⟩,⟨(R u45 Z2310 45),(R (R Z6246 u16 16) u88 88),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3353,(R (R (R Z7783 u30 30) u94 94) u104 104),Z3353,Z3353⟩⟩,⟨⟨(R (R Z696 u6 6) u30 30),Z4740,(R (R Z696 u6 6) u30 30),(R (R Z696 u6 6) u30 30)⟩,⟨(R (R Z1622 u87 87) u127 127),Z5298,(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u113 Z2516 113),Z6696,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3579⟩⟩,⟨⟨⟨Z164,Z3868,Z164,Z164⟩,⟨Z994,(R (R Z4952 u23 23) u87 87),Z994,Z994⟩,⟨(R u109 Z1924 109),(R (R Z5527 u23 23) u87 87),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u120 Z2772 120),(R Z7302 u16 16),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R Z347 u87 87),(R Z4182 u78 78),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1281,(R Z5083 u78 78),Z1281,Z1281⟩,⟨Z2204,Z5741,Z2204,Z2204⟩,⟨Z3105,(R Z7578 u92 92),Z3105,Z3105⟩⟩,⟨⟨(R u107 Z547 107),Z4430,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1421,Z5199,Z1421,Z1421⟩,⟨(R u109 Z2327 109),(R (R Z6314 u30 30) u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3432⟩,⟨⟨Z773,Z4772,Z773,Z773⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5342,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2551 113),(R Z6794 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3653,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z809,Z4788,Z809,Z809⟩,⟨Z1748,Z5350,Z1748,Z1748⟩,⟨(R u113 Z2556 113),(R (R Z6809 u30 30) u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z173,Z3878,Z173,Z173⟩,⟨Z999,(R (R Z4967 u23 23) u87 87),Z999,Z999⟩,⟨Z1943,(R (R Z5535 u23 23) u87 87),Z1943,Z1943⟩,⟨Z2777,(R (R (R Z7323 u16 16) u30 30) u94 94),Z2777,Z2777⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z4200 u23 23) u87 87),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1290,(R Z5095 u78 78),Z1290,Z1290⟩,⟨(R u43 Z2216 43),Z5756,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u63 (R u45 Z3119 45) 63),(R (R Z7598 u30 30) u94 94),(R u63 (R u45 Z3119 45) 63),(R u63 (R u45 Z3119 45) 63)⟩⟩,⟨⟨(R u107 Z557 107),Z4448,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u60 Z1426 60),Z5206,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2332 45),(R Z6364 u92 92),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3715,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4820 u23 23) u87 87),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1782,Z5375,Z1782,Z1782⟩,⟨(R u113 Z2616 113),(R Z6857 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z191,Z4012,Z191,Z191⟩,⟨(R (R Z1037 u88 88) u92 92),Z4992,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z2006,(R (R Z5564 u23 23) u87 87),Z2006,Z2006⟩,⟨(R u120 (R (R Z2889 u88 88) u104 104) 120),(R (R (R Z7366 u16 16) u30 30) u94 94),(R u120 (R (R Z2889 u88 88) u104 104) 120),(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩⟩,⟨⟨(R u1 Z414 1),Z4284,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1321,(R Z5119 u78 78),Z1321,Z1321⟩,⟨(R u107 Z2239 107),(R Z5984 u88 88),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3189,(R (R (R Z7656 u30 30) u88 88) u94 94),Z3189,Z3189⟩⟩,⟨⟨Z604,Z4548,Z604,Z604⟩,⟨Z1506,Z5236,Z1506,Z1506⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z6498 u30 30) u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3767,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z924,(R Z4906 u78 78),Z924,Z924⟩,⟨Z1847,(R (R Z5421 u23 23) u87 87),Z1847,Z1847⟩,⟨Z2681,(R (R Z7141 u30 30) u94 94),Z2681,Z2681⟩⟩,⟨⟨(R u70 Z276 70),Z4084,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1095,Z5024,Z1095,Z1095⟩,⟨Z2054,Z5611,Z2054,Z2054⟩,⟨(R u60 Z2959 60),(R (R Z7435 u30 30) u94 94),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z478,(R (R Z4376 u23 23) u87 87),Z478,Z478⟩,⟨Z1360,(R Z5141 u78 78),Z1360,Z1360⟩,⟨(R u107 Z2272 107),Z6144,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3321,(R (R Z7756 u92 92) u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u45 Z634 45),Z4632,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1584,Z5263,Z1584,Z1584⟩,⟨(R u49 Z2505 49),(R (R Z6586 u30 30) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3825,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z982,Z4927,Z982,Z982⟩,⟨Z1883,(R (R Z5513 u23 23) u87 87),Z1883,Z1883⟩,⟨Z2734,(R (R (R Z7248 u30 30) u92 92) u94 94),Z2734,Z2734⟩⟩,⟨⟨Z315,(R Z4149 u78 78),Z315,Z315⟩,⟨(R (R Z1223 u23 23) u56 56),(R Z5068 u78 78),(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨Z2175,Z5665,Z2175,Z2175⟩,⟨Z2997,(R (R Z7506 u88 88) u104 104),Z2997,Z2997⟩⟩,⟨⟨Z512,(R (R Z4399 u23 23) u87 87),Z512,Z512⟩,⟨(R Z1408 u92 92),(R Z5170 u78 78),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2315 109),(R (R (R Z6260 u16 16) u30 30) u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3385,(R (R Z7792 u30 30) u94 94),Z3385,Z3385⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R Z4752 u78 78),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R (R Z1646 u16 16) u30 30),(R (R Z5328 u23 23) u87 87),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨Z2522,(R (R Z6767 u16 16) u88 88),Z2522,Z2522⟩,Z3608⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3672,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z813,Z4794,Z813,Z813⟩,⟨Z1756,Z5356,Z1756,Z1756⟩,⟨Z2575,(R Z6824 u88 88),Z2575,Z2575⟩⟩,⟨⟨Z177,Z3882,Z177,Z177⟩,⟨Z1003,(R (R Z4971 u23 23) u87 87),Z1003,Z1003⟩,⟨Z1957,(R (R Z5542 u23 23) u87 87),Z1957,Z1957⟩,⟨Z2785,(R (R (R Z7337 u16 16) u88 88) u104 104),Z2785,Z2785⟩⟩,⟨⟨Z363,Z4206,Z363,Z363⟩,⟨Z1301,(R (R (R Z5104 u23 23) u78 78) u87 87),Z1301,Z1301⟩,⟨(R u107 Z2226 107),Z5768,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u109 Z3141 109),(R (R Z7603 u30 30) u94 94),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨Z568,Z4464,Z568,Z568⟩,⟨Z1430,Z5215,Z1430,Z1430⟩,⟨(R u45 Z2336 45),Z6388,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3733,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4828,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u43 Z1801 43),Z5383,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u60 Z2636 60),(R (R (R Z7059 u16 16) u30 30) u94 94),(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨(R u1 Z206 1),Z4032,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1042,Z5000,Z1042,Z1042⟩,⟨(R Z2022 u47 47),(R (R Z5572 u23 23) u87 87),(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨(R u113 Z2924 113),(R (R Z7377 u16 16) u104 104),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4296,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1330 u30 30),(R Z5125 u78 78),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u43 Z2243 43),Z5997,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z3209 u94 94),(R (R Z7691 u92 92) u104 104),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z613,Z4566,Z613,Z613⟩,⟨(R Z1513 u94 94),Z5241,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R (R Z2457 u16 16) u47 47),(R (R Z6545 u92 92) u104 104),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3774,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z931,(R Z4910 u78 78),Z931,Z931⟩,⟨Z1856,(R (R Z5426 u23 23) u87 87),Z1856,Z1856⟩,⟨(R u49 Z2694 49),(R (R Z7178 u16 16) u92 92),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u70 Z286 70),Z4104,(R u70 Z286 70),(R u70 Z286 70)⟩,⟨Z1108,Z5042,Z1108,Z1108⟩,⟨Z2062,Z5620,Z2062,Z2062⟩,⟨Z2965,(R (R Z7447 u92 92) u104 104),Z2965,Z2965⟩⟩,⟨⟨Z488,(R (R Z4380 u23 23) u87 87),Z488,Z488⟩,⟨Z1371,(R Z5148 u78 78),Z1371,Z1371⟩,⟨(R Z2294 u124 124),(R (R Z6198 u30 30) u94 94),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3325,(R (R Z7772 u30 30) u94 94),Z3325,Z3325⟩⟩,⟨⟨(R u109 Z663 109),Z4687,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R Z1593 u23 23),Z5271,(R Z1593 u23 23),(R Z1593 u23 23)⟩,⟨(R u113 Z2509 113),(R (R Z6596 u30 30) u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3559⟩⟩,⟨⟨⟨Z146,Z3859,Z146,Z146⟩,⟨Z986,(R (R Z4938 u23 23) u87 87),Z986,Z986⟩,⟨Z1887,(R (R Z5519 u23 23) u87 87),Z1887,Z1887⟩,⟨(R Z2757 u56 56),(R (R Z7257 u30 30) u94 94),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z328,(R Z4156 u78 78),Z328,Z328⟩,⟨(R Z1227 u56 56),(R Z5076 u78 78),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2193,Z5685,Z2193,Z2193⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7523 u92 92),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4403 u23 23) u87 87),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1412,(R Z5178 u78 78),Z1412,Z1412⟩,⟨(R u109 Z2320 109),(R (R Z6272 u16 16) u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3393⟩,⟨⟨Z752,(R Z4757 u78 78),Z752,Z752⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5332 u23 23) u87 87),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2526 49),(R Z6774 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3680,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z824 u78 78),Z4808,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1771,Z5363,Z1771,Z1771⟩,⟨(R u49 Z2588 49),(R Z6843 u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z182,Z3886,Z182,Z182⟩,⟨Z1007,(R (R Z4977 u23 23) u87 87),Z1007,Z1007⟩,⟨(R Z1968 u6 6),(R (R Z5546 u23 23) u87 87),(R Z1968 u6 6),(R Z1968 u6 6)⟩,⟨(R (R Z2810 u23 23) u56 56),(R (R (R (R Z7353 u16 16) u30 30) u92 92) u94 94),(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨(R (R Z377 u6 6) u16 16),Z4232,(R (R Z377 u6 6) u16 16),(R (R Z377 u6 6) u16 16)⟩,⟨Z1306,(R (R (R Z5108 u23 23) u78 78) u87 87),Z1306,Z1306⟩,⟨(R u107 Z2230 107),Z5777,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3158,(R (R Z7644 u88 88) u92 92),Z3158,Z3158⟩⟩,⟨⟨(R Z587 u16 16),Z4480,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1466,(R (R Z5224 u23 23) u87 87),Z1466,Z1466⟩,⟨(R u109 Z2356 109),Z6444,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3462⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3758,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z905,Z4847,Z905,Z905⟩,⟨(R u107 Z1819 107),Z5398,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u120 Z2660 120),(R (R (R Z7109 u30 30) u88 88) u94 94),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),(R (R Z4065 u23 23) u87 87),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1076,Z5007,Z1076,Z1076⟩,⟨(R Z2043 u104 104),Z5590,(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨(R u113 Z2937 113),Z7406,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z460,Z4336,Z460,Z460⟩,⟨Z1343,(R Z5130 u78 78),Z1343,Z1343⟩,⟨(R u43 Z2247 43),Z6016,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u63 (R (R Z3237 u47 47) u59 59) 63),(R (R (R Z7733 u30 30) u92 92) u94 94),(R u63 (R (R Z3237 u47 47) u59 59) 63),(R u63 (R (R Z3237 u47 47) u59 59) 63)⟩⟩,⟨⟨(R Z617 u92 92),Z4584,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R Z1517 u94 94),Z5248,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u128 Z2473 128),(R (R Z6572 u30 30) u94 94),(R u128 Z2473 128),(R u128 Z2473 128)⟩,Z3517⟩⟩,⟨⟨⟨Z113,Z3799,Z113,Z113⟩,⟨Z936,(R Z4915 u78 78),Z936,Z936⟩,⟨Z1862,Z5437,Z1862,Z1862⟩,⟨(R u113 Z2713 113),(R Z7196 u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R u70 Z295 70) u78 78),(R Z4130 u78 78),(R (R u70 Z295 70) u78 78),(R (R u70 Z295 70) u78 78)⟩,⟨(R u70 Z1131 70),(R Z5058 u78 78),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R Z2075 u56 56),Z5630,(R Z2075 u56 56),(R Z2075 u56 56)⟩,⟨Z2989,(R (R Z7454 u30 30) u94 94),Z2989,Z2989⟩⟩,⟨⟨Z500,(R (R Z4384 u23 23) u87 87),Z500,Z500⟩,⟨(R Z1385 u59 59),(R Z5152 u78 78),(R Z1385 u59 59),(R Z1385 u59 59)⟩,⟨(R u45 Z2307 45),(R Z6238 u16 16),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3340,(R (R Z7778 u30 30) u94 94),Z3340,Z3340⟩⟩,⟨⟨(R (R Z693 u6 6) u16 16),(R Z4733 u78 78),(R (R Z693 u6 6) u16 16),(R (R Z693 u6 6) u16 16)⟩,⟨Z1610,Z5280,Z1610,Z1610⟩,⟨(R u113 Z2513 113),Z6640,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3572⟩⟩,⟨⟨⟨Z160,Z3863,Z160,Z160⟩,⟨Z991,Z4944,Z991,Z991⟩,⟨(R u45 Z1892 45),(R (R Z5524 u23 23) u87 87),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2768,(R (R Z7295 u16 16) u88 88),Z2768,Z2768⟩⟩,⟨⟨Z335,(R Z4168 u78 78),Z335,Z335⟩,⟨Z1267,(R Z5080 u78 78),Z1267,Z1267⟩,⟨Z2201,Z5712,Z2201,Z2201⟩,⟨(R (R u60 (R Z3075 u59 59) 60) u64 64),(R (R (R Z7533 u30 30) u94 94) u104 104),(R (R u60 (R Z3075 u59 59) 60) u64 64),(R (R u60 (R Z3075 u59 59) 60) u64 64)⟩⟩,⟨⟨(R u43 Z532 43),(R (R Z4415 u23 23) u87 87),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R u60 Z1417 60),Z5195,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2324 109),(R Z6302 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3399⟩,⟨⟨Z758,Z4768,Z758,Z758⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5338 u23 23) u87 87),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2531 49),(R Z6783 u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3708,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z829 u78 78),(R (R Z4815 u23 23) u87 87),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1778,Z5368,Z1778,Z1778⟩,⟨(R u113 Z2605 113),(R (R Z6851 u30 30) u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z187,(R (R Z3996 u23 23) u87 87),Z187,Z187⟩,⟨Z1019,Z4982,Z1019,Z1019⟩,⟨(R u70 Z1988 70),(R (R Z5554 u23 23) u87 87),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R u120 Z2867 120),(R (R (R Z7362 u16 16) u30 30) u94 94),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z384,Z4268,Z384,Z384⟩,⟨Z1311,(R Z5115 u78 78),Z1311,Z1311⟩,⟨(R u107 Z2235 107),Z5855,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R (R Z7652 u30 30) u88 88) u94 94),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R Z591 u16 16),Z4508,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R Z1491 u30 30),(R (R Z5229 u23 23) u87 87),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u109 Z2361 109),(R (R (R Z6460 u30 30) u88 88) u94 94),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3467⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3762,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z920,Z4860,Z920,Z920⟩,⟨Z1833,Z5410,Z1833,Z1833⟩,⟨(R u120 Z2667 120),(R (R Z7137 u30 30) u94 94),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R u65 Z232 65),Z4070,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1090 u87 87),Z5015,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z2048,Z5603,Z2048,Z2048⟩,⟨(R u60 Z2949 60),(R Z7426 u88 88),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z472,(R (R Z4372 u23 23) u87 87),Z472,Z472⟩,⟨(R (R Z1356 u92 92) u94 94),(R Z5136 u78 78),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u43 Z2251 43),(R Z6130 u92 92),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u128 (R u120 Z3310 120) 128),(R (R (R Z7737 u30 30) u92 92) u94 94),(R u128 (R u120 Z3310 120) 128),(R u128 (R u120 Z3310 120) 128)⟩⟩,⟨⟨(R u45 Z627 45),Z4616,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u63 Z1576 63),Z5253,(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨(R u49 Z2490 49),(R (R (R Z6578 u30 30) u94 94) u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3813,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z960,(R (R Z4923 u23 23) u87 87),Z960,Z960⟩,⟨Z1873,(R (R Z5509 u23 23) u87 87),Z1873,Z1873⟩,⟨(R u113 Z2720 113),Z7225,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z300,(R Z4140 u78 78),Z300,Z300⟩,⟨Z1213,(R Z5062 u78 78),Z1213,Z1213⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5653,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2993 u124 124),(R (R Z7459 u30 30) u94 94),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4394 u23 23) u87 87),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1401,(R Z5159 u78 78),Z1401,Z1401⟩,⟨(R u45 Z2311 45),(R (R Z6253 u16 16) u92 92),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3357,(R (R (R Z7784 u30 30) u94 94) u104 104),Z3357,Z3357⟩⟩,⟨⟨(R (R (R Z697 u6 6) u16 16) u30 30),Z4741,(R (R (R Z697 u6 6) u16 16) u30 30),(R (R (R Z697 u6 6) u16 16) u30 30)⟩,⟨(R (R Z1623 u87 87) u127 127),Z5301,(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u113 Z2517 113),(R Z6732 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3589⟩⟩,⟨⟨⟨Z165,Z3873,Z165,Z165⟩,⟨Z995,Z4953,Z995,Z995⟩,⟨(R u109 Z1925 109),(R (R Z5530 u23 23) u87 87),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u120 Z2773 120),(R (R Z7308 u16 16) u88 88),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z348,(R Z4184 u78 78),Z348,Z348⟩,⟨Z1283,(R Z5086 u78 78),Z1283,Z1283⟩,⟨Z2205,Z5745,Z2205,Z2205⟩,⟨(R u63 (R u45 Z3108 45) 63),Z7586,(R u63 (R u45 Z3108 45) 63),(R u63 (R u45 Z3108 45) 63)⟩⟩,⟨⟨(R u107 Z548 107),Z4432,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u60 Z1422 60),Z5200,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2328 109),(R (R Z6316 u30 30) u94 94),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3433⟩,⟨⟨Z774,Z4779,Z774,Z774⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5343,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2552 113),(R Z6796 u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3654,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z810,Z4789,Z810,Z810⟩,⟨Z1749,Z5352,Z1749,Z1749⟩,⟨(R u113 Z2557 113),(R (R Z6819 u88 88) u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z174,Z3879,Z174,Z174⟩,⟨Z1000,(R (R Z4968 u23 23) u87 87),Z1000,Z1000⟩,⟨Z1946,(R (R Z5536 u23 23) u87 87),Z1946,Z1946⟩,⟨Z2778,(R (R (R Z7333 u16 16) u88 88) u92 92),Z2778,Z2778⟩⟩,⟨⟨Z353,Z4202,Z353,Z353⟩,⟨Z1292,(R Z5097 u78 78),Z1292,Z1292⟩,⟨(R u43 Z2218 43),Z5759,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u63 (R u45 Z3121 45) 63),(R (R (R Z7599 u30 30) u94 94) u104 104),(R u63 (R u45 Z3121 45) 63),(R u63 (R u45 Z3121 45) 63)⟩⟩,⟨⟨(R u107 Z558 107),Z4450,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1427,(R (R Z5208 u23 23) u87 87),Z1427,Z1427⟩,⟨(R u45 Z2333 45),(R (R Z6366 u30 30) u94 94),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3451⟩⟩,⟨⟨⟨Z35,Z3716,Z35,Z35⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4821 u23 23) u87 87),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1784,Z5376,Z1784,Z1784⟩,⟨(R u113 Z2617 113),Z6858,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z192,Z4016,Z192,Z192⟩,⟨(R Z1038 u88 88),Z4994,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2008,(R (R Z5566 u23 23) u87 87),Z2008,Z2008⟩,⟨(R u49 Z2902 49),(R (R (R Z7367 u16 16) u30 30) u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u1 Z420 1),Z4292,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1322,(R Z5120 u78 78),Z1322,Z1322⟩,⟨(R u107 Z2240 107),(R Z5992 u92 92),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u128 Z3195 128),(R (R (R Z7657 u30 30) u88 88) u94 94),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨Z606,Z4554,Z606,Z606⟩,⟨Z1507,Z5237,Z1507,Z1507⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R (R Z6534 u30 30) u92 92) u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3769,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z926,(R (R (R Z4907 u23 23) u78 78) u87 87),Z926,Z926⟩,⟨Z1849,(R (R Z5422 u23 23) u87 87),Z1849,Z1849⟩,⟨(R u49 Z2682 49),(R (R Z7142 u30 30) u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u70 Z277 70),Z4088,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1096,Z5027,Z1096,Z1096⟩,⟨Z2056,Z5612,Z2056,Z2056⟩,⟨(R u60 Z2960 60),(R Z7438 u104 104),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨Z480,(R (R Z4377 u23 23) u87 87),Z480,Z480⟩,⟨Z1362,(R Z5142 u78 78),Z1362,Z1362⟩,⟨(R u107 Z2273 107),(R Z6148 u104 104),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3322,(R Z7761 u92 92),Z3322,Z3322⟩⟩,⟨⟨(R u109 Z657 109),Z4644,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u63 Z1585 63),Z5266,(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨(R u113 Z2506 113),(R (R Z6588 u30 30) u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3830,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z983 u87 87),Z4929,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R Z1884 u104 104),(R (R Z5514 u23 23) u87 87),(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨Z2743,(R Z7249 u92 92),Z2743,Z2743⟩⟩,⟨⟨(R Z323 u23 23),(R Z4150 u78 78),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R (R Z1224 u23 23) u56 56),(R Z5071 u78 78),(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨Z2176,Z5666,Z2176,Z2176⟩,⟨(R Z2998 u124 124),(R Z7507 u88 88),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4400 u23 23) u87 87),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1409 u92 92),(R Z5172 u78 78),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2316 109),(R Z6264 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3388,(R Z7797 u104 104),Z3388,Z3388⟩⟩,⟨⟨(R (R Z749 u16 16) u47 47),(R Z4753 u78 78),(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨(R (R Z1647 u30 30) u64 64),(R (R Z5329 u23 23) u87 87),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u49 Z2523 49),(R (R Z6769 u16 16) u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3674,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z820,(R (R Z4799 u23 23) u87 87),Z820,Z820⟩,⟨Z1768,Z5357,Z1768,Z1768⟩,⟨(R u49 Z2576 49),(R Z6829 u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z178,Z3883,Z178,Z178⟩,⟨Z1004,(R (R Z4972 u23 23) u87 87),Z1004,Z1004⟩,⟨Z1964,(R (R Z5543 u23 23) u87 87),Z1964,Z1964⟩,⟨Z2787,(R (R Z7338 u16 16) u88 88),Z2787,Z2787⟩⟩,⟨⟨Z372,Z4207,Z372,Z372⟩,⟨Z1302,(R (R (R Z5105 u23 23) u78 78) u87 87),Z1302,Z1302⟩,⟨(R u107 Z2227 107),Z5769,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u109 Z3150 109),(R (R Z7633 u88 88) u92 92),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z573,Z4472,Z573,Z573⟩,⟨(R u60 Z1431 60),Z5217,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2337 45),(R (R Z6414 u30 30) u94 94),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3735,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z883,Z4836,Z883,Z883⟩,⟨(R u43 Z1802 43),Z5388,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u60 Z2637 60),(R (R Z7073 u30 30) u94 94),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨(R u1 Z207 1),Z4044,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1063 u23 23),Z5002,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z2034,(R (R Z5575 u23 23) u87 87),Z2034,Z2034⟩,⟨(R u113 Z2928 113),(R Z7399 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z449 65),Z4306,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1333 u30 30),(R Z5127 u78 78),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u43 Z2244 43),Z6000,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R (R u63 (R (R Z3232 u47 47) u59 59) 63) u64 64),(R (R Z7697 u30 30) u94 94),(R (R u63 (R (R Z3232 u47 47) u59 59) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u59 59) 63) u64 64)⟩⟩,⟨⟨(R Z614 u92 92),Z4568,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R Z1514 u94 94),Z5242,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R Z6546 u92 92) u104 104),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3793,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z932,(R Z4911 u78 78),Z932,Z932⟩,⟨Z1858,(R (R Z5429 u23 23) u87 87),Z1858,Z1858⟩,⟨(R u49 Z2700 49),(R (R (R Z7179 u16 16) u30 30) u94 94),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u70 Z289 70),Z4116,(R u70 Z289 70),(R u70 Z289 70)⟩,⟨(R (R Z1120 u6 6) u30 30),Z5045,(R (R Z1120 u6 6) u30 30),(R (R Z1120 u6 6) u30 30)⟩,⟨Z2064,Z5623,Z2064,Z2064⟩,⟨Z2978,(R Z7448 u92 92),Z2978,Z2978⟩⟩,⟨⟨Z489,(R (R Z4381 u23 23) u87 87),Z489,Z489⟩,⟨(R Z1382 u59 59),(R Z5149 u78 78),(R Z1382 u59 59),(R Z1382 u59 59)⟩,⟨(R u45 Z2299 45),(R (R Z6200 u30 30) u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3327,(R (R Z7774 u30 30) u94 94),Z3327,Z3327⟩⟩,⟨⟨(R u109 Z664 109),Z4688,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1599,Z5272,Z1599,Z1599⟩,⟨(R u113 Z2510 113),Z6612,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3561⟩⟩,⟨⟨⟨Z152,Z3860,Z152,Z152⟩,⟨(R Z988 u87 87),Z4939,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R Z1888 u104 104),(R (R Z5521 u23 23) u87 87),(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨(R u120 Z2762 120),(R (R (R Z7259 u30 30) u94 94) u104 104),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z330,(R Z4160 u78 78),Z330,Z330⟩,⟨Z1254,(R Z5077 u78 78),Z1254,Z1254⟩,⟨Z2195,Z5693,Z2195,Z2195⟩,⟨(R u60 Z3067 60),(R (R Z7525 u92 92) u104 104),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u43 Z528 43),(R (R Z4404 u23 23) u87 87),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1414,(R Z5181 u78 78),Z1414,Z1414⟩,⟨(R u109 Z2321 109),(R Z6278 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3394⟩,⟨⟨Z753,(R Z4759 u78 78),Z753,Z753⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z5333 u23 23) u87 87),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2527 49),(R Z6777 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3684,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z825 u78 78),Z4811,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1772,Z5365,Z1772,Z1772⟩,⟨(R u49 Z2591 49),(R (R Z6848 u30 30) u94 94),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z184,Z3976,Z184,Z184⟩,⟨Z1008,Z4979,Z1008,Z1008⟩,⟨(R u70 Z1976 70),(R (R Z5549 u23 23) u87 87),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R u120 Z2816 120),(R (R Z7354 u16 16) u92 92),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R (R Z379 u6 6) u16 16),Z4248,(R (R Z379 u6 6) u16 16),(R (R Z379 u6 6) u16 16)⟩,⟨Z1307,(R (R (R Z5109 u23 23) u78 78) u87 87),Z1307,Z1307⟩,⟨(R u107 Z2232 107),Z5802,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z3179 u64 64),(R (R (R Z7646 u88 88) u92 92) u104 104),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z588 u16 16),Z4484,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1477,(R (R Z5225 u23 23) u87 87),Z1477,Z1477⟩,⟨(R u109 Z2357 109),(R (R Z6454 u88 88) u92 92),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3759,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z906,Z4854,Z906,Z906⟩,⟨(R u107 Z1827 107),Z5401,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u120 Z2661 120),(R (R (R Z7128 u30 30) u92 92) u94 94),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R (R Z4066 u23 23) u87 87),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1077,Z5010,Z1077,Z1077⟩,⟨(R Z2044 u104 104),Z5592,(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨Z2942,(R (R Z7414 u30 30) u94 94),Z2942,Z2942⟩⟩,⟨⟨Z466,(R (R Z4369 u23 23) u87 87),Z466,Z466⟩,⟨Z1353,(R Z5131 u78 78),Z1353,Z1353⟩,⟨(R u60 (R u43 Z2248 43) 60),Z6017,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨(R u128 (R u120 Z3304 120) 128),(R (R (R Z7734 u30 30) u92 92) u94 94),(R u128 (R u120 Z3304 120) 128),(R u128 (R u120 Z3304 120) 128)⟩⟩,⟨⟨Z618,Z4592,Z618,Z618⟩,⟨Z1518,Z5249,Z1518,Z1518⟩,⟨(R u128 Z2477 128),(R (R Z6574 u30 30) u94 94),(R u128 Z2477 128),(R u128 Z2477 128)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3800,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z957 u23 23),(R Z4916 u78 78),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1863,Z5449,Z1863,Z1863⟩,⟨(R u113 Z2714 113),Z7216,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R u70 Z297 70) u78 78),(R (R (R Z4134 u23 23) u78 78) u87 87),(R (R u70 Z297 70) u78 78),(R (R u70 Z297 70) u78 78)⟩,⟨(R u70 Z1140 70),(R (R (R Z5059 u23 23) u78 78) u87 87),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5638,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2990,(R (R (R Z7455 u30 30) u94 94) u104 104),Z2990,Z2990⟩⟩,⟨⟨Z501,(R (R Z4386 u23 23) u87 87),Z501,Z501⟩,⟨Z1397,(R Z5155 u78 78),Z1397,Z1397⟩,⟨(R u45 Z2308 45),(R Z6240 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3351,(R (R Z7779 u30 30) u94 94),Z3351,Z3351⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4734,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R (R Z1620 u87 87) u127 127),Z5283,(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u113 Z2514 113),Z6676,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3575⟩⟩,⟨⟨⟨Z161,Z3864,Z161,Z161⟩,⟨Z992,Z4947,Z992,Z992⟩,⟨(R u45 Z1899 45),(R (R Z5525 u23 23) u87 87),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2769,(R (R (R Z7298 u16 16) u30 30) u94 94),Z2769,Z2769⟩⟩,⟨⟨Z341,(R Z4170 u78 78),Z341,Z341⟩,⟨Z1278,(R Z5081 u78 78),Z1278,Z1278⟩,⟨Z2202,Z5730,Z2202,Z2202⟩,⟨(R u60 (R Z3076 u59 59) 60),(R (R Z7535 u30 30) u94 94),(R u60 (R Z3076 u59 59) 60),(R u60 (R Z3076 u59 59) 60)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4416 u23 23) u87 87),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1419,Z5196,Z1419,Z1419⟩,⟨(R u109 Z2325 109),(R Z6304 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3412⟩,⟨⟨Z764,Z4769,Z764,Z764⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5340,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2532 49),(R (R Z6784 u30 30) u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3710,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4816 u23 23) u87 87),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1779,Z5371,Z1779,Z1779⟩,⟨(R u113 Z2612 113),(R (R Z6852 u30 30) u94 94),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z188,Z4000,Z188,Z188⟩,⟨Z1025,Z4985,Z1025,Z1025⟩,⟨(R u70 Z1989 70),(R (R Z5557 u23 23) u87 87),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨(R u128 (R u120 Z2868 120) 128),(R (R (R Z7363 u16 16) u30 30) u94 94),(R u128 (R u120 Z2868 120) 128),(R u128 (R u120 Z2868 120) 128)⟩⟩,⟨⟨(R u70 Z390 70),Z4274,(R u70 Z390 70),(R u70 Z390 70)⟩,⟨Z1315,(R Z5116 u78 78),Z1315,Z1315⟩,⟨(R u107 Z2236 107),Z5882,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R Z3184 u30 30) u64 64),(R (R (R Z7653 u30 30) u88 88) u94 94),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨Z592,Z4516,Z592,Z592⟩,⟨Z1503,(R (R Z5230 u23 23) u87 87),Z1503,Z1503⟩,⟨(R u109 Z2363 109),(R Z6462 u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3488⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3763,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z921,Z4861,Z921,Z921⟩,⟨Z1837,(R (R Z5418 u23 23) u87 87),Z1837,Z1837⟩,⟨Z2670,(R (R Z7138 u30 30) u94 94),Z2670,Z2670⟩⟩,⟨⟨(R u65 Z233 65),Z4072,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1091 u87 87),Z5016,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2050,Z5608,Z2050,Z2050⟩,⟨(R u60 Z2950 60),(R (R Z7428 u88 88) u104 104),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z475,(R (R Z4373 u23 23) u87 87),Z475,Z475⟩,⟨(R Z1357 u92 92),(R Z5138 u78 78),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u60 (R u43 Z2252 43) 60),(R (R Z6134 u30 30) u94 94),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨(R u128 (R (R Z3313 u124 124) u127 127) 128),(R (R (R Z7738 u30 30) u92 92) u94 94),(R u128 (R (R Z3313 u124 124) u127 127) 128),(R u128 (R (R Z3313 u124 124) u127 127) 128)⟩⟩,⟨⟨(R u45 Z628 45),Z4624,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1578,Z5256,Z1578,Z1578⟩,⟨(R u49 Z2491 49),(R (R (R Z6580 u30 30) u94 94) u104 104),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3533⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3817,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z970,Z4924,Z970,Z970⟩,⟨Z1877,(R (R Z5510 u23 23) u87 87),Z1877,Z1877⟩,⟨(R u113 Z2725 113),(R (R (R Z7229 u30 30) u88 88) u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z302,(R Z4142 u78 78),Z302,Z302⟩,⟨Z1215,(R Z5063 u78 78),Z1215,Z1215⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5658,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2994 u124 124),(R (R Z7502 u88 88) u92 92),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4396 u23 23) u87 87),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1403,(R Z5160 u78 78),Z1403,Z1403⟩,⟨(R (R u45 Z2312 45) u47 47),(R (R Z6254 u16 16) u92 92),(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨Z3359,(R (R Z7787 u30 30) u94 94),Z3359,Z3359⟩⟩,⟨⟨Z724,Z4746,Z724,Z724⟩,⟨(R (R Z1624 u87 87) u127 127),Z5305,(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R u113 Z2518 113),(R (R Z6739 u30 30) u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3591⟩⟩,⟨⟨⟨Z166,Z3874,Z166,Z166⟩,⟨Z996,Z4955,Z996,Z996⟩,⟨(R u109 Z1930 109),(R (R Z5532 u23 23) u87 87),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u120 Z2774 120),(R (R Z7310 u16 16) u92 92),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R Z349 u87 87),Z4193,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1284,(R (R (R Z5088 u23 23) u78 78) u87 87),Z1284,Z1284⟩,⟨Z2206,Z5753,Z2206,Z2206⟩,⟨(R u45 Z3113 45),(R (R (R Z7588 u30 30) u92 92) u94 94),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u107 Z551 107),Z4436,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u60 Z1423 60),Z5201,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2329,Z6320,Z2329,Z2329⟩,Z3434⟩,⟨⟨Z775,Z4782,Z775,Z775⟩,⟨Z1731,Z5344,Z1731,Z1731⟩,⟨(R u113 Z2553 113),(R (R Z6797 u30 30) u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3635⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37168 ok37168)
