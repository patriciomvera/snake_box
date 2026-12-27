import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s30649 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 954870334661230632) (lf 57349) (lf 57349)) (node (lf 7852204083) (lf 6715389554328785485864) (lf 7852204083) (lf 7852204083)) (node (lf 1745107) (lf 130849266073612) (lf 1745107) (lf 1745107)) (lf 7852679253)) (node (node (lf 1215988393071165446) (lf 113259361976344) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 35738356244511) (lf 9371783759039157452854) (lf 35738356244511) (lf 35738356244511)) (node (lf 1663131) (lf 855781796473192498) (lf 1663131) (lf 1663131)) (lf 141304358985919)) (node (node (lf 12684894363) (lf 1144026465202847820) (lf 12684894363) (lf 12684894363)) (node (lf 97926681115943859833552900) (lf 1144019866924875840) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040911047) (lf 846777896424374314) (lf 16040911047) (lf 16040911047)) (lf 3408183)) (node (node (lf 15637749927) (lf 954875276826345496) (lf 15637749927) (lf 15637749927)) (node (lf 59929625468941) (lf 17181409363) (lf 59929625468941) (lf 59929625468941)) (node (lf 1067481769849749676) (lf 1153051259327840312) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3277175))) (node (node (node (lf 2617319431) (lf 918841538581725238) (lf 2617319431) (lf 2617319431)) (node (lf 7010591510958326464662) (lf 7822257249148155150376) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778263) (lf 140751447654412) (lf 778263) (lf 778263)) (lf 16577880247)) (node (node (lf 7600770206283894702214) (lf 819747500822282280) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 140200686117047) (lf 1080963973644025910) (lf 140200686117047) (lf 140200686117047)) (node (lf 778271) (lf 130854501482606) (lf 778271) (lf 778271)) (lf 3252619)) (node (node (lf 105014166282383) (lf 86867861291032) (lf 105014166282383) (lf 105014166282383)) (node (lf 13893165191) (lf 8855365009061525962828) (lf 13893165191) (lf 13893165191)) (node (lf 132506789404873) (lf 140749836845104) (lf 132506789404873) (lf 132506789404873)) (lf 3227973)) (node (node (lf 1053944578930204810) (lf 7084306415907579953182) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 1695823) (lf 6789149491433807593480) (lf 1695823) (lf 1695823)) (node (lf 17114734831) (lf 1098992670905106512) (lf 17114734831) (lf 17114734831)) (lf 3539327))) (node (node (node (lf 9740061028098481635332) (lf 927848738507571264) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 35737953443865) (lf 8855392010868080934952) (lf 35737953443865) (lf 35737953443865)) (node (lf 2023575) (lf 1098981672701820942) (lf 2023575) (lf 2023575)) (lf 17248755897)) (node (node (lf 1736850) (lf 837769595913191478) (lf 1736850) (lf 1736850)) (node (lf 35738356228145) (lf 918836585008037946) (lf 35738356228145) (lf 35738356228145)) (node (lf 1990885) (lf 1071984265401319528) (lf 1990885) (lf 1990885)) (lf 3375385)) (node (node (lf 15302230184) (lf 954857684640038936) (lf 15302230184) (lf 15302230184)) (node (lf 110514274869385) (lf 122608164077576) (lf 110514274869385) (lf 110514274869385)) (node (lf 8255283307) (lf 1062963868517138480) (lf 8255283307) (lf 8255283307)) (lf 3391835)) (node (node (lf 16040583339) (lf 8855256897381701435422) (lf 16040583339) (lf 16040583339)) (node (lf 8781650092566125297806) (lf 882808890184990728) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129722695761) (lf 1153052359242137662) (lf 62129722695761) (lf 62129722695761)) (lf 131954482741360))) (node (node (node (lf 2885804043) (lf 113262784675918) (lf 2885804043) (lf 2885804043)) (node (lf 138001394393259) (lf 8855301941074556616748) (lf 138001394393259) (lf 138001394393259)) (node (lf 1007691) (lf 828755800662409258) (lf 1007691) (lf 1007691)) (lf 16846250171)) (node (node (lf 10330573028832560988168) (lf 900825488254632000) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1153027620231151776) (lf 900825485033406528) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 15906709733) (lf 882808892198256678) (lf 15906709733) (lf 15906709733)) (lf 3195179)) (node (node (lf 15503515783) (lf 102261024309272) (lf 15503515783) (lf 15503515783)) (node (lf 7181295691) (lf 116011630624816) (lf 7181295691) (lf 7181295691)) (node (lf 7584194637) (lf 1062952878098710578) (lf 7584194637) (lf 7584194637)) (lf 3211625)) (node (node (lf 1369129474381414440) (lf 7527172388865490616350) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 114912858316945) (lf 97867272699916) (lf 114912858316945) (lf 114912858316945)) (node (lf 141303419347153) (lf 1153055660595642472) (lf 141303419347153) (lf 141303419347153)) (lf 878296495940796446)))) (node (node (node (node (lf 1138823) (lf 864785690750451747) (lf 1138823) (lf 1138823)) (node (lf 31339772796967) (lf 7527046293573482151976) (lf 31339772796967) (lf 31339772796967)) (node (lf 1744981) (lf 140749434142732) (lf 1744981) (lf 1744981)) (lf 16443547861)) (node (node (lf 113809185431691) (lf 139647641436184) (lf 113809185431691) (lf 113809185431691)) (node (lf 69823350956063) (lf 864791190456238134) (lf 69823350956063) (lf 69823350956063)) (node (lf 6510321749) (lf 855785095008075832) (lf 6510321749) (lf 6510321749)) (lf 9445881521099734106334)) (node (node (lf 14832607393) (lf 1080980468466057300) (lf 14832607393) (lf 14832607393)) (node (lf 8412670172896167502018) (lf 9371864833728054919240) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9076870068535266164902) (lf 140750106214442) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3506491)) (node (node (lf 1044936279962468488) (lf 954876376337989656) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 130306155323595) (lf 140753059438696) (lf 130306155323595) (lf 130306155323595)) (node (lf 62129856929871) (lf 1044939579771912254) (lf 62129856929871) (lf 62129856929871)) (lf 3375485))) (node (node (node (lf 11208302727) (lf 1080971125167358006) (lf 11208302727) (lf 11208302727)) (node (lf 9076653869361651826838) (lf 7527136365566029725736) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511432038938879508502) (lf 1099008059235991564) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 17249001717)) (node (node (lf 114909770817673) (lf 918826692624613416) (lf 114909770817673) (lf 114909770817673)) (node (lf 12819325111) (lf 7527136375461634375738) (lf 12819325111) (lf 12819325111)) (node (lf 12986944728738600517712) (lf 936853186835775550) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3178761)) (node (node (lf 8191210140627843104910) (lf 819747494782369816) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 57729259987013) (lf 1080976068271931468) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108608430249) (lf 127555966140464) (lf 128108608430249) (lf 128108608430249)) (lf 3539273)) (node (node (lf 59926403964941) (lf 756691605259616286) (lf 59926403964941) (lf 59926403964941)) (node (lf 100949364644900102929465414) (lf 103363220209672) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 140203773452495) (lf 1099005865044639848) (lf 140203773452495) (lf 140203773452495)) (lf 107214866432035))) (node (node (node (lf 92918464454791) (lf 1144021520621748288) (lf 92918464454791) (lf 92918464454791)) (node (lf 12953526441) (lf 7084369473998944649260) (lf 12953526441) (lf 12953526441)) (node (lf 5973385289) (lf 1153029266276384782) (lf 5973385289) (lf 5973385289)) (lf 1153056760913395896)) (node (node (lf 3691241495) (lf 927841588460765238) (lf 3691241495) (lf 3691241495)) (node (lf 1441187619047669808) (lf 927843784262795322) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1892547) (lf 140753327358060) (lf 1892547) (lf 1892547)) (lf 3522841)) (node (node (lf 10846928731713944436742) (lf 900819985864507416) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 114912455598217) (lf 122608700391436) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040960235) (lf 1071984262045827120) (lf 16040960235) (lf 16040960235)) (lf 3408225)) (node (node (lf 16040386703) (lf 7527109338470707314718) (lf 16040386703) (lf 16040386703)) (node (lf 44535523156041) (lf 1071960074534895624) (lf 44535523156041) (lf 44535523156041)) (node (lf 13577312605488510992464) (lf 1153049061109858372) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 107213926793240))) (node (node (node (lf 11476885643) (lf 1080980471888609364) (lf 11476885643) (lf 11476885643)) (node (lf 9224227824150620029098) (lf 918828888426643500) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1827037) (lf 140748898172970) (lf 1827037) (lf 1827037)) (lf 208915397509212)) (node (node (lf 2080595979) (lf 105562780729408) (lf 2080595979) (lf 2080595979)) (node (lf 565315) (lf 7822338327135587500096) (lf 565315) (lf 565315)) (node (lf 16443613413) (lf 140750106181670) (lf 16443613413) (lf 16443613413)) (lf 3391789)) (node (node (lf 31339370061863) (lf 918839882200645656) (lf 31339370061863) (lf 31339370061863)) (node (lf 15772278987) (lf 17181696048) (lf 15772278987) (lf 15772278987)) (node (lf 110016382146554406048989228) (lf 1153025970157371442) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3178861)) (node (node (lf 11216124835161333661736) (lf 8855337962174994251806) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 132505178579145) (lf 127554087092236) (lf 132505178579145) (lf 132505178579145)) (lf 1085498367919587536) (lf 900827138461597726)))) (node (node (node (node (lf 1597579) (lf 918841537910636588) (lf 1597579) (lf 1597579)) (node (lf 34638307680295) (lf 8855211866882985787432) (lf 34638307680295) (lf 34638307680295)) (node (lf 14564368581) (lf 107764756545548) (lf 14564368581) (lf 14564368581)) (lf 8523800679)) (node (node (lf 10671497359) (lf 900806796556959774) (lf 10671497359) (lf 10671497359)) (node (lf 69823216672799) (lf 7600959378354602573878) (lf 69823216672799) (lf 69823216672799)) (node (lf 761941) (lf 1062950677867495480) (lf 761941) (lf 761941)) (lf 9408965512754617893054)) (node (node (lf 34636696870927) (lf 1144046256412147824) (lf 34636696870927) (lf 34636696870927)) (node (lf 1026937276964839618) (lf 9371873840927309676616) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 62129453998121) (lf 1153051258388316202) (lf 62129453998121) (lf 62129453998121)) (lf 3375425)) (node (node (lf 10994736873683535806474) (lf 1080980466318344216) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 130306960662733) (lf 140746615259144) (lf 130306960662733) (lf 130306960662733)) (node (lf 69826438291535) (lf 1044942878306795588) (lf 69826438291535) (lf 69826438291535)) (lf 3506557))) (node (node (node (lf 13355835527) (lf 918841538850160698) (lf 13355835527) (lf 13355835527)) (node (lf 3825655849) (lf 9371810772940340330536) (lf 3825655849) (lf 3825655849)) (node (lf 2023641) (lf 846770197963816974) (lf 2023641) (lf 2023641)) (lf 17249001657)) (node (node (lf 114359947894926) (lf 1080956279210246184) (lf 114359947894926) (lf 114359947894926)) (node (lf 17114325179) (lf 8855301948771138011194) (lf 17114325179) (lf 17114325179)) (node (lf 1585320401457315920) (lf 1098982773421408318) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3326217)) (node (node (lf 12953329823) (lf 954855485616750616) (lf 12953329823) (lf 12953329823)) (node (lf 44535120437257) (lf 1080980466318442580) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241449) (lf 17181409328) (lf 15638241449) (lf 15638241449)) (lf 3457359)) (node (node (lf 15906218155) (lf 7822194193255813709854) (lf 15906218155) (lf 15906218155)) (node (lf 114912858300615) (lf 1062924286098276360) (lf 114912858300615) (lf 114912858300615)) (node (lf 9372026984762366017742) (lf 140753327587436) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 107213927612460))) (node (node (node (lf 92368641532038) (lf 109964249792584) (lf 92368641532038) (lf 92368641532038)) (node (lf 34638576050203) (lf 7084387488397454164012) (lf 34638576050203) (lf 34638576050203)) (node (lf 5973286937) (lf 1153051256509267982) (lf 5973286937) (lf 5973286937)) (lf 2056315)) (node (node (lf 12282224791) (lf 1144014370574942262) (lf 12282224791) (lf 12282224791)) (node (lf 141300197744825) (lf 8855392020763685584954) (lf 141300197744825) (lf 141300197744825)) (node (lf 1089999768121016514) (lf 828753594659766310) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3522847)) (node (node (lf 12282306727) (lf 100062001020952) (lf 12282306727) (lf 12282306727)) (node (lf 8560262142083443769540) (lf 122606956314666) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16846282987) (lf 140753326932016) (lf 16846282987) (lf 16846282987)) (lf 3514795)) (node (node (lf 130853293572238) (lf 8855274911780210950174) (lf 130853293572238) (lf 130853293572238)) (node (lf 62127843434569) (lf 8707908112678497615880) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507192107241) (lf 8781695128555888640080) (lf 132507192107241) (lf 132507192107241)) (lf 109964249595928))) (node (node (node (lf 1207006482449645572) (lf 1144046259834699888) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 9224227823600260169882) (lf 9371900847131911159852) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1810587) (lf 104464342564912) (lf 1810587) (lf 1810587)) (lf 69827243663423)) (node (node (lf 1269899) (lf 927851484065415240) (lf 1269899) (lf 1269899)) (node (lf 1613893) (lf 7822347334334842257472) (lf 1613893) (lf 1613893)) (node (lf 2007269) (lf 8707908129171172032550) (lf 2007269) (lf 2007269)) (lf 3309873)) (node (node (lf 57728185999399) (lf 1080969471201902616) (lf 57728185999399) (lf 57728185999399)) (node (lf 1679437) (lf 116012436914256) (lf 1679437) (lf 1679437)) (node (lf 132507057823949) (lf 882808893406216248) (lf 132507057823949) (lf 132507057823949)) (lf 3285391)) (node (node (lf 133603213631667) (lf 8855355976573503766558) (lf 133603213631667) (lf 133603213631667)) (node (lf 1080978823360118984) (lf 103365233393676) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 7986913395) (lf 107212987695134)))) (node (node (node (node (lf 4630585349) (lf 1080971124496269356) (lf 4630585349) (lf 4630585349)) (node (lf 105015777091751) (lf 819747497601056808) (lf 105015777091751) (lf 105015777091751)) (node (lf 974937) (lf 130854501072908) (lf 974937) (lf 974937)) (lf 2089207)) (node (node (lf 13892706443) (lf 86871083057182) (lf 13892706443) (lf 13892706443)) (node (lf 106115691405471) (lf 8855355989767643299894) (lf 106115691405471) (lf 106115691405471)) (node (lf 1810637) (lf 107764757299268) (lf 1810637) (lf 1810637)) (lf 17248952513)) (node (node (lf 10551960982613777367054) (lf 864777994168942616) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 13893181639) (lf 1080973869248675912) (lf 13893181639) (lf 13893181639)) (node (lf 13282128667113555558440) (lf 140749434142768) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3506497)) (node (node (lf 102815948431499) (lf 1144046255204073496) (lf 102815948431499) (lf 102815948431499)) (node (lf 1062963875027697860) (lf 936836692550746120) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 140203907735783) (lf 140750643232836) (lf 140203907735783) (lf 140203907735783)) (lf 3408255))) (node (node (node (lf 1122313) (lf 1080971125435793466) (lf 1122313) (lf 1122313)) (node (lf 31339772715033) (lf 7822338313941447966760) (lf 31339772715033) (lf 31339772715033)) (node (lf 2023647) (lf 140747018207246) (lf 2023647) (lf 2023647)) (lf 16443580601)) (node (node (lf 1269907) (lf 954857688666898476) (lf 1269907) (lf 1269907)) (node (lf 140200551833759) (lf 900822186498523194) (lf 140200551833759) (lf 140200551833759)) (node (lf 843843) (lf 140750643003460) (lf 843843) (lf 843843)) (lf 3293453)) (node (node (lf 319523) (lf 819749693805658136) (lf 319523) (lf 319523)) (node (lf 99135754527527676485877828) (lf 122606285029384) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638012073) (lf 1062957271447273520) (lf 15638012073) (lf 15638012073)) (lf 3490133)) (node (node (lf 12819194023) (lf 7379517371482252951582) (lf 12819194023) (lf 12819194023)) (node (lf 131405532717199) (lf 7010591485112017682440) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129856946225) (lf 1153035866567475262) (lf 62129856946225) (lf 62129856946225)) (lf 109964250185800))) (node (node (node (lf 109962438246537) (lf 112163273048140) (lf 109962438246537) (lf 109962438246537)) (node (lf 105016045559979) (lf 7527136367765052981292) (lf 105016045559979) (lf 105016045559979)) (node (lf 761931) (lf 1062940782262845478) (lf 761931) (lf 761931)) (lf 17114816755)) (node (node (lf 1261038683667218440) (lf 954865385248292922) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 141300197728417) (lf 9372026955618059157562) (lf 141300197728417) (lf 141300197728417)) (node (lf 7047258181) (lf 846777896155938854) (lf 7047258181) (lf 7047258181)) (lf 3260711)) (node (node (lf 127005875314855) (lf 900822184887795736) (lf 127005875314855) (lf 127005875314855)) (node (lf 8560262142083443769480) (lf 129757338665068) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15772246187) (lf 7010591508201761865778) (lf 15772246187) (lf 15772246187)) (lf 3260771)) (node (node (lf 35737416605737) (lf 7822284265248361283614) (lf 35737416605737) (lf 35737416605737)) (node (lf 62128917192781) (lf 1044913185854963724) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192074449) (lf 1153052360450097232) (lf 132507192074449) (lf 132507192074449)) (lf 13087014936))) (node (node (node (lf 1207006484530044932) (lf 102264245534744) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 12953559213) (lf 7379535399074901999670) (lf 12953559213) (lf 12953559213)) (node (lf 1728715) (lf 134151156957232) (lf 1728715) (lf 1728715)) (lf 14093884494345342271550)) (node (node (lf 12550660251) (lf 1144024266179592264) (lf 12550660251) (lf 12550660251)) (node (lf 55531042086981) (lf 954868680561950784) (lf 55531042086981) (lf 55531042086981)) (node (lf 7047274535) (lf 1153052357631524902) (lf 7047274535) (lf 7047274535)) (lf 3424565)) (node (node (lf 57727649128457) (lf 954873077803057176) (lf 57727649128457) (lf 57727649128457)) (node (lf 59928820162629) (lf 129754989428819) (lf 59928820162629) (lf 59928820162629)) (node (lf 1080994218402152652) (lf 140750106329144) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3457393)) (node (node (lf 133053390700723) (lf 9371900839435329765406) (lf 133053390700723) (lf 133053390700723)) (node (lf 1080978823225868432) (lf 103365501861900) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 16577880243) (lf 878304193193394216))))) (node (node (node (node (node (lf 90117) (lf 107213658783784) (lf 90117) (lf 90117)) (node (lf 20669988914) (lf 6862963506918730334248) (lf 20669988914) (lf 20669988914)) (node (lf 1728707) (lf 17180262412) (lf 1728707) (lf 1728707)) (lf 7852564565)) (node (node (lf 1216014781350232070) (lf 116557896908824) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 69823350956091) (lf 7379562420672666271798) (lf 69823350956091) (lf 69823350956091)) (node (lf 2056347) (lf 1062947379332612146) (lf 2056347) (lf 2056347)) (lf 141304358887615)) (node (node (lf 1548443) (lf 954876380364570702) (lf 1548443) (lf 1548443)) (node (lf 117111747322053) (lf 7600977402648716738632) (lf 117111747322053) (lf 117111747322053)) (node (lf 16040911015) (lf 1153022671085568042) (lf 16040911015) (lf 16040911015)) (lf 3424567)) (node (node (lf 12416524425) (lf 112156629106712) (lf 12416524425) (lf 12416524425)) (node (lf 100344827939109294114947140) (lf 17181597884) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1080994217999302828) (lf 1153052358839484472) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 3449251))) (node (node (node (lf 2617368583) (lf 927848737836482614) (lf 2617368583) (lf 2617368583)) (node (lf 9076653869361651925158) (lf 837761896110571560) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 974919) (lf 1062977062656868364) (lf 974919) (lf 974919)) (lf 17114783975)) (node (node (lf 88520417992841) (lf 837761899331797032) (lf 88520417992841) (lf 88520417992841)) (node (lf 12953575583) (lf 1144014369366736950) (lf 12953575583) (lf 12953575583)) (node (lf 1827023) (lf 134153036365940) (lf 1827023) (lf 1827023)) (lf 3293443)) (node (node (lf 105014031999119) (lf 1080950779503951896) (lf 105014031999119) (lf 105014031999119)) (node (lf 15503777927) (lf 954875277631717452) (lf 15503777927) (lf 15503777927)) (node (lf 132506789404841) (lf 104466221613104) (lf 132506789404841) (lf 132506789404841)) (lf 3342661)) (node (node (lf 1417261) (lf 7379454321087469649950) (lf 1417261) (lf 1417261)) (node (lf 61028331806735) (lf 846767998537875464) (lf 61028331806735) (lf 61028331806735)) (node (lf 16175194319) (lf 140751448539216) (lf 16175194319) (lf 16175194319)) (lf 107212987195422))) (node (node (node (lf 9740205152082650513412) (lf 954870336271843392) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 106115288719529) (lf 9371900844932887904296) (lf 106115288719529) (lf 106115288719529)) (node (lf 9076798002143725928598) (lf 140750105985038) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 15638143161)) (node (node (lf 1237015) (lf 864791193677463606) (lf 1237015) (lf 1237015)) (node (lf 1441187619047669808) (lf 8855355991966666555450) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1876163) (lf 140753058922600) (lf 1876163) (lf 1876163)) (lf 3408153)) (node (node (lf 15302230184) (lf 94564442800152) (lf 15302230184) (lf 15302230184)) (node (lf 114912455614601) (lf 140752454746120) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315742763) (lf 1071971067906097200) (lf 7315742763) (lf 7315742763)) (lf 3490139)) (node (node (lf 16040419471) (lf 9371765731446508404766) (lf 16040419471) (lf 16040419471)) (node (lf 8781650092566125265038) (lf 936852085713534984) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129722695729) (lf 8707800059272789360708) (lf 62129722695729) (lf 62129722695729)) (lf 139651064135806))) (node (node (node (lf 10403045515) (lf 1080977173353726030) (lf 10403045515) (lf 10403045515)) (node (lf 105015911211163) (lf 9371810775139363586092) (lf 105015911211163) (lf 105015911211163)) (node (lf 614427) (lf 103365502828586) (lf 614427) (lf 614427)) (lf 1144052310303654074)) (node (node (lf 1261056277933662216) (lf 918839886764146752) (lf 1261056277933662216) (lf 1261056277933662216)) (node (lf 1153027620231119008) (lf 8855337980866691924032) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16443580645) (lf 936852087726800934) (lf 16443580645) (lf 16443580645)) (lf 3244331)) (node (node (lf 127005875298439) (lf 1080966172666970136) (lf 127005875298439) (lf 127005875298439)) (node (lf 13893214411) (lf 122608700391472) (lf 13893214411) (lf 13893214411)) (node (lf 7584194605) (lf 1071960077353467954) (lf 7584194605) (lf 7584194605)) (lf 3228009)) (node (node (lf 11216124835161333661736) (lf 7600959365160463040542) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 132505178595529) (lf 101165807632396) (lf 132505178595529) (lf 132505178595529)) (node (lf 141303419314385) (lf 1153052362329145452) (lf 141303419314385) (lf 141303419314385)) (lf 878301993499017246)))) (node (node (node (node (lf 1204359) (lf 864785690951942188) (lf 1204359) (lf 1204359)) (node (lf 34638441930791) (lf 7600833269868454576168) (lf 34638441930791) (lf 34638441930791)) (node (lf 102762974726248130400632900) (lf 103366441500684) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 134706416615636)) (node (node (lf 87420906365063) (lf 819742003264143390) (lf 87420906365063) (lf 87420906365063)) (node (lf 34638576148511) (lf 8855301946572114755638) (lf 34638576148511) (lf 34638576148511)) (node (lf 6510321741) (lf 882806692772347960) (lf 6510321741) (lf 6510321741)) (lf 9445881521099733975230)) (node (node (lf 1810621) (lf 1144030863249358932) (lf 1810621) (lf 1810621)) (node (lf 954875284611965122) (lf 7822347338732888768584) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1908841) (lf 1153029268155433002) (lf 1908841) (lf 1908841)) (lf 3522875)) (node (node (lf 1400875) (lf 1080977167783411736) (lf 1400875) (lf 1400875)) (node (lf 130305886871749) (lf 140753462091886) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129856897103) (lf 1062953978281427006) (lf 62129856897103) (lf 62129856897103)) (lf 3391869))) (node (node (node (lf 13355786375) (lf 1144021519950659638) (lf 13355786375) (lf 13355786375)) (node (lf 9076653868811560468630) (lf 7822284270745919422504) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777875) (lf 140753326931980) (lf 1777875) (lf 1777875)) (lf 16577896681)) (node (node (lf 87970662170760) (lf 927833891879370792) (lf 87970662170760) (lf 87970662170760)) (node (lf 105015911309471) (lf 7600923351756606799930) (lf 105015911309471) (lf 105015911309471)) (node (lf 12986944728738600517712) (lf 1044939577892864062) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3211529)) (node (node (lf 8191210140627843072142) (lf 837761893560287256) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 40136939708425) (lf 1144026463994642508) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175145189) (lf 129754989428784) (lf 16175145189) (lf 16175145189)) (lf 3375437)) (node (node (lf 59926672416781) (lf 8855193846986918133790) (lf 59926672416781) (lf 59926672416781)) (node (lf 100948774286038799349235726) (lf 882780298319101960) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 17114718439) (lf 140753059151976) (lf 17114718439) (lf 17114718439)) (lf 13087408152))) (node (node (node (lf 110510650499207) (lf 918844288233209928) (lf 110510650499207) (lf 110510650499207)) (node (lf 105565532897448) (lf 7822239236948668891180) (lf 105565532897448) (lf 105565532897448)) (node (lf 5973385241) (lf 8707908115977032499214) (lf 5973385241) (lf 5973385241)) (lf 1108019664322756792)) (node (node (lf 10671546515) (lf 954863186225037366) (lf 10671546515) (lf 10671546515)) (node (lf 175926222979120) (lf 8855364999165921312826) (lf 175926222979120) (lf 175926222979120)) (node (lf 1990891) (lf 140753461575790) (lf 1990891) (lf 1990891)) (lf 3359007)) (node (node (lf 10847144912192706764834) (lf 918834384642424856) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 119310502109321) (lf 127558314950668) (lf 119310502109321) (lf 119310502109321)) (node (lf 16846266603) (lf 140753058463792) (lf 16846266603) (lf 16846266603)) (lf 3440993)) (node (node (lf 16040583311) (lf 7600896314765679738910) (lf 16040583311) (lf 16040583311)) (node (lf 53331750412365) (lf 1098981672299167752) (lf 53331750412365) (lf 53331750412365)) (node (lf 13577312605488510992432) (lf 8781713136357328388164) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 107214597963800))) (node (node (node (lf 13624500363) (lf 1144030866671910996) (lf 13624500363) (lf 13624500363)) (node (lf 9224227824150620029082) (lf 7822347323339725979692) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1810643) (lf 97867272699952) (lf 1810643) (lf 1810643)) (lf 208915397443676)) (node (node (lf 3959676955) (lf 1080969473349779520) (lf 3959676955) (lf 3959676955)) (node (lf 1614019) (lf 918839883542921280) (lf 1614019) (lf 1614019)) (node (lf 15906676933) (lf 1153025969352065062) (lf 15906676933) (lf 15906676933)) (lf 3178801)) (node (node (lf 26940786663433) (lf 927847081589604376) (lf 26940786663433) (lf 26940786663433)) (node (lf 13893197963) (lf 122608298721342) (lf 13893197963) (lf 13893197963)) (node (lf 132507057873101) (lf 8707800049377184710706) (lf 132507057873101) (lf 132507057873101)) (lf 3309933)) (node (node (lf 1466419) (lf 9371846796239801221150) (lf 1466419) (lf 1466419)) (node (lf 114912724066449) (lf 129753110380556) (lf 114912724066449) (lf 114912724066449)) (lf 1153054011731837136) (lf 918841536971112478)))) (node (node (node (node (lf 1597587) (lf 927848737165393964) (lf 1597587) (lf 1597587)) (node (lf 93696104730989123407855638) (lf 9371720700947792756776) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16443416773) (lf 114361826410508) (lf 16443416773) (lf 16443416773)) (lf 8523800631)) (node (node (lf 113810124972175) (lf 918821195066474526) (lf 113810124972175) (lf 113810124972175)) (node (lf 11732696719070832541726) (lf 9371846809433940754486) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 761933) (lf 1071957877122252856) (lf 761933) (lf 761933)) (lf 17249067249)) (node (node (lf 10551960965571011592206) (lf 756691601501437976) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1630279) (lf 954873078608461896) (lf 1630279) (lf 1630279)) (node (lf 13282160193960349040712) (lf 1153055656434892842) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3408193)) (node (node (lf 12550774955) (lf 1144030862041055256) (lf 12550774955) (lf 12550774955)) (node (lf 130306960629957) (lf 8781289765007005958152) (lf 130306960629957) (lf 130306960629957)) (node (lf 13503584177088541573222) (lf 1062957276816310340) (lf 13503584177088541573222) (lf 13503584177088541573222)) (lf 3539325))) (node (node (node (lf 11208417415) (lf 927848738104918074) (lf 11208417415) (lf 11208417415)) (node (lf 3825655833) (lf 7527172394363048755240) (lf 3825655833) (lf 3825655833)) (node (lf 1777815) (lf 103363622862862) (lf 1777815) (lf 1777815)) (lf 17248985321)) (node (node (lf 936836693155233928) (lf 1144006673993547816) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 140200551866527) (lf 9371810782835944980538) (lf 140200551866527) (lf 140200551866527)) (node (lf 843877) (lf 140750240350270) (lf 843877) (lf 843877)) (lf 3178765)) (node (node (lf 106113677910161) (lf 92365419511832) (lf 106113677910161) (lf 106113677910161)) (node (lf 57729259970569) (lf 1144030862041153620) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175145161) (lf 140750239547440) (lf 16175145161) (lf 16175145161)) (lf 3375445)) (node (node (lf 130304812884139) (lf 774706003769131038) (lf 130304812884139) (lf 130304812884139)) (node (lf 131405666967751) (lf 1071931485487235080) (lf 131405666967751) (lf 131405666967751)) (node (lf 1974385) (lf 1099009163579523182) (lf 1974385) (lf 1974385)) (lf 107214598701110))) (node (node (node (lf 109960827576454) (lf 1144024269602144328) (lf 109960827576454) (lf 109960827576454)) (node (lf 11585104751532957909018) (lf 7822257251347178405932) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14564368585) (lf 765703206855852070) (lf 14564368585) (lf 14564368585)) (lf 1040507)) (node (node (lf 12282159239) (lf 864793392700719162) (lf 12282159239) (lf 12282159239)) (node (lf 141300197744801) (lf 9371900854828492554298) (lf 141300197744801) (lf 141300197744801)) (node (lf 1876069) (lf 103365233475622) (lf 1876069) (lf 1876069)) (lf 3162407)) (node (node (lf 11342766215) (lf 1080963973643681816) (lf 11342766215) (lf 11342766215)) (node (lf 7969930299079227113608) (lf 122607895838776) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040943819) (lf 140753461166128) (lf 16040943819) (lf 16040943819)) (lf 3539297)) (node (node (lf 130854635782286) (lf 9371783745845017919518) (lf 130854635782286) (lf 130854635782286)) (node (lf 62128917192783) (lf 8781713103371979554824) (lf 62128917192783) (lf 62128917192783)) (node (lf 141303419363565) (lf 1153049061915164752) (lf 141303419363565) (lf 141303419363565)) (lf 112163272884248))) (node (node (node (lf 9887797121270128132100) (lf 86871082516504) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 106115557187757) (lf 1080958476085887020) (lf 106115557187757) (lf 106115557187757)) (node (lf 1827019) (lf 127554087092272) (lf 1827019) (lf 1827019)) (lf 14093884496544902529118)) (node (node (lf 1532059) (lf 954873081829687368) (lf 1532059) (lf 1532059)) (node (lf 46734412161093) (lf 927847082797678656) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876165) (lf 8781695105466144456742) (lf 1876165) (lf 1876165)) (lf 3326257)) (node (node (lf 57727112241161) (lf 1144019866924613656) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535388921925) (lf 122609506680912) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507057823917) (lf 936852088934760504) (lf 132507057823917) (lf 132507057823917)) (lf 3342703)) (node (node (lf 133602945163411) (lf 8855364983772758523934) (lf 133602945163411) (lf 133602945163411)) (node (lf 941365585509941392) (lf 1044926379994693644) (lf 941365585509941392) (lf 941365585509941392)) (lf 16577896691) (lf 1080971123556745246)))) (node (node (node (node (lf 4630618117) (lf 878304194132918326) (lf 4630618117) (lf 4630618117)) (node (lf 101717107859607) (lf 7084387486198430908456) (lf 101717107859607) (lf 101717107859607)) (node (lf 729111) (lf 134153036005388) (lf 729111) (lf 729111)) (lf 2023655)) (node (node (lf 10671480967) (lf 1080950781652107294) (lf 10671480967) (lf 10671480967)) (node (lf 140200686117051) (lf 954863183003811894) (lf 140200686117051) (lf 140200686117051)) (node (lf 794719) (lf 114361827065936) (lf 794719) (lf 794719)) (lf 141304291786944)) (node (node (lf 86441664369572064459407374) (lf 900806791724777496) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 15503794375) (lf 1144024264971386952) (lf 15503794375) (lf 15503794375)) (node (lf 13282160193960348811304) (lf 103366441500720) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3522881)) (node (node (lf 129205167038635) (lf 6346436652957855711262) (lf 129205167038635) (lf 129205167038635)) (node (lf 1062970472298815690) (lf 1062937482117349384) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 132507192058063) (lf 1044949475376562256) (lf 132507192058063) (lf 132507192058063)) (lf 3441023))) (node (node (node (lf 40133852209159) (lf 1144021520219095098) (lf 40133852209159) (lf 40133852209159)) (node (lf 4362543145) (lf 8855355982071061905448) (lf 4362543145) (lf 4362543145)) (node (lf 1826967) (lf 846777894545326094) (lf 1826967) (lf 1826967)) (lf 16443449529)) (node (node (lf 1466515) (lf 94567664451628) (lf 1466515) (lf 1466515)) (node (lf 17114325151) (lf 8855337977568157040698) (lf 17114325151) (lf 17114325151)) (node (lf 106994141370981130044981282) (lf 1044949473497514064) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3326221)) (node (node (lf 352291) (lf 864785690750451736) (lf 352291) (lf 352291)) (node (lf 99135164195684672269221896) (lf 116007603929096) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 8855486620552901755048) (lf 1071964470836232240) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3539285)) (node (node (lf 11476983951) (lf 7527091324072197799966) (lf 11476983951) (lf 11476983951)) (node (lf 131405532684431) (lf 8560117987306438590472) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129856913489) (lf 1153049060707205182) (lf 62129856913489) (lf 62129856913489)) (lf 112163273441356))) (node (node (node (lf 1138699) (lf 1080976073842098252) (lf 1138699) (lf 1138699)) (node (lf 138001528627387) (lf 7600923344060025405484) (lf 138001528627387) (lf 138001528627387)) (node (lf 1007709) (lf 140748629737510) (lf 1007709) (lf 1007709)) (lf 17114816747)) (node (node (lf 1261056275853262856) (lf 102264245846074) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 141300197695649) (lf 7527172407557188288576) (lf 141300197695649) (lf 141300197695649)) (node (lf 7852630117) (lf 8560118003799113007142) (lf 7852630117) (lf 7852630117)) (lf 3309863)) (node (node (lf 127004935774343) (lf 918836583665713176) (lf 127004935774343) (lf 127004935774343)) (node (lf 8560262142083443753096) (lf 122606686961702) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9224444023324234301610) (lf 1153022671622438962) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3309923)) (node (node (lf 62125695672361) (lf 864777996316704798) (lf 62125695672361) (lf 62125695672361)) (node (lf 62128917192777) (lf 140747017928716) (lf 62128917192777) (lf 62128917192777)) (node (lf 141303419363537) (lf 8781713156148537688168) (lf 141303419363537) (lf 141303419363537)) (lf 131954482479128))) (node (node (node (lf 1171471) (lf 105562780467224) (lf 1171471) (lf 1171471)) (node (lf 105565801365676) (lf 7822257256844736544822) (lf 105565801365676) (lf 105565801365676)) (node (lf 2056403) (lf 17181179952) (lf 2056403) (lf 2056403)) (lf 115457101795695841518534718)) (node (node (lf 12550627475) (lf 954875280852942924) (lf 12550627475) (lf 12550627475)) (node (lf 46734412128261) (lf 8855392024062220468288) (lf 46734412128261) (lf 46734412128261)) (node (lf 7449927719) (lf 103365501911082) (lf 7449927719) (lf 7449927719)) (lf 3506485)) (node (node (lf 57728185999369) (lf 109957605818392) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535388872717) (lf 129754989428831) (lf 44535388872717) (lf 44535388872717)) (node (lf 1080994218402152620) (lf 1153029269094957112) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3482023)) (node (node (lf 133053122240658) (lf 1080950779504492574) (lf 133053122240658) (lf 133053122240658)) (node (lf 696403) (lf 140748897206284) (lf 696403) (lf 696403)) (lf 16846315699) (lf 878307491728326696))))) (node (node (node (node (node (lf 90119) (lf 1080971124227833896) (lf 90119) (lf 90119)) (node (lf 169332575764530) (lf 7084324435803647606824) (lf 169332575764530) (lf 169332575764530)) (node (lf 1990867) (lf 103366038798348) (lf 1990867) (lf 1990867)) (lf 958549)) (node (node (lf 87420906365067) (lf 9664462872) (lf 87420906365067) (lf 87420906365067)) (node (lf 35738356211743) (lf 7527136373262611120182) (lf 35738356211743) (lf 35738356211743)) (node (lf 9224371956932425629850) (lf 140749435043890) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 140204578824383)) (node (node (lf 1548449) (lf 113259362123854) (lf 1548449) (lf 1548449)) (node (lf 125908377215173) (lf 7822338331533634011208) (lf 125908377215173) (lf 125908377215173)) (node (lf 16577781927) (lf 936852087995236394) (lf 16577781927) (lf 16577781927)) (lf 3359035)) (node (node (lf 15637881001) (lf 1080976068271767576) (lf 15637881001) (lf 15637881001)) (node (lf 100344827939109294114947084) (lf 17181409375) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1957999) (lf 882809993186279486) (lf 1957999) (lf 1957999)) (lf 3187075))) (node (node (node (lf 9597689991) (lf 954870335600754742) (lf 9597689991) (lf 9597689991)) (node (lf 9076653869361651925142) (lf 8855274917277769089064) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 581655) (lf 1071984262045827084) (lf 581655) (lf 581655)) (lf 17114783927)) (node (node (lf 114908697059465) (lf 864783497096069160) (lf 114908697059465) (lf 114908697059465)) (node (lf 17114341567) (lf 9372026953419035902006) (lf 17114341567) (lf 17114341567)) (node (lf 2089183) (lf 17181409440) (lf 2089183) (lf 2089183)) (lf 3350935)) (node (node (lf 8191075032088930599054) (lf 1144001175226662936) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8486430125394151096454) (lf 8855392030659290234956) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257865) (lf 107764756545584) (lf 15638257865) (lf 15638257865)) (lf 3424585)) (node (node (lf 26941055131661) (lf 7527028273677414498334) (lf 26941055131661) (lf 26941055131661)) (node (lf 61028197556239) (lf 8560036922513145774088) (lf 61028197556239) (lf 61028197556239)) (node (lf 140203773485263) (lf 1062977068025610344) (lf 140203773485263) (lf 140203773485263)) (lf 107213658325027))) (node (node (node (lf 9740205152083657170950) (lf 107215269396544) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 12953526455) (lf 1144006672785342504) (lf 12953526455) (lf 12953526455)) (node (lf 1777753) (lf 8781505941087655018510) (lf 1777753) (lf 1777753)) (lf 1153056760913527000)) (node (node (lf 2080579607) (lf 900819990696493110) (lf 2080579607) (lf 2080579607)) (node (lf 175926223028280) (lf 9371864826031473524794) (lf 175926223028280) (lf 175926223028280)) (node (lf 1925351) (lf 1071986464424575084) (lf 1925351) (lf 1925351)) (lf 3424537)) (node (node (lf 1867944) (lf 837769590141796376) (lf 1867944) (lf 1867944)) (node (lf 128106595147913) (lf 14966587404) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449960491) (lf 140751447654448) (lf 7449960491) (lf 7449960491)) (lf 3318163)) (node (node (lf 12819161231) (lf 7084387480700872769566) (lf 12819161231) (lf 12819161231)) (node (lf 8781650092016033906830) (lf 1044938476770623496) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129722499121) (lf 1153035866970128452) (lf 62129722499121) (lf 62129722499121)) (lf 107212987154456))) (node (node (node (lf 11476787339) (lf 1144027568137027662) (lf 11476787339) (lf 11476787339)) (node (lf 138001528610987) (lf 900814489917128748) (lf 138001528610987) (lf 138001528610987)) (node (lf 1007643) (lf 1044928582776586282) (lf 1007643) (lf 1007643)) (lf 1711434936395595868)) (node (node (lf 1269787) (lf 927847086018904128) (lf 1269787) (lf 1269787)) (node (lf 1153027620096901280) (lf 9371846814931498893376) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 15638241477) (lf 1044938478783889446) (lf 15638241477) (lf 15638241477)) (lf 3309867)) (node (node (lf 1035927981128999046) (lf 1144016568389681176) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 15772262603) (lf 127557509644336) (lf 15772262603) (lf 15772262603)) (node (lf 62129722466349) (lf 1098981675117740082) (lf 62129722466349) (lf 62129722466349)) (lf 3309929)) (node (node (lf 1369155862660481064) (lf 7822320294045380313118) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 114912858284177) (lf 12617777164) (lf 114912858284177) (lf 114912858284177)) (node (lf 9445818464107210014928) (lf 1153055660864077932) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 878304192522305566)))) (node (node (node (node (lf 1597575) (lf 878307491996762156) (lf 1597575) (lf 1597575)) (node (lf 34638441930775) (lf 7822194198753371848744) (lf 34638441930775) (lf 34638441930775)) (node (lf 12544200349672429731908) (lf 140749836845068) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 2023543)) (node (node (lf 9731956871) (lf 837756401773658142) (lf 9731956871) (lf 9731956871)) (node (lf 69823216705591) (lf 9371810780636921724982) (lf 69823216705591) (lf 69823216705591)) (node (lf 794717) (lf 936849888300892216) (lf 794717) (lf 794717)) (lf 9445881521099197104318)) (node (node (lf 120958896832666) (lf 131951059927136) (lf 120958896832666) (lf 120958896832666)) (node (lf 1026932878649893058) (lf 927851480844189768) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 62129454243913) (lf 1153035865225297962) (lf 62129454243913) (lf 62129454243913)) (lf 3277119)) (node (node (lf 10994520700901422022666) (lf 1144027563506122776) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 121510062301381) (lf 103363219914760) (lf 121510062301381) (lf 121510062301381)) (node (lf 69826572574799) (lf 140750240579646) (lf 69826572574799) (lf 69826572574799)) (lf 3416479))) (node (node (node (lf 10134610055) (lf 878307492936286266) (lf 10134610055) (lf 10134610055)) (node (lf 1515577) (lf 864783493874843688) (lf 1515577) (lf 1515577)) (node (lf 1827033) (lf 140753863868428) (lf 1827033) (lf 1827033)) (lf 16577896633)) (node (node (lf 936836693155233928) (lf 954855489643642920) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 140200551866551) (lf 7822284280641524072506) (lf 140200551866551) (lf 140200551866551)) (node (lf 1585320401457348696) (lf 1062953976402378814) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3227913)) (node (node (lf 8191210140077751713934) (lf 864783491727163416) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 57729259986953) (lf 954876377143345230) (lf 57729259986953) (lf 57729259986953)) (node (lf 132506789388489) (lf 130854501072944) (lf 132506789388489) (lf 132506789388489)) (lf 3391821)) (node (node (lf 1351139265060642858) (lf 9371702681051725103134) (lf 1351139265060642858) (lf 1351139265060642858)) (node (lf 100949364644900102929465358) (lf 936823494652854280) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040911055) (lf 1071986466303623276) (lf 16040911055) (lf 16040911055)) (lf 107212988088350))) (node (node (node (lf 110512261111943) (lf 927851487487967304) (lf 110512261111943) (lf 110512261111943)) (node (lf 1531963) (lf 819749696624312364) (lf 1531963) (lf 1531963)) (node (lf 6510288969) (lf 8781695092272004923406) (lf 6510288969) (lf 6510288969)) (lf 1153056760108089528)) (node (node (lf 12282159251) (lf 100065222590518) (lf 12282159251) (lf 12282159251)) (node (lf 106115691421881) (lf 9371873833230728282170) (lf 106115691421881) (lf 106115691421881)) (node (lf 1925315) (lf 140753864228980) (lf 1925315) (lf 1925315)) (lf 3408159)) (node (node (lf 10847144904496058220550) (lf 927841584031383576) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 128106595131529) (lf 17181696012) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726091) (lf 1071986461069115440) (lf 15906726091) (lf 15906726091)) (lf 3473761)) (node (node (lf 104465014505614) (lf 7822257243650597011486) (lf 104465014505614) (lf 104465014505614)) (node (lf 62127843434573) (lf 140750105935880) (lf 62127843434573) (lf 62127843434573)) (node (lf 13577312605488510795824) (lf 1153051260133146692) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 107214866432024))) (node (node (node (lf 909820593553129611) (lf 131954482479200) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 9224227824150619963546) (lf 954857685445673004) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1810635) (lf 101165807632432) (lf 1810635) (lf 1810635)) (lf 208914994790492)) (node (node (lf 1302683) (lf 1144019868133081152) (lf 1302683) (lf 1302683)) (node (lf 1630403) (lf 8855355995265201438784) (lf 1630403) (lf 1630403)) (node (lf 1941733) (lf 1153029267886997542) (lf 1941733) (lf 1941733)) (lf 3211569)) (node (node (lf 57727649128487) (lf 954868679756480536) (lf 57727649128487) (lf 57727649128487)) (node (lf 15772246155) (lf 116011631607876) (lf 15772246155) (lf 15772246155)) (node (lf 132507057873069) (lf 1153051258925187122) (lf 132507057873069) (lf 132507057873069)) (lf 3342701)) (node (node (lf 3959873587) (lf 7822338308443889827870) (lf 3959873587) (lf 3959873587)) (node (lf 132505178579089) (lf 134151156957196) (lf 132505178579089) (lf 132505178579089)) (lf 1153054011731804368) (lf 927848736225869854)))) (node (node (node (node (lf 106662426919046) (lf 954870334929666092) (lf 106662426919046) (lf 106662426919046)) (node (lf 101717107957927) (lf 7084369471799921393704) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002018649834406084) (lf 127555966140428) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 13798732086116386390070)) (node (node (lf 13892722831) (lf 927828394321231902) (lf 13892722831) (lf 13892722831)) (node (lf 106115691405495) (lf 7822338321638029361206) (lf 106115691405495) (lf 106115691405495)) (node (lf 14832804045) (lf 140749837697080) (lf 14832804045) (lf 14832804045)) (lf 17249067201)) (node (node (lf 10551960982613777399830) (lf 819741997224149016) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 5302198343) (lf 8855392028460266979400) (lf 5302198343) (lf 5302198343)) (node (lf 13282160193960349040680) (lf 103366038798384) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3440961)) (node (node (lf 11611234443) (lf 131948912312344) (lf 11611234443) (lf 11611234443)) (node (lf 8707854109071898132676) (lf 1152999579059339272) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 140203907735787) (lf 1071964476071067716) (lf 140203907735787) (lf 140203907735787)) (lf 3359103))) (node (node (node (lf 13356032135) (lf 954870335869190202) (lf 13356032135) (lf 13356032135)) (node (lf 35737953558569) (lf 8855337967672552390696) (lf 35737953558569) (lf 35737953558569)) (node (lf 2023635) (lf 1044913185855242254) (lf 2023635) (lf 2023635)) (lf 17248985305)) (node (node (lf 114359947894920) (lf 864785696119324716) (lf 114359947894920) (lf 114359947894920)) (node (lf 12819292319) (lf 7600959380553625829434) (lf 12819292319) (lf 12819292319)) (node (lf 876645) (lf 1044942876427747396) (lf 876645) (lf 876645)) (lf 3195149)) (node (node (lf 12953329809) (lf 1080956277062172696) (lf 12953329809) (lf 12953329809)) (node (lf 57729796874249) (lf 9372026969911710318676) (lf 57729796874249) (lf 57729796874249)) (node (lf 16175145129) (lf 936856480001851440) (lf 16175145129) (lf 16175145129)) (lf 3391829)) (node (node (lf 15906349229) (lf 6863008537417445982238) (lf 15906349229) (lf 15906349229)) (node (lf 114912858267791) (lf 140746615554056) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129856946281) (lf 140753461805166) (lf 62129856946281) (lf 62129856946281)) (lf 107214867136570))) (node (node (node (lf 900812294115631238) (lf 927853686511222860) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 11585104751532957843482) (lf 837764095133827116) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1777877) (lf 828753601639153702) (lf 1777877) (lf 1777877)) (lf 1007675)) (node (node (lf 819742003734659206) (lf 900822189719748666) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106115557171361) (lf 1080966172667281466) (lf 106115557171361) (lf 106115557171361)) (node (lf 7315726437) (lf 1044926379994775590) (lf 7315726437) (lf 7315726437)) (lf 3211559)) (node (node (lf 15503532199) (lf 1144014369366392856) (lf 15503532199) (lf 15503532199)) (node (lf 8560226109437932765320) (lf 122608701145156) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040943787) (lf 140753863868464) (lf 16040943787) (lf 16040943787)) (lf 3195235)) (node (node (lf 130854635749518) (lf 7379562407478526738462) (lf 130854635749518) (lf 130854635749518)) (node (lf 53331750395977) (lf 1153051256106614792) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192107217) (lf 8781713142954398154832) (lf 132507192107217) (lf 132507192107217)) (lf 113262784528408))) (node (node (node (lf 1207006484530044938) (lf 92368640737304) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 12953559227) (lf 1144008871808598060) (lf 12953559227) (lf 12953559227)) (node (lf 2056415) (lf 129753110380592) (lf 2056415) (lf 2056415)) (lf 14093884496544902398014)) (node (node (lf 10671579283) (lf 109960827240520) (lf 10671579283) (lf 10671579283)) (node (lf 55530505183301) (lf 8855365002464456196160) (lf 55530505183301) (lf 55530505183301)) (node (lf 1892455) (lf 1153049059096592422) (lf 1892455) (lf 1892455)) (lf 3375413)) (node (node (lf 31339370061833) (lf 918844280247222296) (lf 31339370061833) (lf 31339370061833)) (node (lf 42336231399437) (lf 127557510332520) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507057627309) (lf 1044938479991849016) (lf 132507057627309) (lf 132507057627309)) (lf 3375473)) (node (node (lf 133603213598867) (lf 954849988864278558) (lf 133603213598867) (lf 133603213598867)) (node (lf 1080978823360118928) (lf 1071947978161569804) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 16846332147) (lf 1144021518340046878)))) (node (node (node (node (lf 1105927) (lf 878307492667850806) (lf 1105927) (lf 1105927)) (node (lf 135802102669479) (lf 7379535391378320605224) (lf 135802102669479) (lf 135802102669479)) (node (lf 680007) (lf 17181409292) (lf 680007) (lf 680007)) (lf 2023607)) (node (node (lf 13892706439) (lf 1144001176435408926) (lf 13892706439) (lf 13892706439)) (node (lf 12953575607) (lf 8855392018564662329398) (lf 12953575607) (lf 12953575607)) (node (lf 778319) (lf 127555966599272) (lf 778319) (lf 778319)) (lf 3162371)) (node (node (lf 88521357582479) (lf 918821190502694936) (lf 88521357582479) (lf 88521357582479)) (node (lf 13490512007) (lf 9372026963314640552008) (lf 13490512007) (lf 13490512007)) (node (lf 13282160193960214593576) (lf 1044936275599491120) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3547567)) (node (node (lf 12550758539) (lf 6715371534432717832222) (lf 12550758539) (lf 12550758539)) (node (lf 1062970472097464516) (lf 140748226887688) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16175194343) (lf 1062963873886077008) (lf 16175194343) (lf 16175194343)) (lf 3473791))) (node (node (node (lf 40133852209157) (lf 900827140743299136) (lf 40133852209157) (lf 40133852209157)) (node (lf 4362543129) (lf 9371864816135868874792) (lf 4362543129) (lf 4362543129)) (node (lf 2023623) (lf 1153022669206519822) (lf 2023623) (lf 2023623)) (lf 17248887001)) (node (node (lf 12013723795) (lf 1080958478233501740) (lf 12013723795) (lf 12013723795)) (node (lf 9371810785588751548574) (lf 9371846811632964010042) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1892581) (lf 1062963872007028816) (lf 1892581) (lf 1892581)) (lf 3162383)) (node (node (lf 15369347241) (lf 900814488306286616) (lf 15369347241) (lf 15369347241)) (node (lf 99135754527527676485877768) (lf 122604673695752) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1925227) (lf 140750642249776) (lf 1925227) (lf 1925227)) (lf 3359063)) (node (node (lf 16040419495) (lf 7822239229252087496734) (lf 16040419495) (lf 16040419495)) (node (lf 8781650092566125297862) (lf 1153022668803866632) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129856913457) (lf 8781713133058793504830) (lf 62129856913457) (lf 62129856913457)) (lf 116561319952468))) (node (node (node (lf 1006739467) (lf 1144026468625399884) (lf 1006739467) (lf 1006739467)) (node (lf 103916399648939) (lf 7822284272944942678060) (lf 103916399648939) (lf 103916399648939)) (node (lf 761883) (lf 93469226172458) (lf 761883) (lf 761883)) (lf 17114816699)) (node (node (lf 1261056277933662230) (lf 1080966174814896186) (lf 1261056277933662230) (lf 1261056277933662230)) (node (lf 869299194305118368) (lf 7600959383852160712768) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7315693637) (lf 1153022670817132582) (lf 7315693637) (lf 7315693637)) (lf 3326247)) (node (node (lf 12282290311) (lf 927843783054671896) (lf 12282290311) (lf 12282290311)) (node (lf 1663051) (lf 14161510448) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 855787295239290930) (lf 1941613) (lf 1941613)) (lf 3342691)) (node (node (lf 62126769446957) (lf 8855301933377975222302) (lf 62126769446957) (lf 62126769446957)) (node (lf 114912858317001) (lf 93469226123276) (lf 114912858317001) (lf 114912858317001)) (node (lf 141303419347177) (lf 1153051262549065832) (lf 141303419347177) (lf 141303419347177)) (lf 139651063988248))) (node (node (node (lf 43432789794827) (lf 109960827043864) (lf 43432789794827) (lf 43432789794827)) (node (lf 1564735) (lf 837769592691966006) (lf 1564735) (lf 1564735)) (node (lf 1728667) (lf 828760198708920370) (lf 1728667) (lf 1728667)) (lf 141304358985975)) (node (node (lf 12550627467) (lf 112159850496076) (lf 12550627467) (lf 12550627467)) (node (lf 97926681079912863791333380) (lf 9371900858127027437632) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040927463) (lf 140748897255466) (lf 16040927463) (lf 16040927463)) (lf 3522869)) (node (node (lf 12416524455) (lf 1080973869248479256) (lf 12416524455) (lf 12416524455)) (node (lf 59928820162573) (lf 130856045215854) (lf 59928820162573) (lf 59928820162573)) (node (lf 8855504637150434525356) (lf 8707908139066776682552) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3506545)) (node (node (lf 133053390676114) (lf 1144001175227203614) (lf 133053390676114) (lf 133053390676114)) (node (lf 942163) (lf 12616859660) (lf 942163) (lf 942163)) (lf 9224480056519836713138) (lf 900827139132686376))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1144021519011135528) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1499191) (lf 7379472340983537303592) (lf 1499191) (lf 1499191)) (node (lf 1728659) (lf 1062947375842476044) (lf 1728659) (lf 1728659)) (lf 16443662549)) (node (node (lf 9731956875) (lf 131951059927064) (lf 9731956875) (lf 9731956875)) (node (lf 69823350956087) (lf 7822284278442500816950) (lf 69823350956087) (lf 69823350956087)) (node (lf 1810525) (lf 103366442352696) (lf 1810525) (lf 1810525)) (lf 140204310388927)) (node (node (lf 1810593) (lf 116557897007188) (lf 1810593) (lf 1810593)) (node (lf 125908377247941) (lf 8855355999663247949896) (lf 125908377247941) (lf 125908377247941)) (node (lf 15503777959) (lf 1062952877561839658) (lf 15503777959) (lf 15503777959)) (lf 3391803)) (node (node (lf 15637749897) (lf 1144026463994478616) (lf 15637749897) (lf 15637749897)) (node (lf 114912724082885) (lf 17181696188) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826572574827) (lf 936853188714823742) (lf 69826572574827) (lf 69826572574827)) (lf 3219847))) (node (node (node (lf 10134560903) (lf 107214598307894) (lf 10134560903) (lf 10134560903)) (node (lf 9076626847213796245654) (lf 9371783751342576058408) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 974871) (lf 140753058463756) (lf 974871) (lf 974871)) (lf 16577781943)) (node (node (lf 114909770817679) (lf 900812294115098664) (lf 114909770817679) (lf 114909770817679)) (node (lf 140200686117023) (lf 7379562422871689527354) (lf 140200686117023) (lf 140200686117023)) (node (lf 1826975) (lf 882809991307231294) (lf 1826975) (lf 1826975)) (lf 3547567)) (node (node (lf 8191210140627843104918) (lf 774711497837576216) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1646665) (lf 9371900864724097204300) (lf 1646665) (lf 1646665)) (node (lf 15638257833) (lf 114361826410544) (lf 15638257833) (lf 15638257833)) (lf 3457353)) (node (node (lf 59926672416811) (lf 7822176178857304195102) (lf 59926672416811) (lf 59926672416811)) (node (lf 61028197523471) (lf 828737101985349640) (lf 61028197523471) (lf 61028197523471)) (node (lf 17114718443) (lf 1071984267280367720) (lf 17114718443) (lf 17114718443)) (lf 107214597963811))) (node (node (node (lf 9740205152083657170948) (lf 1080971125838446656) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 12416639145) (lf 9372026945722454507560) (lf 12416639145) (lf 12416639145)) (node (lf 6510288981) (lf 8781532962685419290638) (lf 6510288981) (lf 6510288981)) (lf 1153056760913526968)) (node (node (lf 3691192343) (lf 918834389206007862) (lf 3691192343) (lf 3691192343)) (node (lf 175926223028272) (lf 7822347331036307374138) (lf 175926223028272) (lf 175926223028272)) (node (lf 1990887) (lf 1099008062188847212) (lf 1990887) (lf 1990887)) (lf 3473689)) (node (node (lf 1867948) (lf 864791188308672536) (lf 1867948) (lf 1867948)) (node (lf 128107132035269) (lf 122606686879756) (lf 128107132035269) (lf 128107132035269)) (node (lf 8255266859) (lf 1062977062656868400) (lf 8255266859) (lf 8255266859)) (lf 3375457)) (node (node (lf 16040583335) (lf 7379535385880762466334) (lf 16040583335) (lf 16040583335)) (node (lf 1712209) (lf 1062952875280138248) (lf 1712209) (lf 1712209)) (node (lf 62129454063665) (lf 8707908145663846449220) (lf 62129454063665) (lf 62129454063665)) (lf 107213658325016))) (node (node (node (lf 13624270987) (lf 116561319559252) (lf 13624270987) (lf 13624270987)) (node (lf 7010609527555859234970) (lf 7822338316140471222316) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 104576584825608356753915930) (lf 1062942981286101034) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 208915397509228)) (node (node (lf 2080595987) (lf 954868683783176256) (lf 2080595987) (lf 2080595987)) (node (lf 1597507) (lf 7600977398250670227520) (lf 1597507) (lf 1597507)) (node (lf 1908965) (lf 1062952877293404198) (lf 1908965) (lf 1908965)) (lf 3326251)) (node (node (lf 1384489) (lf 900825483422728216) (lf 1384489) (lf 1384489)) (node (lf 13758980235) (lf 127558314950704) (lf 13758980235) (lf 13758980235)) (node (lf 7315497005) (lf 140750106279986) (lf 7315497005) (lf 7315497005)) (lf 3342697)) (node (node (lf 1369155863667154984) (lf 900806793335734302) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 132505178595473) (lf 104464342564876) (lf 132505178595473) (lf 132505178595473)) (lf 1153054011731837160) (lf 878307491057238046)))) (node (node (node (node (lf 1204363) (lf 900827139401121836) (lf 1204363) (lf 1204363)) (node (lf 65425170178103) (lf 774711501327269928) (lf 65425170178103) (lf 65425170178103)) (node (lf 12544308438262711230546) (lf 104466221613068) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 8523800691)) (node (node (lf 113809185431687) (lf 864777999537930270) (lf 113809185431687) (lf 113809185431687)) (node (lf 69823216705567) (lf 7527172402059630149686) (lf 69823216705567) (lf 69823216705567)) (node (lf 6241820749) (lf 1044936279357980728) (lf 6241820749) (lf 6241820749)) (lf 9445881518900173848766)) (node (node (lf 1302559) (lf 139647641436256) (lf 1302559) (lf 1302559)) (node (lf 1026937276696404162) (lf 8855365006862502707272) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 62129454227529) (lf 9003074050948594499626) (lf 62129454227529) (lf 62129454227529)) (lf 3350935)) (node (node (lf 10994736881380184383522) (lf 116554675683352) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 130306155323589) (lf 1044909887320064008) (lf 130306155323589) (lf 130306155323589)) (node (lf 69826438324303) (lf 936856487249707076) (lf 69826438324303) (lf 69826438324303)) (lf 3441021))) (node (node (node (lf 11208351879) (lf 900827140340645946) (lf 11208351879) (lf 11208351879)) (node (lf 4362543159) (lf 8855301938875533361192) (lf 4362543159) (lf 4362543159)) (node (lf 1777863) (lf 828750301896310798) (lf 1777863) (lf 1777863)) (lf 17249001705)) (node (node (lf 114358941237384) (lf 92368641196072) (lf 114358941237384) (lf 114358941237384)) (node (lf 12819325087) (lf 864793389479493690) (lf 12819325087) (lf 12819325087)) (node (lf 1585320401457348688) (lf 1071961175657136190) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3293449)) (node (node (lf 10805829777) (lf 900812289282998296) (lf 10805829777) (lf 10805829777)) (node (lf 57729796874309) (lf 8855392031758801862734) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241481) (lf 134153036005424) (lf 15638241481) (lf 15638241481)) (lf 3359055)) (node (node (lf 12684992683) (lf 7084324430306089467934) (lf 12684992683) (lf 12684992683)) (node (lf 100949364644900102929432590) (lf 1044909887320358920) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 17114718415) (lf 1099008064067895404) (lf 17114718415) (lf 17114718415)) (lf 107213659177000))) (node (node (node (lf 110512261177481) (lf 954873085252239432) (lf 110512261177481) (lf 110512261177481)) (node (lf 34638576115755) (lf 8855256905078282829868) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510288921) (lf 1153049057485979662) (lf 6510288921) (lf 6510288921)) (lf 1153055660596461752)) (node (node (lf 10671546503) (lf 1080963975791640630) (lf 10671546503) (lf 10671546503)) (node (lf 106115691389089) (lf 954865382027067450) (lf 106115691389089) (lf 106115691389089)) (node (lf 1990851) (lf 1153014974235623462) (lf 1990851) (lf 1990851)) (lf 3490079)) (node (node (lf 88859811120682653817520134) (lf 954863182198259736) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128107132035209) (lf 122608164126734) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906726059) (lf 1099008059235991600) (lf 15906726059) (lf 15906726059)) (lf 3490145)) (node (node (lf 130854635782310) (lf 837756398552432670) (lf 130854635782310) (lf 130854635782310)) (node (lf 53331750412361) (lf 1153035862943596552) (lf 53331750412361) (lf 53331750412361)) (node (lf 13577312604388730732592) (lf 8707908152260916215888) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 107215269134360))) (node (node (node (lf 1206988890263601156) (lf 139651063988320) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 9224218816401005428890) (lf 8855392013067104190508) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 2056413) (lf 12617777200) (lf 2056413) (lf 2056413)) (lf 2089087)) (node (node (lf 1269907) (lf 918844284810657864) (lf 1269907) (lf 1269907)) (node (lf 1663171) (lf 9371864829330008408128) (lf 1663171) (lf 1663171)) (node (lf 16443547845) (lf 1153035864956862502) (lf 16443547845) (lf 16443547845)) (lf 3244337)) (node (node (lf 31338833174537) (lf 105559559241752) (lf 31338833174537) (lf 31338833174537)) (node (lf 8634004080183119200394) (lf 122608701374532) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 130307900154029) (lf 855787295641944120) (lf 130307900154029) (lf 130307900154029)) (lf 3162479)) (node (node (lf 102816619585683) (lf 918821191845249054) (lf 102816619585683) (lf 102816619585683)) (node (lf 132505178546321) (lf 17181179916) (lf 132505178546321) (lf 132505178546321)) (lf 1153054011597586640) (lf 954870333990141982)))) (node (node (node (node (lf 872488965) (lf 107213927219244) (lf 872488965) (lf 872488965)) (node (lf 135802102669491) (lf 7527091329569755938856) (lf 135802102669491) (lf 135802102669491)) (node (lf 729159) (lf 129754989428748) (lf 729159) (lf 729159)) (lf 2023667)) (node (node (lf 10671480971) (lf 954849992085504030) (lf 10671480971) (lf 10671480971)) (node (lf 12953575611) (lf 918834385984782390) (lf 12953575611) (lf 12953575611)) (node (lf 1810645) (lf 104466222415934) (lf 1810645) (lf 1810645)) (lf 141304358904001)) (node (node (lf 10551960982613777399822) (lf 837756396002066456) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 6912860231) (lf 9371900862525073948744) (lf 6912860231) (lf 6912860231)) (node (lf 108807456308923179341512744) (lf 1062947375842476080) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3473729)) (node (node (lf 15772000427) (lf 139646433230872) (lf 15772000427) (lf 15772000427)) (node (lf 990906280989769924) (lf 828750301493657608) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16175194347) (lf 1098986073835339844) (lf 16175194347) (lf 16175194347)) (lf 3383707))) (node (node (node (lf 7305658333200028598407) (lf 107214866743354) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 35737953558553) (lf 9371846801737359360040) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827015) (lf 1071934784022118414) (lf 1827015) (lf 1827015)) (lf 17248985273)) (node (node (lf 1237139) (lf 927836090902626348) (lf 1237139) (lf 1237139)) (node (lf 17114325175) (lf 7822320309438543102010) (lf 17114325175) (lf 17114325175)) (node (lf 876647) (lf 1062957274937262148) (lf 876647) (lf 876647)) (lf 3244301)) (node (node (lf 105563922088080) (lf 1144006672784883736) (lf 105563922088080) (lf 105563922088080)) (node (lf 57730333745161) (lf 1144046255204073568) (lf 57730333745161) (lf 57730333745161)) (node (lf 132506789159081) (lf 1044942872669356080) (lf 132506789159081) (lf 132506789159081)) (lf 3424597)) (node (node (lf 129754989961386) (lf 7084369466302363254814) (lf 129754989961386) (lf 129754989961386)) (node (lf 131405666967695) (lf 846777894142672904) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129856946257) (lf 140753864458356) (lf 62129856946257) (lf 62129856946257)) (lf 107215269789760))) (node (node (node (lf 109962438189190) (lf 954875284275494988) (lf 109962438189190) (lf 109962438189190)) (node (lf 11585104749883086422042) (lf 7379562415175108132908) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1777865) (lf 855775199403425830) (lf 1777865) (lf 1777865)) (lf 8523833403)) (node (node (lf 31337759301641) (lf 918836588229263418) (lf 31337759301641) (lf 31337759301641)) (node (lf 141300197728441) (lf 1144016568389992506) (lf 141300197728441) (lf 141300197728441)) (node (lf 7852597349) (lf 140748628820006) (lf 7852597349) (lf 7852597349)) (lf 3227943)) (node (node (lf 100616656707719) (lf 864793387331960856) (lf 100616656707719) (lf 100616656707719)) (node (lf 8560262138234951729288) (lf 127557510103144) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16846250155) (lf 846777896961245234) (lf 16846250155) (lf 16846250155)) (lf 3228003)) (node (node (lf 1071961176328683662) (lf 7527136360068471586846) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 62127843418185) (lf 103363622584332) (lf 62127843418185) (lf 62127843418185)) (node (lf 141303419363561) (lf 1153051260938453072) (lf 141303419363561) (lf 141303419363561)) (lf 116561319460888))) (node (node (node (lf 9887797121270128132100) (lf 100065222246424) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12685107373) (lf 7084387493895012302902) (lf 12685107373) (lf 12685107373)) (node (lf 1826971) (lf 130852622024752) (lf 1826971) (lf 1826971)) (lf 14093884496544365527102)) (node (node (lf 10671579275) (lf 1080973871396290632) (lf 10671579275) (lf 10671579275)) (node (lf 55531042054213) (lf 9371873836529263165504) (lf 55531042054213) (lf 55531042054213)) (node (lf 7449944167) (lf 1153051258119880742) (lf 7449944167) (lf 7449944167)) (lf 3391797)) (node (node (lf 57728186064937) (lf 927851479636181016) (lf 57728186064937) (lf 57728186064937)) (node (lf 59928551710733) (lf 127558315638888) (lf 59928551710733) (lf 59928551710733)) (node (lf 130307497500845) (lf 1062952878501363768) (lf 130307497500845) (lf 130307497500845)) (lf 3408241)) (node (node (lf 102266796662930) (lf 8855392005370522796062) (lf 102266796662930) (lf 102266796662930)) (node (lf 1080978823360086160) (lf 140748628738060) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 16443662515) (lf 878296496611885096)))) (node (node (node (node (lf 1006706695) (lf 900827140072210486) (lf 1006706695) (lf 1006706695)) (node (lf 105015642841239) (lf 7600896320263237877800) (lf 105015642841239) (lf 105015642841239)) (node (lf 974931) (lf 140750642249740) (lf 974931) (lf 974931)) (lf 17114783987)) (node (node (lf 13892837519) (lf 774711504548495400) (lf 13892837519) (lf 13892837519)) (node (lf 106115691372703) (lf 9371900852629469298742) (lf 106115691372703) (lf 106115691372703)) (node (lf 1040479) (lf 129754989854828) (lf 1040479) (lf 1040479)) (lf 3187075)) (node (node (lf 105014166282391) (lf 954849988058529816) (lf 105014166282391) (lf 105014166282391)) (node (lf 15503843527) (lf 7822347340931912024140) (lf 15503843527) (lf 15503843527)) (node (lf 16175145191) (lf 1062950674377408560) (lf 16175145191) (lf 16175145191)) (lf 3195205)) (node (node (lf 15772115115) (lf 6862945487022662680606) (lf 15772115115) (lf 15772115115)) (node (lf 1062970472298815684) (lf 747672308155727880) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 140203907735759) (lf 1071971073140834384) (lf 140203907735759) (lf 140203907735759)) (lf 3506559))) (node (node (node (lf 40134926082057) (lf 918841539252813888) (lf 40134926082057) (lf 40134926082057)) (node (lf 3825541145) (lf 8855364989270316662824) (lf 3825541145) (lf 3825541145)) (node (lf 1630359) (lf 1062952875682791438) (lf 1630359) (lf 1630359)) (lf 17248886969)) (node (node (lf 1745043) (lf 1144008873016803372) (lf 1745043) (lf 1745043)) (node (lf 1581121) (lf 7822338323837052616762) (lf 1581121) (lf 1581121)) (node (lf 1925349) (lf 1062977066146562152) (lf 1925349) (lf 1925349)) (lf 3293455)) (node (node (lf 1409192) (lf 927836086473162776) (lf 1409192) (lf 1409192)) (node (lf 114912455614661) (lf 116011094310920) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449976939) (lf 1044949469739221040) (lf 7449976939) (lf 7449976939)) (lf 3359067)) (node (node (lf 12819193999) (lf 819742000042917918) (lf 12819193999) (lf 12819193999)) (node (lf 8191291231262545068174) (lf 855787292420718600) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129856716849) (lf 1153051259730493502) (lf 62129856716849) (lf 62129856716849)) (lf 13087408224))) (node (node (node (lf 2885787659) (lf 954876383787122766) (lf 2885787659) (lf 2885787659)) (node (lf 103916399583387) (lf 864785692898099244) (lf 103916399583387) (lf 103916399583387)) (node (lf 679963) (lf 801734202898137130) (lf 679963) (lf 679963)) (lf 16846315707)) (node (node (lf 10330573028832560988168) (lf 1144016569598197818) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1153027620231151800) (lf 7822320312737077985344) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852564549) (lf 855787294433984550) (lf 7852564549) (lf 7852564549)) (lf 3162411)) (node (node (lf 15503646887) (lf 954865381221548056) (lf 15503646887) (lf 15503646887)) (node (lf 5302231115) (lf 14966816816) (lf 5302231115) (lf 5302231115)) (node (lf 7584194667) (lf 1044938479589195826) (lf 7584194667) (lf 7584194667)) (lf 3178857)) (node (node (lf 62126769446953) (lf 9371810767442782191646) (lf 62126769446953) (lf 62126769446953)) (node (lf 132505178595533) (lf 10737811468) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507057856721) (lf 1153052362060709992) (lf 132507057856721) (lf 132507057856721)) (lf 878294296917508126))) (node (node (node (lf 43432789794823) (lf 112159850332184) (lf 43432789794823) (lf 43432789794823)) (node (lf 35738356244535) (lf 8855274924974350483510) (lf 35738356244535) (lf 35738356244535)) (node (lf 2056395) (lf 103366039699506) (lf 2056395) (lf 2056395)) (lf 141304358985967)) (node (node (lf 1319067) (lf 1080976070419546188) (lf 1319067) (lf 1319067)) (node (lf 97926681115941660810297348) (lf 1080969471202164800) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257831) (lf 8707664936990316838954) (lf 15638257831) (lf 15638257831)) (lf 3359031)) (node (node (lf 11342766217) (lf 1144024264971190296) (lf 11342766217) (lf 11342766217)) (node (lf 59928551661581) (lf 130856850522222) (lf 59928551661581) (lf 59928551661581)) (node (lf 1080994218401956012) (lf 1153049060304551992) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 3252619)) (node (node (lf 1089973376620322962) (lf 9372026940224896368670) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 679955) (lf 127550328537100) (lf 679955) (lf 679955)) (lf 2007157) (lf 918841537642201128))))))
set_option maxRecDepth 524288 in
private def p30649 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x37c4777c2c51ddb1d3c775c7510e313ba60af8e149dcf115c299864c9dcb194c6f88ed11dc71d1c770c7970f293afe5078ebf141a17fc76e4edf893e184c14386749dbb12247604edb8e8e37c275fc49701e63afa76cc2e10c6e0b7275fcebf0202043275fcec31d7d3b4624f8613052219d2767c19f09a13afe507848d0c12181c22a8401093e04042ff87f7140a3a6c7698ecd0f1628044cd878d0c3a129c15580d10e92110c256844d140e0c6c70a84d1090a15641364df9855603446fc41018202283a08dc45d0cd10406493844f0236040475f8a0d092e123424d86070bfe1fdc25687490e9e1e343a8878b0e3219a432886530caa284c50184a50c3209d4502823d058a09f4768411b8bfe046c253843b094a10e44cd8a0f142612343298ecd0cd228143c487970e0a09d450180eb051e3ae41298a0103d6091414e82249ab3113c256411b9ab2266c08d8a051d9e28047528a0e9daf19d476ac7950f2e1c441624ecf9d7e283408d827b01e635644cd84970c0e17fc3fb861d1d9e284c32e82ad1da33b543484ecf940a283c766c2890942107e2468e9b1d761e2c20c878d0e9212b208dcd591336128475f8a0d092e17fc3fb82751406283c32a80eb091a3ae45008ecd14260a3c334878b0f121e343cb86cd0e921e6439f86770cea16142138419083e046c254846700f60e8c1e3835d0782282a766c2450c3a181c22a869505421934345868f09fa120c7534eb981d6195425080c903da0a2c12987070f1a1b3408a4d599d7e283424b86070bfe03b476784410196034449381fb140208cc7688ecd140a09d45018a0f03da3ae476b8a13051a35a416b8d589daf181c3fb86950d1e3b562d58ea69d9b03b415f8ecd04f604a47698a130cba1a440e182709da7184c1438eba9da312345074ecf8bfe37bc5078eb984fa126c2468ecd140a09d414f82a71406280450986550c263ae2766c27d057e09ec15982ab142628043098eba9d9738243344ec98f1a1e2a763c23d01b93af622583fb09123af2762c4a1050203ac08a4ec3826a227a75fc49107f617fc75f8a0e9d5f3abc5074eab87f63aaa39bc7830e6d3b061fd8ebf888e3af62078e0d1be13aee24f86531d733a6c33a878b0f1a1e6275bc40f01ba1cd639a878d0d853ad608a84270ce93ace158868a8537197430c84a50d2a0a6c3454e099c121e2a758c619094a147c268865b0b2a1a22757c6551d5b111c1fd848d1d5719a43c887510e72103a754c3e114113a9e20086090aa21342752c48d0bfe3a8e1428ea3045e0b12751c4a10e221c4c3cb878d0d961e2c6f984650cd13a863a886ce9d3f0b1474ec6cb0f2e1c4274dc6530cd10db61b684849d33115432446d38086141e36987850d511416283850508853a5e32e8e958c4a1a2a01ac507006901a603484849d0b3a145e14e938a8a3a3a748c02d08853a3e03081909d1b187422b85390c953a2e0608e89892e0432180c2e906fe0c0235cc6e50e8a1ae40374e8786360d62742c10517313a0e18e80149d0301740374e7f8b6615e273ec453088539ee2e8853a806b00d40b2464f8bee07e2323c6470862193a73cc6ef0ec71dfc3b140fb81fa03ec00a46b58f0e1ad273bc6e30d42389a34ec69d000d39d636987850dd60782739c4ed0af539c62de85149cdf39440f3439387260e2c24246c981c21a9e35386c89cdb11fc1cd4e6b89ce0512734c4ed02890c4617583109ccf00d42214e6589fa14ea731c5430d3f04ec34f4e618d6a1e1c3764e5f8d6601ba34fc05f06fe1a7a3b6c0bb03ed1b7e05d8e2e8d3f15a43b4869f0dbe0642352c6a50ed939763c286d29cb713cc0a24e5989b60ba400d837f0c0a0c02725c4f102891b5e72586d28d431a8436b475d89761a943ae43bb85da00c41dd85010649063e2a1818e9caf15e472ac54b0a9a1212729c10b0909394636987850dd5058e268801502c6134400a86271c9f034c1144e4d8dd60792725c69f0ebe1452724c05f034a0632370c7870dc1391e079826a9c8b38f43594e4385d613cc1864e4185d613cc187414b8272052a71fc4e7028138f63c286de9c77187411384330c950e7e219822887330e7c23683989c730bac1888015093238de1b3839a9c6b1dac719c7450d7138c635b87218efe1c82717c5f703f938b627981429c57156403581a08eaf1a843ab84ba9c5315a42c1c6df0f0a1da22bfc57f097e160a713c13b00460532712c7970d95388e01084f90299388605d80149c3f03c470ec06b09091c9e3bd87269c37022c7024e1980160302702c0ed024935f62518e049a3f347c2e385c51af9347e68e85c11a3d385e1378e158cc2197c26840f581ea04b41adc0f700290d561ad842f06a9384e175841309de0c42708c4f3028d15462a985510909383e07780f1002938363a4851d8f1a1cd228dc51d0966146a705c0f700d938263c687488cfb1294221867d0909108621384210ce9381e251831906c60f741df4e0586320f0a701c65d0d19380625286250cba1a440e1826c9bff19742fd81fc973f2e7c5d38171175d37f636587970d8137ee33a82698d9e1d443cf426784d2120c13340f5819603d40964df981f2049a6fbc22f04fe07b41094df583da08126f9c2851bd937c624d8447091212b26f7c0ed024d37b606481149bd7113c2544de9897e051a6f3c0bb03f5) (ReplayFast.packedGroup 6 0x3b42781c4a7093e184c33a867304fa0a342c68a03141603e404f81288fef194c3fb8dec8e9f1c4438c87970ea21b2c3a78f03022935666ac80c50ea60454368c71d0da13ce61578a029e6f0a44367478b8f16249c507844f048a2804063822d091a3cc47794f358f061b1406e4f3384261c0e3c187029e630374797c74b1e5b1e0c3624eaf8c36185c26846cf8652284c24f8eaf1da21e543cf87970ea21d1c3678ef308ba37b23c5ca050652284c3c5899b051208b424f8927018a194c16287110e2a1e5c3c187950d8a19d4795c41901b93ca6162865701d61c44793c7971d691fde1348ed08f1728141168a0f1e4228040688329142603b425387f70ca6123477987490e9e1e343a8878b0e3219a4162860504fa2834096809701363c9605f80149e430ca45098653091a3b7c7718ef29d3f3a7c08a4f118f1a1e2c3354ed58e221c643cb87510d961d3c08a845d09593abe1948a13093e119422d8ded1dee3bca6b2c2871daa3b7a321c44f0652284c0638edf0f2a1e5c36080dc882b129c6f78cb301a20a1c5004329820218641948a050d2a0a6c50184151412190c324842f0866115422b8927141a283c50384891e223b0c24d8d651d5e266c07580c5022a3bdc6f54f11894a0f1c1ed83cf1422282c1b1859f07793abe13e82e29acb1294153812709061a2a321c329140a0a6c50186950c321294080822d048a249c50081ed0c8619142198455141a283c757899b054e1a2c2418659024e07e416a8d649d5f031c7884d658c0a3592321c329140a249c32182451402031c116829b14063abc507899b1e230a2c7904eaf8652281414d8a030d2a186408087f7054e3c4450686051d5d3c8e25282a71bdd3bde77b86ca9e43113c24d80eb1bfa045220ac329140a283c24586950c32129408087f7054a1054345868f140e16ac22b8f1f0a5e191278fc65b0cb2134278ec4050cb217f220ac329140a1a5430c84a502020a94345868f08de11ec2c285a10b5e2844505856107ae12741af831507521cbc3cb872b07060bc41798a0d08aa1052775c6cf1dd60b1a786c2b704493af6252865d05661a42194c329141e123444f8ef3025e1d2c4cd89270f06113c06286c51d8d322e3028ebc86533c345078693113e18641948c8a9e1f0c0c20a4c8b9e1e322a779c49b1de53c4e24c83e106c60e5a787cf0f04fa284432a82b7140232bc3cb86cb1e263c5e0648ec4995f123424d87110e8e1e2416384af0b8a19aa645ca11094a1a44328865d0cb6280c78b848d093632bc64582c70e261c643c687510f161d3c33585b7095d322e2dc85bd195a32ac5abc4e10af50ca67868a0f093612343498a11113e1a0c2d78a0b07a612bc3a787510efa1d243c6878b0e8e1e5c39785ab0b4e2d5c2c286190202322c19482c119523c743258cab08ae170c503866b062a11841d44f1d9422142c2e4855d0ac23c74504432994220ca4646855d0ac2170c5048c8f1e3b12641f58a070a760c5427283a91e370d741ce4c8b941e126c24684af0e9e1d4438c82cb047a249a194cc8d1422324433585c90afe15ec275846107d6322c1d48329140d2d5e7868a0f093612342528683124e113c256874f0ea21c64116889f16ae280c1628f17850209fc4cd8a01197703447844b579e1a283c24d848d094a249c22784ad0e961e0c362874f0ea21c643a4878d0f161d1c3cb872f0c7e08b433f85850d26284444f80f3059616bc50583d316ae125c24c8a0d141218142b0866c96af3c5c2b085c314122d5c65d83eb090a281c1ae831507513c5e33584610752109406e4f1588021052786c619094a04047868649045a3c5434586891e2e283c508848d093609f42d78a0b07a60b1477684ae9e331d443a74f178c3212947808f159e1a283c246849b0cba280c08086190c9208b415f8f15140209fc16287190ea21d3c7794f158202186432287f704f636dc15b8605141a3c4620084a50d161a3c237865b0cb213f420a84e509a137f66fe80dc9e1b249c30c889f086611545068a0f1be21d1c3cb86cb1e1a3c44789c2bb13353c460628ec51e1f0ac45014f0d894a1a2c32e8a031e12266c785c0c51d893c260978dee9e0f129415d85a10d1d3c1632e827a9d6314ac7584e7b89fa138473d4f03883612b2080c101124d3bfe0f68d669d7f181c304864f8b4e16ac2684101941e1234227849b095a1d243a7878d0ea21e2c38c8f030bfe3afc509864f140a3bfc252861914223bf450182b10d1618dc3198101047a19b416585c31ae93c0e75f8a130c3212942ff86931dfe3c062d086889dff1944334464f9d86283c327827d1d7e284c0808eff140a1a541704eff8c9e040465281010c6e3a9664382c118dd193e75f8a1302023a944cd8c9705720acc500864f14053bf632a86689d4b3afc5098ea5140a0a6c0808a03192e0a84500864f83da193c63f4ea59dfa19545018ebf1426040464b8ea5055a280277ecebf142604042ff848d0cd2329464b878b0c661a4c341878d193a284465087130b7a0b1a77dc5950b32134277cc23304253bd624f8ef49def1e5c3a34eb5893e3ad214fc4a7053e03440934ef5895a1d1c3cb8eb58d961e5475a441f893e107a75fcebf1406195c24f85ff141e1234334878b0f1a1d24779cd59124d386e0678e1a81ef03dc04281249d6f112c1fd8eb69de3)) (q (ReplayFast.packedGroup 6 0x103e1fd840e88170fec20544af893612ba24fc49f0ce9044e25081128233128408c4677893e19da339c49f0ce519ee24f867a875f12741d743a9893a0ea21d6c49d07591c2e38e870a8dfb1c7437e44678ea2119a356c77f0d591d0e3c387428e3f1e1c38f46f98f061be23a0c78d0e811cb63c6872c8def1e3437b46e98f1a1ba239fc7970e7d1c163cb87048e1f1c3c3b947458e1e1d9a391c70f0e451afe3a286be8d5f1d1435746158ee21852386c7710e191a763c2869c8eb31e143b746bd8f0a1af230ac7810c2912ee3ac84ba8eab1d6c25d47438eaa12ea233c74308cd1cfe39f84668e831d042334a138cae03ac5094f6f89f2053e09c814e8953126c2544f6d8192045625081149ed7113c255c49b09553d9e00781fc9d2f114c24a8e968cf3127c33c4df3894237ca791c1311e453a4e09d8e929d1b091c7464e1b894e386a702c4a71c09380e2528e0286130bac184430f85d60c3a2fec4050bf90dbe177836e86170bac185430d85d60c321dfc4a3077d0c9617683248783128c1e043bd89460ef21e1c4a307850f1625183c48d2312943484689894a1a22346c4a50d1904ae253812a9bdf129c6f74125894e0492093c4a7024d04a625381288d171294345468f894a1a3a507c2ab141d0a7e098829e9e3b187c78e4f0988ae14cc32544ad927612b445a479581a20ad4096c4a702591b1625380d1056a3c22256ca5f020212b422781011be21d2c3c186c5047e1e547a2cf4501b912b652e823f089e126c24684ad0e961e0c3628f669ed3031406389af197629227b3c44f1ecb203405f80dd018603144d784a7025e386c7a74f638226118c1d54f5b9ec2296c1ac835707d60bc47ad8a589ec30c641f283589ebf025452d4f5d94b2296c7adc5611eb30d7c1c14f579c32015a6f5c44f093603847978dea9eab0d8c1cd4f538d921d4a7a7c0f700291e56227849b1be21d1c3a587970f061e5436280dd084e03144d788b5025e32ec4cd8f4f14c53d4604880f9055e129c09781289977129415c8cba9e9f3ad45284f4d8152016275ac6571d9e19d452480d11d693d2e251831908853d2633786530d3619a429985ff0c95022e2528619011503de25380f6868b0d142214f4785e215741cc4f45818e29227a0c7390f213cfe273853a9e7318643498eb3894a022e32e8eb2810b021404580149e6f126c2564f218942031408a4f1b879e0cf2787c711058d1c963c187249e073cbc06c4f01849635e277ac797093e1e5433a4ef3894a3c0276bc7970f2a3b3a324c22d0c913b3e32b849f051a184c33a4ec39dea106c20c8a029d8317241d4855d1e353a5625382b91d2910361fd840c9d6b129c13e809102553a7674e82ca867b0c5419e4ea98c321922351c3d907b60f4c52c8a571c0e296a003c0070e8a1a8a6acc4a11ab137b606280dc924f12841488dec8e4f129449346c78e4e1b1a39cc7510e711cbe3cb872e917b13f42d840e383be22f206cc0e30836036274fc6451e3a3ac274ec0dd1e5a1c5274bc4011e1d1dee3a9871b05951de63bd8778973f33540bd8b9e9bf7128474f4df9850203146dcc2c51d3a3b12666cec90e25325615680f91c02283a509c28f1407127c5014a11893e3b5a507c4a701a203e40964a0d86c61212194c3430885088e24d848d0ca60ca2110c2210882088a505c0c51d6d280e6fd8114940311bc238826a9337129c6fc4927855a3a5a380c21304a61c04383c78d0e0d1bfe3cb86fe8e7b169c44f44298f2e1cf4214489f8c3e188c26847f788ca3b4238dc71d0e351e2e3ce87318ef61cc2321c4a105221fda194c6751dc612b2080ca0f02023b0c19444159c2a190a194c1010652284c2468ef30e8e1e5c3ca8653082a266c7688a01124e280c3c5889e940b12640864927851e03ac75a489f852a09d416e4415882a04042468ef30e8e1e5c3ca83291426194c34c8a1102623c0c500829f81da0a7a254c44d07b612a2080ca050652284c24f810113360a24493844f018a3b54367c23d05891b2e20284848c870aa4135826d03e23b3a080cf3f140a0ca4509864313360a243678a01124e031444f8455141a37c43a387970d963b1450182a902021814658489f8c86266c49380c5082a28141948a1305121b3c500861d0f16127c080864b0d3612342f18ef30e8e1e5c365811900f602c444f4a09891218147604643894e190c06882b51bdd190e502878b0652284c5008287124e08dc3218c890cae3ce2503c0970029105620a8ec30f1604046668a071402187432484550c0a2832503ca071336283c1948f371425281e20a878b01da0a7c50089270466325220aca0f140a04043c586470a160ca4509849f082a3d0450186531e4212345008ef30c3a1d1c3a586490f2e1e0c216842f088a115422b86cb0f2a1c944938a0d140e3cfc4cd81370512031433a86770232108c2c2807b141228442c683db14160ce41e182f31d51282603d85851e86282c1d1833905e60aa450483ed1b713d0e1f383c29e831e2c1948a130202195c1418f4113361b3c0758a011d6a18743cb86490e8e11546f88a0c9e83105479fc12f113d1056080878b0652284c64a8927046e280430e864908aa28346f887470f2e1b2c20a899b051203147628cb30552280a20ac32914261e2c64a8927046e280415a84149e7b18743244f3b8ca6) (ReplayFast.packedGroup 6 0xf5452d8a5906c61264789839b016215c40448f25061d202e01d86a3878e02d225dc3db07a6295c52d804f1015103652f848d1276113c01d83c7095a103452d86a314c214d425d8a5707aa29641b18a490072028c1e085850b3e298c3298f370e8e1d2c7708f2d0ce6109c06d4a4994be12342068a4914b529767718f36949300ec1e38095015d1a8e35183db0146295c405c4570a723d8225dc04f08ae3d82206c93b089e00ec1e384ad079e0f2c52b8a59009e12ec40582f114ba103428e87491e6d26be7ae81e08f07103428e8749095517c605c81248937032c00a42f78f0a08a206bc653093d00ee01d8a5e815b0244055403b927602b45cc874b1e5a113c17b803b007202943c180da807724ec22782f7101a00ec52e80bf17321d2c7968eb11eca08cc5248eb5135e035c189c0c501b5035e40682f7017e24ec22780ad092e2e643a58f2d1eca08cc5248eb5135e12b430e849b0e8e1cbc71280d71e8a0c4c52b8a5914c211542bf85f10ac2332417883331e2a18cc65f431388aa0f9429c8e8d14b6104c1ab831319193d161f583e114ae296c18a8c8c9d6b386c0688f4e991b1dcc03d80aa9733113c17e403b9276113c05682f7095a12247be84ab0e8e1d243a58ee10a3a3cb4207840d0bfe0bc45cc8a5705e629641f083ed14b6298464680db015a0bdc01d80ab012226ba646c0c3084e03147b489af14c637bc2c6827d0cf12e6622b853914a33d141ab47838186031470289ae815b02b452e8c8d1276125c1198a490c3a3d7c22a822d1e2a192c27281468937115429a8f5f0c950cae3a28514815b297c05684891276113c24d82f7095a20345cc84ab00921d1c3a58ee11e5a036c0618427018e031452489af133603dc528801501723ad409382b914c502b652f84891276113c25584ad00721d2428e840d0f0629643a3872f1c4a0bdc056832b135d3e0603d8315075d3dfe32b828b1405398e2558e0d081d32366468a5e815b1d1c3a4872f0a3a103417887830976296452b84991e260e5c73180ad14b60d7403d83aa9efb24ec227848909563cbc7584c8d927612b417b8c8d048e2924063844f091a3cc42554007800e1d5239ac73501b53dee2c28f7982a207527bbc1510451393e0ab8e4e9ee7005c7b94f7582a206227b9ce811c661bc40f04f5d8eba1bca76ace251da93d6e1af83a89e8b10f43254eb1895a24ec11682471e893a9e1868f149d1f02445074e6386260c5452d809306c60efa405c303097520260a882208f070bc417984bb14ad18561c48484897714e41aa42f7927604bc4d78a5f018a113c3c180a90976297417b8f7289771e0c0548a5f092e115417d8f71127629642458f6b0e921cb425d8e428be3122c7b587491d921cb47ae44bb88aa12b41f78539067e3d6c53042fb88aa125c7b882f9860e051a17bc93b089e29742448f6b0e8e1d243a5851d1e5a00ec52c82f705f23b0452b42f98e5e38941fd893b018a1284256880b10120fbc1f284570a720d5c5308a5b06260d7c3b984290752007c03e840d081e037417c82fb0be212ea17bce8f14b900ee49d84891ed61d343bc874b1e5a1d2428e87470e5e38941fd844f018a1284405880909320fac1f083ed14ae296c530803b007a0c543b9842900fa103420780dd05e20bdc19985f10f0212ee2c5858d0b1212ec30a8755041e001c0738f208f0724ec52f844f025e26bc06287831eea398c52c848b1d4d398e49d8a5f1eee125c22784ad101a3ac40518049009e398c1cb80bf06ce00527bbc44f0e4a1d2c17e4e6385e2295c731833b07360c541b18a5a9d63297c0978eb1135d3dd649d8a5f089e04bc4d780c514ba3dce2448ea79ed61e1e3a58f2d01b51e0e49d8a5f025e26bc25680390f0614d47538a5d092e11547588a5909163dac3a387490e5e1cb43c38e431ee11e1e22a87869d63115424b8eb11ee33c547afc609028d3ac6057893b089e03141818a571d623b563a382fc9d633ac47af4ea79276113c75347838072297c09789af14c23b543c18a59020a15fc2b08d9c9ec718743254f5d8ac23d0e1c184610cd51e0e52f893b089e298417e87470f06295c09789af018a3d0c7588f1314b53d0e52f8a610f06295c49d812f135e031440687471d62296c24b83630736128c18384010af6152c0578393011e383a758c72f1c4a0c54758478388aa12b449d853906aa0c0c52c848b1ed61d2439687829dab24ec2278a5d1d4f12247b587470e923894397851d1d4e295c1958a591d830bcc206432b92763a9c52b8039018a1034178832b1e26296c758c77300f602ba753c039095a14e41aa8e8f85e21032731ca5705e213ac19d830d06260c541c583bf14b539262ff86649c47034c700c02b08851e5e1838f148f1b10f41a8478786b20d547b0831305e20c0c52d8a5906be0f2c1c183a90aba16142f44785819a0052395c3cd0ac20e0c1d4872f0e551e0e1aa8f6105e20c0c7ae4781893a3b023bfc6071d4d1dce24e8f628ee3126c76a474f89361d3a07ac4a701e91dbe3498eb08ecf06a4731475b855238023a8c22f1be9038e0ec80e28e3b128c7a1467582723a3a180c4dd060112c60b98e22827704ec724418f8276063a08bc4a1022d052609c814885fb126c258414d827205320c8c13b0321063609d818c85d30ba417e42ff85d20bfa1d5c49d0755))) (q (q (ReplayFast.packedGroup 6 0x2e62879c32706e20fc2878c32707e143be2468fe0a1db0a241438283136943ae252869aa02f11dc23a84a5094e405c15e50e9851e28c2873c28313594396148828d1389438e01090d2a1c30a2c55950df8416052a86ec0610321436e2a28190a1b316f427b8516a1af008c8694a278512289a86ac023029942e600290b8a1a713ec0a650d18b6642aa867c56f09a1433601184f90299432e25782fd08b2105c1d54feb888e3faa864c5170e8a1b7285ed0bd03c1431e22b8056a18b006c1748e3100e1430e27681b10b0142fe02f90bea1830d2472150bf8a8a079485ec6e10321398601190bc80e707947308072a17b13e485dc1e5217339440a650b7896612dc2b450b580be0642858c2a3216142ce18a83cf075542c60999050a15b027c5074b21a15a2c1c1e78b20a15f0f641e983db160542b61e583d5161d42ae2a48578a153009c02b459b8b360c7c1de4395892a0d8c1ef8571060e0e521a6c34d09ca0c3a528c45714a1429e27084e90c89429622683cf0955018e05c80630029428e22682fca143259c74b89688f3b0f4c2c687310ce6106421184ab1f2a0ea2398c79d0f3e1cc478c83a9082e12aa777ceef1e6d427e22683db1de94276298864a998313941a6830c8afb153c27681b10af931de6628c770b86330284dc1b1212d42663bc874c9cc7111c731509789da050284ac88707b221fa849c13120f14246346868f0c463c7a847c48b0955423624583d90955422e2f783b70bcd422624b8f14a10f167c1f385ec9ff33fe479b4385870a1d22842c0f30219281e23083a883f307e42fd85f90d15033e8308def01da04a40678a06a10711bc238826ca1030554284507f86d6005283ec04920f70234055507981da0432042d06101093e161368f8504cd0d6e7078e88810b0214830812b0252033c1ad5077913e1a3a83ac087011a0052839c0f101de41c60248014a0df3c7c39ec68b0e7a1a32836c44f1e6d41ae13a82e0a0d30f4c77a504d82664132833c6571de9419607c8128a0c7184c1115061819637ba82fc13505c141760c981b6a0b7145c02190598d5e1d9282bc3b707e941561af83aca0a7064c133449b819e126a828c0910251413e14b82e0a09b0a8c048812a9eef11c423782a71eee412e153868aa09316842f3501b84e6406a823c5610caa19aa822c09f0251410e077836f090941060f6828b1ab93dfe3098f7ea07f0a94347503d89223ada81dc1a103861bee32d8690840b103c37d8204a073112c24887378c0a3d7439b878f1df940de2b3866aa06b1bec6fa5033816e0352818c4f1028d40be00780c0941712245054dfd818a37f4790502d88b63cda815c3a70cf540a6244840ea04f07041e243858e5a0e12812c1ed1199408e1ee8396a043184c77acef50955407e06380dca03b02ec0604ffd89223ff20c6c0610319406e14b9019832609b280bc19304dd1ce60cd84d08df71ce437d50159d9e184c1468f330f351b8637086eca0270a140648771058940460798fd8a01f1a942b445838ad2160c0c84fef848a18747f74ef59dea1d1a806c4570a660d427fec0c70c0a3ff27bdc07b1ef5402e1f680aea0133b243664f3d848a3cf2803cec90cd140160328014a0070d8c800c09f078939ce2a78e729fff18947f94ffd84663ada7fdc23301b93fe63fb87469fef0bbc2424ff584860b7a7f9c5a10d1d380e2d08e029fa309147e84ff184ea3fb27f7c6991dcd3fb614b82de9fd712242554fcd8b3e0ef27afcf5f1f9a00ea75ac7490a3a3ad27e5c6051df93d7e01d8fcf1ebe3f2a7f4c2a50b5e1a3a7f3c4fd1e3d3f960ae80149fb71a2c3478fdb0c9a196c32c84fd09c613427f1cf1f0d113f86075828f0cae3b0a7efc4e91fbb15242684fdb8d2a3aa217bce4f02a20bda7ecc65d04d53f5e71882e89fab067c1364fd3893212127c3c0eb1f0d3f4614e82de9f9f3f3c4a0844f14d93f3e225844712853f3609a88ba9ebf3d7c6f84fcb826a22e27e4c5350c8d3f1e2d485a509a13f16275830c9f870c942214b9981922e627e0c6550e7d0c2627783088e17094c38587929f7f0d9c1ce4fbd9e323cda7ddc65d0d213ee618c83bc9f6f1e4478c84ae9f6b0d7c39f4fb387da0e6a7d8c6170bf93ebe18a8f5a8f07122422383d505e61e0a7d6c30f09d60e6a7d5c12d1f53025c04d80149f4f0ab43484fa58d2618643264fa38b461c727d0c153006d3e7e30c86889f3b07c42fe4f9b8c26035a7ccc53109a13e5e27983109f2b1cc43a64f9387963d6a7c8c28b01d63db27c7c31907e93e363af87590b253e2e2d585089f130ae40934f87851e3c827c2c5fb1bcd3e0e2058f419e8219927bec5a307791e2e1d4878b0ce53dde22081269ed303b47b2c0d1056a049a7b0c0d11c091cd639a8f5c9ebf1d2428e8f5d89223ad27a7c47f07393d160ac86270a113b8e2298609060a3c5275ac605081d3ac603d812c991b14e4298830c973303ac7bf4a63804a014a530c2bb14bf19743454a5b887a193252cc50b06ad295e15a8f7694931184339493b88ca127a3fbce251dc21fdc49343b98aa20ee41b748b586320efa01dc03b11692036063823301c1202e1b383968f0b0c541d547438a2a1d0c3b044bb89d215ea256c36509091036069878481133834205403b895a00ec52f84bb14c20f1c406840d101601240278a57079e) (ReplayFast.packedGroup 6 0x49362488eaaa4970fac924c303072d3a460188e909ab312346ac435d86ba0e6a8bdc48d22f5491e05880b5010e009400a4fad9f5a0e5a922c3ed0731490e1f680b088cf119c3844f479e8e199a911c65d244548061b183e1073545c6900874881c7038c8b888b0949f159c2b08a4e9dd7158c33341159dd60452920c6510cd53ebe1e48faea47f193c8fd523d82a2189415b8228a4773864029523980fa001a91bc30308a63a0c0258352a46b1a84869523386060d52918c2b1202148be2f4834d073148b67769224a4570d741d4522981e61212913c575073548962468f36a44716848fd5221818a40f288fc1dd223d487e1d98442a43b16bc8fd4f4389263d0a90dc1df059543ee14890faa4134824242521985523de290bc625055a3eea161c1d9058548561549164a42707644575037892640da908c4931df9483e1008252a41b1a8435b515b83ba456a905d1691271482632e8e1d04da15662ac836ea40f38542425205a3fa0102701c2b11c05480e1a88e8385da3a0a900cec90ccd47fe0ee82caa3fb1ad435551fb8c4a0adc34851f98c4a0adc7f94ab38ca6195455951f7819247ba8cec493233947d61448285154547ce25880210da547c60ec82caa3df124c2b391ed858a37ec8f5c71308ca3c428f4c3e51af9479e0788484883b0d7c397873f083a3d6a8f2d1e5155e0a2456b51e585020a3c580470b8e163bf28e6c4bd239944c626784cd05de44c28f1c2f31571478611482210c4207f28efc5d50d11477625f84c10cc5476e05d81fca3b3153c0d051d784f215fa8ead1d5051e0a2c55151d595ae0a4453e51d3886210cc11351d181e61974136454d89d615342bc51cf80be42f28e6c4c50af1472e21891c9886608928e3c5f50cc542ee85d828f052223028e2c02500a1470e0a891c1844208a406681fc95b319543298ad8a37f189434751bd9f2225428ddc6550ca62b5a8dcc15103993f0626084cb0af112862508fc0a36f00940438f24a36b0f2c84751b389da051a059c1931f09023e04780b2a363025405851af826a03cc8ba846f203546b60ac8188a35709d414b905ea3530a946c651a7859e32926b4c1f91ad1469624b8484a347064c0e951a18326073a04ec09d0029467e7048efc8d1b1a347f9519d8caa40da8cdc56d09a14666218839ea32f0a947f9519587c617a27ffc29d05b93f960ea8fe503a51a5e15086971ffd3e3e1ab8f8f06a9464e089807b078946462758310a31f00a402a408987aa0bcc04484aaa31b099c10a81cea3170f041e2831907f11bee85586fb0af1461e2428551230d3876252865d1c3a09b28c4c5670ccd461e2d7836ea30b0f5447b5183853a45fa8c0c2431ee945fe09a82dc82c7067c0ce8162a2fb447424f517b9bda45e6797906ca2ef10c42198f98a2eb03cc13b810ca2571de438b4a81850a0a0454050eda1da44ac4e9517385863334333517183be0774080516f851237ec2328a10a2db07f4115516b8ac2199a8b4c2b10cba45928b3c151081a06540e6516581e609dc80c516381e204328b0cd8b1a0e093c6b0515f9bd206828aec2ed0806110a821c00f080e410a8adc5650b9945666bd8d8106fe30321b5c0f106d601b2895c28122551d061ec83cd12090fee3cc870704a5011e1fd848f0e8101160228001008d3f060758fc08fc71f8c00a5065855e419245ac09507ca22d230fc6250c3e07ea760c48f1d8144ae13f8283138539860b68e60a07b181481e50478926411a81dc06520751cd62258734877311b41dc4ead8c0a3ab2872c28721c942be0d290b4964342bc5904e638912398a861c54f21853ece24c8fb2a0ff194c76f4f89804e40ca405c49910153d760688f889df7112c7ae430180360c0270dc12f1c35281e2c68a070ced3b0e32982891d850f0e12987090e0e3a843cc912a86430f0c1e0832120fd1a36311861f1e3e3bec3464e7d880239f28abc3cf062a0ea21dcc06707711cae1af84930e5545561af90b2a2a7195c3ce51519b0e0b046b9514f9aee302c1bf8d70a29b04bc828c0ed20a1452e07690b0a29309e40db5147812a0fc28a2c44f0896219a8a1cd77040236ba89fc275026a44fa8a0c13504f20b9289fc29705b944f626684c31ba215ec89dc2eb05de12641f683969d57181475547378912111c39b513988aa422289bd1370ac2159c40c513790b6158c4084dd18932374289ac499073944ce7648e9aa263198c242512f8c0a103a6e8c2eb05de0e726e7cdcf1a7e16e46e8512d87d60e5a895c0eb22530a3c893c49f224b109c08a426384c61212426d12507960f54426512590aa0f3c4254fcd87ce0bbc1768fcca01b0bac176900ca247034411451218d263e7a7a0d0ab0af2152c344440f89223d042074f9982a20aa4114466d8a4e3e62333c66708b619b288fc5630b99447622d84651ab1446e2ce859709a144660a88226a177237c14588d09f43008c85d44b1827212c221dc43708763e8288bc02900a144563bd8df0a22703ac7905111894a443e29a869aa21b139c0c38142a2170a2414189c8a17f069485f510988ee11d480c51078a060592882c95f122e3b944b2510386be194c3ce5101869e01520b0c4c902c2005287fc029004a07427f2c1951fc943f687089dea1f70a3c53b476789ba1d9a87cc02902c943de2a18190a1eb14fc2b44b998c26)) (q (ReplayFast.packedGroup 6 0x4dc724830722760fb407984992482115408280bf0eaa1134901897e8eab02fc200848d22760fb491287490e963b2439292ab12fe0f3c5b98fb306ce3c943aa8d2700720124014833d126e05b4671524b8bee48be278860aa40714cc925830306ce480a816c2890e221c643b88ee11e3240b4210430782c6043c15f81371c92194c7668ead0bfe0c1c969894f0c3a48bc222841b08324b0c8b78533045a192a917c48d0512489411187470e92109c7128ee11d9248ba969c65324ef08bc6b2430782c63b342ff810f057e04dc89d8e4901e61264082845522720c1c93b861d028a14d4963c2470c954b0e76685ff08361064226916f045a08ec3258535125d49de76685ff1d2e0fb496192d324ed4b0e20d8419089a45bc1178948a4ef3b342ff8e970ca612341448ff9244a252449c87490ea60e54764871b129a19ac16383cf0356304a8dcc44f24ed392611e8b608c87091c961416382c639244b992d7258e25c408781370f9e041405f86432372251a321c653091a184c1488643213e118c4b3879d07ba25aa963d2c725af28244b652c7821e04dc3e78105017e4b1c8dcd1b905f54b1e2468371128e3fe422692d9214139260b1813504ea4b6c72492df14124b847af87471dc24b1c14a819325ae06da972ce69036d392609a8889091a04d432982fb01664b9497387491d92091422a827503264bb40db82eb0aba392489c52ed84ea03cc80d819308fe06dc946855d1cd24bae72488be816709d4079829701654ba61789138a5cf12bc25483d310fa0f7444052e5826a221a96fc48d25c21d2476492df13262664971c6051dd54b866f88882a5bf194c74d866b0c0a158c4c852db826a058c96d8a091326194c7568882a5bb1d1c25752db84ea4b4c17d4ef79dee12ba96cc653091a115405f85ff08264b6476887990f3e3b2478c8665095e15741e38398a5b325241f4853306a2202c7415133a2661d2296bc1b1018207bc13352d589ce051a8e4d1c90c953fb60aa818885f313a430541639fda113c24692250e9214747648efb05f204d434d816325aa2bf20b1c1350d36113c912874b1e5a1d24764848d018a02fc8bd80db045a08cc11f803925ae2124546816314614b5e09a92d5820a194c96a92d700754b563298c1d0cd606ac69848bf8cbe19843368e150c36192a17cc10f026e09d422792250e92147477d874b1e5a3b242468fed018a03cc8bd80db046608fc01c88bf05f23d7c22792250e923b2424692d5166a4b6c92b52d5889e48943a48ec9091a194c335856312110be608781371fda0be245fd01b0326194496a42f9891a113c91287491d9209d48bd823f018a1d2c79680db007208cc07982f925b64b6496b88bea5b70a5c328826b04da234445981f1033e46043e1866ca5b31234335856312210be613a844f244a1d24764848d0ca60be496bc19325ab06dc2ae866a85f3113c91287491d92123474d85ff05f244e2965c6530cd53fb67f6913b07da04d422792250e92147477d874b1e5a03148bd80db045a08cc11f803925962a1c7ba8a2aa5a715d482e4fed889e043c09b827522f608b434c8feca5a3101c20281fa9d531a4c30c8ea90c8a14d412552cf9e324892917c3ed0512194c33b81190cd6161403d855d245e02ba7bac5351ee94b36227823720254b2e05f80db00721d52964c19d00d94b1e4a78f3b13254b163608f2d1c4a1d2c9624ea19e323a84962d06d08ba3c82501c44f018a0a443098ff9223a11745014f499dce115c7a452c38c3a14d48bb864a96c3113c8bd4755a0ea02ba301cb610909180630086030ea94b0634c82451fd94afe24684aea57b031408c52bb889e489295cceed05f94ade03e8591000d14b68b48a4a8a4314b429051b9855241d40c981b7237239a20b1c2a902a241d41108189039a07c42738162a56b10cc1154225845a0892290c52109a14ace1e98988a5630f4c48152af86ce01b27fbc4031fed4ab6246866aa5570fac1818e97073217fc2ae8666a4830e544c64fb389323ecc242855d24814a9695288e0a5530e741cc836307ed4a9e1e788e4a3bf17848ef52a587b623aa951c48d1d354a8604a83e1253f0d8c1e0529d8caa4a6e24692252533382433552979c123baa205c48908154a5632a92578ac619aa924c57524ad47861f485e88b3702fc20691e0872b1004251836307be166c1ca4a0d894628321eec36307ba492204ec09901394a4e4448fe110f14a4621e8036a51f1c7c3b0528d893215dc279839ca51716bc903c36307ba3ee281dd03b039d0e561ca92068d97134470a86caa5131894150868ea493126492452878e5e1d1c7b552858e0e0952870d0fb21c22a32941c2f3131d4a0601c81889f4f18947d3527f82ae00da93ec1dd058d49ee1ed82fca4f31d1c85152779bfa37b422e9178a4eb079472881488e1f1c3c36e4a278502289a939c31521461d1c3978f92a4e31614937c2a9234549b67de871895030a24540526b9e5a37b2934c16b21c5499e74b895a958f29ec90e8ac6a4cb01ec8dc4fa3812a3e8a931c02f02c9498627584e91e291b1e06f86c70679497e1cd84eb0af549761458d58a4b7496c1ed83cf1595496e55a83d315752cbe92d83db079e2cba92dcb1507a62c2a92cc0f304ea281292bc4811f654956240810ca4a741d40555251807e2992927ce5b0739) (q (ReplayFast.packedGroup 6 0xb2c2ae8247115a076423188b8920712a44858907091a220c2278f370e8e3b8483f88cb01a20ad43a9871b0c3a08a40a888ad0482240c7a4c8d905060b12481c8830952242c483848d089e3cdc3a38ee120fe232c15a80d10c3a08a40a888ad04821d4c38d87491d92240c48482bf1e920b2c994805903b22edc13b88b889534cec4848907091a4cfc46c93370caa189415b84a90ea61c6c112889701a24ccc4568fb3848e48f2112c7471c4a03ac1408ec501860892254c4af09523ecc1ec88f30b5e481c47d533fa67624244838883089e48943a9871b22d222e40ee933d847a0b2a99dc5a1267512b625684d0a6771a4c99582b70d261864344933711b14ce63b7865922414b8611792e0a66f232c4838883246f1234227926d246d4cce11d921a8e171954385502d8caa07b43854f919f2219547128cae92074cdc48188d9050640b2481c907091a0afc9998289112e283c856807b12063ecc2c683d3075a1d1a99bd2d311954cce33785b30d36194c4838883089e48943a38ee10cee163448182a9215a32ce09b8cb2a05b241c24686531fc2225c9998cae92771c44816874f1dc2106449d53339dc24ccc33b530f856a4c3a99ac29f112d359611b8d64a667163415a930f12054ae611e844f25720b12998c0b701814cbe2b884d0a65b13843234ea59d4a325a73bce770ce94cae30c868ea65322b401f88f2a1bb150c86e418f9c7a063a993c43304364c8a992c57507314c8e01a81650066110a990c1b122194c7e0048050a63b16e487a531b8b6e43d298cc6dd0dce4c5e0a68005032148de11b92e0a03f08dc80f4063816a02c4086804b00c5202e1f58303101602fc91b8f24a62b09e4849504585464112380c613019203ac32b81ed0e014c4e32b82830ced4c460978e04a61f034404f930d81da04b23cec45d0f393e3e9838f8f07f1409681288daa6172f341998d98a6130c6c1ab530788ae0fe2982c5bd0b86378a981c58d0759454e1af9152811f0f94047438586be0f2c2b08385095d489e0088009026a0d6a6ddce69036e04fa699cc8918c2093c63e4ceb9a6633ac0b68e6b1b750f7e15182e286c712641b183df244d4c0600f92ff802e010a38fc4d909620ba438f86d4a5fb39a40df81b6a41319742529208a1bf05a486f52fb8aae068297cc4a701da3fda112c7470ea61c1438d8253058a07ac1124f998c3a091c7cc43ad8e5e3b841d652f78512194c33b82691e414bd611e903ca2bf06bc12e81fd001e457a979c02902fe015a978c0ed025114162828fc28efb446c2f347758eea1df43978f19095e0bf422c841707513ed624e848b1f694bbe20084050c150ebe3128690875b0ebc1d684231491049621f81248d13197434452ed81e63a2a973c33305d100c60d891b2805b00b4018844308aa3862970c27f05894b7e3028eab9d56106475d52db85121b3a96cc289022d464e061843f23254b5e2ff8efc9cc7181473152c38d2a18647f45297a52e3faa959cf1f247d149629785251e3d045e7708e25022d2b36566828f05022bda566caab05122b32958c48d25291e5e30484550f2d3b5676a9112a1db08f46fc4a81950243b21dcc481077140a62239028a4b304d492c4f9d8c423e722a6c38b0a993b062248ec09d871234761439f873e19328cbc6190d2a465a955c31f07894a861b2855aa52f1d247648fcaa33f12348cf9224a4bf17dc3055241853a46047278052a40b123494c4a5b885e296a894c0eb1dc2389432b9128a4071d2428e8efaa24b0a242c68648a00f0a141448a9e9f9f186417d4fb3895e37c49584fa78b5e0bea7a3c7f725b93c9e295864a869b0d3418784ef0c952dce1448f26822f045c08c8465084124fe0ec823b059524e62f185dd07311d562268447161516962ba8463832609dc0db440b845e404a183c45508850bee1588fba82c7058c32e8463060e04d43aa82fb25ae24e47d391690b0a2dcc2d2893f0e923b24205493f9be24acc95f45a589320f8478983630b4a497a205c74d0ef2102c3028941131224f61e9911e88171d2428e87470e5e123433486671dd611842ae8fcf128224fc205915705e224f4751c3eb07312dce4c884471be23ab430287470e921184397851d1d92102c33382f10aba3c4c1cc898b07d6455c4be4939a2d2123449c80c9050a08bc75182c5202637ec30287131f9e11944c88ec924ad24e64a78953127237c43029296931b37ec162879d88ca401c38947559e72058a231c44f08c608f48bd446382c60c1c09a82fb020a123483687490a3a3bec227917b04662a1c156901d20210f762d0912085f7058c8b482fa860f058c087829b026d058e0b18e4908c60c1c5048992860f123418381631c92118c4cc87550f223c6425484af12fe0f4c1ee898c8eab0c1c0b182bf0d36043c09b8e4908c62664955897f07b604141b88da3183a0f8405480a7131a2f346988c43002e077c03e807f240a01c2324ce251dc219dc33c84652249118e0b18289060e043c15f81371c921234761865308c63ab432489910f3a32bc4c48ee10cee1614950464982c63b342ff8307057e1a6c32982891c923a5c22a86490832113424f897d1dc232ba324cecd0bfe0a24111902d0c1a19241624307860e043c0b182bf026e0fb472487551326111c6f886050e9214747648f4708151d560b1810f057e) (ReplayFast.packedGroup 6 0x45ee0998f0e83fb4d7c411886105d607f441993710faa08cc227913922f61fb49bac29902623b629afc86103fa20cc14d88650ca64dc42468455099a0044264800d048a18749b692c110c616c43ea906d23064814050856324de204a0fec86108aa07f443290ef0fda4d7c41193738c3a4db29afc28d26be1f520fec013099e09340fe93710d2a4dcc77f8822a6e71a5412282a105bd4dc6261936f84f2051a9b6c4a701a2457278dc44d1e354dae26184cd0af1466e2b9919aa6d3060c72553678a8642ba9b2c27d0f794a5e24692969ff7031c7fd53639c961912814c6052051035e912841901ad4d8622790629df314d42f747039d9e1e6c381828d1df14d7e767879b0e063be63098ef8a25744ac2e6535d9d060d629adc61d0a6a091c32653599e4a067404c836aa6af03cc0b18a048a4b0a8431282450d2a149434553558542091434a82e2a6a704bc50253518576453277cc0c703da3be29a7c6191f753b6e79a8edaa69b1a4c8fc534b825e0244921534984ea09148c153478f12411a9a2c7892595295e068861d14ad4d0e11e8dec9ccf0ae48df45059cce14129a0c61b0c2e3f7e2f78fdf0bd90b9609a82e49bef1bfc6fb4c4d8032313206ac00d002603548ae50358c0a3bec1199034a0d7115432645258c32115c292864c9fcf18649958fe70d15412e23e810c872b12541ca412b826241aa067c1310546033a094c12b02521104241904a919f112c4674f2f9e5e407a943d2871f5d4cfe27085d10af5389e0118e272677020435f86daa45b13dc28b922d0ebd4326104814a896305cc27c83330032137438f84b10aca432299bc1a31c21053e01084f902e6053a99ac55d17b904fe0d1813e97bf00740a646d789f2008c36b451397be144a994c4f90dad4c4621e8644a51f005c1bd8c4ca367068c8d9522d9cba12c265bccbf066632da889c37b11dd319e947851a97bf1d8c3714bdd97ba2f7c0d581a918b92f7e63381a518e92f765ef8beb034e2f72832d22d05893d86225924c919f0a0407588ce9e6b0a2432444218f321b3432b84211d891cce3998ec09e1f02447b04e9f8936110a550c28922523c3a545c6191d3d292652491568e671ccc3978fae949f186452f49c182660b724a9c0912621233e11e8dfc9053233c5508a4f1516254c227823d105204bc4e0482992a6293c545844f244a1d4c38d823d058a09f44148085138345ec4e04aa58122419254ec48d0ef641b254cc23d0caa0a0c1628a110e2a109c20c8f3494ff3bf43c487911c4a3c64762841b2449293e97389c1154212348898a4f14fe3f8434a8aa4949f254c550844f244a1d2428e8efb153a125c467813504ea49648ba8a990afe293c64f5113a5ce27044a98aa1089e233c09a92250e8e1d24712851d1df62a7424b933504fa4474889920514fe49648ba9328a66b254c550844f25ce270491287490a3a3bec54e8497119e04d499a906b14fd4cd622792250e92147477d8a9d1d9212344148fe11dfa2a942ff8619265616ac22a8f150c8a1a2c2728f1ea653293c54c531781d6356298ac4bd09fa182c32252e7a296233a936c4992629490624c9174a47b126492a839ca30f420c8424c4d89b24b9a623c4fb0a8a4c5a33ace5d1c7a389c25b86748daf1b5c0a64b93989a311c1998b92a2e713842bc45e5a6721792887c2bb013e1a4423f8483078a10fc096508f9d32443c3254f039e063cda034ce2b0a9e01a40d0502d87ea3a5c1fb5015880a07f27aec0ed1eb93fd6145902c9fb7074434181cc81c7038c01d88a503b623aa635cc6d040231aa7dec56122e53826718807692170ccc862490981da1f9c7074907894a19fc8c348fb88a2407a473c455061d232e2ec9338912f1cbc7708f5b084619ca441c5670ac229ba3dec44f0445049e09388828d1f182c3254127920e118c473868f0f7a113c47d88cb046640bc079890922f6225c14c849b024d2426483846311ce1a3c14d890b0262280c44b48fb88c6239c99a8e090e963cb43a48ec9018a241c227846311ce1a3c14d890b01ba08fc4568653091a19ac47d827508c6239c122868f052a0b7247dc46311ce1a3c14a890704ea058c47d856112121a647fa4e09a576241a5dcc2a305c123ce151813105b9236622683d5233a22e6704908e8787195c075828f07851a3e44188b90d1e187423188e7048a23643de829d11e60544114843301a22ee2479c46311ce0a74441861d048a1ef44798457053e2ee644b890701d62ee4485828f1ab12ee634a8fda91e7220c456823f08c6239c14e8245265201645dc88f31212187423188e7053e225c483828f07b6242c74286951fd20fda45cc46311ce1a3c12288d90d323fbc8cb829d12160b8c44188b9115a4ca402c8131047e225c1478bb891733fbc30e82450a6a49021fdc657051a0fea347c8d90d1e225c75c88ca8d1f232c44180c7046623640f6868f202a242a347c8d9119603b423188e7026207b43de8f23054e10cc22080cb03ee1a54345868f1eee196408682791172465c3278909214e158c6b643fb83da0fec7674f49a4da0b1a254c4191f79118e4418463112e12a4485890712071234144893b25b5118e254890b120e1234441844f1e6e1d4c38d8903045a3d24481822d0952242c483848d1106113c79b87471dc241fc46587530e361d2476486530cd6))))) (q (q (q (ReplayFast.packedGroup 6 0x1fd43f387f30fd2163418a90a30eea1d1c2e6872f1dc2077450387e104fa468a4d7c6190d262982484c12f10d7490489e48638cba1294177840301e63f4a3c5c4590f15218613c81a090ab04c45dc484388a6422237ec0d126190b8e6848d31034e36c20ffc3ed2649039614f92e68113111c0444047808e1bf412684cf002603943d587bf0f86113c171822d048a09240ff87b30f5e07b442187ad01d60a2c6fe48438d2a0a9c09891970f820b8413c8d1903b61ec2171c0470dfa03943e187ab03fa0b8c3d887bf089e465c3e0875787a60bf43a48ec925610b8e34a8279109d039602386fd03fa04d417187dd10de113c3ab848d0f1e09e48a082dd0d3209f443883d309561d2476480e5208e2172072c279026a49b450287f501ca35623c7c4c3028d1d5e261824902890b8e30c8695094a04d400982a522960b8c12280d50a1b115406041098d2a04d4152913d04f20b82023c6fd021207f442287b71092215441e83cf008e37442ae8655091a4a64851436186c216242c585bd0eae3c6c377803f03c10d861e7831522ae1e041b085110a1a26ba023c109108a20fc24581fd06be215441e83cf0f9e127417586550f1e1f9c0758f6b0e923b24023884325ae44e23c7c8550c3232ec3c78109103a093400984cf03fe20fc0fe8845107a0f3c26684c3108e15e41f8856103da35aa42ac1090f9e211422781fd1066211c1e9848d09561d2476487c9208e20fa3e4c2eb05de126489646fd8212093432b87c9108a1f3c3db844f10aa1f9c362881d0c260a343f388450cde07f400689090dfa20fc2459069108e20cc42688608dfb129c20186fc90bf1d1c8da485582121f243e7885110891f260fe80130022003442a885f0f922194431813522961f8c122918305c609e434c913d091a1fcc8a987ea90cb1ecc14f87ac90c7004c008800d05460a743f147c98e061f22430c48b1de9217e42a87bf22961fc242ac7c901d6031442a8f7f10a2209a42ac2450f92130c42887bf26de460a428c28f262d1f2633784cd09921eac3e485b10d32452c3e28b990f96091414e88508f931f243e58b9922961f123e4c1fd048a0a743e4858d0fb61a64428c13505c51f268bd87c5051e1f6414e82450cae19dc6e087990d32460c76487db04f24ac43e4484f854a0b7a409c6190d2a40fa400c2ef08061f5e0818e528f470f4c47b475d8d2a4caa08dce4521ed042608d81090fb11bf624c91308c23181476942258e9e1844162841b244a1d1c3a48705044918462468655050203ac6fd8ec50d9a1c1c112cec904a6080477e411b823604240fe87c501d619542468ec30fba18643088747044a38946f987ca8c23429437e84ae844b0adc112411b821207f408d84a70caa123430887cb01a21f543eb875d0e923b24335855d0fda1e8c3ed4611891a195430c86110fae1d743a48ec90cd615743d1878f0fb51e8e17582ef208e44d43e9475da14a3fac37ec7d1078e0f4c80687da8c230bac89c85ff1dfa1d4437e879287570f2c7da82238e8e4afa08dc109049a07f426684cf0caa123433187dd050603b497c849709321f5c3e9844707960d7c8da90211dea1d1c3e58423056a1cbc1d54109823607f4084875d0506088c0758d591001088e4278241045a1954409828305ce1e8c3f887df089e4894111841f0e8e1d2c21386110c1e17fc77087251e5a3a3433b87ef0fd2163c3f9833b02a214d4940484f850619546fc82c514221fc438c8419259d1d7687687f48213133c08d824d099a198c97c849709320424437886b10ba48dc415937308ae1e0c429410983fa046c267824d099a198c97c84970932195417582830eba219c42c8d65104e4dcc22b885105e60ad47b481091b0920ce1f7900c8ebb0a0c267824d099a198c97c8497228a1264243865505ce489491b8223083e1d1c3a487530c22183c7708ec90e3619dc3f7866b058a0b1c2c784db048220cc3d388210eba4674420c6f303c920ce3a9871b058a09043a9871b058a08b415a8a57229a1eba1d5c3ab01a23ac2412c2471ee90cee18a83cf1e36038419d84d904821d0a411c24714ad1fbe32b858d0ced046e876811b0fe21954175844f091a48943a48ec91dfa17fc89c8f610fdd204e0098011001a204c3f192370fe1204e14080eb1bf2356411b8826900343b43f847ed8c321e3a08dc1fd2072046a3c7c6931e0d046e3c7811b10ce451430c9237244a20943a380d126da3a5415c872f08ae120c8df884f025a16141e78f808f1f046c30c869310d2219c8a29237244a20943a9936d0e36190452b88010df3090490d411b894a186422a915d01864db417582ef080603b489c8497090a17fc328811b104e113c11e8f312449046e11b827f1bea07b437a86f90e0a1e3c08d82528fab115430e915c83fb204c43281fd10821f54430844f244a1d1c770907f10461d4c38d87490a3a3bec96d885f0fda11549b9481390c2204c3ea87ed018a4dec419865d094a07f442080f31fee125c97a885e902721849bd88330cba18649b88a6105663af4349858510c61f5422781fd1082121c79b874d0ef2459424c881310aa0f6488f537b8c321f540fe8841089e4dec3f68655246e208c9b68455249a217a9bdc7d503fa43b4420537981e60af29bbc6531d594dc625380f91fed4d7e0c38e6a83fb21840fe8a0910bd) (ReplayFast.packedGroup 6 0xb2490c88048593090416481d924de206208bc4cd099216c40fe803d008e045c19d936b0796122c17582ed095e49cc3a382f5224a0ce217ac3cb091612bc3a3872f20aa01ec93982eb05da20b4424883d0fee115c40e82f50aca49bc01d433b898613342bc81fd0b1a21241e582eb05da1a6c2b08dd719920fc405484571aa20d5c0ef8539100d045e08b936b0ac2011c41d8275026a327a19cc8530ac2115c17acdd50eea33142e480a914b1045e1b081fc807b011c3f287eb03fa00f408b8fcf0fe9045e1b087f2807b00f426684c903fa1fac2c285b1094a18641e592730fd2115c06a403d899a13243f981fd0fd60f2c24580470fca00f43f3811705ea16142d886830cf61f147b587750e8e456c2e6872f0fc2077c82a819324ca1f7a17ad21708c5045e3f980470fca07f43938462807b1fcc0fe80470fca0a6c23140078256042402381fd00260044006883310be001c3f587e50fd21a2422687f5236a1d1c3a4872f1dc23b248aa807b007a1f8c93787e10ca640da01ec6890fea00f483f87e6807b0a5c3d7400783fa011c084812b1066213442f87b1093a1f543fc8689000e00f441e883f1092207418a844d01920a4430991b50e8e3894214845f1ed900f6084812b1066213401e885d10a620ac245844d09561d2c796901f0fb900f6084812b106621342d981fd007a045c425881f09163d1a08bc833109a428c3a387f70f9500f6144858f0b220b9c22780c51406447475092c505fa20843d3881f0f3e1d1c3a4874b06be122c18a917d25b22dcc39687250c1e01fc073833b007e00f2003c689106616cc08b844f018a218400383a705fa1d1c1d292d8807b116401e833905ea4ada1d3c85d10a646d418a87471c4a1cbc3b983a580f64862003c0c5000e21744298807091600fc1208dea800f031422782e70b22163c144911d05fa1dc475092c50e8e1d243a5879f25b22dcc396872522fa01ec03f807d074e0e9422e80e70c1e203c3ff87fd0f4a116419d803d000e0bd419c480f84820384164803f03b249bc4074861818a113c261883d107e0c548da87471c4a1cbc4308772822f1f3c344883309861f443ee90a305121d1c08b886180f6486493781428ff320cc418882f105a122c22691b50e8e1d2c77087251e5a218441d85910b1e3fe440d87cd051211343d485b305ce03148be860f067600e401f88250ff12186419882f089a4d3440d901f0f991f568cb869910661f548d5882e8fab1a6424e8315089a21ac418883b236a1d1c712872f22aa01ec3e680c50faa09f414e8f211036117c30984288fab133400881d310c2417a3d8c8330faa1a244d787b1140e0c5422692730fa6489406282970e8e389439788970ee5281e419884b09160a5c3e88f6b0e8e1cbc82a889780f61eba3d8c7b11096214c41e848b112e12ba3d8d2730f62242441f49af906626ba42fc833109a011c0fe85850faa217c4d7c7eb24e61fa242fc83310be212c2c2884d008e1ec4484886b107d242685188979e6a1d1a42fc833109a07f442f886b8d3246aa42fc5851066122c42f883d250e1f3a42fd2bf0e8e1d2c3978f2d1f5e3e4c3e8841726851f56418882f089a3ebc397885e8257042409546898c321a4c34447b190623ce442e474389160d7c39888970ce61d1c20c84aa8cf715843f5446386c21fd222cc74309b213541c1429988ae0d5a095c0470f761ed422c87c108c61a6433d8299025519ee3dd81fd0796122c77b87bb08b21f0423181fd0796011c3da829b0f861eb424587b10b0a1f543d9861305223db4232867b0f3e1eac78c8f6a8fab0f2c7f792730f711ec602387b5052e003400880a10f5f07540b2c6990992003413a8ff1258209240b2446383fa0f2c02387b5002200343db84630f5a028495f87470e923b243d78465206e1ec48b487c30fee3cd493887b28f5f3b0c79c87c288c7011c3da81fd135e1f0c3db83cb091612bc3a38ee108c61e069bb812688c711549b9907f0f6511660fe87bb0796011c3da82eb099a130c2d983f50af215846e183610f860a6c32e87b708b2049c65e8137092e4dc222cc2eb05da3fac179874d0f721de422b83510a1614e42e781df0f5d0d8624591028213042422c836103fa118c3db848d0f5a1eac83687530e361e0479c92db0f851e0624687ab20da1d1c3e091250f01118e08484590f5a0d840fe84cd09920a6c3e184630f6609143ea85b10f8216340b1827519411f5634c8ff088c70a4479d879f1d421eaa22cc36102120bac3d5844f08c61edc91287490a3a3bec0938455092a116478a44638f56113c91287470e923b8428e84630f6641fc3c0c8630f85118e25380d10faa3bec231450f8d322ee222cc27526e90d8608480470f69042689d886b008e04243e4882e821307f4023886b10720f4c48487cd021220ec1b0872f24f10d866e8855d09320c5440983d3057e113c3d482eb05ce455c22c84ab0e8e1d2c3a68ee10e4a1de450387810b9a44f4307850f03460d82409c5850b1a204c41d490990d6011c484882c940f16345244909921221ac02387cd089e44ec3e4882f24b6428c3a58f2d1d8e031436287e4921321ac02387cd089e206c89d87c9105e496c79790a290d72424431886a867b144419e486b83fa0bac17784cd0992496489d8dd10f92126443585b10aba0e5c0b180a7078e)) (q (ReplayFast.packedGroup 6 0x6c17445078082141c87146c78d8e1aaa417c1731057005c8f94821a5de191240fc49514192076003906f0b61206e27681b5028d1b860d384590dc2079240cc6590cb6193c83b4813a2863582127cd8d1ace093c684481187b2203e45c90469017158457f415982b208a2271c45509c5201e228924c89c7138c3048644900b4a6425547db84661f6a121c24323851ff6075925c89cb09143fe8f3c89c713942718f1485ab356c16a8d66900702dc7e147ff89aa14fc7c685148ffb138c32647fb89a2057c8e045018a020c923fcc44b04091fce0e48ce88fd3054412391c08fc70344048812c8fc3337c691816d0ee63622203c40720291f7e2488ed28a0b141411447db83da355a254c65705060b1450884a90e31119e23382548fab06fc348469d8b7214fc1bf8568897305b48664139804604e472e869d097243523e7c16d241a43323e5c4f709ae05dc73847b1896e42ba3d7c4fb02951ea60b490c88d731ae486d47a79c7a43da202c405080248ba3d2c18300a11c8e39186bb00f11e5e72e92688eef49a40b58e748ee70614735476189e2192a3a1c4e10bbe14ea201c4fd08051cc62008407018111e619984788807101420184e11fb91c9600f80428e3f42dc28a470189320e6a363c6b500e11a1e24a839a8cf7008c1d18679a1ae1b6c35f80828c230cc41bd88a90a6e23ba0a0c4e703020502307c1a3028d18066958bfd035233ea2c8ce431c963c52207c44b081d163e3af87611cba1ad47b7800100ed162e20091a48b134b643a34559887a1a1c1de437986f2307c6e2837d1b991466198911286f30de46eb837b18550de61bc837f184109961938fc484c7099413144cba40a0bf2264c0f91fb11276144893a88f3006438f446385161c02094c2a70251023e025808e88bf1f2440540898916022222cc1a721b910960d88e728847152499f43b988f20ee2035c06b0ab1107624a879687ff3f3400343fd88a21b1a1efc2a923190eb609780b0875703f470e43a789223f2a1d2c44d24f50e162278dec87070a2487d433b897a131c30d8527067341ac305431782be08a2188c65f1f390bd624c849706210b9e45688751ffa2282108c21118f905be0b782e7173e05dc0ba8ba485cf05bc5d08cd102f2336a0b7c16f05ce05ac0b68bba85cf05bc5d381731a3905be0b4817102de2eba164c4cb097e182a111d095110907f663b816582ca16e42de8cbe82cb31d42da8c728267078c728814a825706bc8184117864e0c9203fc5af221d011e1e98775127900f683081f7190100462019130801b12443084007800e011c41b800d10de0ac40038047106e0034437829b108a18640fe8a4f1f761a4c2c2886d0cba1294177840301e6218c8b2848510b2205c24b83cd10ce456c3bb8ec90c0a4622006c007007a1fc40238837099a004426484c3001a19bc08b884504ea04cc0b2886d0b62088c03f82c9014249648bf88590af209142b08827052236f203fc86d099a130c09587bf104e496414888590af201fa164cc450522209c122913f0f7d088e0038117108a011c14b883682cb001c08b8845008e20dc14b8007022e211434c8047106e09d482f87be8267001c08b8845008e20dc13a803d03fa004400685850b1a21b434c829702ca417c05081d4825721b426684c300f649bc90c88170af6200c2b181db1a99045e003803d0fe21f64088c0c5047a4b6c8b78715083249aa01ec007007a1efa03fc5611b7900f60978047000e2a9441b40078256001c01e8f5100fd0426159914c80ff011c9a8883a807b07f4084812b000e00f424580470222045c03f858d107220cc41790a50e8e3b840978f0f20fe206a03fc3cb09160d7c398807f0cf20a1c40d937308ae49cc417411783fa011c1e5882d022e194c3a141178266129c20184c90b0a163441c82a30d32024482683df03aa11041249326822304ac7a8800681d301ec1d692dc80ff0f2c2458419084612ac7ca8f5a807b011c7a88830800f04ac084804703fa001c01e807f10b620c41e980e910ba044441f81170e8e1fdc9a48820822f0bf422787d282230f4c892822281d307f442d83d3008e20c430c829b05f620fc2c28775223e45a4408407f821204ac003803d008e07f408b82c9062e133426185790ac21ea41e5848b06be0bac17384af070a1d1c3a4872d1d920e0c00d8111105a0bd42c285890b1601fc23280e9206e199403785ff1c6644e4300883480ff0f2c1af848b095e1d2439683831d921d1c71287a905ce37cc40d91fb0f9a194406283ab0cca044c1fe83ff09be01fc91c41118e5e186424e82a50d2a204c3458dbf20aa1944088841c862f042409580070592045c30c81fd007a0a6c17d85850ac20f2c24582eb05da12bc93987750e8e1d2c2e685c90e5e3cb42858f93084a105c17a87cf107a115c1ab8039009e03840bb87fa85eb15841e587750b920d7c24584af0e921cb41c184d9070a006c3a3872f1f260c5c82a807d0b9a49cc49e81df0a321d8435a806e8593045c0fe804710720f2c24584af0e92147430c82fb1d661f6c201801101e6241c24b8efb10d1045e0fe803d008e133426485b1022e20e443887db0592211c1e5848b093a113c0628f6b0e8e3894770934910520a4449386130232117c232902b08510b261e5848b051212bc49d874725b21fdc03d88290fb6) (ReplayFast.packedGroup 6 0x37ba7bdc6531ec1189e0d58be2862f189c18b49858ac6159c4c24aed8ac6159c5764f759d722b5a6b7cd6f0f7b1ef47b7c2d1234d35be6438d7905a635ba7b6c8a5007e23823dec7bd1b19270615189c09ecf1a6416f4f5ba6be2f320acc62702b13d1e04a89ca9e7b17fc1884f358aea4782387c4fb029a1c3c2c94f31834a2f92793c30b1af53c8e1bf8db09e372524179894a9e2305545d2478589da42aa1d4c3d1062a1e147bd83a88bcb1a4c2f24321973e0c82419c4d5106536f6235904a90630bb46de47e386fe20c22ccc2b50fc50ee623983b88b2b16642ca859f000e1342713c173245917965cf85e495171a4c5454ceb82ce33aa030c0611c4d108614784209e07259414089249def0adc4044ef5a4c21bea769c2bb0e7939c624d8e708fdf114406e426984d21fba765c62500fd38de1f68e369d8f0ed42214dbd8986133c6de4ec39e3e1a4240cc2ed05de1d7239ec8190e793ace181839882af034c0ab82268e532cb43948b129beb18746fa84550622192c784851f0bae177470a84d10336156a753c4550c1214ac322455b8ab64a842368ea69d63113479b4df588aa18247934cbd818a32f211acdf504693a5696988289cf30af45408d8c9ceb12bc1d283d924ce2562739c61900fd35966b288cc9ce303e41578faa9cab1db4729cf1d0c9d12b62cf9120892b100420e84951c2a12b26f9c3e91be5394630e8455048e423a282c61d08aa10041238e8d0a09387612091f09bfb10049308e569bef05ac67443bf877e001a6fac237048228622e6c5610b9937ce29992329bdf39542bd4ded800e41d26f5c2f31b310b0e11d82c29b8706fc6c5477da3361df26e0c61b0c2e466a6deca3d05de40040034d6b87aa23e2022c51b20b201126b0c433088219126adca7503b2291268ec0f9055e40622bbc577219d34666c682c11af133ee11e877a99bf189415c912299b70aec0ea4751845e254211ac23512a11bd67659224846b08d4499464f8b5e001c327420583da1d4410286f5083610646fb4cd1a4b62b5492d8ab924b60f445644c85879e25f2597c1551e3d17361ec85cc964f15d42f447299f5e04a2364cb270e250cf619e803f0d921ca2593c55d1e210da61b4855a964b18648538f409647462c1fa4b1f87b24afa582c47f090209aa427c695109d2ba632386170c152afe23f848120352a965528126952b16ec6944a679a620b4c6914805891a19544024a39826a4d524f6c2830d9d26063418ca0927b11bc23f839690af070c05747bd85b6325a07ec36701fa021c964456b8ad64cba3b0c4e70ec11dd672d81fe8ebb0f1400346978ade065c0db42a18aea179a121c6190d2104a6668898102522c9c1218abf054227b414f8a95051a184c3de8b228543090c55f8129164e43bc591424385422ba44c08b2304862c7c4f6899b152a04a45938525850e4d82150c2a1024d139634c904e854303cc15090b113d90a860948b271646260450193491529090e1218ae9026a049a121c24302522c92121ca9502522c9c59182a115d204c412189ec854304a449e424394062602094c12913da1dd4574824305362afa121c981025227b43ba8ae90d2a18641268b2310ae3ae454a82a10a4a0914944868b160a19648e085031e3e13948e58dff00161a5c1218fe91472431c59783f1007e3a12094cc8515d20a9c30c86950d161964241846f0eba215c7918131086604a40869315038609e478f8a67214e2f72668cc8515d120d629a8834990b2c7c4f68cdb164e4d440934b1f963e2a543ba8b25990a2c9a58fc775127b4b4c593477599a22c94591893d152a0a143ba8f91157d1dd630c8b2319a22c943ba82fa927b2c8c6688b2519be2afc90b87758b0a16bc58f83d30eea24f48b48a6699bf2c8c14080eb1ab22602668c9811646113c6688e250e8e4892668cf0b19a1336e64292d31529334679c8abe990b32145914cbd847a37ea642cc8513da0a243678980990b321455f8e8f024d321614189810d9e2c8a63fc0eb25ed1b3e22792250ea61c6c367492d8ca63b4478887988fdf0a3c3f7433d88a200fc19e425f84c2097c03584848e3b36ec83880ae812704bc04943c1878208f4117892887832854119892c824b113c78140938b46024c1f383c10e3a1204092447188e209ba63ec76d190931de01084f920b531ce73790cc988b28346984bf988da11c40364bbb9cf2079a5dcc333105d2e9e0c08ba6941b28346844ba789fe498a5d2ca3d039d2e8635f86f0973f0bb417783bd000d2dce68d8c0b035635da530c2ed05de001c1f38f7c94b310bc9884a57947a17b2524ca3d0bcd291e73787ae947b168c003911a941b069460e46018c02283451e81a5182d28f66838a0d8356069c5fc41f383e608aa503c4c70c4e45b24d7d10d2062191a0a3c147127713048ed4927828e12fc2608f670341241e10a82668c4716ac31182fa8be719642f98690917321ac6438c7f0402392c65148ad9c964d7c3234897947a15845234871890211c4927486d91620f64454486ba3b613040a248698c321a2a433c49508aa3c52431c48d208e0f647db4861851a418a42fc48d24ad216e32e827090a70b1c388871901af3b8478c80d6909b04146f7483d81d60a043a782c49073034415a8faa906b1a647e493410c99132615984c8906716d487a483189ba))) (q (q (ReplayFast.packedGroup 6 0x215428c8da307f2177c2ea85b31b5636d411c874182f242fc68480170666136486c8c770eca33a435793010376310a28ccc1d0a321d023fbc7f707b2461242acc1d179a34c46d88ad91b4608e410b8bcd10aa06ac00b82f106fe1374477807926161aec6d586a50bb21a746da4ad9983a36c41be88ef066208e2500c32f14012a5e03c8e35263528061bd84d92189242e26a837f1215241e0d1857e90ab0fe46d1837d0fef23fc1ed88ee8f7b0df41bd8db10e833f146cc452194021aca250c37d06fe368c1b9c3491b31099e27f8f3e8473390c6cc42358aba06da10bc2350f7a128411a837304720a7c47487411ade085c69892131175085e15588311a3a064c32f86611a62099c2908d19042e115c10a864509e22e923a0d0ad0556081c2d9816702a233a43a087f7064e14dc6d584f902961b743a2851709b238446cc47f787e62fe46d147419a3a468432f813d147908e6250823506e6215447482af1b1a380c4878287119908d61b984a115b2380c6988239046a0aa46c68d19048e1d04144886f148a356c7ad819322ca06dc2b98ee919d11d061548d19135207647ad89b319d2064c483423584721d0411a8d790ea308f43a842358b6634c411a81671c4e380c6f5822d058a1c447268b2b0fee2a5c4a880c523dd2cae59591f7154539e622593429c9b29343fb8a749c4f09340d1819303ca307468486eb140338f409d47419c0627f496989be8473389c11c8741145a4d6c2198f988e83187415480f312de21146988e4d1eb633a40af8215082a09ac50084e30ca23d8457c42399a6216cc11c81670a6a079c6d586ef0ec61a8428d83271e021d047218e789e0302340a98c43097233a211cca8912de28b411c8f009cf33664985832f0152368a726cd79047e25ba56cc37309422b64713cf8d1c060a5c6c6889925822334148890e89430dcc079824d170e12840d18c1d1a62064c82e8d0909da017c09d86e51c6601bc00b801b179a3664186919106960bd46fe4deba3ea2c041488a888caf397472643f589b2389a1b9c3730f7a0fd21ffce6119d10fd61b983f510aa0ffc15a8d8d11d2236c141890e87ff0fd41b98657194a04c41ff4235846a3c026b7c88500b23e745e643f586e61fb41fa4bf991fa24141e488f494af4c2c6d5480b9b323c8c60e4467832a2fe21fac46707ea1ef41b9446786e6119c3dec12f19491d06575884515c20d6c1858dea8d930f5c47e44679ce6215498784670caf221446d890f0cae3592233d30f07ff2abc544896f0e062c021fac90d07ea368c3a088fc86e70dcc2338ca51f1a1b241ff880b23ca36346988d6f0702295c3de8a2294af187429a824726b63f240a88433031213c488c80a90bee295a3ded0ed12650e0630e87bd1af23b9c0ba8169070135be4b78d6f048e39e47e44d6fa3ca363451687bd047e35e21ffcca51f1a35bc8fc83fe9e83260c941897a87ff0ffc30c86c91de616847f9865104fa3dfc1628f410e262b047649339092619ac2ae90489eff16841ff822d046a14d47e490490bda13a40548fed1e3d3d060758dfb1bf203244a84d6fa3f235bc364c9db139e2484364880b13fa0a0c6988d8d1efe09043de8d788d9327bc8fc8619139e1fc44ed89bf1de6168413f82370ca24ce416284930d92412273cc5ff15d62abc58091290f12124c74d4d6f955e3ae4544480b9cf23e4c4ed47bd84323d6c67444679f5e119c65281351fa247546b78f4110162e644664467939e27f449087bd05be0a7423347bd848a1ef414689be9f5f465c1b94f5b82da05ac7ad8daa9f3b23d401f88ae9f270af48708d8c9bd737ac57c4f7f9352091c11e8d789e8325841198a7c9017265c1198aa288cf1c0c4df43778c0a36da1b9cca508ce202c1bb8373194912862bf8a691b610dce09a890d026a236c09a8b8111fa124c2b090471b621e2425086191e82429c27593071b320dcc6d1480b994a202c233c9cf1242119c32a8db11f263d844fa480b90160ddc7ce8f7f12c2265414090471b1a1e2471282b723793dfe7bf90ed15a93dfe2b08db11efe18647a084e909d6429c6cc913908ae478c5674f9d9582260c1408df91b1a08dc15b8a969eff411c8048f0a9017276c1bb8b8115d62bfc557880b0926411c6d887890c3212847a084eb183a0dd46cc4f6d89264b2a210cf6d10f50e065e692f319d10dde210837707022b6609a8ca4870315741c088db121e22647bf88fc87032cdc5948ad513f6124c894934486ef10846d88a6906ee0e02233c9fb0ac227ba1c0c8fd0ac224321bbcd311b622e045c281352282452460e82e1031609f43b98dab0b862ca456a89fb15b20ddc1c080eb08cd3e3609b8ca4884310847c68ca49f2b06fc6c64f8d97062e1c07f81071f191ae62bf81a30afa13b468490ab00be1ae46da4e459c8a436a7c9cb83170e125c07f8f8d89da395a210cdb114d23e342108b370ac22caa210c65308413e367c68ca49017202c5754f8d9b6229a47be8b87026e125c69881b701fe02fc008907518863e3411687731b56170c57f899515aa37e44fd4f8d9af23e3468c8d8d23ca276a7c6c1b9038233a46da84fb02d216e47d04f818b8613549944a699efa29cc2b08a68884330746d881b703163e5c6cc837f15d627bc5608289084203ac9424f7fa08e44a43c44f7d8ac6159c5944defa4c2) (ReplayFast.packedGroup 6 0x5065e68d3101ce02040d181391b4628340a08ce9068e108c6da434782d6008400e8c1d002e0dc42df92690daa1b6c72e86b50d5e1bac03892ff03ce01741988c431b3206fc71681851a310ba66338c4c8273068c276801d06e20e3c6cc8c1d141a00642a781391b6a17540e18c43003e017403886b70d661c8435e8c4d1b5613f404183a10382207209cc54f003a30741c78d99068e36ac2ef8b568103039c5e68d31003a0dc40408da3183a005c03c86b70d661a843568e3d02720ba46d58179066a4bfc128872285d300740738d31179a020460e801706e201e435b86a10d6638f409c82e91a1242d425b84a119d200840b5814c8943174427e854909da07240c08e7b1c0e071c40e42e981ce00746988bcd0102307400b837100f21adc35086b31c7a04e42e88424827330745e68d311b6a49a467489751b6a368c0d881bb188602bc94f83a3116d020600e8371071e366460e801900f21adc3598e330d421c843568e3d0de231346d5813919d200840b592691b6a020468490b5096e053209ccc1d071e36641b884ff03021d0c19382e9096a42d484d8d0881cf2f346988db1183a06ac00b801d06e201e435d86a50d661adc35086ad1c661bc471e93671a120dc40d584a11b6a020635e80170386310c00f805d037a33a40b58149027201040f08081018e039c11b82851bf5128698e92691066136c6748dab1b6e060472543759a62346416f803a868f16f43a042ff8bb2146211cc5c718e5087684c908c842f006426c872520b243620c6c21d0885010e27c85170e8a4c6200ecc1d04720c9c0c68d99003a010c1a48cc11b4636ac0188d0900be34c42e38375188a079437786eb0ec638f40c884b5096e145a021c01d1a6200c45068c1d047200740c68d990062342402f8bcd1a62005c19380431b460d1c6d5806f0d6e1ef426b82fe808700745e68d3106ea307411c83270086085c3b28dab0b8e146a1bac1671cd1085e5e68c1d1a62005c00e8239064e085c02186f106ea1adc35692ff004239a40c08ce886eb01e41ec81e485ff384c6db4043802e010a128c0171d0247f4392401d831a366411c8c1d1b6200741a48cc10942368c6d585c10bde23fc0278e5a803b36c40c68d9905d608e41938c1d179a005c7cb8d3103560944621801d1b460d1c6d581790b86135463b8ce9005e3c9403281b71c2100765e68c1d047206346cc8db11a6206ac1288c4309e63e5c00b82eb064e0df403c86b70d5a05147088167036e4bfc032801d1e4909460c68d9909e6307400b8239064e3a0435b86ad2602059c0a240439c661abc03780050085063611c8c1d1a620e046d891b304721a741938c1d1a620e046d8857d069e36ac26c83c7042e00c4684805f031a310c05287e31b6a16f427b851321b5063626c805f0d620dd4245801b17022e1474086b70d661a843908e3d09720bfc0c890db031a33a47f585471b6a1d1c0e3873f04a236322becc1d1b4621540d18c45221a15f46d585ed1402070c02e8c4290ab0dec00d86b900f212d426c86b31b5638f499090b51a110e0619383808fe7017450047e38baa415a35cc01b06f63f5c03c46b180363824174469d85e208e41938c1d179a34c41c08db10d6231142be85b311de1a741aa46b1983a08e41938d31179a006c35c8dab02f213643de86b71d0201bc621800500be010c68486b103861d1486c8db48f7b05e43b186ad21b2010c3928db50e4700843f98c428d73307411c8d31064e1c8c1c08db10036177c35c4723864e0e046d8801b05e2368c1aa837b00f21adc35987211c7a0ba425a90b51a1215f434ec53721350e0600d81ab06fe1c8c3f14239870208e22a0c0a514c50e061c08d31183a150442a91b30b661a746d185df0baa36ac6da87bd0d6638cc71e86f11466310c0128a8f15b3029402a4a8f82ce0792519c4ed1d2634240f281b102ce050a3dec4f700363a046218025014a01540b3817f19d201bc85c81e48d3b006c3de869d0d6e1acc3908e3d146636ac26c832f05d128ce2e893211b6a25d6684805f21b521562a08c1d070234c42be8d09141a21546d18a3307f1215602f801b0d3a28043598dab1c7a146486d8db48d3b1ef403c4541983a006c1c08d31042e36c40d584dd06fe21546d189750b661a74052807918861adc35d805d0e421a9486283010ad211342a0924c8d3b36c426e8d310356006c1f98a8f18863a0435d86a50d3a168c6da4a8f804a422c0c38054946702a4652497590aa368c60e8db106fe137469881ab00360e0410b83f9014a01e462186b700ba1c848628301089a122475a8fea8a3313f428c4855983a36c41bf8d310356006c1c080790d6e1c843f1832f26be36aa28cc1871e7d0e0611c83811b462f346988c1d0a3236c442a85b311df177c2ea8dab0e8236d242acc1d1a622f341c085191b62368c00b83f1074215f46848a0d00be01bc3598e3d0d7a436c6da83b71886212e00f80828a33368c00b81ab09ba0dfc03c86b70d661aec39086bd0d4a313434e8dab1b6a17641f883a1076e310c00f805d01050e0628c8c1d179a085c1e380af016a04d40978855047216cc1e38d3106620dec56d89e112ea4b3454788ef070236ac0bc8c67251d0e0642585d10a6a4ce45198b0907020a246c648ef9a6217ac77c81c91bee28ca42ac095164114666988c1d179a)) (q (ReplayFast.packedGroup 6 0x3a4e13c8a0509020924946814499d7288c5b0899e9087396c725884280c712641f580628fc333ac16b87e09cf73ae44894d678eda359a73bcb330c0a3ada406d03d15351cee12280b28d4f45e41c246a3889e12344fc8efb0e7614743538749101a12ac01c86a29cdf012c206801503de08aa0cdc163248105660db81990336134420681589cdb113c0628f5320d91e1e22780c50f0e41b2127c007012a093a726c1c904410b7e0d58d2680ab002c02a427384e63d9a14bc29705bd093e261824e813b027463b4e45a54e23821a2c62f0689350e2da8d429c534bf405542df84e60b7a40fc401103d321643f809f06c222024c5c98b07a632124c5c98b07b625da6adc155037a3b0a410d2171ab50cee293833a86e706941b94435886a20823ffc4f70ffd389e00b8e80827705e409d40d381a649fa2f8c6170be138260bf91168a07185c281471d877e1c722adc4bf0ab50cf6228833c8c5718ac9a04c7790323f9241ac249106905ce0b98c76904310ac41047ff8b6a1ffa703c66d0c95380e04f80071f5119863308fd49b230a246c84ae7879e2b9a24ec2890939297652e8ece806b00d40e84e0187de491a6fbc3e7236137be1f685eb0bda147c2b54deb888e049a06bc78901ae1e426c8c2c7093b1c4424e8e251dc2117422d91268ef7113c11b877b244935be129841b0402467a37ac48d0de91bf622a864485730ae437e4d5b856e18940a8903b1ef134262a483ae999b248c4e8903913ed2a0689582ca87072a041c14833892220ca639c71b25c1319e2b1856713e131360ca836a8b5b16b48404a8584662a12623c973188708cc54647f9892218143fc4bf9837206ec9784bc39c5606841ce84bf061d2e964d090e914352e1e249892c970b1c0c5434b83911e049c910887a87070e0c87e8a8c970310046f749b793b20a3c5564383870626da134c2691f0d26de87289b6822b158c0ee927d022a11748f54b57856a20a2595c72d1d923d0a590d1ff199a3baa579cefb024d2b662ff92e8952f15847b64a33892228ca547c1a304f5298e03d92bc9467194c96f490ba072237a419c493025115062a08832843712f4485418d84360632506c76b1d5e3b9a4bac7af15d5242e26285808f5f1ebc1ea83cb15b923fe217843d214d14662d780070a3123be81a8828916f1f8c0554855817a07da034d22900d120ce6cd8bc30666363a415c1a5182517c622a86070c89032e06585f0903b03b49bc43bf85da0bbc1df47e380ae42a470c800b00560c1c23b8e8a8f9f14d484d47bd86ea28122acc3bd0ab20c7c7f147af95c20f245794381913e0e02194c45706511dae274932c84c70d3c7a6417b84c634a468d817b17511da60c0834f231d1d9686393628e1f14fc387475d88824a423a1c2a50e791d06737926885d30ccc174473f80ae009e0138e008e47008497f46d788aa115c72046c788de39b234ec46f1e9d176624c92008afb392c323454788ae01622a2c4e71cc9093e26782ef0c9e093a2a0c5411b220cd45e04541865e0cc45e2430788020c1a28cc1c10e79145602e890a8a2713e428a45038c0e3a6219dc33b0c8d13fe06292f489b7129c74f412d8936381203cc49b025901de206822680eb017403b400380ea000c03c44d78c3a092a22cce19218d0ffe70c8050870314247f1437581de030219cc6471f3e186432c833885ff048409b42e39c7a311a131c263178a05d46ba426382f205dc5db424f85da1d7210bc327061904ee199821681cf385497d40818a8606a473b4077802e098a00ecd310102039c03b8da305c613b422c8dab0b8e00740d1814302ce05fc0c18ce9141a070c62184b91cba1bac0f381c11a31007669880771b4611646d585c705c6039c040801d06e2307417f8d0900be01d43598e331c7a1bc409d81e502ce05b40bb8ce91af200a488381c7042a093a17fc4ed0362070c0a18c4302fe0ffa171c0e7236636d400e837105c600c407342e39a12151460e90b500be0b8c3724263a1ae4834038407781ce46cc07384ed0102007460e838f1b32006c698837104c636d42ea854905fe36ac26c83751a12017c03b86b10d6e0c9c350838119d212e42a08c42870300a40bf850300aa071c1f0881c86eb02041318db505fe36ac07384ed003a30741c78d99003634c40d881c30286310c0bf8e810f9e33a2131c0e709da020400e8c1d071e366400d8391071234c41b88b83170e0dcc684854f264206c46d581430b7a059c0c1837504c6068402d807286e7017c722807681cf34c400e83711b6211646d585c309aa0dcc6d18c1d03560e046da80e709ad0e0626a8833152e1dac00182e39c6601d2073cdb11a62072462181bd1a120b8c07343739b6211646d584d51a62170c040801d06e230740d58373070236d497984d799d205b427c81411a12070c7308c42870336c400e808108b230741b98d31035636ac2e183710a7e13dc41987690ed61a9472e8e3d0eb238cc379838119d205b425c8c470f5e164c0f18c431a120a1c7ca4381803a0dc40bf84231886017403a4373810234c41c08372896f05b436b44a189e228f222cd35f0101108e0128ad885ff0d3c17f41418a8604e6807931881cf150c7148458810334c400e8371179a039c04081391b46307450681411b5605e419a8347188606ec4158ce8868f005c02e86c72601) (q (ReplayFast.packedGroup 6 0x45940db92e5251a15748bb92ea84e702cc14f8872813b107422a861d0c0e192c07f853b103e17ec4044011893209cc251809d01fe004204ec0bf013909ce20e84550c3a001c3fd84c70c0e192c05f853b18ee054472780a1032a073a134cb3120722b5211ac561052d056611a80b304f2023c167890f02b2236c14e8f67121a44a43c48269208e23f2134c23505ee0b3c487808f04f202cc14e8f67121a056446d828f0ca63ffc7c386d10f4219dc2c385850d9a1c1c0628a13083209a448291290d8203ac0d1920711ea0afc06d825514ce303c01f91ce82b308d417b82cf121e194c06280b30c3a1efc13c808f052a03cc139890d03262afc829866122ca0a9c84192e5251a07c4268815122ee393c45f81590cda0ff48d081cd0bfe104c2ae918126b2161403d8397007224141e393030d821e2406d8665082e10643c542f7846a2212153c0f3032619842814235859e12340598279011e103c227906d046a0a747b382f70956194c7f082a724090bde246906d0e92147430e8efb024e107428786531fc248143da855d036e065417b81448a1f123483687490a3a3bec09387c311be1954902855d036e06540a281510b3508d620780b304f20a540c991650ca208d2281c1b725ca04f42bc4235891a41b411a9204881f1234207929289572444480881111bd103e24680b304f2023c14a80f3033609cc0c9905322ca442484181f10ca21eac43f8887212a158495f87491d921994302812708aa37f40ac92e480cf019c2c540e59fc2248a059c4ab0166039446642978c0a103a072c0b3091a03942818699052e222c7f088c08a0721dc414844f244a194c246888b1fc223040cd81618a1e231a072c0b3059e2342059c1610166140c28884ab01ca2232288c503016605841678279011e12ac4e9876d0fb5140e25580b3059e3ada0b0c503059e02cc85d823302c1143e2b092048a0702cc74f82cf84f20b3a255c279011e23ca1fec4c70a4e186c34743618b8234a2170cae90c990b5628186090ef9056609e815885a30fa47594297811e0a5a167c08f109d0a9e46e856111ad0a8e0c182918156494c04a800683f3122c244812881cb1c0c445408f84f2023c07281310a1d0396072808f02ce07e409a82790d321dd482f92fd1c5202c41f787e31c86015c31691391c31088e81c89f883f3088c167808f0d32091439d822d05222234439888b03da0b5438181f911390a46122808f0e7608b48cb8eb721760582111c08f0d32091413c873b04462234749888a851b25844cb8b9912a1088e34c82e104fa091411691971d6e05860b0890f11b6118c4664161a62e21e446f93611181023e13c873b048a0924047822324da452c451828d02c220a450c8a17089e21b4407416182620a9c246844f10da12ac0b087471dc23b3c44b8804851b1f1c0674223811e0396124824504f21cec11680e5026a0b44111828d05222d8450c870314890a464ce870313590a364948913173224da111cceb12550396124824501ca28644d48eb914450396122824901ca228c450844f091a29743fe89ad0d2a0072072c9291cf624aa047c08f2296023c93682790e76088c151824505220394146899506531c0c59b4291848a0a441538827019d0a9e146870310de033a148c1310522260c82381610f123b5c4cb42a384461cec46d4223811e49b4122873b044620a44608291089e20444634291848a21da111c08f24da091413c873b0522088c22782a3051a218448842a3851a113c381881112010a36153869503f23bfa111d26d04460a44246813104f208b40b082a31332184c767828d03da419c3cd841b1e650a8e151926d02624bc4642888885231cec3da80ce82c303b434a8f770219023e04782db04f20072047c80d05a2091439d876d04f208b4047882905220582168c2791b7a092412284a50c321a541708e2925fa3e243f1832901610a464198b6113a21c0c4ff41619246258c77f82d12081023e13c8f6f0522203413c8dbd0492091439d822d1db20b8434a86310c8218fc047836116c2475453e903915361f845b5816086c326d481c8e771379023e3b6808f13fa273c41b8ad71e761e6428e8efb159e02fc83a8843116d023e3b6808f045a2d840f687030d46357c288884313d5023e1168b61018e36f43f289d307fa018c4e483611396023c8198f4a87fb08b43f189c7015600fc28883db07fa3d1a148c80d04f21cec7b782450eda36f412482e10d2a18c4320829112aa254448a89450ca60a3c7568b6b0fc2253c0b0d323244e02fc0b0429185222484820896085230a44820892503da0a346ae4291891a245c3e689650522194c309892d213e15844ac806312b53a4e3b68efe906727ec56a8b99166d2036122873b101a3a4c75b8833119a12342278f370e8e38944458eb5118120ce39d8279048a0b4475b822d0eda20cc77f88da9d6f21dc4398e9f90f22e644444e93854a203613c873b1d260924122822d1db20b8434a8641101a39de24b8e5b1e2927f6381904113f920ce5b0889d0e062232406c8331cee3a7c75b880d018a26fa75bc44f11823cdc3a38e251d6a40e44de4eb581d642ec7904e7790663ad40638eb71cee1c0c761cffd159d3ade0939035111a3b9446f4eb584463ad449089611732265a75ad105252e3ae448f4e9f8446253c4a892971289) (ReplayFast.packedGroup 6 0xf141df8585078e19dc24983a5108a1f9c4168fe110910e9633b8493074a1f643e287d112121f721d2c3a50fe220dc63f886e874b3dac3a38e251dc20e943f293130fe90e961d28f0b107519de3c782eb052a20fc42c87d310ba0e943f542a3a0ba19da0dbc2eb0cee06dc1518c9f0f563a9400382ef00260bb414b90268f571e3c17582950b12211c2b0883e85470bac00984c30546051233bc78f05d60a542c4824f226e1a6c6d8459597620ccc69c458994c20bae3df82eb0f561e3c2c487b7074a20c43d645898f860bac3d5878f000e133c2618693095a165432e932b04fa1edc3da9237262e1ecc73387ac874b113c1448ea1223a1e7c33b8585173e20641e3807b0b120bf2175c7ab0f921f043df844f074a0bac3dd87b9211a049c3a48ec90ac21f6a3dcc44f0f1e1edc6f8874b1e5a39e47fd87ad26e61eca175c00705d60bbc24c9022874b1efc3e087b9074a1d2428e8ec90f9a37442ae8af30fb70bac89c85ff0ccd1f363df87c10f720e943a48ec90a3a0bac3dd8ec1024e44e42ff916a8f93115c3dc87c10f7e0e943a4851d08aa2bca3e3c1c30c011ef698781368f1f00443c7478b8cc620023c2d16900751806300877d836e00ea3bacc631e6231ba3a1c2851319116e13f81ed058a1c4438c87051e32116c79b4317848e0c5a39dc48d14fd1c1e2278f2f24491b4632986f48d9b127414482c48d9308f48dc46c18bfe3942347cf2d0e96489201dc03b0d1d1a8e22a82788ccb02fc14b4415825e03b474440cf826203b48228007019d0c5e18891771c0d07c615483170829036622384891e6e1d2c7968e788077282401d4085a0c2380c978403b810a26cc06c803b0cca29d414d8a550d2a18644a18817207207c424b84e30e8502164a188bb102e04bc042899b053e295481c827b0a2607c2042c8bb025e205c0428a4d26a2250c53a8703055e29522d5c9811949154614080c9045e36e2080c0eb1fe903664a1810101b243b452a4101857e043c3518a4c81b303cc36484a5128603140878817242e08f49118a730b564bd436081f10202100424b84550efe4ccc2a883111e2a1c542688f2d01b20c1492846c98cca29d2360c943136643b452a80f3018a08f415f88170cca1a8c97a8a75149a07c42528619048e0ab4911849708aa393c5c0865d01e612942c5849708023c941d58367020a29a464846a38cca29d44a189b3018a00ec1038237050a40f40f882c51bf61154389871508ba11947648f2d23da19a42ff8ea914d23a5c47d8a648d1f17ec0f846658bf607c47bd89428bf7115424b82788b77123441e445b88ba116c129459b9d0639f22c3c19d1ce1144e70d835a83e329b40f889b10a2604bc09345138a2607c455289b08a2707c44d88a53024e4d444a08a710a2627b401d451394e225040f889b1053e1c0c52542e58e221c643978f19219507c60f88a7105ca292c501894085cb0b94289803b048a44fc09345139282113c91287530e3607c496d8a7085cb07c453890ef14a507c60f8803b05ca292c51c812685cb07c401d829b14a61a5410381ed1ebe31f20f8c1f11496123414280c9102a08bc80982c51bf647b422284190e221c4c38c84650aba1bfc7648f19042619a495f81eb0bfe2a2c537888307a604a409385d914d507c60f88a5305024c5c4a041f1a44629bc90b82ad0c3216bc53583d3257e1d4c38d93330202091c8bb880903e20b94278909c895712ac281451186820d2c221417182e2144a287c50f1a7e351c2db8d488a1f143c2e085bb1a99143e6a18d408a07373c2df85c51bb512ae2de85c71ba9119e7228974881f06a467e42e58c9e2082146c4a5170249842418d090af509e67088f7081af4b8c414408f87da2c9a031d24914090046008827900c6023c34c82e481ab123432980d70cc90276246878680c709e4008808f1382004404782e5026a1a5404e84ab00c63ffc14680d5092e02fc0868297016202ac40c90c120e60ff6725913885bb11b492a428d80c60044047813505ba07043c29148846b119c8b140d5846a0a3413480d5159e1c0c54d40d58ca640e406a428d851a248211ac99715ae2a8c81a8b3281ab08d456040b99df604a204ec4ab0022023c09a82dd04fa0b9434a80631ffe027424b8455017e043414b8477016202ac86091390c52392c06a9072813b12341fe840f013a194c05c8503137a1c0c4e645038a0623bc4e845038ca608d21fec3fd0ca602e428185610a1e253c4af8b99123d143e3298447225d140e756899081733ab40944063802204d40318a05052a11dc24080b9251a1a5c757850306b60a5c83e80ab215200ac1834503802204d43de44aba35e0042207c44f258a41b406280db0e8e00e47128a6301550ff64c9898713320bde22390291c1a4232167c60706210a9e00980bb00ed0a5e04a8dec80c71f24031429585d63c4c00342738fee23d4364890c82b3149c8d640b38a4e0622008c0b30022023c13c829d1ecd00460ac80b3053e22640598159053e226c059801104e6113c2468f370e923b241678159053e224c54b889c8023056413982cf0021027611189d2802302cc14f889d0ca6081c43282790d2e113c246808f1ffe3cdc3a48ec90a3a0a7430e82951df62234093919f083a17fc3fd8e97098e004404e85b084e705641394295853a09e40478193157e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x132c4b182cd053e20a40728999020217fc30286950c323a644c844cb81ca0a6c4cc42cd853e20a4145824d01ca266434a81ed1d260b346b4429f910e039451c899881cb03944b88e950d8a4ddc01e424584ea051e24c909281cb051c0729259110d03964b180e510522e64067892281cb258c01e848d053e03920a3c147107a20a41229183007a20f441486c5088e00444c28653212a132a41ec887007a00444c2883d2296248a41ec48d12591b1601e89910cde221c41e89710d36187417586c512450bae766849d051217fc17582c4907b004441dc4971073115413c4837847e28ba41acab115a203644b141a38346249a01dcc4d007508d611a803a80c7018c01d47398e7200ea047c08f00750a360d1828c84f3068c13c42d585aa00ea419d2e500750046008803a8437068c10d483183462f0a034c1a300d1039e0d180e6905b3cd401d42a1854200ea3edc7db00751f663ec803a8aef15dc01d48279a3a00ea34bc697007520860d192d4903f068c4d740e38346038a40cc1a323b11f163e2803a902f068c71f41ff83fe00ea40ac1a31e091e2e0d192fa86c70d8c01d46a3a0ba00ea2d2c5a5007517ee946803a8b0331dc01d457fa2ea00ea2bdc78b007515d60d1910c8ae7405c01d456f8346425a2b6c1a32061123e0d18e2c88c7068c71543298ade00ea0dac1b5007506ce0d9803a836306c401d41af835e00ea0cbc197007506560ca803a8287068c0a142b58ada00ea14ec575007509de0d18580827b04f401d426b8ae600ea134c1a30af506660cc803a807b09ac414803d121a091489f890d007a09ac4148245132a004414e917f028e1264351826884d7243401e899504d609d40a38ad5206a08cc598914b13f6118c20e8b370d2a0a9439e426b807a2654008826b14d2496456a801d0d2a0ca2135c26b13f600f413b8b2924b22b5414582b5166e1a548d442b5807a496456a8703132909de01e801106e215fc6d88695170e2cda135d14b007b09dc59b826b00760ad4414848f22d22b540f685fb102a27ec15d81050079205615a882904d600ec13b8b3722d23ae456a45fb856a20a4135803b04ee2cdc8b48ad50bf60ad4414826b007609dc59b916915aa07b424782bb0eda35722fdceb913f512ee125818301550ad613b8b3704d600ec15a8277166e093415b84bb13f603444ca930d04d2144e04b809b0f1d12ee57f90ed1329123e13b8b3704d600ec57f827f056b45a456a42778cde1a6c13b801c84f7485401d4277932a2bfc135803b04ee2b54876870313f620a415a826b007609dc56a8aff21da20544fd426b95fe09ac289823d132909ae0d184bb04d609ec079848f13f5144e0d18995018a40f42fd8b308977144c4fd826b03462bfc4ca90ed047a2b5407982a90cc204fc30e8247000e12ec5b9451384d603b4247c599121909ae13589fb091e205c56a448f903209ac4fd80ed1052068c4869351025e2cdc50285131d9e2ca45988799091e3b2453492ca90332a3c13589fb102f0abc40ad14d121909ae41481a315fe0a140648995046e09ac13d80f325a63ff459b8b310c321294311849705f61dbc16291ef22721c5459483031e5a23ec58c426b95fe265411b826b1bf22b52135caff132a08dc064826b166e184c8b7426b95fe03cc11b82850cba0ac413581eb058a08dc06482850e221c5437f8f2d1e56084a407c4910c0a0a243298eaa901b1f4432542e39cba0b8a400c55507810c5e30e840d0451001e003831683e3001c0f84587800e161a289c0070a251ce600387388ff7001c3fd42d5800e0b523fec00725651fde0038e6e8feb001c70047f1800e356a3f5c0071bdd0e0600383808fcf001c5064559800e15623f2c007165d1f86003909081cf001c0734077800e01da26dc00709b504b6003812c80f3001c03c47dd800e3b4a3edc0071be91f660038dc08aef001c2bb4495800e12523e9c007106915ae003856a8fa3001c75747cd800e20e23e4c0071f551a36003868c8e7b001c39e462b800e18aa3e2c00723351f0e00390708f83001c7f347bf800e3f7a3ddc0071d7d126e003849a8f73001c54547b7800e4ce23dac00711951ece003923e8d97001c3654395800e0e523d6c00720e51eae00391b68f1f001c792478b800e459a206c007081919b6003866c81f7001c07d435b800e0d6a3bfc0071f8d1dbe003877e8cef001c3b74627800e227a2e6c0071e3d16260038e208a77001c70744d1800e385207ac00701e9133e0038e168783001c2684015800e00520c9c193007508c61e08231047608fc4a344cd864e14ea261c4e924bd0e9695288e883430b5c1254147828e004401d8105266a0e940d0441b8c4e31b21d2c0112061051e08291d719920044818827523ae004401d8147074a068420d82011a9e30a40d28d0e8837345c60381a519fd068613a80111bd206840078e11077f44e406043a585ae04148eb8c9085df159c2b18ac285db001c70d80f71e490bae1168e988547113c11e8eee8337066c01d4295891a04540ee841b1e91093e8b2803a843b001c80241b784ee00ea009c21d0b99001e175824f0026001c25184cd099e1e2c0db82eb049e004c3c782950b12133426182770af244dc34d8cc8836f0414009c2eb052a162426684c30af21e3c175800705de004c17681b7025e0a8c45a824f052e) (ReplayFast.packedGroup 6 0x6b607281ad269a001c24b80e50c3a265c41f83c3225208b411d81eb04021e2449992110cce44644c1855d081a38dc44240e5800e03948768950835b43b400341198432074207ec7610c1d035e5048a20800f03940fc821301fa06dc06b8119047a1b24366827d000e2a7c95d865d0ea6144438d91ff1051001e07e8119047a1b3406b81b7091a4aec736875300721c6c70e91ff035a485c39386250d26169c0038a40835b290c4128b348233035c0db80fd01ca253c08c8993051212747668295058617fc12986431261046630e92170e4e1a4c2c28253008e3e9c4c440d7836e03f40728df101b21d2476493770232255479c80d6823303f40db8df10ea61c6c49f93770e923b2406c92e304a6488c49b856d0c8503f618a81b701e604644c7811105ee485c2c2823d0c3a488c7d3803d165a07742b191ff15021c4c38b83d10dd21474764877916260f3405c8127055203f41f584570c3a485c9118585007a158c77581ad0b9617fc0c5850b0c96216c10a81ef0fee4d7208cc1b7062a0ea4302849105d60a2408c8e9a85d706dc1d48605062a0bdc17592170c4a00f42d38b21047624cc003c56d000d0ea618a80c5047a39e42258f2d1d3a1c540ee82c5007a0a2491182f6862b03944a884ff15350bde4cb84ff16650bae91189968427084c0fc41199d761e243c984271c4a192438d81190b0a24fc03d92191265084e22a84ef036d07e6109841705d607e4724825312b615841ec92bf0e923b245958ad922d507e61758417057e084c072883503f20bdc11e80d90d9241b43668ad314f604a413e87470e921d4c2b0872f1d921c6c90286670df2118432885ff14422b1c74683a9156d0bde4ad82f712bd0bae20b850505d628244af42eb8a0a105c246821301ca251418a80e5128a0afc20b861d04261a6c1758964862b100412984a5056e0b448fd85850f7616bc73a8e97131625743a387d712b20c54397922a8a0b392420bc21312c200f4062823d25ea2b3c20b8cbd058a117423287130e2a47b47648f2d0ac219a456085ff1d2e1fbc55c4417857e031497a8acf080208f401e80e514fa09f48f284a50aa20ebc2c285af0f762b2489c82f10fae105c5608e9706ce2ae4668840d067a141451144178ac20f343958b2b082e1b0c06e45518c4a194432c82d11582124c2b0866b0f261c6c37c87e914450b4632d86590c4a107432787fd0e7a1fec0af863f0a1210fc05f8a068427084c1688213021e15441448e491e05154607282bf0d9225144b286cd1d9a4ddc11d85ff12be394449542d195ae04444b04213857e2a3c9a6869301ca29f44a2821301b229ea109c6191de6196433b846f09c62122072c0e5108a0b4411780c9050a102c6fd82c5088a106422e87110dfe084c0f586c481cb154442280e5036e4b344b180e50aa221140db80c9045e0a146fd845d259a3bc416287430bfe1c6478c8e75108d211675c82d101ca06dc11780c9040e0afc4b0903d0c322b3c22a8845007a1a4c7548ea70c0e19dc424c1b51491211642280e5036e258411780c9207a2b3c1428cbd058a117438a91ed1e5a1584560845f11f62ae2422c0e5036e236a40ac1df1f790b4696980e5036e3dd407281b7045e03241428db9259a2592072c845259a212411788450d9a2054064828508163bc4246811523de47b4226899301ca261c2ae82d112fd21264248815108a08bc0648285040e0afc205848d022a1d0c22280e50bfe3aa2424d2cd1089211e966895e8d8b1b143a14815908a211c15f881507ba211414280c9022a4b344434847845e4b343668888908b211411780c925a6265c81e883b1665211642382bf1089211e0648285022a00f2422c81507b91446349886889df125c13c434d89de0d349778510907f0a04794483d89223a6a3dcc59f0f6e421a39dc44f1da91c260ca92ae8d8b17fc3dc459ba5763bb437c4587820a3da22bbc105017e380c702450f891a06dc95d87491d9219ac08280bf0b0e4cd20c7c18f000509a627682688a0715dc1ce418f831e1aca255c50f0956170c28143078fa20c1a2bfc1c100f112ee04883ac85db14d42f4425b89ce17a20b9c4d9066605ca049cb9b19222fac0c2817d197e32dc4178c5880db4534076934b025e386c04984a705da10cc22080d1024615fc25d858b04b601b40678a8e80db453409780ed05da048c70d878f01264d2c219844101a215fc25d819500d912ee1f7849700d609e400880ab00ae12ec0c392f30c9a176c0e8457fa29a04bc176812307590b369308276820311546fe40e58202248c072935113310a7e24d859a84a703944cc810112464d44443410184a6264424b845504f203944cc81010f0a258a129c0e5133204044b18785007a0b34080896302c61b12080c03d02021cdc4c84101807a04044b885bb0caa0a040758887053e1cec100845f04a625f4384844d259d0b3601e82cd092e264441e857f0e6e258a41ec2cd092e264424c803d0d8b2614265457f81ca1e144cc42cd807a0b345048990859b221c08082cd12e200f422f897d089a48943a38705107215fc4b180eb050219542dd920f0e750b3601e82cd130a132c41c8990899737c43029170859b15fc4b1829f81ca266401e810112e216ec11686550c321cec75c8ead047617fc4148991126a115489c8e8d213a0c32080c03d091a)) (q (ReplayFast.packedGroup 6 0x9165d48bfd1a5634a461985151a4907e66928ba91a5211e4669407f80560314063888a8057051c43d802b111201fc3f6869310e604dc0038ca480ff07e443b8253028e21ec442802b1112186412288790caa09fc6578e251e2e21cc03f888107a64afc6398752848b094c0a3887b110a00ac4448619056209120fcc253028e21ec442802b1112186415b81f910f209163c2934f1f4e1614023888083f300ac444888504a6218c43f84990caa093415b86191d5a049c168841d0d2248743d985850f7622040fc902d07a621f495f844d0e8e2014397855d06ba455a0a3c8850056222414d88790056222415280110c321a5496191970d161cf4440825308de1d5c2718dea80570a3c43d8011001a00ac2b3856310fe094c4428147048a21cc0b184e4828f0a3c43d80110056159c43f800d0556051c43942ab910a43bc43c402b855600ac4408885091a1e4478c87891dc20a3c43d8653244a12bc20c844d0ce621f42c292071062203c84a402b85561e4478c828f10f6221424690a510fa115c26584af024e0f1c1e983cb04a621fc18185330fa600aa155c653255a2212147c0d11109080e302883c83db11f4013853a81a303442468653057e0034337813710e60a247f0849d10f249dc9bb841f058a329443b81270bfe08b434d87db1ca204fa068c837091a0afc3379377024e033c43c82830952107c11d85ff1ca221d2067c0d1055603e405f87c8801b033c006827503da21ec0038873020a266a0f6c0cf036e3dec42c400d819e09d4067841703da003443b93770ca6143c093400d83da003443d80cf082e3dec09381b70ca608cc06380f9020a080c7cd827d0109080e246844f0f321e6c3cf8ec91e5a3c64956885f01be159c475803911c60e546f988e5214a2382006c417019e19bc29281b7001a21620f6c1ed082e223c445852510e507b620b800710f6280c46140cf882e213c42d80cf051e03ac1fd931710ed033e42781ed10ee222c42d841713da033c46141ed90b61c0c439885b03da3b3c3cc86f70e06080c067887a840708bc101485b90f2213c46084170a4a280c46980cf1119213e427885b11a6001c44680d110f2105c367885d84fa213242dc1051ed2213c20b848d10b63f84447485b882e001c4f68872909f004442788599076049a427c6531d5a105e20b81271ef6221241cc2af0109105e24b88390cde06dc20b80110b0e06b2424c1051ec90cf611f833c8fc300843f0484783721802418c8470a9e20c400848478022206c400482b9a0a20ac693484582fe0742028c02700a11e2e3c58484907f153c418c4ed04ed0b3622a82cc903f101c221481987963d62407c5332329134640784d08f8704bc83c476f81da4d4a2acc4970edd0ef6256847f0d26167c2f283bd11fe156207bc0f701961f0a3f0c16d1f010a9e00782a6847305b411c4173803205ca2b9c709103d068e00885728133068c0d7403b813200ea2fbc5f70781069e40c88308283069c0a0404382da010a2acc5590fc108161178204867b0f4419e462b8c5218aa41bd2d310ed0db6268836d078111c62378470906b064c0e84815a05e04b2407c4c7097a3c42400d1b30c011ff672081fe8ff70a741cc402b86aa0d440158050864307042f440559afa015419041f380ca087420681f28a47148c7a247f7903206c212dc4ed04b51b4e01086d324d11fbe07d826e8fbf049c76e890f11d21f7c46647e9905208cc12947b9951a001c4e144898f261ee41178c4712da12244b747b9929e25544a88489891244cc7f54793846608f46218f7b150d1d0e2588bf68e5706ac5a38b4909622d2a393cb3d16761212301cb630c051c7e5b28b6709091c5e5fd81a7185510c621892b4801b21dc00688888e1713f44004709830604fa37fc1c301611ba61be80030d6e1aec3b186a50e3d19e6011867889b7136c2df85c51bc5136e6eb85b91bb10f260948b2d07922c4a1ddc3bb09b51b2619784d90d711b1623484428cef20dc129465992da255c94b896e8bf317e48ed464f820a31a2324cb8b0b7a2e2230ac4a3243d0e461c88614823304640e9427189a209c22e5c6370c762c922d3c4890d4d13fe27f891884330864125425584aa169c0038a2b252e286a2d3c9a7252e267a2a8c1b705791416053813689ff271481c89d889df18941154461a28e0fe2213c1b70ed9105e46d8885119a1c0c48743cd820a02121e1c8e907b223aa109c21311d50ea65578af9207225ba1b5c10501690c56303913885ef4a744e842eba07225aa161c213000e06b41e9889484ab26a40038a2c844b40e446d421391d20f4c47241f98c0e3a5a0d9c007199906b644c800711d103960ee889a800f0394003818b81d60a0432a848d0449039600390ed110a001c07582810316263c3028491074e1c2c3c4879303d61c6c71280e50c3a001c14091291d8a0b144cb80c3045a3c320c5c105035a062c05580870f1d06b683d818b88aa10040d6803d057e039430e818b0092388c49984a503be1a6c5b4418b892e0afc003824d151e19540d6803d01d60a043c787ab03f20dac0c581b304aa48043829347130507e615f8007049a2a3c29d878f0f5606b414080b10e1200f44c183f1009e0d244999139047617fc40a41ef8d261ee20d6c007035a07bc46781f9101e265a0fcd34d01c907be00390ed131d) (ReplayFast.packedGroup 6 0x16bc0b28e5b002506868178233151e06d4006810504ea07f42d78683078e0b0c68f80b1034240740e484ee80270cf410f80070026196411583be843f13fc99987130e323b2478c821f1be2137210fd2bf13e9004e54781b5000e196410f844f0456049c00983cc867b2a3c0da81df09fe19645c1821f089e08ac0628aad067a20441e6cea302510efe062833c846704fc11943af8bb6215a14bc1bb015d08ce72d8e4b036e0a5c89c8232852f041434d8df7052e40bc081810b036e06d42d98e5b035e1cc49228145097e47741b78485168a2d645a8876716a90e5602f806f0d6638f486d90f719890a5e22a84970d3602fc14b87f524861642168cc6b18f108ae00385a7043d080e40f822a8367094c0d9855a823b113c8dc906513b901b699b80bb0ada0efa006c105001a20e4547400d80da00340978f0f015a060c125400d80da00340768849034100360db811d00da08b41018693072a00ac168800d11be116c46842338056049c006890a8407091c036c5870c06080c1198a8d16020474272806c846709d408e8603040601b41198455079a113c1d78ab30aee1bd21e6c11d0c06080c0368a890e062abc1d7c2af079908ce7bd83af1ea20e52036c96f12e6194c309806d0729080e1198603023a09d4101844109ae127c4c944d7932e3bc413e914d0055110622084d700da0b4226bcaa31ffa2cca220d2bb0e92147477d8707153e01b446842038406110424682a304fa45340064441a5a6135c036800c8407080c96989508407194c10187891dc23b7c32d4203a546080c2ff844125a6253a220c65308aa192c220860d10ba2842119c603023a09d42c38233047a08bc3a889550cb74ddc4a7849f80da00aa119cc470ca608cc4b7849f0c273ab44b6449f988e08cc4a3861312de194c22a865b093e1e6476492a30aef17fc32584410aed196e13e83cc8467194c3c9823308aa2a2422786f50bfe192c220860d26ca2132301c69302391626287823d00550476082869b023a0aec97841238e0e20a208ec5890246047404245898d360aec426455b956240e457d44fd825e00aa26ed2e3074e06dc4e744b1800e26fc20f87b888b7113c22d449d8e3e1c9c30184b116b50ebe5568afd170a25b204cc25d01310da6873899e84eb18cc082882106d2139c0da83af04ea4d7c0d780b50bc61a6c78e8e6b0a4e173472987b286d318cc1b4442789ba0dfc2b48e3500050da61b485391cd50da64108275035e06d421384a51e3a1cc4735863d0c5e13f433685270cb6156c1b48e1910060302213c821075e06dc34d85e30a6a396c89c87fb09390ebe410801084eb0ebc13a8099075e206c16c8bdd0021101e6368c9318c242fc5f143af8fa6101c1d780bb1bfe47ea1d7c821084d087e557903915f102f605e8855043e37fc1d744078fa619fc3418821036e101c31f862f094a18cc05d876d10d61f5c72780c10b1244e41b38c8c8fbb08fc11d86588fa71f4c0db869b0fb714ac29a81428fa71a6c29a886a893b003416889011ad612723e6c6b70e4239623e4c2c10a1d087e10f88548083005c02047b38a7219b4950836907e1154e00b806e89fb208427385d71cca13f4319801122221a6c33f8f1d0782154c39887d68f372a144b44311855a485c188870b23a11d0e3b986fd01811c5e3cd8717185630742b69337185a04fc60f860f0982139c8af8c2718120804606870902fa1d0c5c8479b835636c499b8dcd0ada37940d28d110c1e04fc26084e722be37746b682011b021c240be8bd5177233da342cbdb1cc2309a2e5c455080244e405f8291052e009c058878f0a760d240ca803b255e0fc22dbc49b0f9100b60168fc2853715b472587b30c7218dc39e85b702fa0a6c2e583dd0b4217b423781d1021a029c17f45cb9c9616dc3d9873d0d0a172a2dbc197032a16dc2fa86390c6e13c40be922f0a3217343c7832307011a1672587b30c6e18ec39e860109e24da40be873105362c943ee81370f3617d4342922f0cca07423cdc4a50f360e4405747b38c6e120c0778f9f0f7603022e5c10d140a11bc2e585b70c0113be20684ee8b6f18dc43481c11f3d136e26d8d511aa616dc6a2435d97f206ec055835d07291e7e0be8e4a8f373e7c0e588688e7b041431c86370ada06d42789369028a05f437bcc7b1992330c62d87e117391b46206822a867b2bc419e8ade860f181c30483070d2b0c8c1e0468f9b16170c6c4468b9a36080468a467382fe43e2287c8c3005623a4272c44f09c90a66474802b089e0a6446184e58d1e3fea0acc24702b10a66474802b089e1394093848d053239442ff86d111d90a6614c802b11d22294210823f02490a662728127017e23a4015844f11da1234912874b1e5a3fec461829911a63f8423c888e85331394093802b11d2113c912874b1e5a3fec46180bf01e60a643e6888e85331394093802b11d2113c912874b1e5a3fec46182cf01e6125c77180bf08aa100404e8b61007208fc4528e510a72104c14c9309086e0db474144e591d237c4901802a89af2a8c54d8f7b12a1127600682d1024e4a5c46f447d8d264caa23cc0ed0f990ac615891d083af1a040eb44199b6236ac6cc8ce909622f3220bc05908423a121fdc64509ae191a1cac00d11d90d76006800711390b46006890e85571d140b842a5849a1db214dc4f10e79))) (q (q (ReplayFast.packedGroup 6 0x39646f04043800e396c7258081036a067c0068d110086344c68587cd0005001e0cf800d000e193a021c19f001a02040da8d1106e20df41bf8d0d2182342a003c183028205fc0b38081036a4d7c006800700c2352c66b8d5109f2150c16c84d5008604e2040d1b304c101862d9817f001a001c66b935f1a9613e402f8167036a354412c84d50102170461c8d45014a0edc82b83f706e20c9c1a486b11a79001e0c1814102ce4d7c00681a5002206d40d4817104b2001c03085c309f2171c6eb81e10dde1bac35086750296314410380a50a1d01860d281b500be00346ee85432179001e0d281b500be003400382c1045e01846ee93670dc61b943508e330292000403740618b8613e46df8061039631420b8c1a9034a06d402f81830282059c9af800d05da377473084f918a20cac0c890db096a378c0b8837106020de405283b707e60c9c28b875f0e8a397437982c286571b8c71e86a10dd60b0e0a5822f03c505c60b881e305861bba0b8c22f0b1e05c2180c1b500224d7c00683711c86430402785ef1bae094c11e83c285db06a40d28183028205fc0b3935f001a0b649b386e30dce38f435086a50dd6078c117814b0966010c85b41a9834a06d402f8183028205fc9af800d19ea33dc2e184d50a860b642c180438a8606a41b8837d1c8643041938dd319de010c6a242d9a6be00340bf87671a7a372467684d526ce1b8c161c76302e105060cf800d1a42340c0d281b51b024d7c6bf85c30282396c3b38d7a8283360426a85c30a86059c0bf8cdd09f2010c0a0832706e2390c8ac426983060512130c19f001a1c5c6a8840f1805097630e839e84b30b0c6ef8ddd0b72352a124c01b060238c403741af8f6e179a0cfc1af0ada09240cf8a8e849300342b681cd1042191a0e6c249027d067e12e82611f6206dc0e68105033d0736006854f09da15bc13487cf14b20b5a0cfc259036e00342b9825d04c23ec4527819f039a205c32382d104960d7421841cd801a15cc336864702fa073216bca3d0fa242041e042d1801a0fea161d3051aa216d42e18d5284eb349c54a8d2c84e314d417084f11f91097e1ba810c84ab1c5c69842339afe360c7938c3d1a4204ec5de421f88aa1162108cbf70d0a082661585c3184d07f66e685c31b91073600686f6836721a4237861909c61f0437e41ad8306050a0c7c4630f1504ce69781ab183504ae0558b228217178c1fb4103820617141b041039b36170c69340fb9a5636942de8dac8127054c04940a1802200343ba800d002202644188499021a421407887f68133327c63781ab17c9024e87f8188801b003400882d710360b642b68bdd013206b2009c6ff0bd10036082801304ea206c0068099203a2f740db876d0dbe17e402dc455258d0036398881b0026003413a8093025603ec39e818900b6129477b8f89020618d431480270886042c0fe86830f7616bc28081cd205e013c050410b807a094c3f48829023a084462a41038d26016e049873d01f604ac2b6881b0026059c00682750d3616cc314805b18aa323c6488c6109f213542a1832b2631016e2b681b70b661cf409585ff1036016c1c182bd0205016e2d9818909e215b40b3815722320a9c03b843f0182016c20986070942074429187ab0782014c29e83270266146c085875f18ea1e9c62e413398ca32fc5f487671969042e28d875f1cba38f40c88c5f18a613e43d4410382ce20246558c7118ae320427c8209096204ca07dc01302fe05f4049812b1036059c13a815101f6071c0e281fd0156162420340fb802605540a98151012615b409584f11036003407d81030bea173491786630d360e0c209853d0b662f9c6568427194d040e049812b0026042c081817f02fa15b4398881b02ce09d40d98be3191e32445a98b9718c234cc636818f002e170c24286e106e20e541dc8c2e8367004c0a8817f0bfe16241b5829101560f1c05f81c9245e17cc24440fb81f609c2049c81b0026024c0be817f05a208cc0d981af151e06ec0d58259083602ac5f381510f9106ce009809310362f7409e8255002605f4006815102aa06cc12f821f0706394c2e6824284bf004c0a8817d02ce003415e81c7080e1a4c3f4425590362f740db421f990232c41008c888127206c009800d043e2a3c99b82550d36190c89c8e192066024c0d6c2d1046606ac20d8be104022fb2049ce190d36206c5ee8a8f033a098412c810b01e64cdc3988013001a09d411686310c82060c0d681d505da08ac05083ed0126097c035849d0e562ce20d6c69b001a0ebc0d68a09024d095640d821f17ba2a3c0ce8259266e004c00684ef0d2644e49a781c304aa08b40c180ab035a049c2879115000e039212ac2330836158c3f442339906331c1008c90843f004c09e81af103606cc10f8167001a09d434982550466176c51e8fb10cbe0e0c15e8cab17ce32a465684d50dd109561238e3a846706bc0e7800d0aa108ae2518ec6843f003434d803d04a6394c0e7827d056e1fa408e41b384ea16cc0fe8e530d35004e009813f036d004e00682330026068434981b28343396c1fe4013951e06d4082823304ea07f400987bb02cb396c89c401384662a3c0da800d020a09d40fe85af0d06004c116823102ca0f1c16180b1203a39320b2c7dd04a9004e00681a104aa06841198a8f036a0034082827503fa) (ReplayFast.packedGroup 6 0x1c69586010376339c0b6801880ab0934717404580aa22aa009c0071a560114673801302d605b45e38019a6be3692009c007003230fc0118d2b029636b486b86d50db61ad435786bf00e616fc6ce8171000e2f1c6ce8019187e004c60b805d002e4c040418327074201c41f84073800e006461f814b1b5a435c36d86bf004613ec6958fa1182e017404183a31b3a01cc0958171178d04ae0038d2b003230fc0a58dad09f607347d04073800e006461f814b1b5a008c86b86db0d7e305c02e8083074636741d086af002615d45e3930121e601d2022c007003230fc6958013182e01740ff82510256011451a82671b4a098400380170666364c721848f06e201ca022c00703fe094430081b91b160064695801316f22dec0be818102fe05446bb8da5178e02bc41483c7041e08340228337065a10a493c803c8257001c0ff82510c0206e40958181033d04ae0038019029647a46c58601187e34ac6d68013147e0e8c6ce83eb041628ec035812b007a122c09a84af145e1d2c160812f1e5a26ac1c2825284a3001c60b8019187e34ac0a58dad002616fc07d8d9d0302099c193834f178e205c12841ff800e052c6d68d2b0026059c0ff85bf01f636746d882670c7e0d3c6bb8175178d07fe00381671a56004c0ff82671b4a05e4130d2f3178d07fe00386010372362c0a58d2b003247a40ff8db104162f1c0bc81751b4a08e631f8d768417001c0b841ff800e18040a58dad1a56006461f80131b3a02c41d1813515ea07640c983ad15960a044f941e990520cd4022419f800e0c9c0a580fb1b4a34ac009804f02fa05445e38d7710520116022851b046e2eea0a5c007033e052c673419f800e327c0f48821033d07a600381ff182e02a45e380171a5605ac00c8c3f0c02067c009820b0e4a0c9c2a281851aee3dcc00381e884171aac35a8e2683ff067c00c935f015d067e003819f0c0106b60e681e4833f001c64f80071b4a067c5e38d2b003230fc25c8e5d0dd605b40548d9d182e08e42e381e50fe6364c27981ad1aee07a616081c11b15067e0038d2b003230fc25c86db0d5e1b5435a816d182e005c02e930117720c9c6c98e4300e30dc40384019800e07fc00c414982d600842834019800e06d40518bc7182e005c3008d9d1a5600646c98331033d006600381b501462f1c60b80170c0234ac00c8327033d006600386010032001c0da86011c860dc460b80a3178e367469581490b7e005c0b593370395067e0dd81c319ce36b40b586d28033070c6d64013833e00640f48012833f001c0cf8d9300322f1c1058db11b4a176c6958dad027630fc0ffc0a7193d067e00c8013033e07a600382970c01067e0cf83ef1c850066003801902e302a464f401980324d7c2f44019800e052c009c007033e339c00c8bc70026364c6608da51a5605b427c81710b66123c7d081e88027001c67381ff000e369400c8bc71a56098461f80a3014a004c300426189b216cc25b41ff800e339c00c935f178d072e03981e5000a48d43774019800e00640b58d2a8033001c0b8819f0032072c19381ff1c86364a0ffc0070b6605cc1988da50416367200cc007003207fa0e5c00702e216cc0e58da502e607fe72d8d928397001c69586d3039506d60038c9e82e3001c2d9817103fe2f1c1308da5036a05f40e68ce684c3001c0ff8bc70c02305c6958167033e14dc0c08e4319ce364c1058d9d015e0cc40e187231b5a1e5c354420b800e178c6d841b5800e07fc5e386011a56067c2858189037630fc05783ef1b62390c1d781b483ff001c60b819f009e061c7218da51b26001c64f80a3015230fc3f98d9c82e3001c69585b302e22f1c0bf818719ce369473081e9987e028c64f4171800e04f46958167033e16cc0ff81e90dde1d8c1058da502e236c2105c1b70a3508260038167030a05f46d28ce7036e1c8a0ffc007182e04f4695819f03fe35dc0c2817d1b4a339c0db882e83ff001c09e81670b6608f46d881711b4a06dc02241e1839230fa0e6c0071b4a05cc99b8d92839736b42eb8db0836f001c1938333061a364a0dacd93027636b20d4c0070edd067e0cf81ff09e6051424c8e370352013c024878f0ff906a60038371033e305c69580030d6e1ab40ff84f3028a059c30083ed1b3a36c45e3900b02e206ec6d28ce7066a1c8a0cfd33724890646003816b029105c600381670b66175c0c281811b5a35dc6738777004208bc93a416982d2082c523414d8ce605fc25e8142829706f430041498376339a0a0c1bd19cd04ce00381331b5d04e600386051b41046e2ea92ab07e504163d78adb15ce2baa040c0071939018616d80a0801b0954003c00701020042005c0210f620532003c007033e003400581b5020a2e746348cc917de017c08d804380be154a005ca8f010206da003c00b000e067c0068bfb181a4d7c6018081184e06d4615820900862fdc0bf857c808713542a1817709f20aac98c400b80160734008400b8e7a00340c1824b0c3a4d7c3b2800b0e85001e006935f010206d400381451c96396c269804300be05040a5814900c204e41bc414b80be37746e68a011bae04e60548138829300346aa8d3d0c0a09220a0c0071c960204008935f0a8e0b42030c543036a003400186b70d761c84352856900c207f209ccc7b1992330c65c85430b861a7a030c00d0b86)) (q (ReplayFast.packedGroup 6 0x30540d58d28810715b40038b7302661a2c10081ab180901ce16980a080df0d9c8f34045974a289c1b44041800e326a019c31f0b590076003801c805303c495740258646110c01985088047001c6524019856601e2002c5a10bd500060038db100020184008856d00da204a000c007193e001c0008dad00260014695801900460a6444785a101c6208c2874023800e00646958005000236b400981dd00461684071803d01ca00ac41181228047001c0028d2b0032004c01192131132243c147890f1046194c6b24023800e001469581d9002600ac09b80231166208c38388d08047113c329929a8033004c0878136800b001c69580070032059c6d88005004636943198025178e05d411c4025800e36bc009826300b233046ce83271b26137c35c8c168047001c00980248033004c09b8007002600640768e0919ce18046958c17021e00046d68029030e369401181c3187d008e02e8023267612e2014d1c5263e15fa00cc007182e2f1c00b80011b5a006435b8e2700de30fc02f81c31a0d006600280070d5a2f1c60b8013005636c40008dad0c0200646d285d71cd606046738723064e0fe41398d9c8033001c35686a1178e00046d680130032229445788a90916113c79b874b1e5a407c0a781408033001c2858bc7000236b409e81b704124c040f08188800b001c0008dad00260dc400283270032305c00186b70d421ab4014813700822f1c1a38723187e07246734041800e004c7048ce709f22f7c00380130f4a35dc69590d521be30fc0908d8a8053006400380131a5600960bc816d178e38246734019800e00640008dad1b6236940028013093214e42eb88b1115e18cc74b81271be21d343bc85c9078e0f4c7aa88aa8033001c6d88da5002618fc6bb823f005500160038d2b000e36c40008dad002600146d285d7093218049548e5b0c6618fc29881811c821c2c05f81370d3619fc66f8f1d104e07da002c007000a30fc00380010f8e36b2002c00706e200046d68c170c02000c35b86a109720502000c007000200a46954001800e001400080251b3a00642c280130bd217ac2ba8181178e123c60b89390c22364a014c007004a36742df80050032004c458817f02fa06040a88bc71aee07a46d24005800e00040128d9d0032339c69585bf000a00a45e387410082362c1608d77030a0732020c041008901c60038600808b001c67380251b3a006461f867b00ba305a014c00719ce001469580251b3a16fc0008575030636946bb80291b1601040388c3e8083001c0df860080530b040b44005800e00040128d9d1a5616fc00c8585002622c412d81428003001c000802919cd00060038c17004a367400c8d2b0b7e079437786ed0d421ad48698001000a01ba014c0070106001c60b80251b3a00642c28013187e01741d1867919ce00a45e38d2b0b7e07945d0884a805305fc0224025800e34ac0398d77003200a40098041114a0b046c58601004a06e46734025800e34ac0398d77003200a40098041114a36c407d88b10bc636940128bc7182e005c01081730292364c11b848f24e903ee0038025178e305c00b86011a5601cc6bb80190052004c02088a50582362c0ee81b9037e339c61f9269241a3a02020c007036a00a40128bc71a5600642c2801300820a6407d818119ce305c3a080170b661b4c6d88327026e042c1fc8cdb076a400a07dc00700260a6407d88eb0d26179a020c00700e635dc0da8029004a2f1c69585850582362c02080fb03ba060467392690daa1ad460b80070026389c17f8c3e8083001c69580731aee0b046c581b51b6200a40128bc70032004c09585e30302339c93480210db61abc60b8041046e2d5c09b412b800e34ac0398d770582362c0128189000e211a039c007004a2f1c69580190b0a01cc0c2817d01f6339c9348e5d0dd606b2039c0070032004c01488a5045a06d40128bc71a560f1c2c28db1115e04dc015810f01da113c17e87490ea63b2438d82c504fa01cc10387950256339c93486d90e1a4a741498671255904ae003821503760f7c8b088a280e72294450828704fe18c44598ebd114500a60038c9f000e01cc01482bf004a2f1c69580190e82339c041c1bb0c0101ce00380110b0a208407d4029800e34ac6d882d300c235dc00882bf0032161461f856d1b5e305c01481e701f6139c0a1818103a900a6003805d004a2f1c695801f1b62006400986ef0dd61d8c35686bd0f964c040418da5064e0e840854025800e1804003801900e6305c0a58ce709f604ac0128c3f21aa017436a86b50051009600980250f49052e0038d2b00321614009817f231e1da419383491b4a03ec6c984d921b21d14420412b800e01cc60b812b0daa1ad40a58c3f00ba00a20a5c00700e604ac72e86eb1a5635dc00c8585002600940df8d8b0582078c07d8187220104ae0038d2b09f635dc00c90df21ae362c0df8c3e80e7001c69585751b4a13dc09f818302fe35dc6738071187e15b46d787cb0ebe397486f8dc280e3001c25c86dd0e8a1f2c2b68dae8053001c037800300360dc48608d928033001c6958073178e00a46bb8177003100a60038073178e09a40038071187e34ac0398bc70256161400984e71b4a03ec7308ce700521e92095c167027d01ce0038d2b02ea05e46bb87731b4901c60038071178e34ac0c8860080e3) (q (ReplayFast.packedGroup 6 0x11bc2418f070111001604580cb0b0a015c002845708aa1a4c30c802301aa04149118a5f0ea209f409182c50c761c44050872f0c0a1ca2082cab9159e2b043998ac881ab195406a40cb8116015c002845708aa1a4c34491210ca2008c06580d581aa0f244c78133047a37e41f9812f13e903561bb8f6106123d041b540cb95722b3c403896081170044217869303de12b42cf847f08fa0f1417f802280af1fb422b8455088a10ac34984a507ba11bc241865d00ae02260088023026e02243fe40578ca23ab402b4089821e40bc0c7405782524a6c2ae830b0a0d0016349808b0022115c22a8693000a02cc02b81ef075200440448aad15e223641e780cb025102260088605011203541e782eb15550356008929702660fb455440cb87da04ca02bc455000a111402b855d00220ea4008929d09962ab2059c01115be2a9c39b8ae080af004422b86930b66000436b857306d603f421081670a6a04c42b382e8800b1a4c06580b300ae0a7400240578022032c05983bd08ae119c02b40cb8022115422b81ef0ffa032c13582b501aa1754082805681ab0044349868d085e44843db833907021f9410c40cb8d2616840d740b38f6a115c21786930c3202cc135829d23be175415a868d0b9a0e0423f81c5023502ce349904880af1a4c09940358c12181c0cc87390f1e056c05940138022092c0098057034226f448a8c8b137d004e00881a10a62032c4a38951129e111c24692250e8e1d243968ec9074e251426e8013025a076c0ef882908b21e140c9855d0fb2255406a8edb25b217fc2c2807b006a08d20edc0cb0a6225440d0894f088e48943a48ec9074e251426e801303b508d64a58f091f463c6c40c894c825b00444a382890259076e00889471b2204b69058954802700444a58947244a1d24764848d03b240dc2b380131b223d24328890712aa09f428840cb802203140d080cb15124bd454d40cb8342032c2988241018a123495d85bb25ea1d4c53d82a30e36401c70e852c8197004454386050a7902b60c984d680af004470d812f0a6202b402b905101220aec065812d0fea08d4414869b03b6020a056c12f015913ee008886909f60e0a2a0c195085108c600882308a7b00444a38231141514c650c8011142a24a411e824b036a14c44ce812f114114c60088e491429148e008824a8a3706ac1f78e430106178c04c85178152029c1224275838201c2003c00704e9142600385408a0f001c4054103800e040a188c00706210266003809884bf001c12f4245800e091220cc00708311406003882a89ff001c34744fb800e391a158c007056113e6003880089ef001c3e14471800e11c2277c0070fdd018e003806289cf001c52b44e5800e209a11ac0070469138e003923089bf001c2d541f1800e07c226ec00726ad1056003841485bb001c16e4377800e0dda26cc0071acd135e003883289ab001c330417b800e05ea269c0070fc5133e00392088993001c68c44bf800e2dca25cc0070d2d12de003871c896b001c84244b3800e22e2258c0071b7512be00384c8893f001c6de449d800e461a244c0072479118e003914e88b7001c9764459800e1a8a220c0071d4910a6003877c8757001c1d5441b800e2812207c00722a1068e00381a2880f001c7c2435b800e0d6a1fec00720210f7e0038c94879b001c74543bf800e133a1dcc0070eb50ed60038bf0875f001c60a43ad800e2dda1d1c00716e90e860038ce4873f001c6c4439d800e303a1cac00716dd0e160038d9686fb001c6084379800e35c21bac0071b090dae0038d9886d3001c5e04361800e34921aec00719310d260038ce0867b001c6c74337800e2db2196c0071b290cae0038b7c863f001c6cf430d800e34b2180c00717910bf60038db285db001c6d342df800e306216dc0071b690b660038ca085a7001c6b142d1800e357a161c00716b90afe0038d228557001c5b84297800e361a149c0071aad0a3e0038d5c84e7001c64b426f800e2cfa136c00716810436003810c84cf001c1364263800e2efa130c0071b3509560038bc484a3001c6944239800e36a210ac0071ae9083e0038d2e841b001c5e5420b800e328a104c0071a4d07fe0038ce283f3001c60941e9800e2e320f3c00717c9078e0038cd883c3001c5d141cd800e31ba0dbc0071ae506d60038c86835b001c5fe419f800e2ea20c8c007188105e60038bd682ef001c1374171800e34120b4c0071861053e0038d008297001c61d4149800e346a0a3c007181505060038bb6826b001c60e4133800e368a098c0071b5504ae0038ce88247001c6bc40fd800e2f32050c0071b6d020e0038d3080e7001c6c6406183560002008c0070022020c091825500c202840398135020e04ac09f933702622c140998809073a183c273814101fa1a647c781270072051c03f873481fb001c00880830246095403080a100e604d4083812b266e2c141ce860f09ce039434c80fd0f1a09ca0a0c0070022020c091825500c201cc0508135020e04ac99b8b05073a0504072869908ae09ca0a0c0a1026a1a6498341338ada44e2095c60f098204fc6f380bb018245dc13c4123a3660042087c0071889020e00e801100c246cc00080831276183a085c00716ee2dfc5af8b41169e04ec5b740fb800e00042b280e30b8607e2072c001000e0b7c60940e3800e) (ReplayFast.packedGroup 6 0x259c2278ae5022a2b6c2458653244a3f849028aa70aba159c22c41158022259c07e84dd10a22a9a087c01113aa03f42528619000a2b8c24681150802125c22a8967089e031483687470e923894764811b1ab2044c13e807b023e2a9c75c919f2562043c04e8a830bfe107401c85cb017e06cc2c080af01fe19fc1c8812180e206f40ca8145048e0c5a08fc0f309ba3e9c267411b802203f423280eb10be1e145534115802203f45048ade821f00445718adb0ac23bd400040cf800a03f408780cf019608f43298ead0d9a2792067c0fd1d1e033c3c040cb8022113c32986f50bfe032a087c00501fa194c082891b141e3ab42898978820b004432980fd1d9a1b3475685ff047625e4728892e81fb004457081051572043c07e89e7055e453447a410f820a2ae432e878505620f7401e8563084a0002082c01115c2043c08289e6821f043c58d935111e9043e0088ae111ea043c4f3841516260a0c519410f80222b84082d0ed12f501b60368f39020901b626e806d0079041626e80fd820a25ea036c4dd01fa09f41448b1b0f0a01b41fe40fd89ba25ec06280fd020b044458d40fd822a1e1207ac0110d3604ca073c1dd11ed02ce4f380e713d202cc4dc80f501ef091c48d859b134503d600880e71122027c4f483d301ea0fc41b8891b257608f43a981b5028e1c6c28280a92666052c1a3814081eb06dc11e891a81cf02cc00289b901ab246c00889eb091a4aec3a48ec91d3617fc30289e5019744e47288e5a8167279c383891a8143159c000409f961a027c4f180a1082a23c2050c755244a2c2c3a4851d1df625da04fc0a1013e2ad2050c01115ba02cc588890312ed027e04f80a0816725dc0088f39161e197456e80b3050a2a4413d92bb03ba33ea059c011018a113c79c8b0f15ba1dc411e91ff0f090286581848b1fc22c444318005161d027e00884dd156a03ac56e82811ab225da049c907000101ce2ee85df00e5022e104819f06620d82044c333075d01e61b4837f03d100ce0088298805b00b4019856f001900ce016803304d60512039c36b01fa0cc40994067802228b45148a2b143602cc1ea9296806700b4725801100ce191c2f3802d085211640e081bd0066092c435843080d3004472d81370911019e0168e6a806700441fd402d80ce14d4016859d006646cc3e285f1030646cc14e85b302fa3e5c098836b01fa05cc0954067806614d42f7802d0b2e091c2d1800500ce3584034813d147a1f4432284570dae01cc1f985a50d3a1db47d8407388b2254c06a40698a6a00cc0be818300d1019e019817d030614d40338069a66e1062033c071005a12842fa85970b3a13c42fb8033048e00140c981c3032a0704039806700d101ce076807880cf453427d8072806700b42ce8fc90a6a00cc03382d50b2e0014278827124961f44219845700e217bc2d181bd031202241f6923a811302241f940678ada3f22029c1bd031100ce016859d0b2e3f2429a80050baa1dac3f3862b0f7e17dc32685f50c0e15b42ea8011086606c4019818923a648ec25d87ad02ee032a019c1c703924bcc0a98151049e03d40578068805b00b429a8fc9067600cc24b845504f20b52019c5350bce17b40168fc90ed60cec21a800505f2130c17082c90c2e10b421980670066014c044c0a90f5a029408680f70112064c2384089802244640654053802214d42f6802d0bce1dac7e4843506760b24170842d00ce00cc21982f90bea130c0028189104a06c40a984ef12a6032a019c0110a6a0a847e485e705f217d426180330bda00140d883f30126014c277882500d2027c2c4823280d300441c182bd0115019e034827680671dac22b82e0805b14d42f385ed048e019c016863b085e4204215842d08aa00cc3e2808908de3ec4050876c81ab004406540a18a6a179c2f68067005a18ec2179081085610b422a80330f8a02242378fb103ea1d0a044c0110a6a179c2f68067005a10bc840842b085a1154019826b056a0a8405080f301121b2c086813707ce0352065c383057a01ca050c5350bce17b41238067005a1154002842b085a10bc8408033036200440be81cf03a2097c09082bc806700cc034c499071215c481784f901ce01a2033c6170c361f642b58033907e043a016c5350bda179c0028645214e019c25380ed0ada0a8415a84350112471c01982f9098e02840658485005a027c1e2843f020e3812016c5ed0542179c15a80cb020a179c15081b1094e16cc0c1817d1f2e074424d8121005a0c9c5ce8c5b199632e41fa8cc2820b025c0ca8e0a8197032c06ad02f06dd032e23680ed094e0ec4221811f0219028600885350c8a179c85380670ada0ad40028089238e00cc12385ff229a1f7a044c2af03261344272406780ce14d42b6864480cf14d42f38645011200cc17c84c7214e497c0be80668117004465940678022091c0028031039e20741df82bc806714d42f382b50542429c24b85f107820b5c019832302aa10dc82180310a76005403381d0811314d42f390a70c8a17b4002846f08f611d42fa854b05f20f0433182d7004a00cc0aa831b011209e415083f2811300443f5835b0436141441a4005802218643498005011214d4322829b0c9902260088089269a092a044c0051f4a16843db40578baa01c2002c00508ae115421586930c3212942d086892242))))) (q (q (q (ReplayFast.packedGroup 6 0x16da04dc005012e0bfc015882904f22334227815b257607743a48e730f0a147476488c911823bec1e9929d233e411c09385b90bfe231c816841d1caa0c7a04bc0970056046c0938f7b1412243a04bc0ed0f2a0ee404d809700561e3c0938a0904490bfe096801c85f70c6402342eb8ac60002173c033005608f40198b610222243a166cdfb0f3a0b12150c28d0001080e166825c80d339ac038836305d616940e182a1105a17a472d91351c9621ac23991390846051499884bd00d2396c89c8071037e06ec04d832505ce148c320863104050b9e0b7822105cd0bae0e1808e823b1484021401180220472174c0110f350b96008850e85af004433b42d580221412166c0110785084e0088212859700441d242c980220e0a022c01100890afe0088c46857b00444db42bb80222bb215cc0111ca10ad60088acc8563004487542af80224442154c011214104de0088136853700445774299802228a2143c01113ad09ee0088aea84f3004446142778022234a138c01111d1097600888e2849f0044447424b802223aa11ac01115ed08ce00888e48437004457e421980222ab2105c01112d907d60088af883df004451741db802226820e7c0111461071e0088968838b00444b741b3802225ca0d7c011143506660088a76831f004455441778022255a0b1c011155d04b6008869a825700444ed411f80222772087c01113b1042600889c4820b00444ef40fd80222bea07cc011160103de0088ab081eb115c47340e980460d740f385dd0bc20204364804081cf181410540cfa3660262059c01108d2129c09b810c813f0d5402340939f72011a042c4e70bc2142200cc0f907760062036c4ed0af1011e0498047021e027c4f4806d15760214059827f105232ec47b40b3821e03f402386cf04a5027e0368047021e024c55d828101fa4c5c1294093800a021607e80850126043c03680cf1579024e042810f13d623e4097897f00da2af47879237152501b6036809f01fa0214227897e80db027c042806d13d6027c04282af229a23e2036c10f013e03f4079808508162a4c15484d500da027c04980fd010a2c242b3800109962c5c24b82cc813f00140878047013e27a40368093008e2c1c050c9070141027e023810f010a2c7407e809302120f7c07388290ef6094a049c085012602cc04f800513d5027e07e80f7013d02ce02380850f0a2c7204fc785010a25fa049c4e5010a197423784f711f1011e04f80930f0a02cc023809f138e4d4405988d48127043c049822f01d2027c05980f512b2042401540f5821e03f40ee8a9d021d03a608780fd03ba024c023877b123502ce07e810f0166024c91b887c816703f402380e90126043c91b891a8127024c02389b9016603a69a8809e8167024c462404781fa024c059809f021e18640748a79008e0bea059c10f01fa0a1404f80b3052a1e12059c0b301fa043c4ac82851f2102ce07e92cd021d027e07e808501262a4c087870712fd024e2d98085013e02cc5848561012600442d9809f0d36021407a8abd01e6043c08281df146e091c0a882a904f6135412e865f0cd90416087809f010a03f40ad897e816700442d9809f0d3603f404280f5157a008c0b180b281eb027c04280f5016702cc4f540f5821e027c04280cfa1da25fa059c011013e16cc0768f690b3204ac3de83f701e9027e0878625013e033c059811f020a027c067810f016603f443189e10836120c90e4105813e033c48d8011013e043c06780b301fa18942278137020a047e7d389c6820b043c0598863253a27842ae85d8813f189408780fd01d2041490b80478b0a043c3c28fa7008e027a082c95901fa03de724810e81d30a0407586550b7632bc71287051ade3b1206ac2810e75033e15c807b1eba32ec103810f01fa16cc765812b013e0b9443e86f90209021600880f701d2043c067812d021e03f424680d5047a149415186cd04fa02144dc40f78cde1a6c06a802281d3004406a866f01fa047c0bb80f701d2125c139881d021905de0878287050629e208fc0fd023e05dc07b80e882ef091c06a84550046055631b8e76823f004408780fd01aa19bc220827d01ee03a425986c1083d03de9bb80fc81d3043c55b89ed12f1035607480d509fa246a06ac0e901fa043c08f92d3091a0a8c13e80d5019e26e48a688c481ab19bc06a80e9021e08f496980f70ca63d8407e882901962c5208fc10f01fa149411e866f0ca612347b084a914f2032c55b40f7802203f408785b303be1a6c0918105025e03dc4dc4105802204dc4538823118903a60748111021d03a608780e9045e19bc082894881d3043c36680fc81ab043c08f817701aa0a2415482be81ab05dc08f810f02aa19bc07e848d01aa027c059858d07a603a450740d581fa42b406a4177821e04b4087815b01f90556087811f01fa05540adccfb257505560878253019e04b69698948825703f43d1930f013d047e08780fd023e0a0c429411f821e047c07e89590a4a4aec53c87530e36208c16582411439047e08f89c712362a64087411f823e043c0888958823f2a84087c01101fa259c22792250e963cb40878ffb1505043e00880fd021e259c22792250e92147477d8adf023702fc23c410f8022043c4704115a43a16bc23f848323263ecc0088137082e106c1fc410f80222754087801101fa) (ReplayFast.packedGroup 6 0x14fc2c985b900e905865c9816121aa07942e18cf2803f007c5c98c01184a2fd42e18fa0803f1ffc5f98b8f17fe2f6400f85b90e1d05ce09e8e19006f054c3138037087e05cc2938f8a82e70f042e686071f6100de2528307006e3c7434a41698eda10347d941658b2a351a03ac1610b6a2ffc61a8cd500ea2eba0b0cc371a9234ec5d98515180104fe62580751845004601e82530fd2004209dc099083603bc1484137972a31241998c4e80d315043c74051803a01441cc84ed013201a40a28499072e0e642768365025a189c49e80e700f904d669a83331a7d03ee22a8e910f1d039e319866d227240742fe406980a20e648d9829c80a30264073933701f6402c034853500a103ee07386c709320e6c1b2801d013202bc03884f3025a1f440e187d481cf007499b8e5b071613cc398809909320a74194812d015e129431386d71d2214ec1c985cd0a4e3a1c3328fac802f005c00186b70d5a039c667837319f1039e0b58722813302643d68e6901321eb4438409989320434054809900620e641cd8e5b06ce013c024878f1c81026624c810d00e2028c95780e725e613b405484b726be02fc187807123660a7407d813502660dac0988099140103ee7ed812c81cf013c73440e3849a476a04cc05d00be05a2045c67f03ad02261ab804680cb0b0c15584030b7e0caa029c01923660004032933700a6011c045800d0132491428d85e301120df204cd1b3001a014c99b8001011e20ec15d91b3001a0004029808b00324cdc04783c7203a00347be812d130a02640978c6709c60354177408f80e215b424c8fbf10ce04b40d3901d09c5022e0298047266e46cc000806501ca022c19881ab06f9014e029933701c601f2029d33723660004032801900a6026404780e38a7204fa047c00101c601c405385170356023c1be8179076a04ec0de82de80a74cdc8d980710002014c40b8063037a03ea029d3372366014c0c2817d01f5014e8d9800100e214e4029806281a30eb41ca833304d902d6137833706660e8a059c1330b7e0b6a042c3e9008d01e633f812c80c7039c18685c305d901660cf808504a1008602c85e10002176c03180190b660fb41f78e43008e026c0688021033e07a41b480790036072a010c021016609440b983608167195c869408f86fa05cc1d7406380b2178400080e300c6011c032833300320fb428d8e4306f901960cf81ab03d1018e1f7801880b301f400c80511f2e19940574051a66e023c14e885700e100be028802f00ca127c10f8059025a129430c81ed0e7e0f3472580b7068a192a02cc13f005e087c02c805100c602cc7ab853307de392c72d878d0c9502ce017821f00b2125c1ad804b0b21016601783ff10860162032c051115a00ba028c02f0962148c24f861d043e134c028804b016a087403280bb037606fc368405180a211dc05940b5893e02c4025834306b64cc4362825e812b025400c402f805e04dc24e813f032500be05580b510d600bc05584b10a4601940dd861d0da100be0178137815602d60df84b080cf090c096402f80ce02ac2588065005e1e3c1188e4b1cd6407430e91c8805f00bc18b823080cf11040558019016a049c1ad8067096239ac21280ab003202d416e84bf1c96051472d8a510bf61182033c3ef07da04dc0dd802d0bc2178c0b784bf08b2019a09bc0710bc2177c2be4127a0f6006208dc291003102ae0558018822b05b412a408586660d82039c0730109039e2dc85b504a10346180832d06660bb204dc1e106920ccc1d0407f841e06441c2823905fa04ec106407d86aa1424023403387de011a015c32d06f60b7a00cc07d00fe0064445802b0066026c41480050229026e03e807f119a039c00c888b0236034404d411b806600ac95d80e700fa006403f888b223a0a540cd8160822b044446840e780fa006403f888b005600cc4608f0b1c4a1d1c95d88cc80ff00cc08a828501ce00ac11b801900fa01fc09b80050e0e00f465e801d04e606d422e84df0c7e47b42da8080822b00ac01980190e0e2262073c03325a60064173889c809b013402340d18066006409b878503ba073204dc07d00660a1414488d080fb01f400c8136812f18cc00e407d805600cc11e8023036a091c31b80e702ca049a019c0970032093c138803309ba09da019c0d10466026c125803304e2025c24c807d0eae158c1728001088a111c15b828d024d01f600c81370032093c0758655013603441098233049609c4246802b089e03148368b610e8e1d2471287051d92044c03e8efd100a08fc10081cd04ae157c85e40d185ca00cc30c80d11f4e09da068c019049e03ac04d803304e2123404b802b20da1d1c712928b0596045204dc033269a0b9204bc03304ba025c1e3827104060f2c1de8232812f00cc12e8005049615841388019005604dc2278a09100a049c13b80bf08b5006604b820705ca025c04d80d10032081c07684a711b609fc08d81270ea240943b684d905260a3c34086830c6e18fc2c5912105a644e4168854d007a16d4000411b892218141024019813612bc05d82b3269e025c015823703d6081c968861f00321fe40934019895e02ec15984a7092e11541d5829f003103460158707012d026e015809725a61c1c487409781da025c13c88cd091a026c46880d126ee27b41518127118209f405f8407033a)) (q (ReplayFast.packedGroup 6 0x6544ad80a1083a04842c040458b66158c150403b803e245c0138295016e25142468a0912be00ec16387130e321d3c7648f1908ca19a42ff8e7480771004252861d0b66077c49582b7048e3ecc77b8e4f019a02f46ff813d0f1e048403786fa804f16cc17f4005803e031c04c8027007a0014164803b122e032c4e9403b804e00f400280c7051204444b24027818e02dc1608027136a2d844a24027818e077c013824702c5009e0228619094a077c0ee80c701321154200827d0882055401380a9081e1e3c1ed83d30076013c50f404583be0774063809904fa0b24022861d048e05440aa84410452028c2bd4099816e02644da8a7b01b2251204cc27d0132091c0b481df007a00b4320863f005e02c472d807d01fa029c0d585db016a03440ea815d02be045c0c640b18132091c0b481df007a0764017802d0c7e190405480b104c205b40ff826904b606f425840b1800a396c1e387fb01620f2c1ea80f7056a272a058d10b1589026630e827d013202c40a89331045102c6160827d0882051c051814b00ba02a4207935f042a280472d8378813309f426482c1028202c40a3811d029e05a40ef816b02f600f40f185e3013105a6510892b01b2267a058c61d04fa393c160814100a6051c0a8811d238208a40a780b10af50556160814702aa058e4958111133d0556160814100a609f430e8e4f0f1e04740ca814e82230b045b040fd8066027a064c033007902de00f80c70222031c07e92cd050a032411786cd1bf60b144b2845d0e32001478c803d016e39d20a4c005007903f6117801f018e03f4223901302231c1c48b40fd818e257c96689cc81ef05e417d8190818f03dc5118163018e03f408881df02474d3401e41119446058c4b08241003e273c06292f5003a2b3c22a8155029103f60b18961003e273c0888ad6818f058c53e80c725a62b5a063c16314fa258400280c681ef058c07b8a7d01fa031c4b040fd81ee29f400f89cf02c6001456b91bb1da21e8438d92db12c103de123896101ee013c024801f139e03140b1811125ea08f456b8123036a2b3c349803d015205240db878f03ba0f4401d8ac881ef258400f89cf02c6014c1238111047a2b5c0a38149028204740a882b7029e065418b40c7807a1c1c07b8ec3050a08dc0638cbd059a0b1422e85ff0e2a11548f690891e5a158447d8173158103de383801f139d037603d80aa8143100407d409d81aa0bec023407581ae173201ec01f007a0284246825320da1d2428e80751df603f203ac03d091a094c836874b1e5a113c03a8ffb105101d603a803d01421234129906d0e963cb43a38e25018a113c17f82b702d203dc075929d022602742ae807b007202fc02980dd0b020b5c09e812082d30adc24b84010c3212947d3862301e60b3c24a84ce803305a400c416582ca0062019c0330031013e02780188097012c00c41bb87da00620d5c3e70031029e0538018815302a400c404980920062046c08d0031021e04380188147028c00c401f803e00620d2c47703d904760d2811c801705ac00541a99e0606ca021c1a5008501be24c806e80b7187402d41a7891620620cfc327061d066e193830a808f0d64023419186a2011a0c2c353008d05e61f1804682e70c0c023416987d6011a0b2c3e5008d05861a08046827f0cfc023413b8a6e011a027c04f008d04d62948046825f0c1402341258a5e011a08fc34f008d040e1a580468097012c02340ed88a6011a073c31d008d035e18d804681ab115c02340b18c4207ca050c253007a392403ac03d04a601d44148707023d01d600c8075007a047c12992bb0e92147417f8625047a1b3c77d827d13ee125c771845f0df627c40a282471d1a104c2314075807a0bfc00189f101421e1408f89f1008e02c42268253091a0bdc2ae80d5135601d4120812481ab091c11e8e4308c5000e00180188163113491287491d92006417f83d5079e27c44f985d91e26157427582f70cce3cf405840b78bfe0b32045c08b179d01ae23f848100d6099a058c77f242d02be29c8046814b040c0004099837602460578018811f0d54023808f012204d45d64091865e0cd45d5408f86aa011c69f8baf066234da045cdd30666371203bcddd17aa0ccc6e6406186fa01841b0406384a201841d7405780ae074202cc1950fee0c82028c27d05922024022401f825e024405880ab01da04bc0868497014a2052009c5d10f6d00465e883311b8d000e24c8003003e022c038801d00a20fb41f5804707c20f1c04c81a91cb63efc34e87311cd6051425e841d025a40749988e190c320c942218641016e01dc0b78013011e018c06b80d500b2004413a84fe811f000c00f8e5b00a20fb400e83eb011e116206bc0d71445035613f828b03b502de0de81b90485022e239924e80eb094c01f8063807a094c4d581ef01aa289200fce69000701441f68003003a0fac99b91b3011d00460318000800704f4028813b014e00741f680ff0e62000c0d8812d094a0e443f2808a8007014409d80a7003a0fb41f58099035211640968071032a12e409e804706e2189c0b48173002a1e3c05b8e410d3a3ecc073800303721fc2001c6270cde059c0c486371e3a394c1e0869109ea09f400181650022007c6ed8dcb06662f4a00fc5bd19e204fc5e84003803e000c35b86b31c661a843ac86f102c2) (ReplayFast.packedGroup 6 0x1cc03840178292004c0298009005a021c07e803b002e01cc0238071037200840b3852302dd00ee00980530012021c014802d02be0092014c013014e01f2012c01300a6002407e80910186008404d824502d60452009c0a30152004c9af861d004a00a4038803b0e1209a40e081bd0176065426080e30da100de141828104460442014c003002602a40518025005a02dc8618118804b00b49af8025007600c40e881510961009630e80b700e207040de8229062e08848cc80cd01a201547b14013805a004c0c185228027028c00980b7004a000c86180138152028c014935f0152004c03880bb002e002402c80368053039409d80b100c6018401480d50286123c04b876080c3000c197806109e6085a058c003016e430c0a681d0802f007c0904013819602c407b8013002d03960018501218603920a0c68300b500f6252805a802b005401e413f8b661332035c5b321e1019e2d98066800b01ac00240fd81fa00f2009c01300790146126805080b3093402c803c8043008401e407380e600f201ac035000902b60568004805b00b401e40e981d200f2036c5b300d904ee3ed803c826b0c44002413186da0012080c5b3020104b61678004824f16cc483412383e20012090c24d0591047612682bc822f16cc15d4111849a06a2084c5b31bf9040e25a800481f716cc72b40f78bca00f207ac5b322e503ce2d991cc81db16cc37d40e78b66153206bc5b31f81034e32e800481971a4c01e40c78bc600f2061c5e1007902fe2ed803c816f174c01e40b18b4200f2046c5350079021e28f803c810b16cc2d8408384d600f203cc52b007901a6079800480b716cc0964057810207342de82d8809b34f45da83331a95011e06b839e806f0e741cf82970d920dd2019c0830262171c0994025908a39a200cd3370011005e2f6803c802b1774016400f871a125c0cd40078196001c2e385bf05d900260048e5b191a003c00490c309e60bd47cb82171cb61cc400a80bf0032005c08d804d06b5005e70182d5002e02da00cd0ab1f8207440e9815302a214ec0fd81a31cad00560078009218613cc7cb80bf042e396c00c8025002a021c0198029809e0242012c153002e015c70182d480330d6c0268126802f039c02680b0801f01c40048f97017e03b472d8071001e13cc0048f97017e085c048813f0066065c0ca8193002a034c0a981f70eba00dc0968e130031003e0048f9709e6085c72d804d00d100260048e5b001e0124093400f8012003c27982f51cb603fc02480f71cb6012470c8411082613cc398838f070e029c21d804900e2005c24285570052131c336802500f21bf2014c5cd025a006200bc4390eba12140c0817d0aae2032007c009011a396c004804903760242004c4f3001e067c3c78017001206c401440198dfa1dcc74c401789e6003c0cf878f071e1502007c01902e64cc404283711cb6003c0d883290186016c21684a5086e128c0968047169a2da45a18181117a005a02dc4f305ea05cc998853b010a003c1c587310726007402d80c6818705cc72d84f30e62061c081816104d21f4417082b10885003e27981732662396c398870108e60d9400781610fa2040c221400f815e003a042c173203a13cc17a8e5b053a021409d80710bde00ec38080c30d8e155423987d10bfa03d431b81bd069a0622061c0c307360d941e040f7811a0242076c08d04390366156800481af098c199837481a3067400240cb800e09842de831e818f04b406a867c801b46cc00640c3898e12f4061860b08260e62061c399018e131c06184c50cd9031e06184c5097a03d44068183001f01c401d81c3012100261cc8009001e0d9c3438e388187396c1cc40c181ae04d404440bd8f0a001205dc193000902de0438014816b09642f3803c8163011c04f80ed1f2d025e21e819080eb485c002403b895617a401e4005818e00146f887490a3a3bec01d406f85f605940c2400580de007c4e68005018e2d8401d4005800a08fc01d406f800a059c0d0405b80ea04b2002c01f007602dc05e8451018e02c430e8247000a00e4037805b0c0e1b7c0bf91c1044e09f406180db258a1b3c084406f816e02c4123861d205e030420680bb2231016e05b80050162061c02d4005816e02c4123861d00a604f40658005205e10040ac809706ce02d402d8e990a6a04b415785cd00dd02d630384130a05025e05b80530196001401d902f08aa100409e80c7017a114410b8f15244a1d2476485ff012e199c37a80d10aba194470f8070800b02dc063803b017a11442438f370ea61c6c24b8499016a4cf400282a2819702dc05882470c3a032c0a882a6819702c420680b7048e187400a80c102ae1b7c7d982b8816b02dc06380bd031e1e0c10c40b1818e02d4058803a817b031c05a803b013202c60588198816f031c01d80b1035d02d6063803b089e48943a58f2d1ff600ea058c6cf000a056a04cc0af048e05440278188808b12447c1403b8076007c48b403b8076259432981770512031c05b89451d5a107c4af86cd0bfe08ec15c892a807705dc05b8945024605dc01d80c68053021c014403b8b6602dc4a2801f122e187401d827d000a0a244b284a51412257c2008455092e02fc0228083039a03fc04c81010162160404380fa81631004252867f0f760e4c89c4099817e187400080710ac2))) (q (q (ReplayFast.packedGroup 6 0x1de411681a705e213b400a8023087e048c15f4015800a03dc3a58f2d0e8e1cbc227835f000642cc03d8014804700e400680d50112142c057802302ea073a00bc01701da000200bc017017a009200bc0310009004678c80f6801b19bc013400b811229640088a5a800b001401080bd004d001600580050caa0084006801f00e6113c95d923725361d4c040855d0e3603a401b8151048e0264038803b2572065413e8316801b002c00f80288017002c002818b0105002e0758005050232f2002c005005a03ec00f807916c2018a002c02d000a114400f8079018a018c246906d0e963cb4005803901b5002e002800b0006128c031848d20da1d2428e8017004202e400484970082115489c804901fe010c725803500e1002e031848d20da1d2c79687490a3a001401d861d001a00e401f804b010a01a401080b90802125c09680910016056409e803d02620282006c01f08a20c4c03c4005803e01e40628063091a113c836874b1e5a001401c804f01c208fc042400580c6123483687490a3a187406a800d0096001401280170c9a02e405781a0800b01a42528075000a16a404e80b90ab2049409a404b80c6123400f807920da1d1c71280c501d6044c03d8090801b018c06a848d20da1d24764851d02ca003400280cb00120126031848d20da1d24764851d1dfa02e42ff9088800b129403480d301b200142c580b8801b018c00f8079004a021c0068fe1013202b2020c01f00f2018c246906d0e8e3894062810301d603740894019802200743188041003244e2020c01d0042010431f8011004a00bc12380bd054a04f472980568083005c010801d002208b431f80cf0082009405380a9009213b406380bb04fa01fc16286050e2601f476480b7017901260008245012e026c03e86050471010600e863f008a004409c807d012e01040004045878e0294020c0070a9201b200bc01f002208b400b804100c601e4022807d0c0a282c016404596c20aa2020c017003e0044116849300820114024810f03ea1a9c1054049a2720d6c02580530011011600e8025003e0114095822d00921b0c0e29039018a112c02680de80933b241d380e7017901160288e628083025c00f822d008a132c0204045802e012402281f48093025c00e803d0022100424b9139025e03fc06b8000808b007c00e8025007a08b402480510926025c087820b089e017200bc01f003a009401e822d002e015404b849300b20114024810f03ea082c226805d9cda2014026c03900a602f2024c497009101163c18041825648840e24017802e125c0208063009a01f2020c01d0c8218c400b846b092e0104001801f1c3200bc12390330456060c055404180b2010200bc01f0022011402a809700ba07d489c80170001017602c8097089a20140814055845a018c03c848d1d6211343a5926b00590116302804500c6013601d8e62808b112404b82f3008a19540814049812e03fc0798000808f03fc08380d6802318ec31680110c6e18e427480bb008e13a405f82f925de125c06b80f101fe069405080aa808f03d45b44011880a4da427886370c7218b431d80b11c961e7c2b68047011e022c04f805500c20042023c071016a011c1d983b70c2a022409b9331009a01dc204821101fa017412440478aaa000c0608519008d010e07180bf05f100c600680090a0d002e0078091184203946a28049179e00c4686805f00861adc35986a11c7a002c86d8cef03923762045c08b013d0126007809100e2070c080400f826600e400f80a9005e013c024853b021a121c0078497018632e408482f300f21e1c016410984161e1c08740c383ea018c179836a812713ac06180bb0125004e0a08012807b00f4009405780ae004a019c0330025040626d801280d704fc00940038026000c0354007800e004a033c067002502960528012800b000c002406580ca004a059c0b30025009e013801280db004c001806c81fb07f400940fb80060ba205cc003017103de58f801281eb192400940f38026000c08040ed8026000c08b40e98df2004a073d2e30025038e00980030211035e009800301f503460019190819f000c7cb40cd800603d400940cba52a004a064c013000603ca063c013000603b2061c0e7002502fe00180d7002502ee009800321a102de82380128163000c70940a383be004a04dc5c30025025e2b08012811b000c73f8012810f000c14d408580060a62041c0031305020600189ba80fb000c094407980060a1a039c00313dd018e001827a80c31714009405b8b7e004a02cc3d7002501562e3801280a30f640094047810a004a01dc3db002500de00189a4805b000c0e3402980062472012c05b0025008e2e780128043000c009812705d5004e00980cf005e023401181e7010200241ae80e90d9200040208427017e14fc16c40178006099200ac0db00720242009c037002602340a24013802600540488053001200a200ac037029200b400a801300a6007c00b80bf0012032406180c7014e01c40cb83c1004a0c5401086372496011c0bd8050804b00b40618071014e031c0124037829200b400a801300a6007c03c808300e2002427880fd005244e404880bf004200960dc8024804301fc0238605006e047410d40158026014c05d8071001200b400a80c300f9005e04380170026014c00480bb01fa) (ReplayFast.packedGroup 3 0x2ec0108009001e02a4053810b0e62011a007c005012e000400680bb00ad0036002809709da0002005c005012e003401384a50016003c00081c5207207d424b80f2801f001400586550926025c33580110f21003607f80ef004e186428681a50235002e010800b001a02f407c400b802e46cc05e8005002e01a4006800b020e005407b84a30e9214740078ec101e6086a007c005001a007c082848b03661e1c01c8015002e03540b2809300dd002e002801700a200340818025092e003c068821b0f0603540058023815e00ba00ac005001a08d400f8105002e1574028848b00d203dc0d987490e9a1e1c35380c50e5a)) (q (ReplayFast.packedGroup 2 0x1e005800d0032000c003803300260114207400d800a0084004800304120d841bd81ac8007001400a800f012e000400680c9002e02ac04a80030045005e08f818700d50056002800f012e0004006808d0a9e152c05d80c9014e009c00e87310c3218f4008c4a523f607440c09322801f001404b8001001a) (q (ReplayFast.packedGroup 1 0x8400680a3000e138406680650176152c2a780090166019c012862f0c7a0adc0088ba7001e016c015400f863e05c419e81f903fe017c00d82e31cbd) (ReplayFast.packedGroup 0 0xb000a000c04b80010192)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30649 : (runProg 6 (evenMask 217) (s30649,get4 s30649 0) p30649).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1857 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1963 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h30 h62 h64 h70 h74 h76 h78 h82 h87 h88 h90 h112 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u10 := (R u74 Z459 74)
  have u14 := (R u78 Z671 78)
  have u18 := (R u82 Z883 82)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s30649 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4292,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u26 Z1311 26),Z5315,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6979 u70 70) u88 88),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u62 Z2952 62)⟩,⟨⟨(R (R Z321 u8 8) u23 23),(R (R Z4744 u8 8) u76 76),(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨Z1575,Z5662,Z1575,Z1575⟩,⟨(R u109 Z2326 109),(R Z7345 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3241⟩,⟨⟨(R u78 Z700 78),(R Z4882 u8 8),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1756,(R Z5782 u112 112),Z1756,Z1756⟩,⟨(R u113 Z2613 113),(R Z7588 u30 30),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3574⟩,⟨⟨(R u82 Z1019 82),(R Z5030 u76 76),(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨Z1963,(R (R Z6597 u30 30) u64 64),Z1963,Z1963⟩,⟨(R Z2785 u126 126),(R Z7765 u64 64),(R Z2785 u126 126),(R Z2785 u126 126)⟩,Z3855⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4484,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1407,Z5367,Z1407,Z1407⟩,⟨(R u43 Z2221 43),(R (R Z7026 u64 64) u70 70),(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u107 Z3041 107)⟩,⟨⟨Z348,(R Z4787 u8 8),Z348,Z348⟩,⟨Z1605,(R Z5698 u112 112),Z1605,Z1605⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7367 u16 16) u30 30),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3322⟩,⟨⟨Z758,(R (R Z4932 u76 76) u112 112),Z758,Z758⟩,⟨(R u107 Z1828 107),Z5819,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2660,(R (R Z7651 u64 64) u88 88),Z2660,Z2660⟩,Z3635⟩,⟨⟨(R Z1093 u81 81),Z5198,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1996,Z6796,Z1996,Z1996⟩,⟨(R u87 Z2822 87),(R Z7785 u30 30),(R u87 Z2822 87),(R u87 Z2822 87)⟩,Z3886⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4564,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1430,Z5404,Z1430,Z1430⟩,⟨(R u107 Z2240 107),(R Z7143 u30 30),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u124 Z3097 124)⟩,⟨⟨(R (R (R u74 (R Z509 u66 66) 74) u76 76) u90 90),(R Z4838 u8 8),(R (R (R u74 (R Z509 u66 66) 74) u76 76) u90 90),(R (R (R u74 (R Z509 u66 66) 74) u76 76) u90 90)⟩,⟨Z1630,(R Z5727 u112 112),Z1630,Z1630⟩,⟨(R u113 Z2508 113),(R Z7389 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3432⟩,⟨⟨(R (R u82 (R Z931 u81 81) 82) u90 90),(R Z4960 u76 76),(R (R u82 (R Z931 u81 81) 82) u90 90),(R (R u82 (R Z931 u81 81) 82) u90 90)⟩,⟨Z1867,(R Z5996 u30 30),Z1867,Z1867⟩,⟨(R u49 Z2686 49),(R Z7674 u88 88),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3735⟩,⟨⟨(R u87 Z1189 87),Z5254,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2046,(R Z6849 u30 30),Z2046,Z2046⟩,⟨Z2852,(R Z7816 u64 64),Z2852,Z2852⟩,(R Z4036 u8 8)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4656 u112 112),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1501,Z5469,Z1501,Z1501⟩,⟨(R u45 Z2309 45),(R Z7322 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u109 Z3151 109)⟩,⟨⟨(R Z590 u16 16),(R Z4859 u8 8),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1675 u88 88),(R Z5756 u112 112),(R Z1675 u88 88),(R Z1675 u88 88)⟩,⟨(R u113 Z2549 113),(R Z7532 u30 30),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3519⟩,⟨⟨(R u87 Z981 87),(R (R Z5007 u76 76) u112 112),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u45 Z1904 45),(R Z6466 u88 88),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u62 Z2748 62),(R Z7701 u30 30),(R u62 Z2748 62),(R u62 Z2748 62)⟩,Z3794⟩,⟨⟨(R (R Z1222 u8 8) u23 23),Z5277,(R (R Z1222 u8 8) u23 23),(R (R Z1222 u8 8) u23 23)⟩,⟨Z2079,(R (R Z6921 u16 16) u70 70),Z2079,Z2079⟩,⟨Z2880,(R Z7848 u64 64),Z2880,Z2880⟩,Z4196⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4329,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1362,Z5319,Z1362,Z1362⟩,⟨Z2155,(R (R Z6991 u64 64) u70 70),Z2155,Z2155⟩,(R u124 Z2986 124)⟩,⟨⟨Z330,(R (R Z4750 u8 8) u76 76),Z330,Z330⟩,⟨Z1582,(R Z5667 u112 112),Z1582,Z1582⟩,⟨(R u45 Z2330 45),(R Z7354 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3258⟩,⟨⟨(R u78 Z713 78),(R Z4890 u8 8),(R u78 Z713 78),(R u78 Z713 78)⟩,⟨Z1778,Z5795,Z1778,Z1778⟩,⟨Z2626,(R (R Z7604 u30 30) u64 64),Z2626,Z2626⟩,Z3595⟩,⟨⟨(R Z1040 u88 88),(R Z5036 u76 76),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1972,(R Z6688 u64 64),Z1972,Z1972⟩,⟨Z2790,(R Z7771 u30 30),Z2790,Z2790⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4500,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1411,Z5374,Z1411,Z1411⟩,⟨(R u43 Z2225 43),(R Z7032 u70 70),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u124 Z3079 124)⟩,⟨⟨Z397,(R Z4791 u8 8),Z397,Z397⟩,⟨(R u87 Z1609 87),Z5709,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R Z2456 u64 64),(R Z7371 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3351⟩,⟨⟨Z774,(R Z4940 u76 76),Z774,Z774⟩,⟨Z1840,(R Z5828 u112 112),Z1840,Z1840⟩,⟨Z2664,(R (R Z7655 u30 30) u88 88),Z2664,Z2664⟩,Z3660⟩,⟨⟨Z1105,(R Z5203 u112 112),Z1105,Z1105⟩,⟨Z2017,(R (R Z6820 u30 30) u88 88),Z2017,Z2017⟩,⟨Z2830,(R Z7789 u30 30),Z2830,Z2830⟩,Z3930⟩⟩,⟨⟨⟨Z173,Z4588,Z173,Z173⟩,⟨(R u124 Z1457 124),Z5444,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u43 Z2244 43),(R Z7157 u64 64),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u124 Z3101 124)⟩,⟨⟨(R u43 Z531 43),(R Z4842 u8 8),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5733 u112 112),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2513 113),(R (R Z7394 u16 16) u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3439⟩,⟨⟨(R Z957 u23 23),(R Z4993 u76 76),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1876,(R Z6076 u70 70),Z1876,Z1876⟩,⟨(R u113 Z2708 113),(R Z7679 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3759⟩,⟨⟨(R u87 Z1193 87),Z5260,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2050,(R Z6853 u30 30),Z2050,Z2050⟩,⟨(R Z2861 u64 64),(R Z7826 u64 64),(R Z2861 u64 64),(R Z2861 u64 64)⟩,(R Z4064 u76 76)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4680,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1514,(R Z5483 u112 112),Z1514,Z1514⟩,⟨(R u109 Z2313 109),(R (R Z7331 u16 16) u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R (R u62 (R Z3181 u30 30) 62) u64 64)⟩,⟨⟨(R u45 Z633 45),(R (R Z4863 u8 8) u112 112),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5762,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2553 113),(R (R Z7538 u30 30) u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3528⟩,⟨⟨Z994,(R Z5013 u76 76),Z994,Z994⟩,⟨(R u109 Z1930 109),(R (R Z6492 u64 64) u88 88),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2757,(R Z7711 u64 64),Z2757,Z2757⟩,Z3810⟩,⟨⟨(R Z1227 u8 8),Z5281,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2087,(R (R Z6927 u16 16) u70 70),Z2087,Z2087⟩,(R Z2889 u88 88),Z4220⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4340,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1371,Z5323,Z1371,Z1371⟩,⟨(R u74 Z2196 74),(R (R Z7002 u30 30) u70 70),(R u74 Z2196 74),(R u74 Z2196 74)⟩,(R u43 Z3016 43)⟩,⟨⟨(R u87 Z334 87),(R Z4775 u8 8),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1591,Z5673,Z1591,Z1591⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z7358 u16 16),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3263⟩,⟨⟨Z738,(R Z4900 u8 8),Z738,Z738⟩,⟨(R Z1782 u66 66),Z5801,(R Z1782 u66 66),(R Z1782 u66 66)⟩,⟨Z2647,(R Z7629 u64 64),Z2647,Z2647⟩,Z3614⟩,⟨⟨(R Z1065 u23 23),(R Z5043 u76 76),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1983,(R (R Z6730 u64 64) u70 70),Z1983,Z1983⟩,⟨Z2804,(R Z7777 u30 30),Z2804,Z2804⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4524,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u26 Z1415 26),Z5381,(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u107 Z2229 107),(R Z7098 u30 30),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u124 Z3085 124)⟩,⟨⟨(R (R Z403 u70 70) u88 88),(R Z4795 u8 8),(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨(R u87 Z1613 87),Z5713,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7375 u16 16),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3359⟩,⟨⟨(R u78 Z806 78),(R Z4946 u76 76),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1850,(R Z5853 u112 112),Z1850,Z1850⟩,⟨(R u124 Z2669 124),(R (R (R Z7659 u30 30) u64 64) u88 88),(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z3684⟩,⟨⟨(R u82 Z1128 82),Z5216,(R u82 Z1128 82),(R u82 Z1128 82)⟩,⟨Z2023,(R Z6825 u88 88),Z2023,Z2023⟩,⟨Z2834,(R (R Z7793 u30 30) u64 64),Z2834,Z2834⟩,(R Z3992 u8 8)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u76 76),(R Z4604 u112 112),(R (R Z188 u66 66) u76 76),(R (R Z188 u66 66) u76 76)⟩,⟨Z1480,Z5454,Z1480,Z1480⟩,⟨(R u43 Z2251 43),(R Z7169 u64 64),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3105⟩,⟨⟨(R u107 Z557 107),(R Z4848 u8 8),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1658,Z5739,Z1658,Z1658⟩,⟨(R u113 (R Z2521 u81 81) 113),(R Z7502 u88 88),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,Z3467⟩,⟨⟨(R u87 Z967 87),(R (R Z4997 u76 76) u112 112),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1884,(R Z6244 u16 16),Z1884,Z1884⟩,⟨(R u113 Z2718 113),(R (R Z7684 u64 64) u88 88),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3763⟩,⟨⟨(R (R u87 Z1197 87) u88 88),Z5264,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2055,Z6874,Z2055,Z2055⟩,⟨Z2867,Z7834,Z2867,Z2867⟩,(R Z4088 u76 76)⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u14 14),Z4720,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1518,Z5498,Z1518,Z1518⟩,⟨(R u109 Z2317 109),(R (R Z7335 u16 16) u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3226⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4869 u8 8),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1731,Z5768,Z1731,Z1731⟩,⟨(R u113 (R u82 Z2557 82) 113),Z7557,(R u113 (R u82 Z2557 82) 113),(R u113 (R u82 Z2557 82) 113)⟩,Z3550⟩,⟨⟨Z998,(R Z5017 u76 76),Z998,Z998⟩,⟨Z1943,(R Z6578 u30 30),Z1943,Z1943⟩,⟨Z2772,(R Z7734 u30 30),Z2772,Z2772⟩,Z3823⟩,⟨⟨Z1293,Z5288,Z1293,Z1293⟩,⟨(R Z2096 u112 112),(R (R Z6950 u30 30) u70 70),(R Z2096 u112 112),(R Z2096 u112 112)⟩,(R u49 Z2895 49),(R Z4236 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4356,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1391,(R Z5358 u112 112),Z1391,Z1391⟩,⟨(R u43 Z2213 43),(R (R Z7006 u30 30) u70 70),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u124 (R u107 Z3031 107) 124)⟩,⟨⟨(R u87 Z342 87),(R (R Z4779 u8 8) u112 112),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1601,Z5683,Z1601,Z1601⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (R Z7363 u16 16) u30 30),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,(R u124 Z3308 124)⟩,⟨⟨(R Z749 u16 16),(R Z4927 u76 76),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u107 Z1815 107),(R Z5807 u112 112),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R Z2652 u60 60),(R (R Z7642 u64 64) u88 88),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3618⟩,⟨⟨Z1076,(R Z5053 u76 76),Z1076,Z1076⟩,⟨(R Z1992 u70 70),(R Z6773 u16 16),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2818,(R (R Z7781 u30 30) u64 64),Z2818,Z2818⟩,Z3882⟩⟩,⟨⟨⟨Z141,Z4540,Z141,Z141⟩,⟨Z1421,Z5391,Z1421,Z1421⟩,⟨(R u107 Z2236 107),(R (R Z7117 u64 64) u88 88),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u124 Z3093 124)⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z4807 u8 8),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1617,(R Z5720 u112 112),Z1617,Z1617⟩,⟨(R u49 Z2497 49),(R (R Z7382 u16 16) u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3378⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4954 u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1858,(R Z5968 u16 16),Z1858,Z1858⟩,⟨(R u124 Z2674 124),(R Z7669 u88 88),(R u124 Z2674 124),(R u124 Z2674 124)⟩,Z3713⟩,⟨⟨(R u87 Z1185 87),Z5249,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2038,Z6840,Z2038,Z2038⟩,⟨Z2844,(R Z7807 u64 64),Z2844,Z2844⟩,(R Z4016 u8 8)⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u76 76),(R Z4632 u112 112),(R (R Z193 u66 66) u76 76),(R (R Z193 u66 66) u76 76)⟩,⟨Z1494,Z5465,Z1494,Z1494⟩,⟨(R u45 Z2299 45),(R Z7316 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u109 Z3143 109)⟩,⟨⟨(R (R Z586 u10 10) u16 16),(R Z4853 u8 8),(R (R Z586 u10 10) u16 16),(R (R Z586 u10 10) u16 16)⟩,⟨Z1667,Z5749,Z1667,Z1667⟩,⟨(R u49 Z2525 49),(R Z7522 u30 30),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3503⟩,⟨⟨Z971,(R Z5003 u76 76),Z971,Z971⟩,⟨Z1888,(R Z6280 u16 16),Z1888,Z1888⟩,⟨(R u113 Z2726 113),Z7689,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3771⟩,⟨⟨Z1212,Z5271,Z1212,Z1212⟩,⟨Z2063,(R Z6896 u70 70),Z2063,Z2063⟩,⟨Z2872,(R Z7841 u64 64),Z2872,Z2872⟩,(R (R Z4104 u76 76) u112 112)⟩⟩,⟨⟨⟨(R (R Z273 u8 8) u14 14),(R (R Z4740 u8 8) u76 76),(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨(R u78 Z1559 78),Z5654,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u109 Z2322 109),(R (R Z7341 u16 16) u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u109 Z660 109),(R Z4875 u8 8),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1748,(R Z5774 u112 112),Z1748,Z1748⟩,⟨(R u49 Z2579 49),(R Z7565 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3566⟩,⟨⟨Z1008,(R Z5023 u76 76),Z1008,Z1008⟩,⟨Z1955,(R Z6585 u30 30),Z1955,Z1955⟩,⟨(R Z2781 u126 126),(R (R Z7740 u30 30) u64 64),(R Z2781 u126 126),(R Z2781 u126 126)⟩,Z3829⟩,⟨⟨(R (R Z1302 u81 81) u90 90),Z5302,(R (R Z1302 u81 81) u90 90),(R (R Z1302 u81 81) u90 90)⟩,⟨(R Z2101 u112 112),(R (R Z6962 u30 30) u70 70),(R Z2101 u112 112),(R Z2101 u112 112)⟩,(R u113 Z2934 113),Z4272⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4296 u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R u26 (R (R Z1328 u10 10) u18 18) 26) u30 30),Z5316,(R (R u26 (R (R Z1328 u10 10) u18 18) 26) u30 30),(R (R u26 (R (R Z1328 u10 10) u18 18) 26) u30 30)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R (R Z6981 u64 64) u70 70) u88 88),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u62 Z2963 62)⟩,⟨⟨(R (R Z323 u8 8) u23 23),(R (R Z4745 u8 8) u76 76),(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨Z1576,Z5663,Z1576,Z1576⟩,⟨(R u109 Z2327 109),(R Z7349 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3246⟩,⟨⟨(R u78 (R u74 Z703 74) 78),(R Z4883 u8 8),(R u78 (R u74 Z703 74) 78),(R u78 (R u74 Z703 74) 78)⟩,⟨Z1768,Z5789,Z1768,Z1768⟩,⟨(R u113 Z2614 113),(R Z7596 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3575⟩,⟨⟨(R u82 Z1029 82),(R (R Z5031 u76 76) u112 112),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z1964,(R (R Z6598 u30 30) u64 64),Z1964,Z1964⟩,⟨(R Z2786 u126 126),(R Z7767 u64 64),(R Z2786 u126 126),(R Z2786 u126 126)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4488,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1408,(R Z5368 u112 112),Z1408,Z1408⟩,⟨(R u43 Z2222 43),(R Z7027 u70 70),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u107 Z3042 107)⟩,⟨⟨Z384,(R Z4788 u8 8),Z384,Z384⟩,⟨(R u87 Z1606 87),(R Z5701 u112 112),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7368 u16 16) u30 30),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3325⟩,⟨⟨Z767,(R Z4933 u76 76),Z767,Z767⟩,⟨(R u107 Z1830 107),(R Z5823 u112 112),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2661,(R (R Z7652 u30 30) u88 88),Z2661,Z2661⟩,Z3641⟩,⟨⟨Z1095,Z5199,Z1095,Z1095⟩,⟨Z2006,(R Z6797 u30 30),Z2006,Z2006⟩,⟨(R u87 Z2823 87),(R (R Z7786 u30 30) u64 64),(R u87 Z2823 87),(R u87 Z2823 87)⟩,Z3906⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4568,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1444,Z5407,Z1444,Z1444⟩,⟨(R u107 Z2241 107),(R (R Z7144 u30 30) u64 64),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u124 Z3098 124)⟩,⟨⟨Z512,(R Z4839 u8 8),Z512,Z512⟩,⟨(R (R Z1647 u30 30) u64 64),Z5728,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u113 Z2509 113),(R (R Z7391 u16 16) u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3433⟩,⟨⟨(R u82 (R (R Z932 u66 66) u81 81) 82),(R (R Z4961 u76 76) u112 112),(R u82 (R (R Z932 u66 66) u81 81) 82),(R u82 (R (R Z932 u66 66) u81 81) 82)⟩,⟨Z1870,(R Z6028 u64 64),Z1870,Z1870⟩,⟨(R u49 Z2688 49),(R Z7675 u88 88),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3739⟩,⟨⟨(R u87 Z1190 87),Z5257,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2047,(R Z6850 u30 30),Z2047,Z2047⟩,⟨Z2853,Z7819,Z2853,Z2853⟩,(R Z4048 u8 8)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4660,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1506,Z5472,Z1506,Z1506⟩,⟨(R u45 Z2310 45),(R (R Z7323 u16 16) u30 30),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R Z3153 u126 126)⟩,⟨⟨(R (R Z591 u10 10) u16 16),(R Z4860 u8 8),(R (R Z591 u10 10) u16 16),(R (R Z591 u10 10) u16 16)⟩,⟨(R Z1676 u88 88),Z5757,(R Z1676 u88 88),(R Z1676 u88 88)⟩,⟨(R u113 Z2550 113),(R Z7533 u30 30),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3521⟩,⟨⟨Z982,(R Z5008 u76 76),Z982,Z982⟩,⟨(R u109 Z1918 109),(R Z6468 u88 88),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u62 Z2749 62),(R Z7702 u30 30),(R u62 Z2749 62),(R u62 Z2749 62)⟩,Z3795⟩,⟨⟨(R Z1223 u23 23),Z5278,(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨Z2081,(R (R Z6922 u16 16) u70 70),Z2081,Z2081⟩,⟨Z2883,(R Z7850 u64 64),Z2883,Z2883⟩,Z4208⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4331,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1365,Z5320,Z1365,Z1365⟩,⟨Z2176,(R (R Z6992 u30 30) u70 70),Z2176,Z2176⟩,(R (R Z2997 u90 90) u126 126)⟩,⟨⟨Z331,(R Z4772 u8 8),Z331,Z331⟩,⟨Z1584,Z5668,Z1584,Z1584⟩,⟨(R u45 Z2331 45),(R Z7355 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3260⟩,⟨⟨(R u78 (R u74 Z716 74) 78),(R Z4893 u8 8),(R u78 (R u74 Z716 74) 78),(R u78 (R u74 Z716 74) 78)⟩,⟨(R Z1779 u66 66),Z5796,(R Z1779 u66 66),(R Z1779 u66 66)⟩,⟨Z2628,(R Z7617 u64 64),Z2628,Z2628⟩,Z3596⟩,⟨⟨Z1042,(R Z5038 u76 76),Z1042,Z1042⟩,⟨Z1975,(R Z6708 u64 64),Z1975,Z1975⟩,⟨Z2793,(R Z7772 u30 30),Z2793,Z2793⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4512,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1412,Z5376,Z1412,Z1412⟩,⟨(R u107 Z2226 107),(R (R Z7033 u64 64) u70 70),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u124 Z3080 124)⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R Z4792 u8 8),(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨Z1610,Z5710,Z1610,Z1610⟩,⟨(R Z2457 u16 16),(R Z7372 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3352⟩,⟨⟨Z775,(R Z4941 u76 76),Z775,Z775⟩,⟨Z1841,(R Z5831 u112 112),Z1841,Z1841⟩,⟨(R u124 Z2665 124),(R (R Z7656 u30 30) u88 88),(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3671⟩,⟨⟨Z1111,Z5204,Z1111,Z1111⟩,⟨Z2018,(R Z6822 u88 88),Z2018,Z2018⟩,⟨(R u87 Z2831 87),(R (R Z7790 u30 30) u64 64),(R u87 Z2831 87),(R u87 Z2831 87)⟩,(R (R Z3976 u8 8) u76 76)⟩⟩,⟨⟨⟨Z174,Z4592,Z174,Z174⟩,⟨(R (R Z1460 u76 76) u90 90),Z5448,(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨(R u43 Z2246 43),Z7163,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u124 Z3102 124)⟩,⟨⟨(R u107 Z551 107),(R Z4843 u8 8),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5734,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2515 113),(R (R Z7396 u16 16) u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3460⟩,⟨⟨(R Z958 u23 23),(R Z4994 u76 76),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1878,(R Z6084 u70 70),Z1878,Z1878⟩,⟨(R u113 Z2712 113),(R (R Z7681 u64 64) u88 88),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3760⟩,⟨⟨(R u87 Z1194 87),Z5261,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2051,(R Z6854 u30 30),Z2051,Z2051⟩,⟨(R Z2862 u64 64),Z7827,(R Z2862 u64 64),(R Z2862 u64 64)⟩,(R Z4076 u76 76)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4692,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1515,Z5488,Z1515,Z1515⟩,⟨(R u109 Z2314 109),(R (R Z7332 u16 16) u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R (R u62 (R Z3182 u30 30) 62) u64 64)⟩,⟨⟨(R u45 Z634 45),(R Z4864 u8 8),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5763 u112 112),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2554 113),(R Z7545 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3545⟩,⟨⟨Z995,(R Z5014 u76 76),Z995,Z995⟩,⟨(R u109 Z1931 109),(R Z6572 u30 30),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2763,Z7719,Z2763,Z2763⟩,Z3816⟩,⟨⟨Z1254,Z5284,Z1254,Z1254⟩,⟨Z2088,(R (R Z6928 u16 16) u70 70),Z2088,Z2088⟩,(R Z2890 u88 88),Z4224⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4344,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1383,Z5326,Z1383,Z1383⟩,⟨(R u74 Z2201 74),(R (R Z7003 u30 30) u70 70),(R u74 Z2201 74),(R u74 Z2201 74)⟩,(R u43 Z3018 43)⟩,⟨⟨Z335,(R Z4776 u8 8),Z335,Z335⟩,⟨(R Z1598 u23 23),Z5679,(R Z1598 u23 23),(R Z1598 u23 23)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z7359 u16 16),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,(R u124 Z3295 124)⟩,⟨⟨(R Z746 u16 16),(R Z4921 u76 76),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1784,(R Z5802 u112 112),Z1784,Z1784⟩,⟨(R Z2649 u60 60),(R Z7632 u64 64),(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3615⟩,⟨⟨(R u87 Z1070 87),(R Z5046 u76 76),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1986,Z6745,Z1986,Z1986⟩,⟨(R Z2809 u23 23),(R Z7778 u30 30),(R Z2809 u23 23),(R Z2809 u23 23)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4528,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u26 Z1416 26),Z5382,(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u107 Z2230 107),(R (R Z7109 u30 30) u88 88),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u124 Z3089 124)⟩,⟨⟨(R Z404 u88 88),(R Z4798 u8 8),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1614,Z5716,Z1614,Z1614⟩,⟨(R u49 Z2490 49),(R (R Z7376 u16 16) u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3372⟩,⟨⟨Z811,(R (R Z4947 u76 76) u112 112),Z811,Z811⟩,⟨Z1853,(R Z5856 u112 112),Z1853,Z1853⟩,⟨(R u124 Z2671 124),(R (R Z7666 u64 64) u88 88),(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z3707⟩,⟨⟨Z1130,(R Z5217 u112 112),Z1130,Z1130⟩,⟨Z2028,(R Z6826 u88 88),Z2028,Z2028⟩,⟨Z2840,(R Z7794 u30 30),Z2840,Z2840⟩,(R Z4004 u8 8)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u76 76),Z4620,(R (R Z189 u66 66) u76 76),(R (R Z189 u66 66) u76 76)⟩,⟨(R Z1489 u30 30),Z5458,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u107 Z2270 107),(R Z7307 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u62 (R u45 Z3108 45) 62)⟩,⟨⟨(R u107 Z558 107),(R Z4849 u8 8),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1661,Z5742,Z1661,Z1661⟩,⟨Z2522,(R (R Z7503 u30 30) u88 88),Z2522,Z2522⟩,Z3498⟩,⟨⟨(R u87 Z968 87),(R Z4998 u76 76),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1885,(R Z6256 u16 16),Z1885,Z1885⟩,⟨(R u113 Z2719 113),(R (R Z7686 u64 64) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3764⟩,⟨⟨(R (R u87 Z1198 87) u88 88),Z5267,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2057,Z6878,Z2057,Z2057⟩,⟨Z2868,(R Z7836 u64 64),Z2868,Z2868⟩,(R Z4092 u76 76)⟩⟩,⟨⟨⟨(R Z270 u8 8),(R (R Z4734 u8 8) u76 76),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1547,(R Z5499 u112 112),Z1547,Z1547⟩,⟨(R u109 Z2319 109),(R (R Z7338 u16 16) u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4870 u8 8),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1742,(R Z5769 u112 112),Z1742,Z1742⟩,⟨(R u113 (R u82 Z2558 82) 113),Z7558,(R u113 (R u82 Z2558 82) 113),(R u113 (R u82 Z2558 82) 113)⟩,Z3551⟩,⟨⟨Z999,(R Z5020 u76 76),Z999,Z999⟩,⟨Z1944,(R Z6580 u30 30),Z1944,Z1944⟩,⟨Z2773,(R Z7735 u30 30),Z2773,Z2773⟩,Z3825⟩,⟨⟨Z1296,Z5294,Z1296,Z1296⟩,⟨(R Z2097 u112 112),(R Z6954 u70 70),(R Z2097 u112 112),(R Z2097 u112 112)⟩,(R u113 Z2921 113),Z4240⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4472,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1394,Z5363,Z1394,Z1394⟩,⟨(R u43 Z2214 43),(R (R Z7007 u30 30) u70 70),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u124 (R u107 Z3033 107) 124)⟩,⟨⟨(R u87 Z343 87),(R Z4780 u8 8),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1602,(R Z5693 u112 112),Z1602,Z1602⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7364 u16 16) u30 30),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R (R Z3314 u112 112) u126 126)⟩,⟨⟨Z750,(R Z4928 u76 76),Z750,Z750⟩,⟨(R u107 Z1818 107),(R Z5810 u112 112),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R Z2653 u60 60),(R (R Z7643 u30 30) u88 88),(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z3619⟩,⟨⟨Z1077,Z5193,Z1077,Z1077⟩,⟨(R Z1993 u70 70),(R Z6775 u16 16),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2819,(R Z7782 u30 30),Z2819,Z2819⟩,Z3883⟩⟩,⟨⟨⟨Z150,Z4552,Z150,Z150⟩,⟨(R u26 Z1424 26),Z5393,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u107 Z2237 107),(R Z7128 u30 30),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u124 Z3094 124)⟩,⟨⟨(R u74 (R u65 Z440 65) 74),(R (R Z4808 u8 8) u112 112),(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨(R u87 Z1618 87),Z5721,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u49 Z2505 49),(R Z7383 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3380⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4956 u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1859,(R Z5982 u88 88),Z1859,Z1859⟩,⟨Z2677,(R Z7670 u88 88),Z2677,Z2677⟩,Z3715⟩,⟨⟨(R u87 Z1186 87),Z5250,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2041,Z6843,Z2041,Z2041⟩,⟨Z2846,(R Z7811 u64 64),Z2846,Z2846⟩,(R Z4020 u8 8)⟩⟩,⟨⟨⟨Z194,Z4636,Z194,Z194⟩,⟨Z1496,Z5466,Z1496,Z1496⟩,⟨(R u45 Z2300 45),(R (R Z7319 u16 16) u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u109 Z3145 109)⟩,⟨⟨(R (R Z587 u10 10) u16 16),(R (R Z4854 u8 8) u112 112),(R (R Z587 u10 10) u16 16),(R (R Z587 u10 10) u16 16)⟩,⟨Z1670,Z5753,Z1670,Z1670⟩,⟨(R u49 Z2527 49),Z7526,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3505⟩,⟨⟨Z972,(R Z5004 u76 76),Z972,Z972⟩,⟨Z1889,(R Z6356 u88 88),Z1889,Z1889⟩,⟨Z2731,(R Z7696 u64 64),Z2731,Z2731⟩,Z3773⟩,⟨⟨Z1214,(R Z5272 u112 112),Z1214,Z1214⟩,⟨Z2066,(R (R Z6900 u64 64) u70 70),Z2066,Z2066⟩,⟨Z2874,Z7843,Z2874,Z2874⟩,(R Z4108 u76 76)⟩⟩,⟨⟨⟨Z300,(R (R Z4741 u8 8) u76 76),Z300,Z300⟩,⟨(R (R Z1567 u90 90) u126 126),Z5657,(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u109 Z2323 109),(R (R (R Z7342 u16 16) u64 64) u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3237⟩,⟨⟨(R u109 Z663 109),(R Z4877 u8 8),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1749,Z5775,Z1749,Z1749⟩,⟨(R u49 Z2588 49),(R (R Z7569 u30 30) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3569⟩,⟨⟨Z1009,(R (R Z5024 u76 76) u112 112),Z1009,Z1009⟩,⟨Z1956,(R Z6587 u30 30),Z1956,Z1956⟩,⟨(R Z2782 u126 126),(R Z7753 u64 64),(R Z2782 u126 126),(R Z2782 u126 126)⟩,Z3830⟩,⟨⟨(R (R Z1304 u81 81) u90 90),(R Z5303 u112 112),(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6970 u64 64) u70 70),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u113 Z2937 113),Z4276⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4300,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R u26 (R Z1330 u10 10) 26) u30 30),Z5317,(R (R u26 (R Z1330 u10 10) 26) u30 30),(R (R u26 (R Z1330 u10 10) 26) u30 30)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6983 u30 30) u70 70),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u62 (R u26 Z2965 26) 62)⟩,⟨⟨Z328,(R (R (R Z4746 u8 8) u76 76) u112 112),Z328,Z328⟩,⟨Z1578,Z5664,Z1578,Z1578⟩,⟨(R u109 Z2328 109),(R (R Z7352 u16 16) u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3252⟩,⟨⟨(R u78 (R u74 Z709 74) 78),(R (R Z4884 u8 8) u112 112),(R u78 (R u74 Z709 74) 78),(R u78 (R u74 Z709 74) 78)⟩,⟨Z1771,Z5790,Z1771,Z1771⟩,⟨(R u113 Z2616 113),(R Z7599 u30 30),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3589⟩,⟨⟨(R u82 Z1030 82),(R Z5032 u76 76),(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨Z1967,(R (R Z6599 u30 30) u64 64),Z1967,Z1967⟩,⟨Z2787,(R Z7769 u30 30),Z2787,Z2787⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4492,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1409,Z5369,Z1409,Z1409⟩,⟨(R u43 Z2223 43),(R Z7028 u70 70),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u107 Z3044 107)⟩,⟨⟨Z386,(R Z4789 u8 8),Z386,Z386⟩,⟨(R u87 Z1607 87),Z5704,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R (R Z7369 u16 16) u30 30) u64 64),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3328⟩,⟨⟨Z772,(R Z4936 u76 76),Z772,Z772⟩,⟨Z1833,Z5824,Z1833,Z1833⟩,⟨(R u124 Z2662 124),(R (R Z7653 u30 30) u88 88),(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3654⟩,⟨⟨Z1098,Z5200,Z1098,Z1098⟩,⟨Z2012,Z6801,Z2012,Z2012⟩,⟨Z2827,(R Z7787 u30 30),Z2827,Z2827⟩,Z3910⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z4572 u112 112),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u124 Z1446 124),(R Z5411 u112 112),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2242,Z7149,Z2242,Z2242⟩,(R u124 Z3099 124)⟩,⟨⟨(R u43 Z519 43),(R Z4840 u8 8),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5731,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2511 113),(R Z7392 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3434⟩,⟨⟨(R (R u82 (R (R Z933 u66 66) u81 81) 82) u90 90),(R Z4991 u76 76),(R (R u82 (R (R Z933 u66 66) u81 81) 82) u90 90),(R (R u82 (R (R Z933 u66 66) u81 81) 82) u90 90)⟩,⟨Z1873,(R (R Z6040 u16 16) u70 70),Z1873,Z1873⟩,⟨(R u49 Z2694 49),(R (R Z7677 u64 64) u88 88),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3756⟩,⟨⟨(R u87 Z1191 87),Z5258,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2048,(R Z6851 u30 30),Z2048,Z2048⟩,⟨Z2856,(R Z7822 u64 64),Z2856,Z2856⟩,(R Z4056 u76 76)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4672,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1507,(R Z5476 u112 112),Z1507,Z1507⟩,⟨(R u45 Z2311 45),(R Z7327 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R (R u62 Z3179 62) u64 64)⟩,⟨⟨Z618,(R Z4861 u8 8),Z618,Z618⟩,⟨(R Z1677 u88 88),Z5760,(R Z1677 u88 88),(R Z1677 u88 88)⟩,⟨(R u113 Z2551 113),(R Z7534 u30 30),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3524⟩,⟨⟨(R Z986 u81 81),(R Z5011 u76 76),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u109 Z1924 109),(R Z6474 u88 88),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2750,(R Z7703 u30 30),Z2750,Z2750⟩,Z3799⟩,⟨⟨(R (R Z1224 u8 8) u23 23),Z5279,(R (R Z1224 u8 8) u23 23),(R (R Z1224 u8 8) u23 23)⟩,⟨Z2082,(R (R (R Z6923 u16 16) u30 30) u70 70),Z2082,Z2082⟩,⟨Z2887,(R Z7851 u64 64),Z2887,Z2887⟩,Z4212⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4332,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1366,Z5321,Z1366,Z1366⟩,⟨(R Z2177 u10 10),(R (R Z7000 u64 64) u70 70),(R Z2177 u10 10),(R Z2177 u10 10)⟩,Z2999⟩,⟨⟨(R u87 Z332 87),(R Z4773 u8 8),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1585,Z5671,Z1585,Z1585⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z7356 u16 16),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3261⟩,⟨⟨(R u78 (R Z721 u70 70) 78),(R (R Z4894 u8 8) u112 112),(R u78 (R Z721 u70 70) 78),(R u78 (R Z721 u70 70) 78)⟩,⟨(R Z1780 u66 66),(R Z5797 u112 112),(R Z1780 u66 66),(R Z1780 u66 66)⟩,⟨Z2634,(R Z7622 u64 64),Z2634,Z2634⟩,Z3610⟩,⟨⟨(R Z1063 u23 23),(R Z5041 u76 76),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1980,(R (R Z6722 u30 30) u70 70),Z1980,Z1980⟩,⟨Z2795,(R (R Z7775 u30 30) u64 64),Z2795,Z2795⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4516,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1413,(R Z5377 u112 112),Z1413,Z1413⟩,⟨(R u107 Z2227 107),(R (R Z7036 u64 64) u70 70),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u124 Z3082 124)⟩,⟨⟨(R Z401 u70 70),(R Z4793 u8 8),(R Z401 u70 70),(R Z401 u70 70)⟩,⟨Z1611,Z5711,Z1611,Z1611⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7373 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3353⟩,⟨⟨Z776,(R Z4942 u76 76),Z776,Z776⟩,⟨Z1847,(R Z5838 u112 112),Z1847,Z1847⟩,⟨Z2666,(R (R Z7657 u30 30) u88 88),Z2666,Z2666⟩,Z3672⟩,⟨⟨(R (R Z1117 u18 18) u30 30),Z5207,(R (R Z1117 u18 18) u30 30),(R (R Z1117 u18 18) u30 30)⟩,⟨Z2020,(R Z6823 u88 88),Z2020,Z2020⟩,⟨(R u87 Z2832 87),(R Z7791 u30 30),(R u87 Z2832 87),(R u87 Z2832 87)⟩,(R Z3984 u8 8)⟩⟩,⟨⟨⟨Z177,Z4596,Z177,Z177⟩,⟨Z1466,(R Z5449 u112 112),Z1466,Z1466⟩,⟨(R u43 Z2247 43),Z7164,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u124 Z3103 124)⟩,⟨⟨(R u107 Z554 107),(R (R Z4844 u8 8) u112 112),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1652,Z5737,Z1652,Z1652⟩,⟨(R u113 Z2516 113),(R (R Z7397 u16 16) u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3462⟩,⟨⟨(R Z959 u23 23),(R Z4995 u76 76),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1879,(R (R Z6100 u64 64) u70 70),Z1879,Z1879⟩,⟨(R u113 Z2713 113),(R Z7682 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3761⟩,⟨⟨(R (R u87 Z1195 87) u88 88),Z5262,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2052,(R (R Z6855 u30 30) u64 64),Z2052,Z2052⟩,⟨(R Z2864 u64 64),(R Z7829 u64 64),(R Z2864 u64 64),(R Z2864 u64 64)⟩,(R Z4080 u76 76)⟩⟩,⟨⟨⟨(R Z244 u70 70),(R Z4696 u112 112),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1516,(R Z5494 u112 112),Z1516,Z1516⟩,⟨(R u109 Z2315 109),(R (R Z7333 u16 16) u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R (R u62 (R Z3184 u30 30) 62) u64 64)⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4867 u8 8),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5764,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 (R u82 Z2555 82) 113),(R Z7551 u64 64),(R u113 (R u82 Z2555 82) 113),(R u113 (R u82 Z2555 82) 113)⟩,Z3546⟩,⟨⟨Z996,(R Z5015 u76 76),Z996,Z996⟩,⟨(R u109 Z1936 109),(R Z6574 u30 30),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2764,(R Z7729 u64 64),Z2764,Z2764⟩,Z3817⟩,⟨⟨(R u26 Z1255 26),Z5286,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2091,(R (R Z6930 u16 16) u70 70),Z2091,Z2091⟩,(R Z2891 u88 88),Z4228⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z4348,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨Z1388,Z5353,Z1388,Z1388⟩,⟨Z2202,(R (R Z7004 u30 30) u70 70),Z2202,Z2202⟩,(R Z3021 u60 60)⟩,⟨⟨(R u87 Z336 87),(R Z4777 u8 8),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1599,Z5681,Z1599,Z1599⟩,⟨(R u109 Z2360 109),(R (R Z7361 u16 16) u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u124 Z3297 124)⟩,⟨⟨(R Z747 u16 16),(R Z4925 u76 76),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u43 Z1789 43),Z5803,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R Z2650 u60 60),(R (R Z7634 u30 30) u88 88),(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3616⟩,⟨⟨(R u87 Z1071 87),(R (R Z5047 u76 76) u112 112),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1990,(R Z6747 u64 64),Z1990,Z1990⟩,⟨Z2815,(R Z7779 u30 30),Z2815,Z2815⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4532,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1418,Z5386,Z1418,Z1418⟩,⟨(R u107 Z2233 107),(R Z7113 u88 88),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u124 Z3090 124)⟩,⟨⟨(R (R Z405 u70 70) u88 88),(R Z4803 u8 8),(R (R Z405 u70 70) u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨(R u87 Z1615 87),Z5718,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u49 Z2491 49),(R Z7378 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3373⟩,⟨⟨(R u78 Z817 78),(R Z4948 u76 76),(R u78 Z817 78),(R u78 Z817 78)⟩,⟨Z1856,Z5859,Z1856,Z1856⟩,⟨(R u124 Z2672 124),(R Z7667 u88 88),(R u124 Z2672 124),(R u124 Z2672 124)⟩,Z3708⟩,⟨⟨(R u82 Z1139 82),Z5247,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨Z2029,(R (R Z6828 u64 64) u88 88),Z2029,Z2029⟩,⟨Z2841,(R (R Z7795 u30 30) u64 64),Z2841,Z2841⟩,(R Z4008 u8 8)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4624,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R Z1490 u30 30),(R Z5459 u112 112),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z7310 u16 16),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,(R u62 (R u45 Z3115 45) 62)⟩,⟨⟨(R Z559 u76 76),(R Z4850 u8 8),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1663,(R Z5743 u112 112),Z1663,Z1663⟩,⟨(R u49 Z2523 49),(R Z7507 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3500⟩,⟨⟨(R u87 Z969 87),(R Z5001 u76 76),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1886,(R Z6268 u16 16),Z1886,Z1886⟩,⟨(R u113 Z2720 113),(R (R Z7687 u64 64) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3767⟩,⟨⟨(R (R u87 Z1199 87) u88 88),Z5268,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2060,(R Z6880 u64 64),Z2060,Z2060⟩,⟨Z2869,Z7837,Z2869,Z2869⟩,(R Z4096 u76 76)⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u14 14),(R (R Z4735 u8 8) u76 76),(R (R Z271 u8 8) u14 14),(R (R Z271 u8 8) u14 14)⟩,⟨(R u78 Z1548 78),(R Z5502 u112 112),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u109 Z2320 109),(R (R Z7339 u16 16) u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u109 Z657 109),(R (R Z4871 u8 8) u112 112),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1743,Z5770,Z1743,Z1743⟩,⟨Z2575,(R Z7560 u64 64),Z2575,Z2575⟩,Z3563⟩,⟨⟨Z1006,(R Z5021 u76 76),Z1006,Z1006⟩,⟨Z1950,(R Z6582 u30 30),Z1950,Z1950⟩,⟨Z2776,(R Z7736 u30 30),Z2776,Z2776⟩,Z3826⟩,⟨⟨Z1299,(R Z5298 u112 112),Z1299,Z1299⟩,⟨(R Z2099 u112 112),(R Z6956 u70 70),(R Z2099 u112 112),(R Z2099 u112 112)⟩,(R u113 Z2924 113),Z4252⟩⟩⟩,⟨⟨⟨⟨Z88,Z4476,Z88,Z88⟩,⟨Z1395,Z5364,Z1395,Z1395⟩,⟨(R u43 Z2216 43),(R (R (R Z7008 u30 30) u64 64) u70 70),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u124 (R u107 Z3035 107) 124)⟩,⟨⟨(R u87 Z345 87),(R Z4783 u8 8),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u87 Z1603 87),Z5694,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7365 u16 16) u30 30),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3317⟩,⟨⟨Z755,(R Z4929 u76 76),Z755,Z755⟩,⟨(R u107 Z1819 107),Z5813,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R Z2654 u60 60),(R Z7647 u88 88),(R Z2654 u60 60),(R Z2654 u60 60)⟩,Z3620⟩,⟨⟨(R u87 Z1082 87),Z5196,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R Z1994 u70 70),(R (R Z6778 u16 16) u64 64),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u87 Z2820 87),(R Z7783 u30 30),(R u87 Z2820 87),(R u87 Z2820 87)⟩,Z3884⟩⟩,⟨⟨⟨Z156,Z4556,Z156,Z156⟩,⟨(R u26 Z1425 26),Z5396,(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u107 Z2238 107),(R Z7136 u64 64),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u124 Z3095 124)⟩,⟨⟨(R u65 Z446 65),(R Z4809 u8 8),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1621,Z5724,Z1621,Z1621⟩,⟨(R u113 Z2506 113),(R Z7384 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3382⟩,⟨⟨(R u82 Z922 82),(R Z4957 u76 76),(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z1862,(R Z5984 u88 88),Z1862,Z1862⟩,⟨Z2681,(R (R Z7672 u64 64) u88 88),Z2681,Z2681⟩,Z3716⟩,⟨⟨(R u87 Z1187 87),Z5252,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2043,(R Z6847 u64 64),Z2043,Z2043⟩,⟨Z2847,Z7812,Z2847,Z2847⟩,(R Z4028 u8 8)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4648,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1497,Z5467,Z1497,Z1497⟩,⟨(R u45 Z2301 45),(R (R Z7320 u16 16) u88 88),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u109 Z3147 109)⟩,⟨⟨(R (R Z588 u10 10) u16 16),(R Z4855 u8 8),(R (R Z588 u10 10) u16 16),(R (R Z588 u10 10) u16 16)⟩,⟨(R Z1672 u88 88),Z5754,(R Z1672 u88 88),(R Z1672 u88 88)⟩,⟨(R u49 Z2528 49),(R Z7530 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3506⟩,⟨⟨(R u87 Z979 87),(R Z5005 u76 76),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1890,(R (R Z6458 u30 30) u88 88),Z1890,Z1890⟩,⟨Z2734,(R Z7697 u30 30),Z2734,Z2734⟩,Z3774⟩,⟨⟨Z1216,Z5273,Z1216,Z1216⟩,⟨Z2076,(R (R Z6919 u16 16) u70 70),Z2076,Z2076⟩,⟨Z2877,(R Z7845 u64 64),Z2877,Z2877⟩,(R Z4120 u76 76)⟩⟩,⟨⟨⟨Z315,(R (R Z4742 u8 8) u76 76),Z315,Z315⟩,⟨Z1572,(R Z5658 u112 112),Z1572,Z1572⟩,⟨(R u109 Z2324 109),(R Z7343 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3238⟩,⟨⟨(R u109 Z664 109),(R (R Z4878 u8 8) u112 112),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1754,Z5778,Z1754,Z1754⟩,⟨(R u113 Z2602 113),(R (R Z7577 u64 64) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3570⟩,⟨⟨(R u82 Z1017 82),(R Z5025 u76 76),(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨Z1959,(R Z6590 u30 30),Z1959,Z1959⟩,⟨Z2783,Z7759,Z2783,Z2783⟩,Z3831⟩,⟨⟨(R (R Z1305 u81 81) u90 90),(R Z5306 u112 112),(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R (R Z6973 u30 30) u70 70) u88 88),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,Z2942,Z4280⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4312,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1360,Z5318,Z1360,Z1360⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6988 u70 70),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u124 Z2975 124)⟩,⟨⟨(R u87 Z329 87),(R (R Z4747 u8 8) u76 76),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1579,Z5666,Z1579,Z1579⟩,⟨Z2329,(R (R Z7353 u16 16) u30 30),Z2329,Z2329⟩,Z3255⟩,⟨⟨(R u78 (R u74 Z710 74) 78),(R (R Z4889 u8 8) u112 112),(R u78 (R u74 Z710 74) 78),(R u78 (R u74 Z710 74) 78)⟩,⟨Z1774,Z5792,Z1774,Z1774⟩,⟨(R u113 Z2617 113),(R Z7601 u30 30),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3591⟩,⟨⟨(R u82 Z1031 82),(R Z5035 u76 76),(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨Z1970,(R (R Z6600 u30 30) u64 64),Z1970,Z1970⟩,⟨Z2789,(R Z7770 u30 30),Z2789,Z2789⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4496 u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1410,Z5372,Z1410,Z1410⟩,⟨(R u43 Z2224 43),(R (R Z7030 u64 64) u70 70),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u107 Z3045 107)⟩,⟨⟨Z388,(R Z4790 u8 8),Z388,Z388⟩,⟨Z1608,Z5708,Z1608,Z1608⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7370 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3339⟩,⟨⟨Z773,(R Z4937 u76 76),Z773,Z773⟩,⟨Z1837,Z5827,Z1837,Z1837⟩,⟨(R u124 Z2663 124),(R (R Z7654 u30 30) u88 88),(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3656⟩,⟨⟨Z1099,Z5202,Z1099,Z1099⟩,⟨Z2015,(R Z6819 u88 88),Z2015,Z2015⟩,⟨(R u87 Z2828 87),(R Z7788 u30 30),(R u87 Z2828 87),(R u87 Z2828 87)⟩,Z3926⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4576,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u124 Z1448 124),Z5414,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u43 Z2243 43),Z7155,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u124 Z3100 124)⟩,⟨⟨(R u43 Z522 43),(R Z4841 u8 8),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5732,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2512 113),(R Z7393 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3436⟩,⟨⟨(R (R u82 (R (R Z934 u66 66) u81 81) 82) u90 90),(R Z4992 u76 76),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u90 90),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u90 90)⟩,⟨Z1875,(R Z6048 u70 70),Z1875,Z1875⟩,⟨(R u49 Z2699 49),(R Z7678 u88 88),(R u49 Z2699 49),(R u49 Z2699 49)⟩,Z3758⟩,⟨⟨(R u87 Z1192 87),Z5259,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2049,(R Z6852 u30 30),Z2049,Z2049⟩,⟨Z2859,Z7823,Z2859,Z2859⟩,(R Z4060 u76 76)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4676 u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1513,Z5482,Z1513,Z1513⟩,⟨(R u45 Z2312 45),(R Z7328 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R (R u62 (R Z3180 u30 30) 62) u64 64)⟩,⟨⟨(R u45 Z631 45),(R Z4862 u8 8),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1678,Z5761,Z1678,Z1678⟩,⟨(R u113 (R u82 Z2552 82) 113),(R Z7535 u30 30),(R u113 (R u82 Z2552 82) 113),(R u113 (R u82 Z2552 82) 113)⟩,Z3525⟩,⟨⟨Z989,(R Z5012 u76 76),Z989,Z989⟩,⟨(R u109 Z1925 109),(R Z6476 u88 88),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u62 Z2754 62),(R (R Z7704 u30 30) u64 64),(R u62 Z2754 62),(R u62 Z2754 62)⟩,Z3800⟩,⟨⟨(R (R Z1226 u8 8) u23 23),(R Z5280 u112 112),(R (R Z1226 u8 8) u23 23),(R (R Z1226 u8 8) u23 23)⟩,⟨Z2085,(R (R Z6924 u16 16) u70 70),Z2085,Z2085⟩,(R Z2888 u88 88),Z4216⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4336,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1367,(R Z5322 u112 112),Z1367,Z1367⟩,⟨(R Z2178 u10 10),(R (R Z7001 u30 30) u70 70),(R Z2178 u10 10),(R Z2178 u10 10)⟩,(R u43 Z3011 43)⟩,⟨⟨Z333,(R Z4774 u8 8),Z333,Z333⟩,⟨Z1588,Z5672,Z1588,Z1588⟩,⟨(R u45 Z2334 45),(R Z7357 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3262⟩,⟨⟨Z724,(R (R Z4897 u8 8) u112 112),Z724,Z724⟩,⟨(R Z1781 u66 66),Z5798,(R Z1781 u66 66),(R Z1781 u66 66)⟩,⟨Z2640,Z7628,Z2640,Z2640⟩,Z3613⟩,⟨⟨(R Z1064 u23 23),(R (R Z5042 u76 76) u112 112),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1981,(R Z6726 u70 70),Z1981,Z1981⟩,⟨Z2801,(R Z7776 u30 30),Z2801,Z2801⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4520,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u26 Z1414 26),Z5378,(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u107 Z2228 107),(R Z7058 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u124 Z3083 124)⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R (R Z4794 u8 8) u112 112),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨(R u87 Z1612 87),(R Z5712 u112 112),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7374 u16 16),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3357⟩,⟨⟨(R u78 Z805 78),(R Z4943 u76 76),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1849,Z5839,Z1849,Z1849⟩,⟨(R u124 Z2668 124),(R (R Z7658 u30 30) u88 88),(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3680⟩,⟨⟨(R u82 Z1126 82),Z5212,(R u82 Z1126 82),(R u82 Z1126 82)⟩,⟨Z2021,(R Z6824 u88 88),Z2021,Z2021⟩,⟨(R u87 Z2833 87),(R Z7792 u30 30),(R u87 Z2833 87),(R u87 Z2833 87)⟩,(R Z3988 u8 8)⟩⟩,⟨⟨⟨Z186,Z4600,Z186,Z186⟩,⟨Z1477,Z5450,Z1477,Z1477⟩,⟨(R u43 Z2249 43),(R Z7166 u64 64),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u124 Z3104 124)⟩,⟨⟨(R u107 Z556 107),(R Z4845 u8 8),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1657,(R Z5738 u112 112),Z1657,Z1657⟩,⟨(R u113 Z2518 113),(R Z7500 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3465⟩,⟨⟨Z960,(R Z4996 u76 76),Z960,Z960⟩,⟨Z1882,(R Z6136 u30 30),Z1882,Z1882⟩,⟨(R u113 Z2714 113),(R Z7683 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3762⟩,⟨⟨(R (R u87 Z1196 87) u88 88),(R Z5263 u112 112),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2054,(R Z6873 u64 64),Z2054,Z2054⟩,⟨(R Z2866 u64 64),Z7833,(R Z2866 u64 64),(R Z2866 u64 64)⟩,(R Z4084 u76 76)⟩⟩,⟨⟨⟨(R (R Z268 u8 8) u14 14),(R Z4708 u112 112),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1517,Z5495,Z1517,Z1517⟩,⟨(R u109 Z2316 109),(R (R (R Z7334 u16 16) u30 30) u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3211⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4868 u8 8),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5767,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2556 113),(R Z7556 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3547⟩,⟨⟨Z997,(R (R Z5016 u76 76) u112 112),Z997,Z997⟩,⟨Z1939,(R Z6576 u30 30),Z1939,Z1939⟩,⟨Z2770,(R Z7733 u30 30),Z2770,Z2770⟩,Z3818⟩,⟨⟨Z1292,(R Z5287 u112 112),Z1292,Z1292⟩,⟨Z2094,(R (R (R Z6931 u16 16) u64 64) u70 70),Z2094,Z2094⟩,(R Z2892 u88 88),Z4232⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4352 u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1390,Z5355,Z1390,Z1390⟩,⟨(R u43 Z2212 43),(R (R Z7005 u30 30) u70 70),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u124 (R u107 Z3028 107) 124)⟩,⟨⟨(R u87 Z340 87),(R Z4778 u8 8),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u87 Z1600 87),(R Z5682 u112 112),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (R Z7362 u16 16) u30 30),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3299⟩,⟨⟨(R Z748 u16 16),(R Z4926 u76 76),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u43 Z1801 43),Z5806,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2651,(R Z7639 u88 88),Z2651,Z2651⟩,Z3617⟩,⟨⟨(R u87 Z1072 87),(R (R Z5050 u76 76) u112 112),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R Z1991 u70 70),(R Z6769 u16 16),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R u87 Z2817 87),(R Z7780 u30 30),(R u87 Z2817 87),(R u87 Z2817 87)⟩,Z3881⟩⟩,⟨⟨⟨Z139,(R Z4536 u112 112),Z139,Z139⟩,⟨Z1419,Z5389,Z1419,Z1419⟩,⟨(R u107 Z2235 107),(R Z7115 u88 88),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u124 Z3091 124)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z4806 u8 8),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u87 Z1616 87),Z5719,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u49 Z2495 49),(R Z7379 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3375⟩,⟨⟨(R (R Z828 u76 76) u112 112),(R Z4951 u76 76),(R (R Z828 u76 76) u112 112),(R (R Z828 u76 76) u112 112)⟩,⟨Z1857,(R Z5865 u112 112),Z1857,Z1857⟩,⟨Z2673,(R Z7668 u88 88),Z2673,Z2673⟩,Z3710⟩,⟨⟨(R (R Z1145 u70 70) u88 88),Z5248,(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨Z2032,(R Z6839 u30 30),Z2032,Z2032⟩,⟨Z2843,(R (R Z7796 u30 30) u64 64),Z2843,Z2843⟩,(R Z4012 u8 8)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z4628,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,⟨(R Z1491 u30 30),Z5464,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z7312 u16 16),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,(R u45 Z3121 45)⟩,⟨⟨Z573,(R Z4851 u8 8),Z573,Z573⟩,⟨Z1664,(R Z5746 u112 112),Z1664,Z1664⟩,⟨(R u49 Z2524 49),(R (R Z7511 u64 64) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3501⟩,⟨⟨Z970,(R Z5002 u76 76),Z970,Z970⟩,⟨Z1887,(R Z6274 u16 16),Z1887,Z1887⟩,⟨(R u113 Z2725 113),(R Z7688 u30 30),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3769⟩,⟨⟨(R u87 Z1200 87),Z5269,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2061,(R (R Z6892 u30 30) u70 70),Z2061,Z2061⟩,⟨Z2871,(R Z7839 u64 64),Z2871,Z2871⟩,(R Z4100 u76 76)⟩⟩,⟨⟨⟨(R Z272 u14 14),(R (R Z4739 u8 8) u76 76),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u78 Z1553 78),Z5653,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u109 Z2321 109),(R (R Z7340 u16 16) u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u109 Z659 109),(R Z4872 u8 8),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1745,Z5773,Z1745,Z1745⟩,⟨(R u49 Z2576 49),(R Z7563 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3564⟩,⟨⟨Z1007,(R Z5022 u76 76),Z1007,Z1007⟩,⟨Z1953,(R Z6584 u30 30),Z1953,Z1953⟩,⟨Z2779,(R Z7737 u30 30),Z2779,Z2779⟩,Z3827⟩,⟨⟨(R (R Z1301 u81 81) u90 90),Z5299,(R (R Z1301 u81 81) u90 90),(R (R Z1301 u81 81) u90 90)⟩,⟨(R Z2100 u112 112),(R (R Z6958 u64 64) u70 70),(R Z2100 u112 112),(R Z2100 u112 112)⟩,(R u113 Z2928 113),Z4256⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4480,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1398,Z5366,Z1398,Z1398⟩,⟨(R u43 Z2217 43),(R (R Z7021 u64 64) u70 70),(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u87 Z346 87),(R Z4784 u8 8),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1604,Z5697,Z1604,Z1604⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7366 u16 16) u30 30),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3318⟩,⟨⟨Z756,(R Z4931 u76 76),Z756,Z756⟩,⟨(R u107 Z1827 107),Z5817,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u124 Z2659 124),(R Z7648 u88 88),(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3633⟩,⟨⟨(R u87 Z1083 87),Z5197,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R Z1995 u70 70),(R Z6794 u88 88),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2821,(R Z7784 u30 30),Z2821,Z2821⟩,Z3885⟩⟩,⟨⟨⟨Z161,Z4560,Z161,Z161⟩,⟨(R u26 Z1427 26),Z5399,(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u107 Z2239 107),(R Z7141 u30 30),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u124 Z3096 124)⟩,⟨⟨(R u78 (R u74 Z492 74) 78),(R Z4812 u8 8),(R u78 (R u74 Z492 74) 78),(R u78 (R u74 Z492 74) 78)⟩,⟨Z1625,Z5726,Z1625,Z1625⟩,⟨(R u113 Z2507 113),(R Z7388 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3388⟩,⟨⟨(R (R u82 (R (R Z930 u66 66) u81 81) 82) u90 90),(R Z4959 u76 76),(R (R u82 (R (R Z930 u66 66) u81 81) 82) u90 90),(R (R u82 (R (R Z930 u66 66) u81 81) 82) u90 90)⟩,⟨Z1864,(R Z5994 u30 30),Z1864,Z1864⟩,⟨(R u49 Z2682 49),(R Z7673 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3733⟩,⟨⟨(R u87 Z1188 87),(R Z5253 u112 112),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2044,(R Z6848 u30 30),Z2044,Z2044⟩,⟨Z2850,(R Z7814 u64 64),Z2850,Z2850⟩,(R (R Z4032 u8 8) u112 112)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4652,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1500,(R Z5468 u112 112),Z1500,Z1500⟩,⟨(R u45 Z2308 45),(R Z7321 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u109 Z3150 109)⟩,⟨⟨(R Z589 u10 10),(R Z4858 u8 8),(R Z589 u10 10),(R Z589 u10 10)⟩,⟨(R Z1673 u88 88),Z5755,(R Z1673 u88 88),(R Z1673 u88 88)⟩,⟨(R u49 Z2530 49),(R Z7531 u30 30),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3517⟩,⟨⟨(R u87 Z980 87),(R Z5006 u76 76),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u45 Z1892 45),(R (R Z6460 u30 30) u88 88),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u62 Z2736 62),(R Z7700 u30 30),(R u62 Z2736 62),(R u62 Z2736 62)⟩,Z3793⟩,⟨⟨Z1219,Z5276,Z1219,Z1219⟩,⟨Z2078,(R (R (R Z6920 u16 16) u70 70) u88 88),Z2078,Z2078⟩,⟨Z2878,(R Z7847 u64 64),Z2878,Z2878⟩,Z4192⟩⟩,⟨⟨⟨Z318,(R (R Z4743 u8 8) u76 76),Z318,Z318⟩,⟨Z1573,Z5659,Z1573,Z1573⟩,⟨(R u109 Z2325 109),(R (R Z7344 u16 16) u30 30),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3239⟩,⟨⟨(R u78 (R u74 Z698 74) 78),(R Z4879 u8 8),(R u78 (R u74 Z698 74) 78),(R u78 (R u74 Z698 74) 78)⟩,⟨Z1755,(R Z5779 u112 112),Z1755,Z1755⟩,⟨(R u113 Z2605 113),Z7584,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3572⟩,⟨⟨(R u82 Z1018 82),(R Z5028 u76 76),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z1962,(R Z6592 u30 30),Z1962,Z1962⟩,⟨(R Z2784 u126 126),(R Z7762 u64 64),(R Z2784 u126 126),(R Z2784 u126 126)⟩,Z3854⟩,⟨⟨(R Z1306 u81 81),Z5309,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z6977 u70 70) u88 88),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,Z2946,Z4284⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30649 ok30649)
