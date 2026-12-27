import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s29717 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087522846) (lf 57349) (lf 57349)) (node (lf 97318121824393) (lf 138549069316126) (lf 97318121824393) (lf 97318121824393)) (node (lf 729159) (lf 16376389748) (lf 729159) (lf 729159)) (node (lf 16712130743) (lf 96768029491236) (lf 16712130743) (lf 16712130743))) (node (node (lf 756688309476966532) (lf 139651064447102) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 64324987297813) (lf 9372062974519473537064) (lf 64324987297813) (lf 64324987297813)) (node (lf 1892581) (lf 6272631652368769122316) (lf 1892581) (lf 1892581)) (node (lf 3318163) (lf 855780690384846896) (lf 3318163) (lf 3318163))) (node (node (lf 12147925125) (lf 131951596797976) (lf 12147925125) (lf 12147925125)) (node (lf 175926223028272) (lf 136354475212896) (lf 175926223028272) (lf 175926223028272)) (node (lf 132506789388457) (lf 103364831641620) (lf 132506789388457) (lf 132506789388457)) (node (lf 3359035) (lf 130857453863016) (lf 3359035) (lf 3359035))) (node (node (lf 123708011454617) (lf 139646432804892) (lf 123708011454617) (lf 123708011454617)) (node (lf 15772278987) (lf 9150666030031676768320) (lf 15772278987) (lf 15772278987)) (node (lf 62129856913457) (lf 882798996190953514) (lf 62129856913457) (lf 62129856913457)) (lf 3178869))) (node (node (node (lf 1597579) (lf 107214598897704) (lf 1597579) (lf 1597579)) (node (lf 128654337392778) (lf 1144014371514466334) (lf 128654337392778) (lf 128654337392778)) (node (lf 135254830006422) (lf 792721504474628104) (lf 135254830006422) (lf 135254830006422)) (node (lf 136905708437736) (lf 1044938478649671716) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 11476885643) (lf 1117015865977405536) (lf 11476885643) (lf 11476885643)) (node (lf 1098981675319459988) (lf 131953610063916) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 7315726437) (lf 93467883945996) (lf 7315726437) (lf 7315726437)) (node (lf 3522833) (lf 8707908134668730171440) (lf 3522833) (lf 3522833))) (node (node (lf 6715326495144419672198) (lf 7379562404179991855128) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1663171) (lf 8265006135112823734324) (lf 1663171) (lf 1663171)) (node (lf 16040960235) (lf 765693304271880212) (lf 16040960235) (lf 16040960235)) (lf 3260741)) (node (node (lf 24741763391493) (lf 123157516910620) (lf 24741763391493) (lf 24741763391493)) (node (lf 44535523139599) (lf 9372062995410194464846) (lf 44535523139599) (lf 44535523139599)) (node (lf 132507057856689) (lf 11946688562) (lf 132507057856689) (lf 132507057856689)) (lf 3441021))) (node (node (node (lf 10000343173) (lf 1491107) (lf 10000343173) (lf 10000343173)) (node (lf 4362477613) (lf 9150593953745941037086) (lf 4362477613) (lf 4362477613)) (node (lf 104576584825608356753915930) (lf 7231916385199915925512) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2072701) (lf 1044938478783889446) (lf 2072701) (lf 2072701))) (node (node (lf 113260302033030) (lf 900803493189877784) (lf 113260302033030) (lf 113260302033030)) (node (lf 66524816023593) (lf 109963242962996) (lf 66524816023593) (lf 66524816023593)) (node (lf 16443547845) (lf 936852085981970444) (lf 16443547845) (lf 16443547845)) (node (lf 3473693) (lf 129754318340146) (lf 3473693) (lf 3473693))) (node (node (lf 87971199090824) (lf 9298167903037351002136) (lf 87971199090824) (lf 87971199090824)) (node (lf 15503843527) (lf 927847088569040960) (lf 15503843527) (lf 15503843527)) (node (lf 139104396091627) (lf 9932570644) (lf 139104396091627) (lf 139104396091627)) (lf 3359063)) (node (node (lf 100616656707719) (lf 1117005965339246620) (lf 100616656707719) (lf 100616656707719)) (node (lf 8781650092566125297806) (lf 122604942196748) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 68727597867123) (lf 12751994942) (lf 68727597867123) (lf 68727597867123)) (lf 83565836787736))) (node (node (node (lf 13355786375) (lf 900827139937992756) (lf 13355786375) (lf 13355786375)) (node (lf 133602945179827) (lf 7600869298665473605672) (lf 133602945179827) (lf 133602945179827)) (node (lf 1827023) (lf 8707529812508821061644) (lf 1827023) (lf 1827023)) (node (lf 14093884496544902398014) (lf 11408965674) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 3422724115) (lf 9150341748868272947224) (lf 3422724115) (lf 3422724115)) (node (lf 8523358271) (lf 113262583201856) (lf 8523358271) (lf 8523358271)) (node (lf 62129454227529) (lf 1062937482520002574) (lf 62129454227529) (lf 62129454227529)) (node (lf 3227943) (lf 936856487249707076) (lf 3227943) (lf 3227943))) (node (node (lf 10551960982613777399822) (lf 1144001175226662940) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 128106595147913) (lf 1135043457754038392) (lf 128106595147913) (lf 128106595147913)) (node (lf 132507192090831) (lf 1062939682751217700) (lf 132507192090831) (lf 132507192090831)) (lf 3178857)) (node (node (lf 31338833174537) (lf 10603560990) (lf 31338833174537) (lf 31338833174537)) (node (lf 16174948559) (lf 1004407181917274154) (lf 16174948559) (lf 16174948559)) (node (lf 16712114405) (lf 91270471270436) (lf 16712114405) (lf 16712114405)) (lf 1335324)))) (node (node (node (node (lf 77978150488493595035746308) (lf 100066498166814) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128104984289445) (lf 7379508364282998194206) (lf 128104984289445) (lf 128104984289445)) (node (lf 974931) (lf 630578718380752904) (lf 974931) (lf 974931)) (node (lf 17114783927) (lf 8707664933691781955620) (lf 17114783927) (lf 17114783927))) (node (node (lf 900812294652502148) (lf 1080969471201927232) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 103915996995733) (lf 13422362668) (lf 103915996995733) (lf 103915996995733)) (node (lf 1876131) (lf 846766899294666764) (lf 1876131) (lf 1876131)) (node (lf 3178761) (lf 11811618864) (lf 3178761) (lf 3178761))) (node (node (lf 2080579607) (lf 819754098428903448) (lf 2080579607) (lf 2080579607)) (node (lf 106115691421857) (lf 138554572243056) (lf 106115691421857) (lf 106115691421857)) (node (lf 136905372803241) (lf 1098966279941685268) (lf 136905372803241) (lf 136905372803241)) (lf 3522875)) (node (node (lf 123158188531870) (lf 13422362652) (lf 123158188531870) (lf 123158188531870)) (node (lf 15906463941) (lf 9372062987713613070400) (lf 15906463941) (lf 15906463941)) (node (lf 62129722499121) (lf 11409817642) (lf 62129722499121) (lf 62129722499121)) (lf 3375481))) (node (node (node (lf 1089541) (lf 360483) (lf 1089541) (lf 1089541)) (node (lf 26941055131661) (lf 9150449838557864919070) (lf 26941055131661) (lf 26941055131661)) (node (lf 8120901705) (lf 1044923083607834632) (lf 8120901705) (lf 8120901705)) (node (lf 16712106216) (lf 9002866882067200196644) (lf 16712106216) (lf 16712106216))) (node (node (lf 1946263557) (lf 1117024662070427760) (lf 1946263557) (lf 1946263557)) (node (lf 1107989974220161190) (lf 1080973869248479276) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 7315693637) (lf 7010555458514021908492) (lf 7315693637) (lf 7315693637)) (node (lf 3277077) (lf 130853695766576) (lf 3277077) (lf 3277077))) (node (node (lf 10330428896601853558792) (lf 9298023787849274884120) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1459221259480481796) (lf 8855337974269622157364) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16846282987) (lf 6567833605142233874452) (lf 16846282987) (lf 16846282987)) (lf 3408201)) (node (node (lf 99517145063557) (lf 900825483422728220) (lf 99517145063557) (lf 99517145063557)) (node (lf 100949364644900102929465358) (lf 9298276029010826690656) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1085498367919587504) (lf 127554087092280) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 3359103))) (node (node (node (lf 11074117765) (lf 13087801408) (lf 11074117765) (lf 11074117765)) (node (lf 62126769446953) (lf 9298275992726942973982) (lf 62126769446953) (lf 62126769446953)) (node (lf 2056395) (lf 103363220275208) (lf 2056395) (lf 2056395)) (node (lf 14020088513050675347548) (lf 792726996664057898) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 3288457225) (lf 1134990677302804504) (lf 3288457225) (lf 3288457225)) (node (lf 4228276267) (lf 136351522422836) (lf 4228276267) (lf 4228276267)) (node (lf 7047274535) (lf 8707718963693170966540) (lf 7047274535) (lf 7047274535)) (node (lf 3408159) (lf 129754989428792) (lf 3408159) (lf 3408159))) (node (node (lf 253979) (lf 9372026936926361485336) (lf 253979) (lf 253979)) (node (lf 57729796874309) (lf 927851486615552072) (lf 57729796874309) (lf 57729796874309)) (node (lf 16175177957) (lf 12617678868) (lf 16175177957) (lf 16175177957)) (lf 3318163)) (node (node (lf 1035927981128999074) (lf 1117015860944044060) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 53331750412361) (lf 14966439950) (lf 53331750412361) (lf 53331750412361)) (node (lf 112434676557187077582389300) (lf 1062963872007028816) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 100066498117656))) (node (node (node (lf 11208417415) (lf 1080971125033140276) (lf 11208417415) (lf 11208417415)) (node (lf 1089970077883973778) (lf 9371756729744811786280) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 12986944728738600517712) (lf 747685508469276684) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 140204578889967) (lf 1062952877561839658) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 10403111059) (lf 100065759035416) (lf 10403111059) (lf 10403111059)) (node (lf 140200686117047) (lf 138551351017536) (lf 140200686117047) (lf 140200686117047)) (node (lf 62129453998121) (lf 846773496498749454) (lf 62129453998121) (lf 62129453998121)) (node (lf 3195179) (lf 1044949475376562256) (lf 3195179) (lf 3195179))) (node (node (lf 105014166282395) (lf 864783491727163420) (lf 105014166282395) (lf 105014166282395)) (node (lf 128107132035209) (lf 8265042170506912530496) (lf 128107132035209) (lf 128107132035209)) (node (lf 140203773452495) (lf 792724804620124198) (lf 140203773452495) (lf 140203773452495)) (lf 3178861)) (node (node (lf 26940786647049) (lf 927828389891768350) (lf 26940786647049) (lf 26940786647049)) (node (lf 15101206729) (lf 122607358115888) (lf 15101206729) (lf 15101206729)) (node (lf 16980549813) (lf 846770199440212004) (lf 16980549813) (lf 16980549813)) (lf 12215148572)))) (node (node (node (node (lf 1335429) (lf 878307491057238046) (lf 1335429) (lf 1335429)) (node (lf 1044931881915957412) (lf 9297969747952281223198) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 974871) (lf 720654014831771656) (lf 974871) (lf 974871)) (node (lf 66528440295481) (lf 855774093315080228) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 2885804043) (lf 1135014321366990912) (lf 2885804043) (lf 2885804043)) (node (lf 134702322573461) (lf 16643981356) (lf 134702322573461) (lf 134702322573461)) (node (lf 1892515) (lf 9002749775282748817420) (lf 1892515) (lf 1892515)) (node (lf 3178765) (lf 1062952877964492848) (lf 3178765) (lf 3178765))) (node (node (lf 10671562903) (lf 9371756720948718764056) (lf 10671562903) (lf 10671562903)) (node (lf 106115624304816) (lf 139654889193596) (lf 106115624304816) (lf 106115624304816)) (node (lf 9150666052579048063144) (lf 6567779561946705330196) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3440961)) (node (node (lf 352291) (lf 16643981340) (lf 352291) (lf 352291)) (node (lf 15906513037) (lf 9150666034429723279432) (lf 15906513037) (lf 15906513037)) (node (lf 13577312604388730732592) (lf 1044931881311469616) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 3473785))) (node (node (node (lf 4630585349) (lf 13087719468) (lf 4630585349) (lf 4630585349)) (node (lf 59926403964941) (lf 9150485867354883948574) (lf 59926403964941) (lf 59926403964941)) (node (lf 761931) (lf 6493992579054663139336) (lf 761931) (lf 761931)) (node (lf 1024123) (lf 134151425392676) (lf 1024123) (lf 1024123))) (node (node (lf 1171471) (lf 1144050655733727352) (lf 1171471) (lf 1171471)) (node (lf 9076653868811560468630) (lf 1144027563506122796) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6778560549) (lf 96766418878476) (lf 6778560549) (lf 6778560549)) (node (lf 3408153) (lf 11945836594) (lf 3408153) (lf 3408153))) (node (node (lf 10330573028832560971784) (lf 9298059816646293913624) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1613957) (lf 9150512901047276126260) (lf 1613957) (lf 1613957)) (node (lf 15772246187) (lf 96766955749396) (lf 15772246187) (lf 15772246187)) (lf 3539273)) (node (node (lf 1026913085091496068) (lf 1144019866924613660) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 131405666967751) (lf 9372081028500401651824) (lf 131405666967751) (lf 131405666967751)) (node (lf 7852679219) (lf 104466222415934) (lf 7852679219) (lf 7852679219)) (lf 3473791))) (node (node (node (lf 13221798021) (lf 15033983072) (lf 13221798021) (lf 13221798021)) (node (lf 132504104607913) (lf 98967321215016) (lf 132504104607913) (lf 132504104607913)) (node (lf 8389402717) (lf 1044938476770623496) (lf 8389402717) (lf 8389402717)) (node (lf 139105067180221) (lf 9002803834970951778346) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 5435924489) (lf 6641539518842936737816) (lf 5435924489) (lf 5435924489)) (node (lf 11585104751532353863706) (lf 13423263816) (lf 11585104751532353863706) (lf 11585104751532353863706)) (node (lf 16577798375) (lf 129751768203276) (lf 16577798375) (lf 16577798375)) (node (lf 3522847) (lf 12751192120) (lf 3522847) (lf 3522847))) (node (node (lf 1279038238836817932) (lf 86864371630108) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 99135754527527676485877828) (lf 1144024268729729096) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1957999) (lf 134150351650836) (lf 1957999) (lf 1957999)) (lf 3473761)) (node (node (lf 1384489) (lf 1135043453861691420) (lf 1384489) (lf 1384489)) (node (lf 6510223439) (lf 1310803) (lf 6510223439) (lf 6510223439)) (node (lf 139104933028083) (lf 1062977066146562152) (lf 139104933028083) (lf 139104933028083)) (lf 1008895936929988632))) (node (node (node (lf 4899151881) (lf 109963377926216) (lf 4899151881) (lf 4899151881)) (node (lf 31339638579221) (lf 8855301938875533361192) (lf 31339638579221) (lf 31339638579221)) (node (lf 1585320401457315920) (lf 87970325921804) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 1148555360443547838) (lf 9003074050948594499626) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 15944596496403) (lf 1080947480969183256) (lf 15944596496403) (lf 15944596496403)) (node (lf 139650863194294) (lf 136352864600136) (lf 139650863194294) (lf 139650863194294)) (node (lf 108807751456828358694338600) (lf 12617629710) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3211569) (lf 15570796648) (lf 3211569) (lf 3211569))) (node (node (lf 8191075032088930599054) (lf 1134999473395925020) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1044949476249747592) (lf 9371846814931498893376) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1144046262788374734) (lf 1044926383753330726) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 3342701)) (node (node (lf 57727112224777) (lf 1144001175226777630) (lf 57727112224777) (lf 57727112224777)) (node (lf 1080987069898670280) (lf 1062972119552196658) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 8121147507) (lf 93469494558756) (lf 8121147507) (lf 8121147507)) (lf 109964249595932)))) (node (node (node (node (lf 1335431) (lf 1008913529518686238) (lf 1335431) (lf 1335431)) (node (lf 1400875) (lf 1008906382693105694) (lf 1400875) (lf 1400875)) (node (lf 1826967) (lf 6493920521460625080328) (lf 1826967) (lf 1826967)) (node (lf 13872496543863466033208) (lf 11006312484) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 13624254603) (lf 1144024269602144328) (lf 13624254603) (lf 13624254603)) (node (lf 134702322458773) (lf 1116991671687872556) (lf 134702322458773) (lf 134702322458773)) (node (lf 1990851) (lf 846770197829599244) (lf 1990851) (lf 1990851)) (node (lf 3408145) (lf 7674728336952530599984) (lf 3408145) (lf 3408145))) (node (node (lf 12282159251) (lf 1080963976328511512) (lf 12282159251) (lf 12282159251)) (node (lf 565315) (lf 1135007173736103988) (lf 565315) (lf 565315)) (node (lf 7449976939) (lf 8707601874500905631764) (lf 7449976939) (lf 7449976939)) (lf 3547567)) (node (node (lf 1400995) (lf 1144013269854748700) (lf 1400995) (lf 1400995)) (node (lf 129756332376204) (lf 9372062992111659581512) (lf 129756332376204) (lf 129756332376204)) (node (lf 132507192074449) (lf 103366039699506) (lf 132507192074449) (lf 132507192074449)) (lf 3219847))) (node (node (node (lf 2483200005) (lf 136347495456812) (lf 2483200005) (lf 2483200005)) (node (lf 59926403915789) (lf 9150512888952648220702) (lf 59926403915789) (lf 59926403915789)) (node (lf 679963) (lf 765686707202113544) (lf 679963) (lf 679963)) (node (lf 16980599019) (lf 96768163708966) (lf 16980599019) (lf 16980599019))) (node (node (lf 86871016292486) (lf 756688302966538264) (lf 86871016292486) (lf 86871016292486)) (node (lf 31339638497305) (lf 1144046255204073516) (lf 31339638497305) (lf 31339638497305)) (node (lf 15638241445) (lf 97865930522636) (lf 15638241445) (lf 15638241445)) (node (lf 3522841) (lf 12617924658) (lf 3522841) (lf 3522841))) (node (node (lf 720660063086346376) (lf 9298086838244058185752) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 4899528711) (lf 9150666023434607001652) (lf 4899528711) (lf 4899528711)) (node (lf 68727060930661) (lf 97866467393556) (lf 68727060930661) (lf 68727060930661)) (lf 3408207)) (node (node (lf 1324080283297005574) (lf 1135017065582231580) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 113813078204559) (lf 122604673761288) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577880243) (lf 129754989854828) (lf 16577880243) (lf 16577880243)) (lf 83567380234264))) (node (node (node (lf 2617368583) (lf 16913031292) (lf 2617368583) (lf 2617368583)) (node (lf 131954281685160) (lf 123156577386536) (lf 131954281685160) (lf 131954281685160)) (node (lf 778319) (lf 846754804666581004) (lf 778319) (lf 778319)) (node (lf 139105000063164) (lf 97867943788586) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 1225023082331226124) (lf 9371657641756916432920) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 16913006781) (lf 16644489336) (lf 16913006781) (lf 16913006781)) (node (lf 16040911015) (lf 747685508603494414) (lf 16040911015) (lf 16040911015)) (node (lf 3309861) (lf 16375513144) (lf 3309861) (lf 3309861))) (node (node (lf 1279072873654419468) (lf 900806791724777500) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 99135754527527676485861384) (lf 1117015865104990304) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 69826572574799) (lf 801730904363253796) (lf 69826572574799) (lf 69826572574799)) (lf 3162467)) (node (node (lf 57727112241189) (lf 6641584558137745408030) (lf 57727112241189) (lf 57727112241189)) (node (lf 7583965257) (lf 1004407181514620964) (lf 7583965257) (lf 7583965257)) (node (lf 139104664576181) (lf 16375873652) (lf 139104664576181) (lf 139104664576181)) (lf 1135014318682636312))) (node (node (node (lf 92919001325703) (lf 123158390030432) (lf 92919001325703) (lf 92919001325703)) (node (lf 64324987412501) (lf 8855364989270316662824) (lf 64324987412501) (lf 64324987412501)) (node (lf 843877) (lf 1044923083876270092) (lf 843877) (lf 843877)) (node (lf 3162371) (lf 8707664940288851722288) (lf 3162371) (lf 3162371))) (node (node (lf 12147925139) (lf 12215058456) (lf 12147925139) (lf 12147925139)) (node (lf 139650796011678) (lf 131955220676686) (lf 139650796011678) (lf 139650796011678)) (node (lf 132506789404841) (lf 747685509006147604) (lf 132506789404841) (lf 132506789404841)) (node (lf 3309875) (lf 9003074061943710777406) (lf 3309875) (lf 3309875))) (node (node (lf 8191210140077751713934) (lf 12214173724) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12175328513094792527882) (lf 9298086860234290741312) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 62129856946281) (lf 792727003643379754) (lf 62129856946281) (lf 62129856946281)) (lf 3375473)) (node (node (lf 57728185999369) (lf 109961766567966) (lf 57728185999369) (lf 57728185999369)) (node (lf 1605780) (lf 1827004) (lf 1605780) (lf 1605780)) (node (lf 8523800679) (lf 7010555471708161441828) (lf 8523800679) (lf 8523800679)) (lf 138551552344092))))) (node (node (node (node (node (lf 90117) (lf 810737553727979550) (lf 90117) (lf 90117)) (node (lf 128104984289447) (lf 139648580960286) (lf 128104984289447) (lf 128104984289447)) (node (lf 974937) (lf 720652915320127496) (lf 974937) (lf 974937)) (node (lf 17114783987) (lf 801730897383931940) (lf 17114783987) (lf 17114783987))) (node (node (lf 900803497552822404) (lf 900825489529700416) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11363716797751741530132) (lf 12080021548) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1925349) (lf 6493992581253686394892) (lf 1925349) (lf 1925349)) (node (lf 3326211) (lf 1044931877552980016) (lf 3326211) (lf 3326211))) (node (node (lf 810731505810817156) (lf 136349643374616) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1441187619047669808) (lf 138553498501216) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 136904835899593) (lf 936836693356052500) (lf 136904835899593) (lf 136904835899593)) (node (lf 3391803) (lf 134156257230956) (lf 3391803) (lf 3391803))) (node (node (lf 105563922088088) (lf 12080021532) (lf 105563922088088) (lf 105563922088088)) (node (lf 13893197963) (lf 9298239982621621616704) (lf 13893197963) (lf 13893197963)) (node (lf 62129856716849) (lf 1044928582776586282) (lf 62129856716849) (lf 62129856716849)) (lf 3277173))) (node (node (node (lf 1335443) (lf 900827139132686376) (lf 1335443) (lf 1335443)) (node (lf 128654337392778) (lf 7379562407478526738462) (lf 128654337392778) (lf 128654337392778)) (node (lf 6510288969) (lf 801728703729385480) (lf 6510288969) (lf 6510288969)) (node (lf 16712122612) (lf 1062952877159186468) (lf 16712122612) (lf 16712122612))) (node (node (lf 13624500363) (lf 1135030264486920288) (lf 13624500363) (lf 13624500363)) (node (lf 105015642841255) (lf 136351656640556) (lf 105015642841255) (lf 105015642841255)) (node (lf 7047258181) (lf 6567833600744187363340) (lf 7047258181) (lf 7047258181)) (node (lf 3178773) (lf 127555160834096) (lf 3178773) (lf 3178773))) (node (node (lf 1253401) (lf 7600923333064909127704) (lf 1253401) (lf 1253401)) (node (lf 1613893) (lf 8855301945472603127860) (lf 1613893) (lf 1613893)) (node (lf 16846266603) (lf 846770198366470164) (lf 16846266603) (lf 16846266603)) (lf 3293509)) (node (node (lf 88255274378863047984037892) (lf 136351656640540) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 61028331806735) (lf 9372081009808703979598) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507057660081) (lf 12617777208) (lf 132507057660081) (lf 132507057660081)) (lf 3473789))) (node (node (node (lf 11074084997) (lf 1491011) (lf 11074084997) (lf 11074084997)) (node (lf 62126769446957) (lf 9150666011339979096094) (lf 62126769446957) (lf 62126769446957)) (node (lf 1827019) (lf 7674638242969750470664) (lf 1827019) (lf 1827019)) (node (lf 1711436586065756268) (lf 12617826342) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1006739465) (lf 927825091356753944) (lf 1006739465) (lf 1006739465)) (node (lf 66524816023577) (lf 113261777895476) (lf 66524816023577) (lf 66524816023577)) (node (lf 16443547813) (lf 1044938477039058956) (lf 16443547813) (lf 16443547813)) (node (lf 3490077) (lf 134152364916786) (lf 3490077) (lf 3490077))) (node (node (lf 1269787) (lf 9371954879332323426328) (lf 1269787) (lf 1269787)) (node (lf 13893165191) (lf 1008911881861857344) (lf 13893165191) (lf 13893165191)) (node (lf 16175177963) (lf 855787293226024980) (lf 16175177963) (lf 16175177963)) (lf 3424599)) (node (node (lf 127005875314855) (lf 1135020364117164060) (lf 127005875314855) (lf 127005875314855)) (node (lf 8781650092566125265038) (lf 1004407179904008204) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68727329415221) (lf 1062957274937262148) (lf 68727329415221) (lf 68727329415221)) (lf 10939990040))) (node (node (node (lf 10134610055) (lf 1008905283517022260) (lf 10134610055) (lf 10134610055)) (node (lf 819754100241744018) (lf 8264952085320225423400) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 2089183) (lf 9002677717688710758412) (lf 2089183) (lf 2089183)) (node (lf 14093884496544365527102) (lf 882808892466692138) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10134659219) (lf 9371702677753190219800) (lf 10134659219) (lf 10134659219)) (node (lf 69823350956063) (lf 123158187999296) (lf 69823350956063) (lf 69823350956063)) (node (lf 66527500738633) (lf 1098966279539032078) (lf 66527500738633) (lf 66527500738633)) (node (lf 3309863) (lf 1044942878306795588) (lf 3309863) (lf 3309863))) (node (node (lf 10551960982613777367054) (lf 11274616860) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 128107132035269) (lf 1144050657008795768) (lf 128107132035269) (lf 128107132035269)) (node (lf 140203907735783) (lf 1098968479770247204) (lf 140203907735783) (lf 140203907735783)) (lf 3211625)) (node (node (lf 57728185999399) (lf 810734797835304990) (lf 57728185999399) (lf 57728185999399)) (node (lf 123709085573321) (lf 1099000916034355242) (lf 123709085573321) (lf 123709085573321)) (node (lf 136905641205941) (lf 6494019616045590200356) (lf 136905641205941) (lf 136905641205941)) (lf 548892)))) (node (node (node (node (lf 1106053) (lf 100066161877022) (lf 1106053) (lf 1106053)) (node (lf 128104447385737) (lf 8264952079822667284510) (lf 128104447385737) (lf 128104447385737)) (node (lf 679959) (lf 846753704886501384) (lf 679959) (lf 679959)) (node (lf 16577781943) (lf 9002812838871671652388) (lf 16577781943) (lf 16577781943))) (node (node (lf 1138699) (lf 1116998271643877440) (lf 1138699) (lf 1138699)) (node (lf 134702859460787) (lf 13825065004) (lf 134702859460787) (lf 134702859460787)) (node (lf 1925351) (lf 7010501415318493364236) (lf 1925351) (lf 1925351)) (node (lf 3211529) (lf 882808892869345328) (lf 3211529) (lf 3211529))) (node (node (lf 1677910023) (lf 7379508360984463310872) (lf 1677910023) (lf 1677910023)) (node (lf 106115691323553) (lf 139654083887216) (lf 106115691323553) (lf 106115691323553)) (node (lf 132506789159081) (lf 10738630676) (lf 132506789159081) (lf 132506789159081)) (lf 3350935)) (node (node (lf 123158188531864) (lf 13825064988) (lf 123158188531864) (lf 123158188531864)) (node (lf 15906463885) (lf 9372081002112122585152) (lf 15906463885) (lf 15906463885)) (node (lf 62129454063665) (lf 801737501433020464) (lf 62129454063665) (lf 62129454063665)) (lf 3408249))) (node (node (node (lf 872488965) (lf 1335340) (lf 872488965) (lf 872488965)) (node (lf 59926672416811) (lf 9371810767442782191646) (lf 59926672416811) (lf 59926672416811)) (node (lf 5973286937) (lf 1062937482117349384) (lf 5973286937) (lf 5973286937)) (node (lf 2056315) (lf 104464611000356) (lf 2056315) (lf 2056315))) (node (node (lf 3020136461) (lf 1135039060579942512) (lf 3020136461) (lf 3020136461)) (node (lf 1107989974220161174) (lf 1117002666804314156) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 7315693605) (lf 7674638245168773726220) (lf 7315693605) (lf 7315693605)) (node (lf 3293461) (lf 134152230699056) (lf 3293461) (lf 3293461))) (node (node (lf 10330573011789929414664) (lf 7600959361861928157208) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1646789) (lf 9298059832039456702516) (lf 1646789) (lf 1646789)) (node (lf 16040943819) (lf 792714902036152340) (lf 16040943819) (lf 16040943819)) (lf 3424585)) (node (node (lf 125906229469349) (lf 927847081589604380) (lf 125906229469349) (lf 125906229469349)) (node (lf 100949364644900102929432590) (lf 9372063005305799114848) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1085498367919390896) (lf 129753110380600) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 3383707))) (node (node (node (lf 13221601413) (lf 13423370312) (lf 13221601413) (lf 13221601413)) (node (lf 7583703081) (lf 9372062969021915398174) (lf 7583703081) (lf 7583703081)) (node (lf 1663131) (lf 9127264264) (lf 1663131) (lf 1663131)) (node (lf 1711436585663037532) (lf 846773498377797674) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 5435940873) (lf 1143997876691763224) (lf 5435940873) (lf 5435940873)) (node (lf 1414197357364789274) (lf 138550545711156) (lf 1414197357364789274) (lf 1414197357364789274)) (node (lf 7449927719) (lf 9002866868873060663308) (lf 7449927719) (lf 7449927719)) (node (lf 3440927) (lf 134153036005432) (lf 3440927) (lf 3440927))) (node (node (lf 10671579283) (lf 9372062965723380514840) (lf 10671579283) (lf 10671579283)) (node (lf 44535120437257) (lf 1008916279908368456) (lf 44535120437257) (lf 44535120437257)) (node (lf 16980517101) (lf 104463537258516) (lf 16980517101) (lf 16980517101)) (lf 3375457)) (node (node (lf 1035920284480454790) (lf 1117024657037197340) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 62127843434569) (lf 122606553661476) (lf 62127843434569) (lf 62127843434569)) (node (lf 13724918087124272316468) (lf 1071971071261786192) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 864780748853870616))) (node (node (node (lf 13356032135) (lf 1144021519816441908) (lf 13356032135) (lf 13356032135)) (node (lf 1089971177395601554) (lf 864791195288076328) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 12986944728738600517712) (lf 765699906978791436) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 140204578889919) (lf 12617859114) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 12013723795) (lf 900803493190008856) (lf 12013723795) (lf 12013723795)) (node (lf 140200686117023) (lf 139650862661696) (lf 140200686117023) (lf 140200686117023)) (node (lf 108807751488355205487820872) (lf 96766553096206) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3244331) (lf 1062963873886077008) (lf 3244331) (lf 3244331))) (node (node (lf 88521357582479) (lf 927833887449874460) (lf 88521357582479) (lf 88521357582479)) (node (lf 1044949476249747652) (lf 8855337980866691924032) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 9372026984762366017742) (lf 801732003874881574) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3195245)) (node (node (lf 57727649128485) (lf 1008893184392396830) (lf 57727649128485) (lf 57727649128485)) (node (lf 16174948553) (lf 1004407182319927344) (lf 16174948553) (lf 16174948553)) (node (lf 16443547829) (lf 7010528450110397169700) (lf 16443547829) (lf 16443547829)) (lf 13087719452)))) (node (node (node (node (lf 1597573) (lf 900809546275553310) (lf 1597573) (lf 1597573)) (node (lf 1044928033423917192) (lf 9371756724247253647390) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 103367511432038938879508502) (lf 846754804398145544) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 66528306077753) (lf 1044925280483213348) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 9597722763) (lf 1008916280780783688) (lf 9597722763) (lf 9597722763)) (node (lf 103915996881045) (lf 16912449580) (lf 103915996881045) (lf 103915996881045)) (node (lf 1990891) (lf 90169349013516) (lf 1990891) (lf 1990891)) (node (lf 3244301) (lf 12617908272) (lf 3244301) (lf 3244301))) (node (node (lf 10268893319) (lf 864791194214334488) (lf 10268893319) (lf 10268893319)) (node (lf 106115624304800) (lf 864791196093382708) (lf 106115624304800) (lf 106115624304800)) (node (lf 8855486620552901755048) (lf 738671706507608084) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3473729)) (node (node (lf 417827) (lf 16912449564) (lf 417827) (lf 417827)) (node (lf 15906414733) (lf 9298239987019668127816) (lf 15906414733) (lf 15906414733)) (node (lf 132507192107241) (lf 1062946279820984368) (lf 132507192107241) (lf 132507192107241)) (lf 3506553))) (node (node (node (lf 1409392645) (lf 123156241842220) (lf 1409392645) (lf 1409392645)) (node (lf 26941055082509) (lf 9298059819944828796958) (lf 26941055082509) (lf 26941055082509)) (node (lf 1007709) (lf 8707601867903835865096) (lf 1007709) (lf 1007709)) (node (lf 1040507) (lf 792724797640802342) (lf 1040507) (lf 1040507))) (node (node (lf 5301854223) (lf 1144050657881211000) (lf 5301854223) (lf 5301854223)) (node (lf 35737953542185) (lf 1080987063388209196) (lf 35737953542185) (lf 35737953542185)) (node (lf 15906709733) (lf 801717703244398604) (lf 15906709733) (lf 15906709733)) (node (lf 3424537) (lf 855787295239290930) (lf 3424537) (lf 3424537))) (node (node (lf 88520954929301) (lf 9371846792941266337816) (lf 88520954929301) (lf 88520954929301)) (node (lf 1630279) (lf 8855446060660679245876) (lf 1630279) (lf 1630279)) (node (lf 9224444023324234301610) (lf 801722101290909716) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3244363)) (node (node (lf 8412526037914533249156) (lf 927851479636181020) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 114912858267791) (lf 9372081032898448162936) (lf 114912858267791) (lf 114912858267791)) (node (lf 16846332147) (lf 107764757299268) (lf 16846332147) (lf 16846332147)) (lf 3506559))) (node (node (node (lf 1105927) (lf 16107724912) (lf 1105927) (lf 1105927)) (node (lf 12886352040) (lf 12215189544) (lf 12886352040) (lf 12886352040)) (node (lf 6510321693) (lf 12617580552) (lf 6510321693) (lf 6510321693)) (node (lf 139104664527037) (lf 96768432144426) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 5436219405) (lf 819742003800817688) (lf 5436219405) (lf 5436219405)) (node (lf 139101174472885) (lf 13825917006) (lf 139101174472885) (lf 139101174472885)) (node (lf 15638257863) (lf 134149814779916) (lf 15638257863) (lf 15638257863)) (node (lf 3178789) (lf 15570108472) (lf 3178789) (lf 3178789))) (node (node (lf 10478164980977407000588) (lf 10603446300) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 99135164195684672269221896) (lf 1117005969500340302) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 69826572574827) (lf 747687708834709540) (lf 69826572574827) (lf 69826572574827)) (lf 3490145)) (node (node (lf 26940786663461) (lf 1144050653250650140) (lf 26940786663461) (lf 26940786663461)) (node (lf 7583965263) (lf 1826976) (lf 7583965263) (lf 7583965263)) (node (lf 16712114419) (lf 1099005863165591656) (lf 16712114419) (lf 16712114419)) (lf 1008913529116033048))) (node (node (node (lf 4899282953) (lf 109964250497096) (lf 4899282953) (lf 4899282953)) (node (lf 64325255864371) (lf 8265042157312772997160) (lf 64325255864371) (lf 64325255864371)) (node (lf 15101313232) (lf 103364831576076) (lf 15101313232) (lf 15101313232)) (node (lf 1148555359906676926) (lf 129753781469226) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 29139004497941) (lf 1116976278525018136) (lf 29139004497941) (lf 29139004497941)) (node (lf 1144019871287656606) (lf 138551887888456) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 108807751488355205487591464) (lf 104463134605326) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3244337) (lf 15839232108) (lf 3244337) (lf 3244337))) (node (node (lf 8191210140627843104918) (lf 1144006672784883740) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1044949476249731208) (lf 8265069192104676802624) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1144046262788341966) (lf 1062940782262845478) (lf 1144046262788341966) (lf 1144046262788341966)) (lf 3162479)) (node (node (lf 31339370061833) (lf 98966650126366) (lf 31339370061833) (lf 31339370061833)) (node (lf 680003) (lf 14966734898) (lf 680003) (lf 680003)) (node (lf 8523817079) (lf 6567833613938326896676) (lf 8523817079) (lf 8523817079)) (lf 123158389325852)))) (node (node (node (node (lf 1597575) (lf 1134996726899245086) (lf 1597575) (lf 1597575)) (node (lf 10994736873683535806474) (lf 1080963976731164702) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 2023623) (lf 738678308946083848) (lf 2023623) (lf 2023623)) (node (lf 113643491687329514818043960) (lf 855787294299766820) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10403045515) (lf 1008919579315667022) (lf 10403045515) (lf 10403045515)) (node (lf 846776247694688404) (lf 1144013269854748716) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1990819) (lf 7010528436916257636364) (lf 1990819) (lf 1990819)) (node (lf 3440913) (lf 8560172052492199690288) (lf 3440913) (lf 3440913))) (node (node (lf 10671546503) (lf 1116992773347541016) (lf 10671546503) (lf 10671546503)) (node (lf 614467) (lf 1144014372990861364) (lf 614467) (lf 614467)) (node (lf 7315742795) (lf 9002749779680795328532) (lf 7315742795) (lf 7315742795)) (lf 3178821)) (node (node (lf 1466531) (lf 105565330604060) (lf 1466531) (lf 1466531)) (node (lf 129755929673868) (lf 9372081006510169096264) (lf 129755929673868) (lf 129755929673868)) (node (lf 132507192074417) (lf 936846589766008882) (lf 132507192074417) (lf 132507192074417)) (lf 3375485))) (node (node (node (lf 4630683653) (lf 12080930868) (lf 4630683653) (lf 4630683653)) (node (lf 1450033) (lf 9298086841542593069086) (lf 1450033) (lf 1450033)) (node (lf 1007691) (lf 846770197561163784) (lf 1007691) (lf 1007691)) (node (lf 17114816755) (lf 103365233541158) (lf 17114816755) (lf 17114816755))) (node (node (lf 927828394254614662) (lf 10200776728) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 66524279119913) (lf 1144050653250650156) (lf 66524279119913) (lf 66524279119913)) (node (lf 16443613413) (lf 855760899175546892) (lf 16443613413) (lf 16443613413)) (node (lf 3375389) (lf 104465550524466) (lf 3375389) (lf 3375389))) (node (node (lf 87971199107220) (lf 9371873814539030609944) (lf 87971199107220) (lf 87971199107220)) (node (lf 13893181639) (lf 9372026952319524274228) (lf 13893181639) (lf 13893181639)) (node (lf 68727060930605) (lf 103364025581588) (lf 68727060930605) (lf 68727060930605)) (lf 3440975)) (node (node (lf 1324114368224616482) (lf 1144024264971190300) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 131405532684431) (lf 1004384090159480844) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846315699) (lf 134153036365940) (lf 16846315699) (lf 16846315699)) (lf 107212584484888))) (node (node (node (lf 9597689991) (lf 17047249022) (lf 9597689991) (lf 9597689991)) (node (lf 1466419) (lf 138549740404776) (lf 1466419) (lf 1466419)) (node (lf 1040479) (lf 720657313635139596) (lf 1040479) (lf 1040479)) (node (lf 139104597409980) (lf 103365501976618) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 1225023082331226120) (lf 92369177608216) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 16912982196) (lf 16912924796) (lf 16912982196) (lf 16912982196)) (node (lf 16577781927) (lf 765699907113009166) (lf 16577781927) (lf 16577781927)) (node (lf 3326245) (lf 1062953978281427006) (lf 3326245) (lf 3326245))) (node (node (lf 1302559) (lf 1080950779503951900) (lf 1302559) (lf 1302559)) (node (lf 128106595147973) (lf 1135030263614505056) (lf 128106595147973) (lf 128106595147973)) (node (lf 69826438291535) (lf 90170691354660) (lf 69826438291535) (lf 69826438291535)) (lf 3195235)) (node (node (lf 31339370061863) (lf 819747501761691678) (lf 31339370061863) (lf 31339370061863)) (node (lf 7584096337) (lf 1062972118612672548) (lf 7584096337) (lf 7584096337)) (node (lf 139104933028069) (lf 6494001601647080685604) (lf 139104933028069) (lf 139104933028069)) (lf 1144021517937393688))) (node (node (node (lf 110511187370119) (lf 136352529563768) (lf 110511187370119) (lf 110511187370119)) (node (lf 31339638464533) (lf 9371954888128416448552) (lf 31339638464533) (lf 31339638464533)) (node (lf 876647) (lf 1062937482385784844) (lf 876647) (lf 876647)) (node (lf 3187075) (lf 9002812845468741419056) (lf 3187075) (lf 3187075))) (node (node (lf 99516071190661) (lf 105563317338136) (lf 99516071190661) (lf 99516071190661)) (node (lf 1581121) (lf 136353267253326) (lf 1581121) (lf 1581121)) (node (lf 136904835915977) (lf 765699907515662356) (lf 136904835915977) (lf 136904835915977)) (node (lf 3391797) (lf 129755123646526) (lf 3391797) (lf 3391797))) (node (node (lf 106113677910169) (lf 123151745122332) (lf 106113677910169) (lf 106113677910169)) (node (lf 1695947) (lf 9371873836529263165504) (lf 1695947) (lf 1695947)) (node (lf 62129856946257) (lf 801734202898137130) (lf 62129856946257) (lf 62129856946257)) (lf 3441009)) (node (node (lf 97318121824421) (lf 123155906297886) (lf 97318121824421) (lf 97318121824421)) (node (lf 1998996) (lf 1062972120357503038) (lf 1998996) (lf 1998996)) (node (lf 16712130803) (lf 8560081973902582349860) (lf 16712130803) (lf 16712130803)) (lf 139651063988252))))) (node (node (node (node (node (lf 90119) (lf 878300893987373086) (lf 90119) (lf 90119)) (node (lf 128104447402121) (lf 819754098831556638) (lf 128104447402121) (lf 128104447402121)) (node (lf 729111) (lf 6051162634893771505672) (lf 729111) (lf 729111)) (node (lf 16577880247) (lf 846774597486788644) (lf 16577880247) (lf 16577880247))) (node (node (lf 900812293645844612) (lf 927847087293972544) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 11363716797751741415444) (lf 1490988) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1990885) (lf 6567779557548658819084) (lf 1990885) (lf 1990885)) (node (lf 3350935) (lf 1062946276330897456) (lf 3350935) (lf 3350935))) (node (node (lf 1237015) (lf 138548666662936) (lf 1237015) (lf 1237015)) (node (lf 175926222979120) (lf 139653010145376) (lf 175926222979120) (lf 175926222979120)) (node (lf 136904835899561) (lf 1044923084413141012) (lf 136904835899561) (lf 136904835899561)) (lf 3440955)) (node (node (lf 123156108132504) (lf 1490972) (lf 123156108132504) (lf 123156108132504)) (node (lf 14027415749) (lf 9372026958916594040896) (lf 14027415749) (lf 14027415749)) (node (lf 62129722695761) (lf 1062942981286101034) (lf 62129722695761) (lf 62129722695761)) (lf 3342709))) (node (node (node (lf 1597587) (lf 1008913530189774888) (lf 1597587) (lf 1597587)) (node (lf 128654337392778) (lf 7600923336363444011038) (lf 128654337392778) (lf 128654337392778)) (node (lf 8120967257) (lf 87970057486344) (lf 8120967257) (lf 8120967257)) (node (lf 136905708437736) (lf 1098981674178215972) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1155085) (lf 1144037463741677664) (lf 1155085) (lf 1155085)) (node (lf 100617327796375) (lf 139650191573036) (lf 100617327796375) (lf 100617327796375)) (node (lf 7047258149) (lf 792710503989641228) (lf 7047258149) (lf 7047258149)) (node (lf 3195157) (lf 9003074054247129382960) (lf 3195157) (lf 3195157))) (node (node (lf 31337759301641) (lf 8855301930079440338968) (lf 31337759301641) (lf 31337759301641)) (node (lf 1459221259681833026) (lf 9150449850652492824628) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 15906726091) (lf 8707628896098669903892) (lf 15906726091) (lf 15906726091)) (lf 3342661)) (node (node (lf 88255274414891845003001860) (lf 138550679928860) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 100949364644900102929465414) (lf 9150666047623862812768) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132506789224625) (lf 104464342564920) (lf 132506789224625) (lf 132506789224625)) (lf 3506557))) (node (node (node (lf 13221568645) (lf 1597622) (lf 13221568645) (lf 13221568645)) (node (lf 7583703085) (lf 9298239963929923944478) (lf 7583703085) (lf 7583703085)) (node (lf 2056415) (lf 8560081958509419560968) (lf 2056415) (lf 2056415)) (node (lf 1711436586065756252) (lf 104464745218086) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 3288457229) (lf 1080947480969052184) (lf 3288457229) (lf 3288457229)) (node (lf 66524279021593) (lf 123157382692916) (lf 66524279021593) (lf 66524279021593)) (node (lf 15369543845) (lf 1062952875548573708) (lf 15369543845) (lf 15369543845)) (node (lf 3522845) (lf 104466221613112) (lf 3522845) (lf 3522845))) (node (node (lf 2080612379) (lf 9150666008041444212760) (lf 2080612379) (lf 2080612379)) (node (lf 8486430125394151096454) (lf 1116998272918945856) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16980484331) (lf 1062952876085444628) (lf 16980484331) (lf 16980484331)) (lf 3359067)) (node (node (lf 127005875298439) (lf 1144027563506122780) (lf 127005875298439) (lf 127005875298439)) (node (lf 8781650092016033906830) (lf 122606285078542) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727597867109) (lf 13154648132) (lf 68727597867109) (lf 68727597867109)) (lf 13087473688))) (node (node (node (lf 11208351879) (lf 1008913530995081268) (lf 11208351879) (lf 11208351879)) (node (lf 1089971177462849698) (lf 8855247895680004816936) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 1826975) (lf 81373255860236) (lf 1826975) (lf 1826975)) (node (lf 14093884494345342271550) (lf 936852087995236394) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 10403094675) (lf 10200907800) (lf 10403094675) (lf 10403094675)) (node (lf 8523341855) (lf 131954281152576) (lf 8523341855) (lf 8523341855)) (node (lf 66528037642313) (lf 10738581518) (lf 66528037642313) (lf 66528037642313)) (node (lf 3326247) (lf 1062957276816310340) (lf 3326247) (lf 3326247))) (node (node (lf 86441664369572064459407374) (lf 810740295393411100) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 114912455598217) (lf 1144052856032051324) (lf 114912455598217) (lf 114912455598217)) (node (lf 140203907735759) (lf 11007164452) (lf 140203907735759) (lf 140203907735759)) (lf 3309929)) (node (node (lf 57727112241161) (lf 100066161688606) (lf 57727112241161) (lf 57727112241161)) (node (lf 132505178595529) (lf 14966669354) (lf 132505178595529) (lf 132505178595529)) (node (lf 16712114357) (lf 6567806592340562624548) (lf 16712114357) (lf 16712114357)) (lf 1597468)))) (node (node (node (node (lf 1138821) (lf 107214598815774) (lf 1138821) (lf 1138821)) (node (lf 128104984289417) (lf 8855247890182446678046) (lf 128104984289417) (lf 128104984289417)) (node (lf 974919) (lf 8707493781512778776584) (lf 974919) (lf 974919)) (node (lf 9372063017957968363702) (lf 97867541135396) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1006739467) (lf 1116999922857476160) (lf 1006739467) (lf 1006739467)) (node (lf 99517816152213) (lf 15033172012) (lf 99517816152213) (lf 99517816152213)) (node (lf 1990887) (lf 7674584201973245181964) (lf 1990887) (lf 1990887)) (node (lf 3293449) (lf 936852088397889584) (lf 3293449) (lf 3293449))) (node (node (lf 2080563219) (lf 8855247886883911794712) (lf 2080563219) (lf 2080563219)) (node (lf 106115557105825) (lf 138555109113976) (lf 106115557105825) (lf 106115557105825)) (node (lf 136904835670185) (lf 6272631656766815633428) (lf 136904835670185) (lf 136904835670185)) (lf 3375425)) (node (node (lf 303139) (lf 15033171996) (lf 303139) (lf 303139)) (node (lf 15906513093) (lf 9371873840927309676616) (lf 15906513093) (lf 15906513093)) (node (lf 13577312605488510795824) (lf 96767761121328) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3424633))) (node (node (node (lf 1409359877) (lf 1597484) (lf 1409359877) (lf 1409359877)) (node (lf 24741897609229) (lf 7600959365160463040542) (lf 24741897609229) (lf 24741897609229)) (node (lf 8120901657) (lf 1098966279136378888) (lf 8120901657) (lf 8120901657)) (node (lf 8523849851) (lf 9003074047650059616292) (lf 8523849851) (lf 8523849851))) (node (node (lf 9887652997285959254020) (lf 1144046259834699888) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1107986125593821334) (lf 1144024264971190316) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 7852564549) (lf 8707655913298387664908) (lf 7852564549) (lf 7852564549)) (node (lf 3326229) (lf 1062947375842525234) (lf 3326229) (lf 3326229))) (node (node (lf 10330573028832560988180) (lf 8855337958876459368472) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 15369576645) (lf 9371846808334429126708) (lf 15369576645) (lf 15369576645)) (node (lf 16040943787) (lf 8707655917696434176020) (lf 16040943787) (lf 16040943787)) (lf 3457353)) (node (node (lf 810740302977712260) (lf 1080969471201902620) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 100949364644899552838074382) (lf 9298276037806919712880) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1085498367650955440) (lf 134151156957240) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 3408255))) (node (node (node (lf 11074183301) (lf 13826023502) (lf 11074183301) (lf 11074183301)) (node (lf 7583834161) (lf 9372080983420424912926) (lf 7583834161) (lf 7583834161)) (node (lf 2056347) (lf 882808890184990728) (lf 2056347) (lf 2056347)) (node (lf 139105067245805) (lf 7010555475006696325162) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 5436219407) (lf 711652306961285144) (lf 5436219407) (lf 5436219407)) (node (lf 1414197357364723738) (lf 139650057355316) (lf 1414197357364723738) (lf 1414197357364723738)) (node (lf 108203214782563847118569510) (lf 104463000387596) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3473695) (lf 1540152) (lf 3473695) (lf 3473695))) (node (node (lf 10671579275) (lf 9372080980121890029592) (lf 10671579275) (lf 10671579275)) (node (lf 57729259970569) (lf 1117002670965456968) (lf 57729259970569) (lf 57729259970569)) (node (lf 16980484325) (lf 9003074038853966594068) (lf 16980484325) (lf 16980484325)) (lf 3408225)) (node (node (lf 8486322021408760414342) (lf 1135039055815114780) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5436465225) (lf 122606956314666) (lf 5436465225) (lf 5436465225)) (node (lf 13724936101522781798452) (lf 1098992669026058320) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 878307490654584856))) (node (node (node (lf 1122313) (lf 105565331415104) (lf 1122313) (lf 1122313)) (node (lf 1482805) (lf 1008906383364194344) (lf 1482805) (lf 1482805)) (node (lf 1585320401457348696) (lf 792721504743063564) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 140204578824383) (lf 8707718980185845383210) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 12013756563) (lf 927825091356885016) (lf 12013756563) (lf 12013756563)) (node (lf 140200551833759) (lf 123158724870216) (lf 140200551833759) (lf 140200551833759)) (node (lf 108807751488355205487820840) (lf 936852086116188174) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3326251) (lf 13960183888) (lf 3326251) (lf 3326251))) (node (node (lf 105014166282391) (lf 1008898681950502940) (lf 105014166282391) (lf 105014166282391)) (node (lf 936859236700815496) (lf 9150485886046581620800) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1144046262788374758) (lf 91270202982438) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3244397)) (node (node (lf 31338833158153) (lf 1080950779504066590) (lf 31338833158153) (lf 31338833158153)) (node (lf 16175079633) (lf 1099000916437008432) (lf 16175079633) (lf 16175079633)) (node (lf 9298276040563618513076) (lf 8707628904894762926116) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 105564055535644)))) (node (node (node (node (lf 1138823) (lf 900827138461597726) (lf 1138823) (lf 1138823)) (node (lf 1044931881915957384) (lf 864791194616987678) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1827015) (lf 78074452492296) (lf 1827015) (lf 1827015)) (node (lf 13872496543863466164312) (lf 1062939679261130788) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10403029131) (lf 1117002671837872200) (lf 10403029131) (lf 10403029131)) (node (lf 134702859460773) (lf 17046683692) (lf 134702859460773) (lf 134702859460773)) (node (lf 1925315) (lf 6494019602851450667020) (lf 1925315) (lf 1925315)) (node (lf 3293453) (lf 8707718983484380266544) (lf 3293453) (lf 3293453))) (node (node (lf 12282175639) (lf 900819991233363992) (lf 12282175639) (lf 12282175639)) (node (lf 106115624206496) (lf 1008906384169500724) (lf 106115624206496) (lf 106115624206496)) (node (lf 9150666052579047833768) (lf 846766899831537684) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3506497)) (node (node (lf 1351843) (lf 17046683676) (lf 1351843) (lf 1351843)) (node (lf 129756332376260) (lf 9372026963314640552008) (lf 129756332376260) (lf 129756332376260)) (node (lf 132507192107217) (lf 1098975076840013872) (lf 132507192107217) (lf 132507192107217)) (lf 3539321))) (node (node (node (lf 2483134469) (lf 123158389325868) (lf 2483134469) (lf 2483134469)) (node (lf 59926672416805) (lf 9371846796239801221150) (lf 59926672416805) (lf 59926672416805)) (node (lf 761883) (lf 90169080578056) (lf 761883) (lf 761883)) (node (lf 17114833147) (lf 846773498109362214) (lf 17114833147) (lf 17114833147))) (node (node (lf 113810124955787) (lf 1144052856904466556) (lf 113810124955787) (lf 113810124955787)) (node (lf 35737953542169) (lf 1117015860944044076) (lf 35737953542169) (lf 35737953542169)) (node (lf 16443580645) (lf 846774595876175884) (lf 16443580645) (lf 16443580645)) (node (lf 3473689) (lf 1044938479589195826) (lf 3473689) (lf 3473689))) (node (node (lf 88520954929289) (lf 8855364980474223640600) (lf 88520954929289) (lf 88520954929289)) (node (lf 5302198343) (lf 9150593965840568942644) (lf 5302198343) (lf 5302198343)) (node (lf 1941613) (lf 7010564470111323176980) (lf 1941613) (lf 1941613)) (lf 3342667)) (node (node (lf 1026919682161262724) (lf 1080973869248479260) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 131405666967695) (lf 1004392885984198664) (lf 131405666967695) (lf 131405666967695)) (node (lf 16443662515) (lf 114361827065936) (lf 16443662515) (lf 16443662515)) (lf 3539327))) (node (node (node (lf 1006706695) (lf 16644595832) (lf 1006706695) (lf 1006706695)) (node (lf 16107577512) (lf 105564391079976) (lf 16107577512) (lf 16107577512)) (node (lf 8389369885) (lf 114358336749576) (lf 8389369885) (lf 8389369885)) (node (lf 139105000128748) (lf 846774597889441834) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 5436219401) (lf 8855148807692109463576) (lf 5436219401) (lf 5436219401)) (node (lf 12886450356) (lf 15033876576) (lf 12886450356) (lf 12886450356)) (node (lf 15638257831) (lf 720657313769357326) (lf 15638257831) (lf 15638257831)) (node (lf 3195173) (lf 1099008059235991608) (lf 3195173) (lf 3195173))) (node (node (lf 1279072873654468628) (lf 100066161573916) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 99135754527523827993837576) (lf 1135020368009855054) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 62129856929871) (lf 765702107344224292) (lf 62129856929871) (lf 62129856929871)) (lf 3514795)) (node (node (lf 31338833174565) (lf 1144052852273938460) (lf 31338833174565) (lf 31338833174565)) (node (lf 62128917192777) (lf 1004399484933111844) (lf 62128917192777) (lf 62128917192777)) (node (lf 136905641320629) (lf 15570567272) (lf 136905641320629) (lf 136905641320629)) (lf 1080971123154092056))) (node (node (node (lf 40134926082057) (lf 113261912809550) (lf 40134926082057) (lf 40134926082057)) (node (lf 29140480991253) (lf 9150485872852442087464) (lf 29140480991253) (lf 29140480991253)) (node (lf 123709957996704) (lf 855771899526365196) (lf 123709957996704) (lf 123709957996704)) (node (lf 1148553160883421374) (lf 134151828045866) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 10182836929063844724740) (lf 1143997876691894296) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 139650863194270) (lf 139651399532616) (lf 139650863194270) (lf 139650863194270)) (node (lf 108807751488355205353373736) (lf 130851414065166) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3162419) (lf 15973449838) (lf 3162419) (lf 3162419))) (node (node (lf 8191210140627843104910) (lf 360476) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1663051) (lf 8855365002464456196160) (lf 1663051) (lf 1663051)) (node (lf 1144045712696983758) (lf 1098969579281874982) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 3285391)) (node (node (lf 57728186064937) (lf 12215107614) (lf 57728186064937) (lf 57728186064937)) (node (lf 16443285653) (lf 129757338239032) (lf 16443285653) (lf 16443285653)) (node (lf 8121147495) (lf 792723698129174564) (lf 8121147495) (lf 8121147495)) (lf 131954482479132)))) (node (node (node (node (lf 1204363) (lf 1135014319085289502) (lf 1204363) (lf 1204363)) (node (lf 11476942986) (lf 1116992773750194206) (lf 11476942986) (lf 11476942986)) (node (lf 1630359) (lf 747685508200841224) (lf 1630359) (lf 1630359)) (node (lf 13872496543862660726840) (lf 882808892064038948) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 11476787339) (lf 1080987066810892384) (lf 11476787339) (lf 11476787339)) (node (lf 1098981675319574692) (lf 109963377180716) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 8929278100447367282850) (lf 8707628891700623392780) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3457297) (lf 8560226095687728234544) (lf 3457297) (lf 3457297))) (node (node (lf 12282224791) (lf 1135007171857055768) (lf 12282224791) (lf 12282224791)) (node (lf 1614019) (lf 7379562419573154644020) (lf 1614019) (lf 1614019)) (node (lf 7315742763) (lf 90169885884436) (lf 7315742763) (lf 7315742763)) (lf 3195205)) (node (node (lf 1351717) (lf 109963377180700) (lf 1351717) (lf 1351717)) (node (lf 129756332327052) (lf 9372026966613175435342) (lf 129756332327052) (lf 129756332327052)) (node (lf 132507191877809) (lf 1044932980823097394) (lf 132507191877809) (lf 132507191877809)) (lf 3391869))) (node (node (node (lf 4630814725) (lf 13087703092) (lf 4630814725) (lf 4630814725)) (node (lf 35737416605737) (lf 9371873817837565493278) (lf 35737416605737) (lf 35737416605737)) (node (lf 614427) (lf 6567833598545164107784) (lf 614427) (lf 614427)) (node (lf 17114816747) (lf 1044926379994841126) (lf 17114816747) (lf 17114816747))) (node (node (lf 113259295359110) (lf 100065758904344) (lf 113259295359110) (lf 113259295359110)) (node (lf 66524279119897) (lf 12215287860) (lf 66524279119897) (lf 66524279119897)) (node (lf 15906676933) (lf 1062926485121597452) (lf 15906676933) (lf 15906676933)) (node (lf 3391773) (lf 127555295051826) (lf 3391773) (lf 3391773))) (node (node (lf 84122707067016) (lf 8855446045267516456984) (lf 84122707067016) (lf 84122707067016)) (node (lf 15503794375) (lf 9372080995515052818484) (lf 15503794375) (lf 15503794375)) (node (lf 13429788193594314408036) (lf 1062930883168108564) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3457359)) (node (node (lf 10847144904496058220550) (lf 1008919572671741980) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8781650092566125297862) (lf 122606285062156) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1126035163149394098) (lf 1540256) (lf 1126035163149394098) (lf 1126035163149394098)) (lf 878288798956634136))) (node (node (node (lf 10134560903) (lf 107214598996020) (lf 10134560903) (lf 10134560903)) (node (lf 11289920812058490978322) (lf 139649252048936) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 778271) (lf 6051198665889813790732) (lf 778271) (lf 778271)) (node (lf 2089087) (lf 1062942977796014122) (lf 2089087) (lf 2089087))) (node (node (lf 1225023082331209736) (lf 6641584554839210524696) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 1564735) (lf 17047142526) (lf 1564735) (lf 1564735)) (node (lf 15503777959) (lf 792721504877281294) (lf 15503777959) (lf 15503777959)) (node (lf 3162407) (lf 1098982775300456510) (lf 3162407) (lf 3162407))) (node (node (lf 10551960965571011592206) (lf 1116979577059786780) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 110514274869385) (lf 1144037462869262432) (lf 110514274869385) (lf 110514274869385)) (node (lf 13503521126143666995278) (lf 103365100175396) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 3228003)) (node (node (lf 26940786663433) (lf 9150341752166807830558) (lf 26940786663433) (lf 26940786663433)) (node (lf 14027448521) (lf 14966620196) (lf 14027448521) (lf 14027448521)) (node (lf 16980582645) (lf 747687701855387684) (lf 16980582645) (lf 16980582645)) (lf 107212987154460))) (node (node (node (lf 92919001325701) (lf 138551552819324) (lf 92919001325701) (lf 92919001325701)) (node (lf 64325255864357) (lf 9298239969427482083368) (lf 64325255864357) (lf 64325255864357)) (node (lf 942183) (lf 1098966279404814348) (lf 942183) (lf 942183)) (node (lf 3195139) (lf 97868346441776) (lf 3195139) (lf 3195139))) (node (node (lf 10268876933) (lf 109961363914776) (lf 10268876933) (lf 10268876933)) (node (lf 35738356228145) (lf 138552290541646) (lf 35738356228145) (lf 35738356228145)) (node (lf 136904835915945) (lf 792721505279934484) (lf 136904835915945) (lf 136904835915945)) (node (lf 3424565) (lf 127557308317776) (lf 3424565) (lf 3424565))) (node (node (lf 123705863954585) (lf 131948911886364) (lf 123705863954585) (lf 123705863954585)) (node (lf 1925323) (lf 8855446067257749012544) (lf 1925323) (lf 1925323)) (node (lf 62129856946225) (lf 93469226237994) (lf 62129856946225) (lf 62129856946225)) (lf 3457393)) (node (node (lf 92919941079177) (lf 131951999451166) (lf 92919941079177) (lf 92919941079177)) (node (lf 16376168596) (lf 14966833214) (lf 16376168596) (lf 16376168596)) (node (lf 17114800375) (lf 8707655926492527198244) (lf 17114800375) (lf 17114800375)) (lf 107212987269150))))) (node (node (node (node (node (lf 155655) (lf 100066161614878) (lf 155655) (lf 155655)) (node (lf 97318121808009) (lf 7084360459103108497438) (lf 97318121808009) (lf 97318121808009)) (node (lf 680007) (lf 6493884492663606050824) (lf 680007) (lf 680007)) (node (lf 17114783975) (lf 7010564478907416199204) (lf 17114783975) (lf 17114783975))) (node (node (lf 900812294652502150) (lf 1080969471201902627) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 103915996995749) (lf 12885426220) (lf 103915996995749) (lf 103915996995749)) (node (lf 1876163) (lf 738667308461096972) (lf 1876163) (lf 1876163)) (node (lf 3547567) (lf 1098975073886732336) (lf 3547567) (lf 3547567))) (node (node (lf 1677910035) (lf 139648178307096) (lf 1677910035) (lf 1677910035)) (node (lf 106115691421873) (lf 136355548954736) (lf 106115691421873) (lf 106115691421873)) (node (lf 136905372803273) (lf 1062937482922655764) (lf 136905372803273) (lf 136905372803273)) (lf 3506491)) (node (node (lf 1008911880453079192) (lf 12885426204) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 14027415693) (lf 9298276011418640646208) (lf 14027415693) (lf 14027415693)) (node (lf 62129722695729) (lf 1098971778305130538) (lf 62129722695729) (lf 62129722695729)) (lf 3252619))) (node (node (node (lf 7158066364012550996100) (lf 1144021519011135528) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055131685) (lf 8855301933377975222302) (lf 26941055131685) (lf 26941055131685)) (node (lf 6510288921) (lf 103364831543304) (lf 6510288921) (lf 6510288921)) (node (lf 16712122600) (lf 12617809956) (lf 16712122600) (lf 16712122600))) (node (node (lf 1946263563) (lf 1117024659922944112) (lf 1946263563) (lf 1946263563)) (node (lf 855784546461073558) (lf 1008916274136809516) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 7852630117) (lf 846773496364531724) (lf 7852630117) (lf 7852630117)) (node (lf 3227925) (lf 129754184122416) (lf 3227925) (lf 3227925))) (node (node (lf 31337759285257) (lf 9150449835259330035736) (lf 31337759285257) (lf 31337759285257)) (node (lf 11953940559313576148996) (lf 8265042163909842763828) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15906726059) (lf 9002776801278559600660) (lf 15906726059) (lf 15906726059)) (lf 3375433)) (node (node (lf 88255274414894044026257412) (lf 139650191573020) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 100948774286038799349235726) (lf 9298240000213807661152) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1085498367919587536) (lf 114359947362360) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 3539325))) (node (node (node (lf 10000375941) (lf 12886237248) (lf 10000375941) (lf 10000375941)) (node (lf 4362477609) (lf 9372026940224896368670) (lf 4362477609) (lf 4362477609)) (node (lf 1826971) (lf 96766150443016) (lf 1826971) (lf 1826971)) (node (lf 1711436586065690716) (lf 6567833617236861780010) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 5435940877) (lf 1116976278524887064) (lf 5435940877) (lf 5435940877)) (node (lf 11511308765289616048152) (lf 131953475846196) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 7449944167) (lf 12617613324) (lf 7449944167) (lf 7449944167)) (node (lf 3359007) (lf 127555966140472) (lf 3359007) (lf 3359007))) (node (node (lf 237595) (lf 9298239960631389061144) (lf 237595) (lf 237595)) (node (lf 1646665) (lf 1135012671428460608) (lf 1646665) (lf 1646665)) (node (lf 139104396091621) (lf 1098981673104474132) (lf 139104396091621) (lf 139104396091621)) (lf 3391835)) (node (node (lf 819747502366670982) (lf 1080987063388209180) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1712209) (lf 1004417075643023374) (lf 1712209) (lf 1712209)) (node (lf 68727597867061) (lf 1044949473497514064) (lf 68727597867061) (lf 68727597867061)) (lf 878300893584719896))) (node (node (node (lf 13355835527) (lf 1080962877555081268) (lf 13355835527) (lf 13355835527)) (node (lf 8929043885775664726162) (lf 9150395800859894513704) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1843297) (lf 738678309214519308) (lf 1843297) (lf 1843297)) (node (lf 115457101795695841518534718) (lf 1044938479052324906) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 12013707411) (lf 810731499300421656) (lf 12013707411) (lf 12013707411)) (node (lf 106115691372703) (lf 136352327729216) (lf 106115691372703) (lf 106115691372703)) (node (lf 66528037642281) (lf 846770197963816974) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162411) (lf 13154877508) (lf 3162411) (lf 3162411))) (node (node (lf 88521357615247) (lf 100066832744476) (lf 88521357615247) (lf 88521357615247)) (node (lf 128106595131529) (lf 7600959383852160712768) (lf 128106595131529) (lf 128106595131529)) (node (lf 140203773485263) (lf 765703206855852070) (lf 140203773485263) (lf 140203773485263)) (lf 3342697)) (node (node (lf 31339370061861) (lf 900806791724892190) (lf 31339370061861) (lf 31339370061861)) (node (lf 132506252353743) (lf 1004400585250062384) (lf 132506252353743) (lf 132506252353743)) (node (lf 16980549861) (lf 765702100364902436) (lf 16980549861) (lf 16980549861)) (lf 107214463729692)))) (node (node (node (node (lf 1204357) (lf 864780749256523806) (lf 1204357) (lf 1204357)) (node (lf 792726454291169416) (lf 9150395795362336374814) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 581655) (lf 76974940848136) (lf 581655) (lf 581655)) (node (lf 2039929) (lf 103365099323428) (lf 2039929) (lf 2039929))) (node (node (lf 2885787659) (lf 1135012670153392192) (lf 2885787659) (lf 2885787659)) (node (lf 134702322573477) (lf 16107044908) (lf 134702322573477) (lf 134702322573477)) (node (lf 1892547) (lf 8707601870102859120652) (lf 1892547) (lf 1892547)) (node (lf 3326217) (lf 1044938479454978096) (lf 3326217) (lf 3326217))) (node (node (lf 10268893331) (lf 9150395792063801491480) (lf 10268893331) (lf 10268893331)) (node (lf 869299194305052832) (lf 139654620758136) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 9150666052579048063176) (lf 6493992585651732906004) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3408193)) (node (node (lf 319523) (lf 16107044892) (lf 319523) (lf 319523)) (node (lf 14027366541) (lf 9298167929425630068808) (lf 14027366541) (lf 14027366541)) (node (lf 13577312605488242360368) (lf 103365905481776) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 3449251))) (node (node (node (lf 2483101701) (lf 12215148588) (lf 2483101701) (lf 2483101701)) (node (lf 59926403964965) (lf 8855337962174994251806) (lf 59926403964965) (lf 59926403964965)) (node (lf 761939) (lf 10738532360) (lf 761939) (lf 761939)) (node (lf 8389615723) (lf 129753378816036) (lf 8389615723) (lf 8389615723))) (node (node (lf 9463480452) (lf 1135043458626453624) (lf 9463480452) (lf 9463480452)) (node (lf 1107989974220062870) (lf 1117005965339246636) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 7852564517) (lf 9002803818478277361676) (lf 7852564517) (lf 7852564517)) (node (lf 3375385) (lf 1098976173398360114) (lf 3375385) (lf 3375385))) (node (node (lf 10330573028832560988168) (lf 9150485864056349065240) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1876165) (lf 8855364995867386429492) (lf 1876165) (lf 1876165)) (node (lf 16846250155) (lf 9002803822876323872788) (lf 16846250155) (lf 16846250155)) (lf 3490121)) (node (node (lf 1026919682362613922) (lf 1116998268757737500) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 131405666967755) (lf 9372063014101892137072) (lf 131405666967755) (lf 131405666967755)) (node (lf 1085497268139327664) (lf 1310776) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 3441023))) (node (node (node (lf 13221666949) (lf 15033720928) (lf 13221666949) (lf 13221666949)) (node (lf 11216124835161333661736) (lf 11274649640) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 137453853294746) (lf 936852085713534984) (lf 137453853294746) (lf 137453853294746)) (node (lf 139105067245757) (lf 8707655929791062081578) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 3288440841) (lf 86871619387416) (lf 3288440841) (lf 3288440841)) (node (lf 1414197356559417370) (lf 12886392896) (lf 1414197356559417370) (lf 1414197356559417370)) (node (lf 16040927463) (lf 8707800028486463782924) (lf 16040927463) (lf 16040927463)) (node (lf 3490079) (lf 1062953972912341048) (lf 3490079) (lf 3490079))) (node (node (lf 86871821664394) (lf 756691601501437980) (lf 86871821664394) (lf 86871821664394)) (node (lf 57729796874249) (lf 1135017069474971720) (lf 57729796874249) (lf 57729796874249)) (node (lf 1135039063399416036) (lf 129752305074196) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3440993)) (node (node (lf 1035927981061849222) (lf 1144046255204073500) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 62128917192783) (lf 122607358967856) (lf 62128917192783) (lf 62128917192783)) (node (lf 13724936103172250566708) (lf 13959954512) (lf 13724936103172250566708) (lf 13724936103172250566708)) (lf 900827138058944536))) (node (node (node (lf 2751668233) (lf 107215270101056) (lf 2751668233) (lf 2751668233)) (node (lf 31339638579237) (lf 1144014372185554984) (lf 31339638579237) (lf 31339638579237)) (node (lf 1585320401457348688) (lf 801728703997820940) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1148555360443678942) (lf 104465013653546) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1220629) (lf 1008889885857513496) (lf 1220629) (lf 1220629)) (node (lf 105565935550622) (lf 131954818023496) (lf 105565935550622) (lf 105565935550622)) (node (lf 108807456308923179341512744) (lf 1062952875682791438) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3178801) (lf 1099005865044639848) (lf 3178801) (lf 3178801))) (node (node (lf 105014166282383) (lf 1116985074618007580) (lf 105014166282383) (lf 105014166282383)) (node (lf 1044945627757707400) (lf 9298059838636526469184) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1080995317913796814) (lf 103365234393126) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 3309933)) (node (node (lf 57728185999397) (lf 1116979577059901470) (lf 57728185999397) (lf 57728185999397)) (node (lf 132506252353737) (lf 14966718512) (lf 132506252353737) (lf 132506252353737)) (node (lf 2023543) (lf 9002776810074652622884) (lf 2023543) (lf 2023543)) (lf 107215269134364)))) (node (node (node (node (lf 1204359) (lf 1008895937332641822) (lf 1204359) (lf 1204359)) (node (lf 1044931881915941000) (lf 900819991636017182) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 2023647) (lf 720657313366704136) (lf 2023647) (lf 2023647)) (node (lf 13872496543863466164280) (lf 1098968476816965668) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 11476770955) (lf 1135017070347386952) (lf 11476770955) (lf 11476770955)) (node (lf 134702859460757) (lf 1008905279020367916) (lf 134702859460757) (lf 134702859460757)) (node (lf 1925283) (lf 765688906225369100) (lf 1925283) (lf 1925283)) (node (lf 3375377) (lf 104465416306736) (lf 3375377) (lf 3375377))) (node (node (lf 10671546515) (lf 1008906382290452504) (lf 10671546515) (lf 10671546515)) (node (lf 106115489988768) (lf 1116992775226589236) (lf 106115489988768) (lf 106115489988768)) (node (lf 9150666052578913616040) (lf 7010501419716539875348) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3522881)) (node (node (lf 1368227) (lf 1116991671687872540) (lf 1368227) (lf 1368227)) (node (lf 114362766885004) (lf 9298276015816687157320) (lf 114362766885004) (lf 114362766885004)) (node (lf 132507192107185) (lf 11812470832) (lf 132507192107185) (lf 132507192107185)) (lf 3187075))) (node (node (node (lf 4630618117) (lf 136347495268387) (lf 4630618117) (lf 4630618117)) (node (lf 59926672416781) (lf 8855364983772758523934) (lf 59926672416781) (lf 59926672416781)) (node (lf 680011) (lf 91268592222216) (lf 680011) (lf 680011)) (node (lf 16980599027) (lf 8560081975002093977638) (lf 16980599027) (lf 16980599027))) (node (node (lf 113810124955783) (lf 711652306021744664) (lf 113810124955783) (lf 113810124955783)) (node (lf 66524816023605) (lf 1117024657037197356) (lf 66524816023605) (lf 66524816023605)) (node (lf 15638241477) (lf 9002812825677532119052) (lf 15638241477) (lf 15638241477)) (node (lf 3490073) (lf 1062952878098710578) (lf 3490073) (lf 3490073))) (node (node (lf 88520954912905) (lf 9150512885654113337368) (lf 88520954912905) (lf 88520954912905)) (node (lf 6912811079) (lf 9298167918430513791028) (lf 6912811079) (lf 6912811079)) (node (lf 68727060930667) (lf 9002812830075578630164) (lf 68727060930667) (lf 68727060930667)) (lf 3359055)) (node (node (lf 1368103) (lf 1117002666804314140) (lf 1368103) (lf 1368103)) (node (lf 131405532717255) (lf 1004399483054063624) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846348531) (lf 127555966599272) (lf 16846348531) (lf 16846348531)) (lf 83565232750616))) (node (node (node (lf 2617319431) (lf 16912769148) (lf 2617319431) (lf 2617319431)) (node (lf 16107700401) (lf 109962437656616) (lf 16107700401) (lf 16107700401)) (node (lf 794719) (lf 127552476479496) (lf 794719) (lf 794719)) (node (lf 139105000128700) (lf 8707664936990316838954) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 1225023080049508360) (lf 9297870665461944008728) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 138551351550132) (lf 16107618416) (lf 138551351550132) (lf 138551351550132)) (node (lf 16040911047) (lf 738678309348737038) (lf 16040911047) (lf 16040911047)) (node (lf 3227941) (lf 15838576696) (lf 3227941) (lf 3227941))) (node (node (lf 1279072873654468620) (lf 864777994168942620) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 99135754527527676485877768) (lf 1080987068085960800) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 69826572574823) (lf 792723705108496420) (lf 69826572574823) (lf 69826572574823)) (lf 3539297)) (node (node (lf 22542605918217) (lf 92369580261406) (lf 22542605918217) (lf 22542605918217)) (node (lf 6510223433) (lf 122606552809508) (lf 6510223433) (lf 6510223433)) (node (lf 16980549875) (lf 15839002732) (lf 16980549875) (lf 16980549875)) (lf 1116999920173121560))) (node (node (node (lf 79791760605869319544422404) (lf 123157517459552) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 64324987412517) (lf 9371846801737359360040) (lf 64324987412517) (lf 64324987412517)) (node (lf 15101313184) (lf 882793497290637324) (lf 15101313184) (lf 15101313184)) (node (lf 9408965512754617893054) (lf 801737494453698608) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10268876947) (lf 98966247473176) (lf 10268876947) (lf 10268876947)) (node (lf 1144019871287656606) (lf 123159127523406) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 136905372803303) (lf 738678309751390228) (lf 136905372803303) (lf 136905372803303)) (node (lf 3227955) (lf 16376103028) (lf 3227955) (lf 3227955))) (node (node (lf 8191210140627843072142) (lf 98959536521244) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 5302214667) (lf 9150512907644345892928) (lf 5302214667) (lf 5302214667)) (node (lf 1974385) (lf 11141382182) (lf 1974385) (lf 1974385)) (lf 3342703)) (node (node (lf 57727649128457) (lf 105563719991326) (lf 57727649128457) (lf 57727649128457)) (node (lf 1999044) (lf 1826872) (lf 1999044) (lf 1999044)) (node (lf 8523800691) (lf 846773497975144484) (lf 8523800691) (lf 8523800691)) (lf 136352529055772)))) (node (node (node (node (lf 1335435) (lf 1144021518340046878) (lf 1335435) (lf 1335435)) (node (lf 15704875170) (lf 1135007172259708958) (lf 15704875170) (lf 15704875170)) (node (lf 2023575) (lf 765699906710355976) (lf 2023575) (lf 2023575)) (node (lf 13872496542763149099064) (lf 936852087592583204) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 13624270987) (lf 1080987068958376032) (lf 13624270987) (lf 13624270987)) (node (lf 1098981675319574676) (lf 123157516910636) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1876069) (lf 9002776796880513089548) (lf 1876069) (lf 1876069)) (node (lf 3490065) (lf 114361021104176) (lf 3490065) (lf 3490065))) (node (node (lf 12282159239) (lf 1144014371111813144) (lf 12282159239) (lf 12282159239)) (node (lf 1630403) (lf 7600923348458071916596) (lf 1630403) (lf 1630403)) (node (lf 7449960491) (lf 6494019607249497178132) (lf 7449960491) (lf 7449960491)) (lf 3227973)) (node (node (lf 29140078370853) (lf 113261912113180) (lf 29140078370853) (lf 29140078370853)) (node (lf 1695823) (lf 9298276019115222040654) (lf 1695823) (lf 1695823)) (node (lf 132507057856721) (lf 1062947379332612146) (lf 132507057856721) (lf 132507057856721)) (lf 3416479))) (node (node (node (lf 9463472261) (lf 1490979) (lf 9463472261) (lf 9463472261)) (node (lf 3288703017) (lf 8855446048566051340318) (lf 3288703017) (lf 3288703017)) (node (lf 1007643) (lf 846773496096096264) (lf 1007643) (lf 1007643)) (node (lf 1144052860663513322) (lf 11140530214) (lf 1144052860663513322) (lf 1144052860663513322))) (node (node (lf 113260302033034) (lf 864774695634042904) (lf 113260302033034) (lf 113260302033034)) (node (lf 35737953443865) (lf 105565196386356) (lf 35737953443865) (lf 35737953443865)) (node (lf 15906676901) (lf 9395699724) (lf 15906676901) (lf 15906676901)) (node (lf 3440925) (lf 9003074055346641010738) (lf 3440925) (lf 3440925))) (node (node (lf 87971199107208) (lf 9150593950447406153752) (lf 87971199107208) (lf 87971199107208)) (node (lf 13490512007) (lf 900825490804768832) (lf 13490512007) (lf 13490512007)) (node (lf 13429734148749317144620) (lf 1098959680723943444) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3539279)) (node (node (lf 10847144904496058220550) (lf 1080977167783411740) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8191291231262545068174) (lf 1004392886252634124) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2007157) (lf 1062953976402378814) (lf 2007157) (lf 2007157)) (lf 878294296514854936))) (node (node (node (lf 11208302727) (lf 864790095440904244) (lf 11208302727) (lf 11208302727)) (node (lf 100617462112403) (lf 819754099502645288) (lf 100617462112403) (lf 100617462112403)) (node (lf 1843423) (lf 6493920523659648335884) (lf 1843423) (lf 1843423)) (node (lf 14093884496544902529118) (lf 1098971775351849002) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1204243) (lf 7379454317788934766616) (lf 1204243) (lf 1204243)) (node (lf 4362592287) (lf 109964048269376) (lf 4362592287) (lf 4362592287)) (node (lf 1908841) (lf 87970460139534) (lf 1908841) (lf 1908841)) (node (lf 3211559) (lf 12752224318) (lf 3211559) (lf 3211559))) (node (node (lf 10551960982613777399830) (lf 1134993975837704220) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 128107132035271) (lf 1117024661198012528) (lf 128107132035271) (lf 128107132035271)) (node (lf 140203907735787) (lf 1044925284241702948) (lf 140203907735787) (lf 140203907735787)) (lf 3359079)) (node (node (lf 57727649128487) (lf 9371702681051725103134) (lf 57727649128487) (lf 57727649128487)) (node (lf 15101206735) (lf 122606955462698) (lf 15101206735) (lf 15101206735)) (node (lf 139104933028021) (lf 8560036937906308562980) (lf 139104933028021) (lf 139104933028021)) (lf 286748))) (node (node (node (lf 110512261243017) (lf 139650191876222) (lf 110512261243017) (lf 110512261243017)) (node (lf 64325255864341) (lf 9372026945722454507560) (lf 64325255864341) (lf 64325255864341)) (node (lf 106994141370981130044981282) (lf 10738565132) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3252619) (lf 103365904629808) (lf 3252619) (lf 3252619))) (node (node (lf 12147957909) (lf 123155503644696) (lf 12147957909) (lf 12147957909)) (node (lf 175926223028280) (lf 131956428636256) (lf 175926223028280) (lf 175926223028280)) (node (lf 136905372803301) (lf 87970862792724) (lf 136905372803301) (lf 136905372803301)) (node (lf 3178809) (lf 130855843250256) (lf 3178809) (lf 3178809))) (node (node (lf 123708011454623) (lf 136347495268380) (lf 123708011454623) (lf 123708011454623)) (node (lf 1663115) (lf 9371954901322555981888) (lf 1663115) (lf 1663115)) (node (lf 62129856913489) (lf 103365502828586) (lf 62129856913489) (lf 62129856913489)) (lf 3482023)) (node (node (lf 128104447402149) (lf 136350046027806) (lf 128104447402149) (lf 128104447402149)) (node (lf 16376168596) (lf 1071979320820219984) (lf 16376168596) (lf 16376168596)) (node (lf 16712130791) (lf 9002803831672416895012) (lf 16712130791) (lf 16712130791)) (lf 10940039198))))))
set_option maxRecDepth 524288 in
private def p29717 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa9e153841f055141b636187550f4941ae31885c70c89411e82386149e433c840af50698c1241662319058a0cf17cc1708ff48607057c7e68302a0cb0ed405f506388b617cc1708633049a19847e5cfcb060141860628300a07704fc09d804120753fa62f98fe89fbb115c21284511fb91c0e3cf87028e831eac3a08412a0bf180c303849ca0bb117c1f784728e2f1c6438b505b8f621cf63bf873ca0b318d4338505780e204ba82ac5e907f5414e212845308d941463308ffd08d9413e07f83faa09b10a4272861c88d3108c1ea8468a0973c2c01350498c6e195a823c40d06ad41163008622a0870fb4239503d89fe40f424e504181e6055281fc071025540f62a086390ca93f9625c81ae9f8305547e08fe4a0771194173903b00b605da81dc46505ce40347dc814b004d406e21183d708d53fde2298ff68d8f1c3438a87ab0eaa1b1c3a9901b02bd40e67fb81090eae057c368c7190da140de6d18dbb04fa357281ac453084e3fdc096874f0d671e3c35950338bfe17ec24e4fcf9f9e057a7e5cfcb0f5140c62b283bca05f118c1758173089a19c2807d00f0d8d40b61da856ea00318f431d849c8d9f1b3c8008300a0570cac1fb50298966153a813c7550ea540960738262a047051c0aa502182aa407e35e86b09f8b05140848fc502bd4076792812c811304247f64087810e002c0444fdb89fe3f6a3c2c4cf09661e1280dc40508d9406675c8e2704de3b3280bc4df0c4d40562ea85e30939404e3188644a023157c2b1849ca013116c804500f8f561d2a7f2c45b1fc9403623282e7023a05ca805c5ef0c4d4026236874b0f563f9636387a91fc93fce22d8ff29fcf11547f350078eaa1b0c0aa500585fe400e3a990018eaa1c527ffc5070c4d3ff63a58ffb8f561ea27fcc54b0cb13f9e1718fe69fd73fac3614ff7884e11b27fac6610f521eac38682fe9fe711447e38fe90f3a100c3cf874d08d93fc679a86449fdf1e7c3ce4fed88ba0b7c0a4815e9fd71d543d286449fd3116c3168fc70cc21e743cf87ac9fcf116c3168fc70f3a1e7c36487ad1fcb057c20886609fc705ec7f0c11102753f7e267866e9fbb19142368f359e6a1e727edc5fd08c613dc24e863d0abe19ba7ecc11502753f5e05980da9fab178427a849c9fa71d543674fd19e6e055235ec79f0d793f3e17f8fcd8d8e3f2e3d5870c9f93045430482aa9f8f18b43224fc582aa3f0e3638fc18f561aea7dfc45f08e93ef62fe8fbb8bca188a7dcc14d02e5068e01e81a29f6f0cac1fc4fb5858610b40974fb3812e08927d8c4dd09b610827d7c6090ce13eb6249849701da09a27d5c7930d6f1d5435b4fa989661442111c19904453e9e2938223812e088a7c2c4d51f093e9626c856c9f4702842274fa18a4e087a7cbc19b1f2d3e7e26085ec9f3b147c7ca4f9b89aa080c7b54f99899e15b27cbc0e705223d4a7cac09104353e4e300850d0c493e4604e822086530c641944f8f8a561b4a391c7490e453e361c5844e867f0cfc0134f8b811e02b2193c319064d3e2625a85128f0b164c28946858d0a1e127c3c5210a9d3e1603281ce9f071bac33f81bc9f03124c2b646798cf2002233ec67d00113dfe25f854e9efb1e1c3b64f7b863212b41944f79832a013414981b487130e2422746f58f2e1bd27bbc12f0d0f1a1c35c4f7588920e6237bc6f70f0e1baa7b9c06708413dc603584208b9b0c6419485cd1edf1c843c1c7750f0519ee07085b103261c6c33d86f504b93db60ca804903593d5628e81911ea93dae03281ca9eab023c7aa4f51832a3d427aac53f0ed219ec7aa47718d0a1dc236ec7970db93da60ca8051098a06ca370c7690a7d19fe33f86e09ecf0c7c03383bb09ae0d12292c5230a4a113a7b2c24f1ec71b743cb86ee838b127401381c5093a009c3058f61823e0aba7afc195098616d40da800f04cd3d762da85ec8dd31b7c3cc86e89eb707ec0ca8f5d036212042418f5a9ebb002c00681cb0916088237fc52704411b9e37a87970dfd1aae5438251149d1a4629586908d0303d434086aa8a571e5c37340078326078c295800704b93d6e0e5801504411a563a486949eb31a4c7abc7870e3d3d56373821a8daf065402884c5036114c63b681a78f0e1b5a01cc4ab0072069a051c5310146088a7a9c5b504d13d4626185b504d2003c0da475d8cfe1d7423f4f4f8dce1e5c3b441bd832201640de4f4d8d2e3d2e3d586c6818312f432a40bf817e00540604f4980ae14aa28bc77f0e59145628b84810a293d1e12689009e8b117c2104f4388be11da7a0c45f07be0dec1df4f3f812e02ba79ec52d0add2f0e5e184208c1b14bc11045b78842113c2db849d0c7a183279dcf1702f23ce60a680268a5713240df44f58a5614a422744f389ea11e42794f378d7a3cd63cf874c9e6717fc2fd863909393cc623184210cd6113a797c0ff02793cb6230833b06f60f741df4f2b8676117c1f183be9e53117c1f484729e4f0dec1ca45738b7609a2112c52d044915c62b9848b0ae13c9636387ab0d5d3c8e22e81490c660584790c6610d9e1d543d94f1f8c16127278ec14705953c6e05082229e33131c28f855c9e2f045c0a581789e2b12d42874f13856e0bfa788c5450a9a1272787c07f06dd3c3622b83db084e11c2785c0950132113a784c497090601340da4f0781ce099a782c18d0345) (ReplayFast.packedGroup 6 0x44d631991338be61982898c5bf21b5422684490d70cad44be19983aaa25b17cc828512b866a0e9a823c4e5208d44a625d854e9e77047c79d5127821205140ae51259e960572891cffd08d944863a6846aa0eb0cd483a511f8be644763168660a2370dec1de5119887a0e9a88bc4d9039d444631a8672a2031824338504188aa404a7b0c1c11ec140d68208614a0371ccc80d9035064642ee2df83fea0a7014426281b4a08310341a8503589ca187a818c74b08e1406e395873309ca0d44206861c9fab18d43374fcfa1ee19ba7e2c45322213e863008624808b010402283f880c3047c03084209f2b0cbc1fb4f558b7e3d2607783fc9e7704640134f238ba63f523d5c45922011e7e15a90ba8f33115c81a479788ba3f12363c4570d8d173625685cc8cf709cc33d478f88ca3cea3c6c1491f9d1e1e22a90408eff08c47aa477785ca3c8a3bac3e520611dce22b901a834712c40d1476b88aa3f1a3b3c45720a51d7e0cb8fa08eb706647d04759831e3e523aac4a906511c660f28f48843f065c10f4039831a00e20b0c45d02c106e60c781b888e3115c238425d832609720ddc18f0375086e0c8821a864b0c6419243a788b20e9a237c45708dd198622d866082cb11740b2415d88ba05720b1c45d02c5198e22d86628cbf116c32f466788b6199a1d6c45907590eae22c83aa874b11641d243a988b20ea20d2c18d03491c2638c87088d3f1d5434f46c38eaa1b0a397c7550e5d1a9e3c386a68e6b1e6439a467d8f3219f238ec7990e391a963cc86a48dab1e6436a47498f321daa34ec77f0d39104e3c784128e671e3c3c646fd8f1e1bf2385c79f0e651bee3cf86fa899b1eac26644418f561102380c7ab0e011a0e38586828e8f1c2c3bb47458e161d9a392c70b0e491a363a4868c8d531dd4354447f8f2e11fa33cc7970cf11d0e3cb8772899b1d7c266447f8eb211fa39ac75b08fd11063a284408e671d1c22044138e86104a1bcc73306f11a0e39a837880131a0c00451158be641ee319814920f5444e26481bf831e06fa234c45708d1057e22e815ea223109c235c45708d5443e8858493043a0074134510d822205ca332c45b0cc93f7e2318fde9f7311947dc50258336409223bc46308ed3dee01d8f7a9f0b065c7c24f9d83223e727c8c1991f213dae0cb8f6a9f6706647d94f5383363d4a7a8c28f1ea13d7e1478f5e8c1b06643064573833615ca0dac195036906ce0ca81b29e37066478d41af832a06ba0d8c195036106b60ca81ac839b065c0e641cf832e073a10ec199043911ce22f84728397065c0e541c9832e07220e3c197038d0efe23083be868b0c7c1a2510b8332087a110c19904410f0623083c0877b11841de43c388c20f0a1e2c461078919de23186768cdf118c337467388c619ca134c19b04d109ae0cd826a84cf066c13342638336098a132c19b04c93c1e0cd8f06a213045409f417788ca05da0b8c46502e105ce232817282eb11940ba467188c619c233ac4630ce9441e31a9084a0d30ba48344fa783323e9a7cdc1971f35028e0cc80a29e2f119478b503d8c4618a484485fb2079441631e863b0ac63f6c80a862882f311940bc5103867a1082880c15d087a0e9a87fc37b07313dde7bb8756a1fb141c31050fb807e020287cc48d0a213f7e3038fdea1ef179c2eb9010a1eb18d47d745418a82417a879c46106761082878c27f0502383a7bec11d055511d622f83e908e91c7e29f8f7d0e3d43be22a9022a087117c82150ed8972144a875c11502793fde22b8ff6a1d30c8c2df83f68e5b1dfc206872d06ad439e04d814e88db115c23650e58c623f72810d02102513f3e0848fcea1c70c8c07783f89f5704bc7d5861ca1c31e2c30a50df81fe3f62867c5fd219d437622e810902bd3f960ca8fe4a1b703bc1fd50d98e1a0c0286bc6390c6e1272395c78f0e55435616a8ecca1a70acc76650d18c02433e2ee8622a19b1d5c81186c58e321b123a9c2c108ae414c3a987550e2a091c18250cb81de408a833c45b0c66419a3d4c7ab08b61ea433050c98d7e1acc09450c78c0243162ef8622a187114c31990c1828e0b94804d0091e4310142018f20a17f180431350bd8bbe18a27d7c46505da3eba85dc0f32173423c18250b788be060c23b430388ba0c0a85ac6bd0e1d42ce19a8356a163065414e50af8c4e134c21050ad8bfa188a850c29d21420a7a855c27902a942a622981452073117481c50a78bd2413a112c19904494296084812ca14703bc0aa50a1809a06c2818c33b2061427e35e8698a13b145c35a46a18e321a8239bc7ab0e6d426e037807311d542667859097807e02ba84ac45f02fa11da3bcc7790b1d1bfe0cc86fe82631a6c06d41298262101409446b98d7211641d487190e7d1de67fd8778a12710fc2198154a12303bc841508f825a1acc388500388ae414c8018f128efb1dfc3be508d883e188a845c54b0ca942262ff84f70c41421e07e802689cf139c30e508588c617f433850838bba0fea840c7530eaa1c541824fcf8c6217cc83d479d88ba3f3a154c2a90f393f3616f810905fe3f347f6507f9fde1c3a83ec45501e6410480f812ca0f70b94790c45b1e4141be216906e9feb116c7fa50798b8e3f7283bc07120eb13941ab5073828e4102838c37b089d414622b84510c5a4142837c12d1f561862154c79f0f15)) (q (ReplayFast.packedGroup 6 0x5fc48c8a1b057a10b407990a501561ac435e81509a6f18d4339905924da2a8416990690abe3abc42086350a8e463c0108d369d5f060456a482f8c6a41a44174aa1a0b2180c31a867320d249dc93c882f906220bc7578aa0a4f349e421292770c6a19cc834898501562b5c229856515a60f440a3846b24f73cdc0ab5279a20e41a456c51218d7a448293bd06924eb09145425273832a06646f84e2da0d20b4c55e4def9bde38b41158dfe9923324471682371bfd49c67008c93046e38ba936d26d0c6a19cc9339270a4d73c6c164926aa4e33704937c2c91b1149ae768826f1c553c6e730826f1be13bee2968e6f9e36113a666ce6f1d2e089c11582291c563bec8eb8ccca4cf14b4885518f8c6a417c2f3926f0ca93abe2a390109caf47b48394e47840e06b2705ce7d1c1a08d47604de59bca382c73c82271c11382e115822f1be5379672b8e47046a379269bd18f24d6417c00d92669a673c2c7e780ae9a2334cc69b8e0b04fe344269bc27d04f634da699ceaf1a660a047014ebd9d623b0c3098ebca4df49441fb84bd24d549b683482d324aa3682935c023004a417a934c4bf035d463e008801320bd056626c918e82a3054421a8158a4cf040c0139265863a0fe2931c42508d9151e2a385e70ca949861d4925f886211aa19dc50b0675497602683fea4b7013402883f8a4b3123c24a856ea13b1224008849b020617b41fd44f987c213e22a0c6590a82195a365c45108d510de366873d0d96117421b4359a13a0d6221bc0b3066a104c21b83a6825b10b4096525788760e92928c3f724a20fea92ac2650b7616e4338525387f60fdc0739251809e040a8d3d0d7234d046e78b811b02f21e3c2258343077d046e20e811b077e0e0e1c18026a49f47040d24fcf808e012c1fc45418c6a15047e74f39822e05dc0ba811b1e71493682f8674a3af012490b4501812602f227cc56506f616b41de84f90a02106c8eb524b884e11b2924c41d06dd045e0a5811702e5491e8e08326a48b007411052438e9a3fda920c4490ce548fe0848954a47b18c4323523b80da0db291cd1eb02c948de2e390e4a46b48ac657822d1ca148b610e922ca467069c349522da45a48d49198e4aa46b089c1198c98a46708b4653522d9bee48b46f45231844e08d4734522f845e3a42916c229191148ae1138233193d48a60718120a44f0134912c4c30369488e17289f4a03b042480e90dca44310cc236521f9ffa11aa90ec4d309a2108290dc191044e068a90ccef71d7209dc7135217897e06d290ad02708d5484e21687330d661874208812ca423003411051cf812e473a907c0b319e10f961f68fbe86e3051c22a815686770cec1f28370a41b0f6c237520b884a46aa8ccc453233147fe22991ff0ecd1e660798798a4131dc429f4f4f8a3a129c29f8f4f0435481e3008ffea40b1b0c38352038a960e52900c50706d544162fe8671220a19d28ffc74d0d7a46628fec7a50d861e1a892c0b3224947ee7f78644a3f316fc85651f7809202ba1bcc75d06f147d623f871aa3e71d3435e90eea3e31af40aa51efa1de47b679b8ff6a3d7456c1d551e985a6177c18891e7a3ca196a87dc05f21f547962d08628a3c70c8422751e184a20c428efc7570d42036a8e6c5650779176e31a85fd220e19bc18490ad0c4e19642ed85d1099e47328eec14921b9476e2679000a3b319c433a90ad0c4e18f431d84cf096a12728ebd0010cdd47560a482e50c6640228e9c049036947462f98618a39f120c11051cd8a4212722b4c6090ad2471a8e5c50d0c4d4726059815ca38f0ba48008670a38b06c400581caa38707a474451c18e4a1b6a2b3c5690ace12728dcc66f0ce2154416e91b9075546fe0a680b502e146f60a2815ea3770d1421051b98e7e1b440b051b780b602f28bfd17f02b946d678580aea3673bc425a8f15236312342f6470985961c243d351af86fe0e6a8d6d19923573cdc23651a9a04e11b28d3c5b30bd946960898084a347024c05751a186760ef28cfcf11233b435c32a503587f60fe42df83232069466e399872b206946660a2815480f301e4089813c8a83151c2a05197883e04ea85ec509217946560598160a327142431351918a1218a28c7c065039d1eae19a87aa9e4f0f8479346e188fe1b828c6c51b0881462e2fe8626a3131d8427651878bfa19ba8c2c41d02791a0e34180088a0b141424e5183883e04fa8c0c111027d45fe20783a6a2fb15648bdc3ab0752103c21e815ca2f3017c108514f8a960fac7db832b229d45de20d83c4a2eb0bb40b946b9821202cc35c812ca2e7133c2b7517181661dda89cc071227145be2a8865ea2db1acc89f516b866a02cc89f91698e560d5a8b3c72b06a5459608e860905da0aaa097c42b0b7e0ffc1918359025e0d4a8b1c44907354586052839aa2bf18241768676a2bb016c04151518be645423d5c0b30f55456e39e86cca2b3435c22751578c5a197a8aac2bd025a454e2088618a2a3156432f514f872a0e741bf914d808e02ba8a5c60504c216f22b0c43b0cbd0e0624e83810ac20ef28a4c519094213bc29f87490ec5451e31691458be6197a8a1c01d0205450604e8224a27f1b2c39d87aa825f103c309812ea273139489c513da106177407783f702560c8c89dc40f06a544e61ac83570646103c206812b1eaa185289bc5350b19) (ReplayFast.packedGroup 6 0x4402683cd071b554dc62618bc2a6df0b146d74d079a0e049c615536d854e0abc08c8268a6d708449a58216a6d304248e453678c1219d29b2c4bb097a0ffa9a9c5c726a54d8e26181b2a6c30b94582535f8c6a196283dc5f320f545e68bc8216a6bb3cd4809535b85d20c429acc25114a545e68bc8082a6af0b9489a535585d20c4a9a9c42508da1d3c39986b322a94d4605991b8a69f130c2f6534d80e204ba9a5c05f039d4d260ca829aa68f06ac1504139808a04e2154c2a90c2d41ee084907aa68b41fc1804fb584820c12181c14905be0c0a792c2df021247747928fb49f5710b47d54edb82920b7c1c14eb79db639a41648eb6a5cf088424181b49d4b0c7c2104e519c323a2476992e7197d37be6f78c6198c208d41138e7098c33a941178e5098bb318462e823518bd4d0e0cd819705594ce616f9338a683016c01f80848fd71fac3f480268c2f185c201861ea67f0a8414d85b504d54cf6404880d004d206e40d881d004d4cee17089a6a6730b8451052bf832e4afa94ac23925294a3e114928ea4ab010492a529d83d24a72712c27f1c4948be113922e9fcf05147f3532d88c64cb287dc20121f539f60888e7c9c8f010c7235337813a08728bac11d22e91dd62318774834706340d14755806e1d5299ac17f1e85489e14c9226a66718cc1709132a6633d1423983b387663d9c26b83ef0add176e2ed8f42a63f156492b866287870b2c38387031fa61eb498f43838d9e05821a1c3c307820d0c1c1532f8c0e180c80090110ce50ede7a284d7076e15ba22ecf4b08ba18c47f6814908161102996c31f0bfa1082995c19f24e1485690a87a4a6530c7424c848707f20fdc07f85ec9a7f18fc2274d1b9a2234fc1378d1aa64f15b41e25325840e06c2991c7d709ca1f3a990c55910b549b6936889e86df0c7418f836ea493492409f531f82924c761728661263710440af531984a2142410a5317802600840575315833a32ca989d3111cba08d47245311844e08bc7424f0f863a0c7c2858f0ea61f118c18f93038c124c0a8cac2e523294c361e39203863a0c84901530b863a0c842a5839aa613329465e822b192d4736190831f2399480618e831f24014c1e1048bd8a60b0c7c3009303822a1082980cfc51e6e41ca97fc11d055d4bf60888420a5f7177c85652f9858604b2324c6bd1fde424c3245229a452038c00581028a0b13f428252f7899e14a424e464b8bfa47622c6c2450b19190e32184330c95163629d858ca5eb118423289e125e702cc545500f88de403c0b052f190ae216424e51c589aa07ec25c91c4a5db0874885800d25d91c660c78718a59f0bec231846505ea4b3a977c1990442125401352cfa59e2ff28c7c049231d4bb624181b0979b2f345e54bcf812e08725e6cbcf044e2f325ecc4b9178701240d84bb797b2105420b8419176e2f0a975cbe9046e2fd2974c4d503914b9e0f58233149d4b9614b86228d4f1a9c3754bd78972082c5dcc0430361073610281cc976f08e45fd4bb597722ed45ea81ed176d2ed60f981e717692ee65f48bd703d22ee2971c36901094b860598bc48eff12a43bf41cd89aa017c0e652df8a3a086a96eca012186264a7d5c1091f554b6e2ac8afca5b313640e452d78ab2262a96ac46108ca27f40598af8a5a727dc0598ae0a5a3146429f52cf88c6119416f82e114054b3617289529e330e8c78c52cb92a647544ca52c980820212963c05f03954b1602f92c389aa072a960c45123a94afe0e5801b09394af616f863308a2402295dc2f50555430622a863121814ae602b92a4a56f080495ac05f256713640e552b18122086a957c057037d4ab628f821aa557131c27752a980b24a924ebca5d05ca275a953c059037d4a9626581bea54701648894a7987a20f6c53c52a18bca413a3a2c7450dc94a7e26c8f6a9f1f3e3c10d4e2584f6389294ec227253700bc782529980d601941df52978a4e3e4294ac4ab252614c6298853ea05b148426c859520594a4e01a8f0488f311e423d853ea5231c94347528f811e086a946c42508462e42133c5b504cd4a2e13d82711be54a266858d6504f636ba943c5dd07ed4a161bd83e10a924a0e1978394a50312cc25d8620a4ff108c1e4846a8137039404d80268d97108c3654ecf884611c2702c42909ca466a65acca71bee08e4748482f8fea13943f8482ba0b2180c417882b1c0a0094767906904d63ae2415c199105e066c0ca8ecf24f232d4415527d868e143a93cc011003e02ba93ac4bd0982196a72ace931c4e08cc6634e05a4ea18d40604cb59c0a39541168cb49c07380c71352778542039c1355275905e416431a867320be148432c4cb3a4ea32cc64c822f191132ce1188cb2a4eb3314711822d1cd13b3e31a86731d9e20bc9338eae82cf059c04d80b8a4db22842728892a4ab04dc040518f897e06c244dc89f11260f2c44d4ecf905e3b7a757c2c91cd53a0635087569cfb05ec0b94e1187be11ca701ccc7045a39aa69bc1811e8532ee26181ae996708e46f44b5f9c223b3c8eb8cba96af089c11582291c063ab48eb8cb295433c2c8a6482f85a641a492a926d061a38b44178a1b9cfa3a24139827104de3aac69892271c0103062f380c107ed246673b8e8105923922417d06924ea41a44c286350ce64164301926d154220bc716910720d234dc5af8b570302))) (q (q (ReplayFast.packedGroup 6 0x50ae0b18161080a50aa930c7371e9650ba200c6cd24c21cf420083aa8e7f11bc23884310e7d51ce228846ea2f702cc7a5873728a60b7433a855122f5456ea29874b22b551c63a68fef287b1144a1e546f8bc23e5284ec19b032e0a9c4205035885240d2011c0232139455621691548c9311543244a1b84da286a21bc3cd086d466e214919a8f570f343d551c78c12471aa36d37302b945de8bb86748a67108c299525f881a199a299c3d70166497a1bec37d0a654d76228935d278551ae2ee902aa2df0ccc206916f07894c760a48ffb1e9618cc98e546185c61564332537381662bea8adc0b307a251842388435086210040b0915b26e54f4604e93d08e7f101439f5469886a11ba39fc0b30e7e0ea29efd3df0ead519e1018258a4bf0cd492f546589fe1892a31c3d128a53b3e1eb8ecea8c30f4423794530e954c6e2838628a3f747ec38747a98f521c32332cf4b1ff6198c332843f2635322611b8c88a8bf02cc05f8cf0a0c3489483081b4a8bb0c8418e839aa8b718b432354598c56191253ac07114e9515e2df8fc6a63f1994206931ea8ab006c010831f01720efaa29c7371e9602cc88cc16302c2103c88c5221884a4882a28c45120d50c0e08482c30605513e1ed8470a89b0f5c1ed8b6aa8970df4a24c4d70add511e1cd839d06f60fc2a22c1152575510e2288fc6a883152c1f58394a693066c9a4543f86f60f0279acf350c8d1aa63548720a87b18c4a1dc53b0c8d50e629d8ef2a86f02cc5a0543586f60f841cc517f8a160daa838c46120e110ee39b8f4b087e10ec8bf543386620fe28bec0b322f9406e7db8f972055146e21284e528260f543a7851b203550c638e8762a85f02cc8bd504780e2411aa16c37b07ba46841cc91378aa244da2c8c53b048a16428d0c37b07ba468292fc6cd1e961cf43a5925f074d50ae21a846aa7f718241748674a78f02cc8bf52618d9a3d2c39e874b24c11dd61bd8774a4ff0f249e3927ea097114c9fd846a8227044c82551ad81de46b27fcc6351ff150a6008802302054cbe9978670a84f0cc41ff54259aca074c6bb54099fea502417f542386021c34a10cffb2665507e0368356a83b03bc82a541b84b60ab2a0cc3d5282f10a480d54158472364aa09c3d508e148863c492210f251d1e3a386e4a82346a438a540f85c62b72a06c4252819428e85183faa81b1c3438a92219ff6409c910540b8336065c15854098e1e1af484954078b7e0feaa02c1dd2571500e17e8d8ea8030adc47b53ff8c6a422a9fec0ef21dd4fee3a686bd23314fe625e84bb07ed1cfe39f86d102b94fde8368646a7eb47b41b853f38916153a9f8c4970a9d4fbe29a9309046208dc724503988a240e26d2c301216a055a17bc2f71b494fb601781a4a443488489953eb83d61872086d3eb021a2b6a9f5d3bf21be36bc1618781821a241223fc47f0f014fa60868b02a7cf0bd46e053e584b60b2a9eec0b315f94e7e0a483c28def4e7c17f410d9e86043456a93dd0ded1a060708680821b4efc136810ca7c70a2c95d53e18bd6418619783fe821b10949e187570e2e1d347f7874b0e023d2c228814902191bde9e988bb1e8623fc21293c30e961d343ab8f4b0d7a1c5c16f90608a3703bc909445d9bb237543098dae821b0b7c318901308ba3fb4166816106020b2c32385c10a360434048825d04561bda9efc71706014f7686f93be8df3093418046818d021be28cac14923294f6e1208300a0c3051422a815720c205829ecd041014a1e943618370a78b02ac0ab53b781663b6a9a2c2df268941fe83f85bf07f603bc9e286bd0e1e4eda83fc45520fd4f5e1218304a7ab14ec32153d3858636ba9e8c06501711b3e367815ea79f10949e153c5828a4f129e6c0ef1fb147fe07791fea68b18c49a28644a79709340598382a7930f7c7df53c7a2ce1d3a9e2c45502a94f0e228846c92570f4c1ec892a926b24b41e68934a2a710148a9539fa73e1e729cec61f049a4e729e0c7a720811bde37b821a9f3f0fe47cf83faa77f0bec9dec2d71b794eee8368156a73f1c44202939e8c3f139421487330c3e1034826424984920c129dcc77d0d81242615b82c312114ede16f82fe95ef2bfc2b28af6867701fc19d53b58c16440a9d9c24d15fd4ec61608a6c94b3091c52c53af88c60454304842106ba04f29d6c63527570bbc33853a9822a01fc09e53a7856e052416f93a7080a1e729d3c2df02920adc789879d273e1c428b8c5f322e14e9615b9066a7470f8c239507f85be404c83f82fea7430934182539f8e66454a9cec71106090cfe18f833ea1d31a5c06d461f8e661cac30f90e906a13eae1268b088e5b3eac39686b487cf0f9c239539b8c1219ba9ccc2271c4d143e259850ea72f0b8c5ae4b7f85be0b945bf449b8912126c2f651b1890246c29cac2c31f991c263849012a727121c24c85ec9a7f126424a83211a7d4e46243848f0a1d4e3e90e850ea64f123c18f849506424c9a9c6d2c7027d4e2e0499386a713081c9b8538780b602e29c2c2af054e18141345383810e30ba58cc2bd1631145602681b285a30da428a41938322064c1685381809a485a93bd27705394dfe04980b8a6fb039c13441c7838e07240348fb0a6f7028c227537985ca2d729bbc217041e135478a5375858a239a2d9c5b30c7d4dce05983a6a203016c0404dab85d2) (ReplayFast.packedGroup 6 0x3cc15a81512a2604a2864c0f3219205428bbd24122ed54862f283faaa3f1c94194412f825e03bc094812b0c26049295ec14525795476836876aa33b11cc2ee92870c4618a42ff84b7071a4672a8dc6bb0d7a3fec3a68661080611b2a8cc07d0279545e3d38646a1031d9c1609080aa2b3a042375513819e0c1281cc1492071534e1da85708a2b130c28a47598336065c153447b8946513220ec4cb0a3e534a20ac6dd0a5606f423d875886c3105420e921d041a0d84289550d837e1d1427654a786560e52163c273058d512603f813e9cdf028c2938e6ea7e70b4c2f4847307ee0e3432d5005a00a3fda9f6c0f30b8e455275fc26f1d7d4c0e02f92c8813f027c05e52f385be27d27accf59015948c62319302a017402c6ab50e38462378a80bc48127e5402e6bc822d18d912be25793ec9fd7108427a9448951b045408882ee8227043c08944e1951a138447284731e8606040be89e107be02fc9799043150e2a3c12b824d19d51a6e16c8ecc8d0f10443ce44e1951a25d48058a871fd62a442708a850c0211cc1e383e9151201c42748a83056a03cc09486b50a2e405ca5544e188e60fb47f58a9120160fa4544807108560f1c5438a8f04ae09341ef8a8b066a438c34d80dd01521384398868720ae0ad45428a8309d318047dd44e1866a42cc1a984e109d20c8c19483f707f21c8c91386d903463802871c42b0e561acc1a990e30255402e23992311fd62a447a18473078e25d40bf89e1028a0f7c038842b02122a2c8e4916b086e137c805523187d22a227f5cf4324620bec0bf89e1150a3fac54a90690c12529a918d2312a1a2a545429511823a18247d782ed089a18f4a87d367266205e2a86d4e9150d48c654382c31f9a2782917c52f24ce19ba711c5110c0210826f4cde9246248bc7254de99bee388c1158de8aa173b3471381d51c85542677b86131de143c6183830b1b793b2e69d90f11d95541e1048fe4aa0b0c2c6d1547985d21824a3c8fc8a4730cd41e680b324711b9e31384b521590b1e16386e704b94a4e25582392525540e30082aaaa03109c82854ff822a0aaaa1dc455287553f60778fd0a9f7515c82254f9a97205da1e1c63302920b941e151ef81e647ba7e9cfd323b939160e38e44a9ef18c478e54f59da20c1c744512d884a44b2a08d411060146a620191a888ff0ad423f85caa9e70f7ca1f54f180d6072aa77cfdb0c76461a384c6310e11448e2129123266553b62f982c31fe953ae7798e27045e39aa790cf21263a1d2aa74c2c320cd1996171866521b1500e2a4849ca4ff108c19a927e9b6336c4a018da29f073e0c3ac54e78bfa19d2a72c4d51ed5173e6808dbb04fe368a256c4ad0b9d4ac628e92b09edf0d2c19345cf864e3dbc2e754e3864e3dbc2e554e184ea09e46b14fa98b423ea2a6fc0af012a05c2a6ec015001a0212672cd9719ca031463f54db802a003404054d98afa4b42a6bc57b25a1535607080f484bb16c412e41a5894a0692372c6e50dda534e0df8005043537066de8dc1060e365aa68c11d0ac2533e2268178a0af10ac82b433f867e009c03d836ca70701c49c154cd85d620aa8d2c13b234a0502937cdc124de3682354c0f50d520ca22e6c5b10b99532ea65827b04ea3ac2a65cd4104de34e2a64cd0b04ea3682a63ce271a9209d475c54c598a60d3477354c3802e007405e54c182b2136405f92590ae215bc7d7848320010396072814ea97f1af4a47c74d08dd412e212904aa01f05148074e819d0203626afd48f1abd52f636e86f5255e11f412e54bb82f604442fe902ea97304fc09d805b0082026a77ec043097206ca751cea30c263aaa74fcefd1d4615fc74f4efd8b06160477e413981fa04e2a5bc5b504c9145614c8514a96b1284264834f0b0a13baa59c4a30e3252c619394af8e3a1b7aa56c3d128e532d602d8083001a02f2644ccb5191152ae202840f06ad0496215840f024a0d5a7f5cfeb15222a1c0c0907b11c93fae543904512ea16fc0a28feb1e8552a636287a71f8d3fae0c088e521a217945498a830c5a11547f58786a94f2a4c4ba8473293a0f1c8bd8e111515529633394a28f5318b417181450d9e0c0420887a8a947109423854a18e6e3fec1d44619885a0b0c30c549f88aa1af47f790ef2262404aa4ec6bb0f36526e8779131208152661738312a3b30ba430491d8a5cf0a1ca418269003a4b9aa4bc1eb252552566fa8e1303be37726afcd571ab607d46af549385720aec47954919a2609e470b4cb5a92232d41198cc4a92308e411a8ca69913388c6448cb4a91f523c0f581e71b51523e6c881ef1b1952367d891baa91718d432b452f8a5e442aa44c0f30f2d521e088817b027d4f1e39b8f4b278d51a631a8654a843354476c827b1c611cfe07281028ac3182433b43a987560ea420685608ccf50843a543ad87a249843a594690e7d058e0b18161081e104421e843f075a416c333548587a2518c200942b8e9650aaa41c00f001a08842498268a90300ac250944d869a0c9a5b4d44d16d20f645be547f828a1b3a86ec5fd232540c6126908124193c9616f8149084a3c9486e83031e960354818547d827e0c3c02f8201039551ee229846ca8f315cc338547781de049c097486d90da51d608a86012685140e177910689f7140c27d90009e4305243198f2108e150be17282df16f5)) (q (ReplayFast.packedGroup 6 0x6f430995468123074425482310456355c610953d03fa1a146ca8d691b1a184c2649547037901566de8007046208ac6b984f108fa132402a8d5718da35a402481fd2a7a36346108d9503ee09b413f827323a633f46c5848501ce3c1c152813f0205015627884c908fa36f400382311ae61e0c46f805503f635b463480492a7a35d40fb826d04fe09cc8e98cf91ad612140738f072212040a02acd73000e08ac1188dbd09e2172426488df00aa024423e81d1095206446338c77064e0c6438d87250cf21a3c06f80770246049c67b8047020609b414b81f71ac517263568d65099207ec63485c919b11ab6264847d1aae31b466e86851ad20654024809300ca172ca9e8d8d1b2a07dc136827f04e6474c67e8d8b090e039c01344f183a236f42548007046208ac6b9872109e2355c63686850092172ca9e8d8d0eaa3652278c7210d5a07446de84a9000e08c4608890b183613c2608cd731ac91c860e887211b7a12a40038231045635cc0de8c11183755343b14c1183a212a42788c111aae31b4024953d1b1a184c6ca4c119aca242e0fd8d6d18d2184c024953d1ae9237e3c18c1d03f6306a3c1c201040e354a390c4a929611ab62768007046208ac6b985cb0d0a081c6338cd70d1300fc8d146859aae31b466e80432345172e60d8c031822172602491a289db0d3401894b289d700ec25485cb095a538c391853b08fa1d9427541f78c2612a401881f9064e1c8439187830eca172429d84f2800f35f40038d81095207dc1a38d731aaa14d434286891b0e35fc27681ad035e013402184b919f6307c9248d8304fe07e409388dc8d131a2c26184ed036201246dc46859afe07440038d81095207dc1a38d731aaa14d427686890d16541c72381fb1b0e360c60f8d670c26132434246899ae635540fb85352a7654e4024953d2055172e01d832689db172c149803b19f5001e0fb83471ae6355426280510dae06d40e8826d1afa13b460f8bd7264a07f46c18d791ace12842c384c909de35fc3b0953d050e1b7437a8d871af616c400344ed9afa35cc6aa805109da361ca9e8d7e89db35cc6aa8051098a1b5c0e881f7068e14d42768d6703f607fca9d8d791b0654e42c386131afe13cc7bc876519f61a3401681271b8513b66b98d5500a213140da826d0dae07440fb834700ae13b467d802d024e01dc34486ad1af60a1c6bf46ad81c252f2276cd731aaa131463541f79ae635542768c1f03ee1ab40e881fb1ace35f446f8d81098a242c635cf791afd242e02884c5036a0fec13683f5051e33ec6bd86a3805a049c07094d5297a1a8a46fc1f71ae6355435682091b0607ec6b384c909da12840e885351afe307c1a680311afa172c3458d870eab184c342c4f10ec61c7434245cb852633ec2e583268d5b07dc6b98d550a6a1b5c6c086ad1b0612e4a838bd9036236e4026829519f6361c2e58f7a8d5b35cc6aa86ad009a06b41498d7e8d5b13b460f8d731aaa1b5c6c0834d006214d467d86ad1b7231aca4085cb1976361c67d8c1f1afa0504093827f1215172e14a85cb1b0d1ab636b8d81095201249b881ad1b0e0c9c6bf85cb850e35ec33d8d7c83ef13b460f8d731aaa14d4a9d8d792a7201246bf85cb17b21b5c0d68d831b020a4c1a681f719f635f40a0812711bd172e6b98d550a6a54eca9c80491af235fca9e8d87094e13b460f81d10b963de425c84c51b0636041a685870d0a1c8c3b2954509e51a16018944c8b9707446b98d550a6a54eca9c80491afe54f46c384a709da307c67d802d20c209b41438d7b1afa03842d8812701ea1a8c35694bd0d0a359c2e581ff2a8513b66b98d550a6a010c5eb8d8309421d54a9d8d792a72161c6bf953d1b0e55540e881fd1ace35f4264861309da1d8436e92a719b55556021953d1b0e1b5c0d68d81050e0a4c6bd8cfb1afa554e33d8f7a8eab35cc6aa80430a6a391c9928207098613146c38d812a9236e4635828705261d52aa8c0832a9f00540575549a9ba02baa86c64f2369374602c950c9b8701dc02a8cdba346336a6b9c22f1b1131de6ad822f1af91a2e65d9227098648948e981d100520144021868b2a765524a8381fb18ee370c6e88d071ae6132402b80770d124abe36e92ae98ef08c467d8d811b0635f46b3834d2902049c02b87250d1e01da345c1d118b654e463d8c771806541c0fd84a918f231a4638834d00ae049c03b868b2a9b1c741934db99b7231caaa5c4c92a191d5667d8d7b1afa19ec3aa5549985608c460f532580864c92aa3c74509e1370e6e8834d1b8555163098d7c9b7336e41188d7eaa87184c6c15541aa8231ac1138c66aa8308cc1148d54aa7f31fc6cb82291b1154f614a9224aa7754ec11b82311af154ee6c282291b2554e66368c7b045631aa396c109085a0b0c27283d900e21cb482b55378b7e494aa55d4ab20ad1e6615a8798aa6b1b5c1fe5533a93e1c3a88cc453028e02ac93d846e87531b443da86cd0e7a02cc2ac83a88e731ce43649118aa6318048e551c1a382068aa97cf9b0c5154b603280bcaa57014492e4f898c0242fc7c48622aa53182415750d985c64c7486c5527866a0f341d5552587a25292849c1450d9e0c04208870d0e1e3fec35e90930cc1548e31b914aaa270b8c854535388aa03cc9a952f981de5482920c2c322a64be23cac78b0f261e5435e86b70e2e) (ReplayFast.packedGroup 6 0x307a385c04d052606b2257c27d095d172e2da94b71ea64db40128f1e8b630c4418b855382de4e1a1bcc51d251d064e17385cb032605fc1bc8ad488130314678437995ae325c4c241939e860b9c56a85cb05d6064c6b58b0a83270b9c2e58ad71a060b74173898507b618c42288457028e11bc3a5874d0e023fec62486bd1fde53dc0c9911d0cc60dc482086470b62210c20485f90aa6029c25383790e1535ae4ca83db22322a52681c5cb05ce2b5c7a18d0305ce0bac16e8ad5130a114c21283db08d61d2c7fd913515b9340e1738adb05ce2b641739287063a177431186290bf617fc25b8841233d325e5428ad187b6446219bc335066e0de22e5d3350b95295e6528c87044e325a47ec8fd11b601c452b48fd80de01cc47e45cb85ce2b5456882e705d60b746b5817b05ce23e418482e705d60b7456e89850b962b6ca808d030bde3eea2e5c8410b952b4656882e715aa0b9c1758d6c9ae303fc09d4d698c6635a26b6c2dd1ad72b743198ad9130a114c6b4d1331ffa498a6b3c2dd225933ee0798ac895a333ec5688dbc8b97172c6afc31d250d354e11f8df495a30b9c4c282e715a23f846a988f9084e2a149e180ab1aab1d3435e83709a0747bc55e4ad185ce0b746818ad11aa7354c1698ada9aa7024456d4ad1822204fc02082dd05ce340c0778453060e354c3a6877315a20b4c14b931b15e52b46568807f0a0e06b46af8a529aa7051c22991f09a0718c4077814721de1aec36287010f4e0b3410c8d03150934169e184032239340e22980070c8d33ee1738ad499f342c48504ce383ce38e266fd21d0c4933762a88cdb816253ca3c8c3350796156492b91448d6f01c427283d9209a1e443c985170d6e52aa66cc1d51d05335e2ec95228ae315c47544cd585a6526263ec601232531de319843898e300340da4c6fa66e49ba635c53522c131a607f83fc98b711b42028fec985b0f4c6164c499ff61cdc2ac83d3263d30b61718162985316fc82743a985c2508a0b1c559075202cc0b144399f96198a21bc3350ab202cc8f591c8882710dc20984392391309e215903e984b0bb49b34c2381660f3419a810922da415a610d25b2449307e215807122d5307623384e08703106c2fd838098373dc4a464c17828a46647e1815e982308149624c03822a242e7cb82ac91bf04549c64533816614cca31942a8f0717fc27b8626882f0a5465d4091a50e177484186290c460c7425b804f2852105c2ff85fb0e7e127486b80908eab177c8f34745891a182c13482aa8e4b01d462447218bba40f223dc03108f51ab62f494688d530ba49b38563238d1a9600d802502423a92351c2e9055d13ee2fe84fb0c4d1a3e71e81eb1c651a2e0ae874b080a11aa342c5fd29ce476c338467b8bfa53bc31346799ece05e22e5d2870bba49d484445c988aa52222a0c021004a053c8f144f380de4082278ccbb2a5606b2275c145021241f223ec14520390b1e31a854081eb174c80840918a4a1952028c4b30b26153a016c5210b2e44a2003cd73000e3592014c4c903c63742003c0291b8a11f4003822b1ae6365c02884c5036a0a1c36b81d12a7a3de41189325041200b407a838f180631c463c8c7d18b6024463740f59b8e369c6cd8dcd18aa340c048c613024e0384163402d8dae07ec10484c5264a01440da828704da07447bc802d1a0a36746148da90d4635c2016c6d703f613149928051036a0a1c13681d12a7a3de411885850122237c4858cf91ad635b41a784f3024e00b407087630d4a03d2048c5850942074426482a5184a30b4309809123110a9615294b488fb00a4003822b0a6a36e46d98d8f098a1b5c99281d1041207ec6138db71ade132402b838f1b6a52d43b086dd037d01de093802d00ed07de26481f6864b131c27782a58ec21b7438c41f789de1d140de40299ae635940148dbd000e08c40fb8c79009254f419183f683ef07dc0188dbd0952001c118822b0a6a12e47bc83252a7231c462d9507024e09b414382a518dd0c9625c8f79006212a45ec91d3041209b41438d8d19fa362c09382a581c21aa20fbc0291b7a001c118822b182207dc6108c03260e30a20fbcbd7008636446d4953d1c8e374c14982871a0a07dc6ce40299b7a0c8c00382311ae600a402a8bcb18ce011c1fb82972a1a0b6a02ad22707ed00a6014834d068e001c1158d7300aa33dc60b8cfd040e010c15240918dba074446f84c9037501566b98d65064614d402a868b07fd0156014834d068e36f4003823104560a5402a8d95185a024463e405580520d341a38007046208ac02a8c251b1a31c4048c2070086552202acdbd050e00ec014834d068e12a4003823100aa0c940488c6e864b01240fb8c23040e0a968d2808683ef00ec25480918cf60ca202ac0070456554c6c540299b7a001c118822b1ae600a40488d5718da01247b6953d04da0a4c6ca8cfd00aa3632048c0291b7a001c6088231012207dc0d68e47035e002c6018481039613b463441f784da0a4c14a8c5b18fa01546384091832a01247b6937103620a4c243826d09be094c183845d0c52468c57880911e723cb406fd37313fd02466718cd519be015630984ea805336f42548007046235cc0e88055005200c404888df0992037c63391a319ae06f436f871d0649037e04888df099207442548231040e54f461285cb185a)))) (q (q (q (ReplayFast.packedGroup 6 0xfe460ac3f70bd2040a5ffc8a917fe300e299932897ff1f54161831d002600941fc83f702060a5c7664bc79136214c0908855109221345e39063103f305440f82df27952f1e424889b20c604849c880130036226427290950fb622ae041807118ad226e821884b109a21441e487e5028e114c211847110631d3435e882382ae02ac416436d9cd63a4c1158ef2810302041b6481b80aa0fe23dfc467030d1a8e17694d08a8319147f790e08a67118c31a90950a810bce18e831f07de45fa09fc2ed1f5e0474a67412185e62124455813f0a6636e440d81210d4617f4009801b010621341e88495091e1efc0e7931907e215bc33a8eed0612373a3dfc5fd0932009417493fb0556496413491e105164642351c5fd091e006c0e586a31089048609f80130036206c0418533109a36e41e885fd091e121c09086270f7e20c4289859918aa01c40378822906304fc29985fd0242189c24a848f10611efe42683d1092a123c3df88318a1215ba3dfc7cf0026006c041848f090e144c3df85991135206e29985fd08c604fc752881b0243009400d93fb0cea0bac090481b8a6617f47ff92588ffb051c2298fc50da302ac93d4533906204fc18e881b1062367442688ab027e14cc36883d1084e11c43a5931d10620c7488c87fd250e35e443e4831909a1b441e888ab027e14cc22891d510621f7488c87fc90631b4442683d100260094010801b1af21fac88c8830913701cc62a46d1827e22ac42685330da222ac6bc88788da304fc45587d3109a004c010801b01762064059919510f2204444f920701061b444494811816618cc1e983aa8a671f6c45283d10a661fea2bac14926d114ce0a384531f8a4c043a6886b0d7a055418e80ef1b050eb6009802524ca3ef4081436f9a363444139827729210a4664d8df91bd608a46454163841a095209fc8ab05e62134010801b027e21bc9828d79102202ec0c492e0827f22ac4268495063e0084247801b027e058c1489231260a18046bc9193017615d41b783f1075a0f4444d436f80fe14341b743ad97fe2f1c99092d485230b744268013004a008400d887907a2374a0b1c13f1156213400980250042006c0b1887907a20a4486e8f0f18062204439933d05ca14ca148c84d115604fc0b1887907a2004c24a80250042123c00d8ad7075a4cf4a5d817b022222042b594490ab20fc46e54163863a004c1908495093200940108487022a18041558269218a02bc8c9854f073504fe0098499004a006c0b1813f108a04543009207208a0aac0428269052204f2601c021003605ec0888821817a05da09fc1631156213400980250042006c16e882110f20f4409f841f02223ffc99e853310e504fe0b18821115621e416e884d0026006c09f808507d6480209fc3d100260094010801b027e05ec99e853310e6141c1b748218026123c00d81150c02481c82280850396300c09e41639156213418f8821113e21e41e992311af2385c452881905ba058a410c84d00260094010801b1b86385c56b882107a6092c1d6933d297605ec088918102ee220403680b10ab2528487443ada2b60eb4172855129ce220270bc4950932123c24381150c024afc1574dc3909a0b746e1817b0612385c5fc93049c2f004c012802100362b5c99e83d322b5370e16e884d00260094010801b1b862b5c1e98dd3a2b6064c99e4dc389320094247801b022a4c143008fd903960ab4134828917f136e6455885091bf18047ec88df180641126d4cd9b0fe611546d34d9b88a2370a60ac149028e1f72455c2f31b1a1ed422f930510dd1ed669b8d8c8da301c460a43ab8da21ed4366873d0ab20b9492f83aa85e70c746cd8db905e6206e94387d885e736e440d845f1b5222ac16f82fb109a008400d930510fa150405d863505e537462fe93aa9b73206c6d488ab1b3621346dc814905be410c9e587d49b73206c6d488ab08be4c1416f8013004a008400d814f0fd636e49968105237a1b247f78dcda15a16fc8204db98c82117c69f4bc58d224b7a40dcda91156206c6cd87d305f62134010801b031202ec0598bc5260a21e26d4c81b08ca3634982909510f133ce98b930a916b14d491e48ab9036366c00980250042006c40c87bd08be4c1499e481b909a36a46c68dcd063a206c4268da91b1a373445588b5265a04147f68f4b0e9636e2455c2df109a36a46c68dcd1e420f3c67988aa9b9b18c42288dcd1ba60b7c0a490091ba222026e9c013004a008400d933d1ba34b3c9824dcd8bfa1144a56874d1fde404c2df86229b53366c6d48db50f8936a66cd884d1b9a1f14318846502223a94a56874b1ff636a26e6c4651b36357c3ec930510f936e66dc8dc388a636726dcc84d07a211ba6dac111265933ce42683c9078e4c34900889691570c7494388aa85e702cc1798cf2916b0c7494388b49b4f0c746d3481b80260094010801b250e206a6d4c5ef0c02220417086609b4f4a1c4514d9d863a4a1c3fc4d9b82463632124c2bf0491364608183f89b1b0c74009802507f20fdc2f281029b0f16fc9204d838bca0ff26c0d3351aff18d42a04d1b9a22346c13882751c2d35f622f8ea49af7082c77e4d798c0235d6232811d1d4935ce22284209937326c119822d1c99326e6548227193535b60ff870a9ad7114c98044eb885a0af42754d0385760af44714c1f8212) (ReplayFast.packedGroup 6 0x226c010801b115602e46bc884491571d443be885301020c8418f83c510d215442c784df23152296428889b10a60f6c040831d06420c7ca5187570ea21a843be88a5077e0ef4058855101b6163c03684df09ca0dcc42548a5909221441e394a510b6528c3ab871711360c1442282c3261e1f12451c3c7085a02041ee913910952286237885087df0c84040831f077e3cb41ef884b10a21f94411814707dd226e424824d10a512b604983b52a5900ee01d84ac8b9b09e42e64899832e53023f9c03d0fe5154e04e85528f7f056c3df4897822a54a244ac4a91edd1b9e2fe86e690fb08cca4b487981665212194c4b1065121ce11592b0895f07b425740518a420142435c287290520961908824821b19040864869a64e0202432d1cd010121867b5848b1f2121762149046909b10ac89e41c58eb20712418c3d322f915a62b493fa905f24ac49a482781fe4eba412d4550101208e211941290430a4c0268102865300f4194481f8cbe416ca93481d903a0ba455e481d8bfa1b9c8c5883d10761a1240cc205258d20062ff84d50c4d1fee0a293c48ff30b4c56647f7847208b472747f5807e3cfa20bc4172a691fce258924703451fc62558f0481db0a2c0768f528fd73eb427a47e7846a08dc63347dd9e860fc2347c68f0fba52540ed81e31bf51a3e3f3868f03ce07bc71b47e79bba376c0fa8dde8fbb074c0ec8cd8835f06bc0d68483242105d699b81748fb712ac94d47d99956323411a8cce82eb05d40a6821c8faf04749c247d5849e3d8c0dd47cf9b7e367c1648d848f7b121487c47bb88a6403a11ec23d21011e4618e85bf0b8e31a43f3473b81560362345c73b0f5e1e422b5c3f705320fe21fec31d00260094081939307f910060a28160872f18b479a412188a605141e880b3080249843454081824221543f28081109a0e5c1e78453084a11ac3a686bd08a6051c411447188c611c2299c63322a10e5e1cb885287df0fbc3a6408190a20e5c04081211a6e14cc2b587bb010234dc22f80250042006c62b8d3f029e05fc43e82e7023a20822b5c7bb109a020469b831d00260094010801b266a15ac40e83f907ee040c14b80bb241d1eee18e875387f20fdc30ac0ef0b7e1e4a2b5c45f1b0114ce3dd801300363ca49c887f1105e22aa1f7c455063a0c8435e8fef07de055a1cbd043072e2142238d4cd1afd0fbe6358646872f21343f283d1072e2164229842508d61d3435e831d21ca3d54877439798ae0484679932885e70bac73e40818ad611c4424884d072e020417983ef028e1d9c229883087df004c012802100361faa179c08120ba21e2040c61501020bcc3dd85330c1235d479287dc85e70c740a3876708a61d2c3a6874f22463d2c35e873302aa03bc17982c31f9a20046ba85ef21761862179c7db08c618247528d75020a3fb43de4081a0ba020430487d3058635d47e6881881030c74009831f0036020445294e90fa5020617983ef0101185618f92311e1e18543a990670582410c41247539e1e185482e88a48c2b14cc22991230ea6209a299d5250ff50e5e30a84710a661fcc18e8013064200841f480af072d14ce2b58849024214cc3ea47c78f8e1f3c3c947d5863a126424383f907ee4ca407785bf0bda0a5c3c98d110fb114ce42486150ad62134009831d07f200941fb85e902061f5429988ad114a425440f47d585c2419ca11824d0fa914ce18f8533246221e230ac56b08e22124426861508a61d9c3a686bd20461f3e0778fb68c2b10943fa83cf289e52943a687fb1fde18543fc845120261f1e2df902a8c2b0c740098025063e008400d83f907ee17a408192310fd515ae23888490242213418e856b11420fe41fb80ef0b7e185445787f70f27115487787898d8a1e9c809461598ae4ca4299905d116622a4126863305c2156421c456b8ad60c743fb845307f203bc81186bb0d7a3fec3a6887b261e22cc236863305c2100c330456b8fae0c74009802524ca03bc60a8427115e11449e190cd0fed11c6090889b178e21a423888a1112a108c18e87f707f2114c07790cd282511c642681211092226c5e3886510d20c7423890a707ee16fc2b58425079e1e2430a84e510e64c3ca5288988c2b185c30a82b70be621ac987885c8f13004c012802100361e243c98ffb204e4ccc3b387fb261e1faa2b5c4710242226c5e3939124da15ac987887888e3212444d8bc710ca2144426812110d210941e78471109a048443483cf0e9a1af43e380ef10c21f3c3dd48618586146c3f887cf88a6408a3e3c74f063a0ffc2df85e90f8e0b0ca0b874f0d661ccc92088610fe11f1e18e83ff0bd21f3c3e382b728312186079886090d322a444f831d0fea0fe40a3876708a653f23eac2c3056e1f5485388688ad71254247889f109a22942b585591e0121965e3889b1092214c090884d063a0c8443288a1112a22bc1e786cb0c6211443a68fef0c8e14d41f8839490cb04849c8831d112e4ca443288a324da1f4c1618ed2914711543b390e50e9a16fc35e90cb07fd219643287d8912f2ffc09093290f75219616188a30a36225a430c2c310ca146c4304bff85861fcc28d87f0978f048444d939110920c740098025178e2ffc601885507f20fdc0818299052e09b464d8d1185863b3264dc31d264638847638ee3007a12c4160924f0651315e18e8013004a)) (q (ReplayFast.packedGroup 6 0x395a340c3db15ad0f9e00780848767114c3b940eb8c6a2b2a009c63500262b2c0758013157903ae1d982ed01d6182431a863b07ce19166358f9e87cf11341d9917505f6062c1d982ed199d0ece1d9801313050ece07580131592527c1d9403381c200cc340825c87670ecc009874d0ece1c3c36489f3158a1004180802507ce02cc56143b380261912075c0eb0026191407582dd29ce3204304863d089a118c8ba811d02f2326c23983b308410bf617e8ecc8c8b0b7c4f940eb8c6a0bec16b8edf115a0bec33682ed1956060a012c24d158d004e32285fd0c7618f42318013033615cc01280eb0c4e1b9c90e849c8027191437380131a7618d417d82d7101a22b432288550bfa18ec31e8463180650a424e8627243a04740c14d3faa16293a009c63505f60b5c40688ad0c8a215401280130206300a69dc63505f60b5c40688ad0c8a21544958c029a3712d43134c039d723b341388d48925717f431d863d08c650a45e386230bc21274313921d0d0a05b491448558bfa18ec23188550cda32ac132892b0266188c313932d243a12d48008195203124ae31d866d195609942fe863d0c4e0fe418e94c7032a300a42ac8551a86172c76e827f1d89172e31d863d08c63b1413d82711c363acc0ca84c304ca172c98281151f62127242ac63b26fa3acc762827304de3b749138e1a8c8b24ac40688550c6a0bec16b89911d9a18ac22a8d1b0c8a1e94361863b0c6a4ff47cf4d1b84fe09cc877920529ed33668559040925718d417d82d7125532ae2319475260a19ea646c2df119d203617d880d0c6a4ef2406ccab191a0bec0c5880d05ba333e9b3811d089a05e4304863d266132ae17d8c8d0305327608c925099370bec0c54c8d901a182416e86350c7631ac7cf863b05ba20343048c6b022a502c31a82fb05ae18f4231930526da04f47d8849d0bc232343124c8f8c4a04f4646cd7b091d320630481152816118c982864a98d70454633d37d055530560778f9e901b203431a88550c763e7c0778c150f26261260ac5c715b120362fe863505f60b5c31d82650c7a20341fb831d1082189490c8c038a0a3da2406c85505be20342df898511f2051c8fe9040978f0094009831d1b2120364208bc71b6a20325e3c5e10bfa0b7480092f3022235cc26b94e6915f47ec9d048a588aa18ac35e8fef02aa44c43224855914a215431a82fb05ae280416f88af0c6a2f1c9b38ada978f18d406c88570c7618f4335892b161a296e282862692570adc76648af8cda3b7a452c63505f60b5c31a90d314b5215617d88ad114a119c0c5863d115e0bb4226811d02f23e44304940b0c6a0bec16b863b18060abc15581c30ae64df4012849d125604f442a8201178d300e3048463055e2ffe0328fb103952f1e6f48a92925712fc25d848e914b22bc45688a50c6a0bec16b892b05da113408e81790c7618f431a8f91160605f448282b501e6295c9be8d3a94af3abc75c49358e1e0c02495c8af05da22b431a82fb05ae2c0c0be8905056a3b12457c63515b522b631a93be91571c0438648a58c6a264a33dc63b0c7a118c08a90bf09f619ec282921d1f11228e60d82ae914318cc17082ff1fea46a438a4039895614c401c489b8ca644a242dc00d0dfd21660ef92a285470a8c88b485390a61b4a42ac1fd258d06ee26581ba90a714ac96f4851a86213ba425c4a503b2132427748498966167c28948458b2e20b6290856e904b132c95487478e8e1572411ce91194e08c472547e5a7de4c241148e5c8f8b4fbc742473b8e7608cc11b82291bd91cee3748c8f044e3272374c22b046a3202230c27d1d7d02e624084830ad9006e00d802101710ee623083b9089d123e7658e251a2a09f46a34487802e007405c44718a3e4ae4374821a87df0d243f943ad94ae0eb46fa82291bcd0eb6119822d1c91036eaa0900a81b3036404083e101b6214406c83ad07de215490083d710950fbe06c84950932123c243847107dd0eb606c84950932123c24383ef01b2219442d80db10a20eb44248081063e0c841de85510c5a1cec42a920110961b2c3a58ffb05c2198a39dc451084a487c8a3447181b6214406c886510b60204190831f077a154421291470f66409ca3d87e4875b0364432885b01020c7c19083bd0aa2036c42883ad1096480442a842519e621649e18ffd228d0eb606d8851075a0f5c6e743ad904a05ec3e287e501b6214406c886510b6020418f8321077a154424a8499091e121c7fb874b1ff60eb4425920110aa451c1f7d20325e10eb606d88510f8a004c00d834707ae01c40418c5481b702041f380d9810203641ef8fbf010203641ef8321063e0ef47a080db08c2006c412816702d6113c3348d7c81b70364040831f06421254247856d07be0ef206cc84501b6214c42880d91096208c3ab86a10e9e0f6c1d680b10fca20b41eec2450e750eb643494cd075a0f7442a43ad9b6a0eb21eec31f01020c841df86b30e561ccc429860f07b9036e42988450042006c05c80db10d10f7645193290f89036e23888590c620fba06cc85301b2091441640d990a2214c1ed8081063a0c7c06c8855113602c46d488a10eae1a8406d83dd24750366428885307b6020418e94a30eae1d44350877d113602c406c80a507ba468489b839c91373cb4040484590a2214c1ed88a510aa21146cd846e908b) (ReplayFast.packedGroup 6 0x41ac5ac43e390ee0e6e22a846f02bf22943a6401382be0f8c3c385fd0c6a0b5c07580130c7618f4436839b168621bc3f6849d0c4235cc52d8a6b211a200465d950a8c4317f4269833d0c422cfc33dc5bf0b97108c9ae415f91220f8c3c3863505ae0a0c075801302be004c1f1878705ba3204436886f0c95057e33d86c902bd0e6e231839a82bf11cc1e39095028e118c43685cb0d76057c1cdd3050735057e2fe846310de28540af9453020a2d0421083410fda40022e5d09521de42b42e5866d195628542008e11286d19ee0a384550c561af43818fef19b23c721cdc39b0cf619b47e4478780261e1c58983e312563d0c0c185fd0c7a113408e82ed2a1d1e1e1f1863505ae004c3c389670f9a1f2c6de8857030d259e009878712ce2b8a4b4c1c3055d259e07591ef05051e1e1f1828301d6051c4b387870d8a1e9c6e649679e86060c00987cb0f9a0f8c42b8f429257224414180eb00262b8c8f788fa915b229492148578c7618f42fe87ed093a118c3348857215d22460098abe90af05b4a734789801a450a1f1c63505ae0f8c3c48855831636f23c4c6350c763e7c9be862b0c6a18ec00980eb05060b5c1f18891261e0454304814708aa118c7cf80ef02aa1af43a68857115a222c3c485bf10aa0fda3c4c0eb050618d422a81470c763e7c077878902a922b622a81470c6a18ec7cf80ef02aa1af43a688570d8a1e9c835485590aa3ec490c84c5200122460a384551f3e03bc0aa86bd0e9a215c5a190791689215e59293cf16410f8e31a82d7050603ac0a38455002618ec1f18f4308e6215c1f483df1f3e03bc0aa86c50f4e22448358b44912318d431d8f9f0266118c304889090ab045442a4857a12a281c23983df28be2c7a1f1c63505ae0a0c075814708aa004c31d83e31b7a3e7c07781550d8a2c4c3d390130b7e3e540118c2503050f8e821863505ae0a0c0758147002611cc42b83e3115a24ac57348579e5218d400980eb0506051c23983c71e86410c16b8183115a03cc4958b7710ae30945a2492b8f0e1afc359873327d922b64938921124a171c27291b31ded224660d88559f3e4df415647ef863e020400d856507891fb61fa85e10c4113ee7ed918a8507261414188bb11220ba427d8c6b27f51c9679a846a89f7260c27d8725112203ac3f6885505d21fba42ac9a3246e26823f7c60909f618d43f6863b0c891fb669d87ed074251d43f447ed912218ec8c58d3b0c7a0ba418487e90a0a259c7f292e92a151c964488d3709f70a0c45d439b8bfa18ec23182650cd219ea141c01307360a0c4c1863505ae1fbc3f685fd024618ec31e84fb0c4e26a42828969010e0ae4392439b930a0e6c141898d0f6b0ba43ac87b50c950e6e0758427050647e49ae4283930621544488283266a2632141c28310aa2632141c991112211cc09182bd05060e6c1f6895a873718ec31a8f9f1e8625549fd802307ea4fe47668ed31dae0c342c38e8885070af421686350c763e7c07790a50d5e3d2c8ee82dd0c6a18ec7cf80ef01d6171c15e842d214a1ac437d8283059218d431d8f9f01de048c084906f0bde19d401193f90c7a112476c8e610982088c1cd48918026261a42ac8551305223e17486091ef9215607589910b8e18ac7ee44b5a7f6159423ec2e90c12113408e8f7d02f2530c2b9440b9a3641121d0c63b29ce462c37392f681d718d44c9844d01d60e841798c02874318d41d0801301d62ba431a8d3716050e8631a83a114010fd625b84b507ed0e8607583f50c7618d41d0847d29ce102c3048644881711f4a73863508161af43a6947b084a2d82205d4e70c7618d4205447d8c6a0ba456d440b982a46621d0c14508a6115c07583f5002618ec31a84490c56223c4488b4708fa0b7433d8b871f3e03bc8cc904b182e1aec1e3840b1e96110420083a101620f045bc447d8c6a004c5a380eb0c7632045c391ff1f3d03ae07588551af503ae31a8c0316063d0c1fa93fb115a03ac6bd80f308fa539c184892b1a9111f69fd80f30c6a2d8421682bd08fa326c0a28109214a1abc7a5815d016245dc8e48b54993718d450f447d8c6a0b7423e8a00915b004c45680eb1af6203499a8c9a9af718d44824669889a188c31384cf1e450fd6334863507ea2412667cf37076519a666786689a8f09ec7034d3b863a4cb409983f8999f462c26786e70c7618f431a92f08cd319b469d844d1cfa333c31d86350cd231ac5ad8453143e2d8421291ad1f3d31ae44b94791f920c5407392b7028119a631a8b030cda113473e86690cda18ec31a8f9f01de31ac09986690aa218d46a38b5521e6287c8cc86bd0e9a0ecc5794d4788a60f440908a49028e109489081549a77004c31a83f5125219b45a38c810c6a18ec3368b470cd21912667c3f50cd219b4009863b0c6a333c4948b4719021912667c63507ea34dc4824c9b8c6a2c0a1fac3f50c6a215458148578cd219b42a8863b0c6a11242318f9f00464fe4197839b014a3f3c0a881030d76038c78b8737084202c489743f5824619a431d863508c6215c7cf802309024fe4708832d07ea1124794839b1f9e040c00b80e323750cb6240925107ee005c071832d2375008e31a802307fa19a431d85ed2002494426b80e31ae5215e0918c03178e18d442b91d915b5300e00988ad8c6a2ba2096c2bd02592156075880d88a6))) (q (q (ReplayFast.packedGroup 6 0x36ec6ae85151a01173e2468f808a37368c6ae827b1a0106ce0d985cf1ea6003c28d41b3809a4df424281b291230f6c90a488f9d8a386c447827d04f63b747cb8d42911f3b1470d826f1d6521ee08b811d02ee1f5c3a28f6a90eb004c6d548678bfa004c338486390c607b40f98dfa90c73a0c0f48e128dc3129c3704857822253e4886481d80263742400cadb220e2b722dcc265296e16e4311462f8c5e463432347cd827a050408881888f871cec6fe8e4f045a32b23dacffb204e34123cbcc1b05591e1e65c8e0d045a39623a9c26f04e638c237ec307105519a6184882a8c9354eca9c46458c8a192473d826f1bfd192613e82731be519167438df504ee39da30dc5fd21f917b628286288ae7016c1da84488a370a3c9b145118af24b4227dc4a9006e0c9a275c5792291112604e80bc873712940f88f0486df023c0eb822d08e10a0e2e885bc82bf001c63d8d85045a35820aec4b90412144a08cc4b904121442075c453297e0542011c4492505004e009883b02be004ca1482830f8603cc0ca819b29963472009c0230736057c009815d0232057c14180eb028e115431d86351f3e03bc0aa86c50f4e41ac481415d8046057c47c402387360a0c07591ef02be004c27d802302332f1c8ec402381d60a0c1cd814708aa008c8fe906a80471124075828300260e6c27d815d06de04640af863b0c7a18d45208f9f27f6008c2408e110add0576079814708aa13ac084907301b21aec35f91d91e961acc580815d0162309c9b98f2b15e113ee1cd80eb0506115427d907308aa1b143d3906b15b113ee141839b01d6115485685bf20e61b149e044c1857a2c021d0d23712050e6e1d08013266a2b141d084c105060e6c07544c180264cd408c815f050603ac0a3890d115a2cca25ac3d726990f561ea94770a350e864f986350c7603ac141815f074212d447b80eb05060b7422a91dd0d923fbc8fc9012896b11544f988f705ba30543cb43a1957a0e840af8013096a2af4304863b0c6a03ac141815f01b23e7c3a9878918ce013c79d44b58f6a061418a43a18c6a0b6c1d0448f85923c6a23ed4f51c5609bc75d43a180260e8416e830b0476370400943fd828e11549dd90408793123c9be921887430e8414180eb0c7618d43a9831d0982192c2f643a18c7a442c31d83a104ca04b21d0c15f215a18241d08c9d05550e8631d863526fa3e7a1b7c01305d6057c231836f0bfa539c5e3866886df192400983a10c120dba1d0c01305d619d431a815f07fa192431d844d08920dbc447847d023a15cc9be856902f200740079365076a02bc1cc436f8c760994175863d221604b652b8ede82330f240af812d120604b427d836f0026046425a83c9266a0bac1418b011ad621ec27983d1250a2d4a096c4fb050603ac009815f02320bac99a84b50c5641e447f80f306de0f2431a83fd09e6120483c85c7028e115487786bf0dfa1ccc35988ff085a0af4096828508220e840ce861b14da137c128936a89f70dbc0098119096a0f2499a815f050603ac27d864501de43bc35e874d0f0e4f3c58a4787966a243c7e283d1250a2cc2322c63b0c6a3e7a27dc3c900260464175815f0c6a0ff4279c63b0c7a4044926436f8c76004c08c84b504ca0f240af863509120654a1485ed06de20ea1e4c01302324cd4175815f0506539c25a856509f613cca1487c310ee21d46b583c91f6e21c2279c5fd0026046417594e70c76159404084f289f7004c08c82eb29ce159404085fd0c7620ec279c7ed2021102e8d1800b0a010cb6284936a8233046455e811902be23e420585fd0fda11243f7863b02320a0c075832d08921fbc31d880909f5102e821811902be0a0c075862b157a102c322862b09e6102a324c63505b519162758ad889e728749a98a188817246c83c8916865b172416e94e7213a404208cc01305d21d6400993fb08921fbc304863b0c6a404420581191f3d047e65b8ccb0592327a08cc01327f618ec22487ef20221824279840b023215940af863508c60cb408183f5269e010408f8251042d047e00993fb0c761824279811f0ac60ba40e5936c89e711243f784f300260ba4304863b0c6a319c7cf44f380264fec31d90110c121fb21d0c0f3057213ca0afc64902be19141d0801301d6113417984490c5641e43f78ad90c76462c4208fda82bf03ac14180130c8a192440e815e8c93004c1d084630c120ba408a93fb28f2225c7e485630aca005c07381cb2752306a0afc14702be2c5a322c013074218ec31a86490f0e182417486448f0f004c69b8ad485530aa482046499a6e1134179863b0892462c3f787cb1fb5188670c82711c190e6e0a383db07350e86075828300260e8431a83e385b636f21d0cd3707420ba4336830906160f8c56b8d3708aa18ac77a8e930afa160c32387a5204e11bc56243e38c76099456b8ad508aa3b3477a8eb91d2609cc2be82710b061924a4743a187c618841ed8787074251d456b47878c7618d47cf937d1f922b5a310c7871a6e18ec31a86211a6e0e843e5d47510ed1e1e1f18d370f0e0e843e5814707b62ce40afc15f279d0e8669d83a08f0f219c1ed886287c734dc3c38d3b074251d40a383e28f0f1e1c3e5cd370c7618d456286218c423e7a3c3c14708aa18ec31a846f0e9a1af460a81548c43115431d80ef26fa43bc7e486c50f4e) (ReplayFast.packedGroup 6 0x38022e6c5bf2089118623082d314a20b4c230823f15050686230830d05a6068460e8977149e2a5c86189e302f6239c04884271fee2a643a785f3058a1ccc9f58e8883431184186830905a6068432987f7132e25942e689d905ca297c1138beb1171297e7d3865306122f8445c499783421fdc7d38651132e079c11381e917be426461c499783421fdc1868bef0ca622e664583fa8fef0684328830d0fee22e41d681e712cf394c1168cb0917322e446ecbef1cdd22e60f38233178239ba3fbc65308c218cc186830905a625940a385cd13b20b941488219059a297c38190450f5a4d5c53345cd82f605fc46e8a630ffa0f6c2a58a648343118418682d30fee22e41728c6b034217344b289d902f605fc46e8a630ffa0f1c1e890ff14c117360f382c99d4e088e11c8cb083430c3423087f718d60b4c58b8a5103da068445c830d05a6190432a86370c72088c63085cd015e00741348de50592394a2e6c00f008e00fc0258269187a30642e68c409173195418683090c7222e4119899712ce025c30648b99d2a08e41178bfb044639323fbc461061a0c243278c910fee096c08f8b5f117202ac6998bfa98034c7435d4bfb92ce32a25afc25b023e051c327830905a60b945af8bfb014a30042328d329803281460088d11a6e0454505950308a6283c905815697f70b4c08f82e50c9e2d7c0f38bfa98030b148688a0e97f7047c18680ab19612d7e4ec846502f605fc46e8a630ffa0f441e38a611a6643fa3fbc2d31922193c230830d1c161fdc58bc1e714a11fde1868f53001e007458b87f716be08bc05787c2962f028c5f78b1696bf02bc64a4997846a2d7a45ccbfb046a2faa230c633061a22e4077899708c2194c7cb811f180232441378de504323212648c30d18d532160a382cf0e0e1b0c0a88233047239e2600c8b908c2194c3278997061a49c45ee8aa088c30c342308e0108c222e44cb8b53061a0b4c64d86550c6e18e49be8c0104e638246f2823704463212600cdef04463242230c8b9132e2d4c13e8c0108c2327664e865488c30c34169863708c24df411a8644993b0c343288e6f191648d264dcbdd0ca2265c45c830d1cde322c649cc931c0208a46f84c8b8ca22a825fbc65117ed118616986370ca24df42304c5d8caa2fdc5e08fa717bd2fde1868e6f15420eb25a9c30d1c323a245fb822716a639845e3c6511cdd265e45c830d05a6293c4cb8bc71db23864744827703d23ac462580e7176d2f1e3a98b431c0238340f980e7186a2ede09b804102052d0e13e81e71d55265e52788b9061a0c24169864f1f2e286c4cb8ed103ce38aa4cbcf97149e0b944cb8e1917ee3ac40f4848f1896028c09b80410e7e113a45cc30d061230cc64588b9149e296c4cb8e191d1239440e981e91c7e4b146254997949e327415d817b13de43444f248b9991630cc329864f061a0c2445c8b431da122e66458c330ca6193c1868bb711720eb40518b17178d22e61868c330ca6322c62e82e505a602ac60188b921a2265a5dbc30d1866194c6458c5d05ca11945db80ab129d317662e927104f62d4c6524bb7861a194c9954b4396860a445db8c9a993f3d4c640c01d1901327652785dd2925322e1698c330c9e322c1868c9d149e28540f381f317ba426461a4c9d85a630cc327865319160c3464e826f04f6327c5898097015e003c7a98d38993f08641138b20993b0b4c619864f0ca6322c1868a151a3a38bc5ee82710456382c6f88c9b81da4dea645ce1929962fdc7a98f0b1903003c0574c6b96a63a22633c2811a56089c6904c6384f634bc1198235044e318c6a68fa71a4d30cea108c15982a09f413f8d1c982b35041408e1894af0c344ba8a57131d21e604a80931e1641c40bc845f13164b344c6898f12a6156443c4c0d8c664e7c4a84c0385a6047c81294b707f5047e08f8984940f0c34700411f8612047c329864f14d60c341698a06932f265c4b7895d033e05ec46382b91aa522e615d82bd129e05ec45c4bc794362d4e76b82351c31281e5038b5312e92d7e1138e6c96af130c8e94b53999a2ff40518b459f460872503d2cd130625d42328a0714352d0e5a18d471a692d0e13782711a2d047e1848b4513220b4c4c1811f12e9246650d8e61044e08ac1148e191dae475c65f411f86120c34169811f16863ac476c827904ee350448c8e1896870c241538b431d7a3b0c13e827f1a7235b47064b4385a609bc13982711aa238c448ccf092215047e48c8b431436089c115822916a609cc1648ef9023e475c7144b539d8232e48eb8e0c968739641398e74923324645a18e60968b4234a814b43844e08ac5ab822905922d7a59cd0450b712cd6132826309264912230c4611d5a09dc76a4b319ea6007410e419d833a397413d826f16263e5c6f24b21964209ec68f822f1a592c869888e48962f03b42274b139a4a347c11a8d0c94d719a44ca4a57848a295a52dc63305ca352c9cf82711da1295e7448a159a62286c13d827f1c023d447554a079a66308449549a1934208d411b8c04934330cc1198c0c92cf332411a8c8a925708ec938823504663342074c01701d246ea48dcdd7061a3a9a44bc2e9112d243e1ed91df1e1922b61ed8e811e19146e02d80bf017a053473e94da8a2b3ec496341b38a2a06cc81b8f970a3506ce0d985159b463664137827304e2)) (q (ReplayFast.packedGroup 6 0x2a0c4ba88e5101a13823f3ca97153625dc86189e28c43394c11a8e7287cb37c42308e0081db1f9c43c87f90c42003c16983e5028e02ac0768803100a282c22981570d7a1d349318721141d03b605581470c660b940768ac48fcf1f9c3fc8621001e0b4c4718d3711a2237448648e385a6188443c87f911c6208459948e385a6188443c87f910420b4c31087f9001e282c46ec2e5048a370245cc21d2216005400e848b0926072c13482a690f30b4c4c147f99c5a1fe242bc043242d214e82281151fb23e5ca81483d812e4bba073d385055e039c8cb4821a1862b4450647e785a6048c04887e68fef001c41087f71b2520860038d848fef089c6b047e785a62b24169862113e641ec566906915791f9600782d30cd21f165e787878f0e1f9c6b0823318f51e1e6ab941518d918860c986d10f0e0b4c47b82d3001e18840bb811d157918863c38621266e0b4c0078117000e2af43f2900d023a4e1439f8821008e3e6c3e2815e8fcb003c08b82d3157a047443d93851f36080468387c58ca6117456446218f0e18823e1c19306291cee01f868929bd047e39d811e8f0f064c3c347bd843a4cdc05081708f0f0b4c41e883b001e215a368c00f06291886169809080ab010c5eb92250c51003e169800f20a601543104669a21608742418c708c8b1f943e2462185a6003c82983f88933414c40d43ad8da2498a076c4532a36055a010c601211a0aba007c2d3001e2a0c01080ed075a11845e78e73046a37c2230c227045638ba1d6c0ed0042194c1d6822717ba22e21d6c75b0ca62f9445c40ed804224ac076875b0343089c1198ca0833b259c70041338a42164c7cc402182660084329830d17de3804729822d117232c2099c0210ca20c3446e4021861a3a9c18680210446281a08fc7c3023e08e4871411f990608bc64a4021979e0c347008e53045e246a007c00f03a20b4c0d084610042067408f8e611c323b643298f531dae0a446408cbe823f008408f83ad04f613842298a852046434409943ad833a0084230811f0cd20c247188f971a3a03cc54a88e514b605ec4f0419d8042118408f82d30b7e3054077937d204a181427084532046188c099c6bd15221d34931402183420c340108133033a12641d68be91bea322c6334499833a04cc186827d1c01067609980210ca2194c1868e871bfe2fb464e8c628267008432981a1061a067411381331cbe2f8c6318c8b245504ce0ce8233044e00843288653050209f462e8132833b0084329819d18662f74645419d83420c34649402185a611840d0830d00421cec0ce86450932188413f8c9f1bdd12667cb84988c8b379c1158e148c432c4c1158d1889334df42dd8654833b089c989823504fa0674738402188c20684186802126262c8413e8f971bdd00860d0830d1bfa378c11880210fed118623081a1061a0c2424c926b1bca2fcc645878688c3068400781d1061212649358bf31c1a3ac472c827d1d86194c230864f05222a8465c4291811e214c94941a18146087499b852f0142068422792f517910686186875b043a025c00e82d32216124c13481a1014214bc9bd41a183420a445df4499a996188468e44619dae09bc7604291852208d45f8826f17e90a465f4826f17cd068697581a117b608dc5ea41a184de08e45f8411f834205ec4a98a6b023e096c0d0817b08c2300c08a82d30336003c186830905ca19148878291190209a49c284990b7607048458a5710f2421a322c30d06120b4c7a98b3119020a42230c95105ca30320d0c1a105a602444c841a191760af45a9897482670c3432986510f7a08cc11381331f4e2eec73741339a4209f469340ed861a324c4958bdd178d00861868bd505a60c34699864f0c6e19149be83fa801f19a416981a1001e008454d823f14d1008600781a114d619a41698021026603b447180f3149e091453f88e71a2608d42a58d3c81db051c69b8a7b0fb2114c0ab86bd0e9a03b2099c00f047e06843348a948043003c0108461002e320492a89650265118601081a10cd20b4c07b88e7149e008400781a114d632043ec846080430b4c5db800f034229ac01087d912cb033c61a81e718951f660558a4e88c3321c5e08bf7046a32f2010c1a10cd2003c0778a6b02a21af43a6802105a62edc0998a4f048a29fc186854b134203543ec83ed01d904ce0998c8703d23022099c1e703e63012010c00f034229ac186866905a6011c0578103003e008469b8137026603b45da8f0b0c9e0fdc19790d71f62487434740ed949e29ec12284530ee629fc8a78a76801f0684535830d0cd20b4c2308997001e02ac3fb8c8101da03bc02381512346040c35e8d3702f61d3453d89df076629bc53b90d11e5a453c5408a79209503b607688639ea60fea3decd2b04fa34ba076c0ed0f7a34ac13a8e768f7b09ec1378d2881db37d49458d0e801f0c344cb82d3033e2f546fa87bd1a1e09fc9458dff01da3d4c3278653089e00740078dfd014602bc6f182310fed1ef61868997033e37d4169866912ca04dc61881f910c627643228b3926fa16ec84587bc93b30c340cf8bd514d6193c55080ab0fed265e5278e0114363a2450a8f971685239e68188e692cb067c6fa8d03057202444a548e781222a023fbcc83194a09bc13e827b194632bc7cb8c5e88c3068416986691599068618681a108c2) (ReplayFast.packedGroup 6 0x19046d3865d08ca0bec0c585dd210649443c49429002e052c071811702e20bc405e860108420d0403387ed21ad1c2685386411b4e431c170891710ee1c8456b86f90e2251ac39586b3169601c41ec884c8e0b0eec2328709107e210c0888a6105c2326c077813d00da2b6c30084210666114c319951b17f6326c07788a1159609c47db83f911563c74579832301a61c14211916694c3048c54d48439086323c482484388a6051c1708a9b14be47bc541483f89d22b6c54d883f10862a5a384c3bb14c22c4c0888b0305f60b5c170845515aa18040a38ac514de1c3c17f870920892c4e53082e1158a100c47f4a61a54213a453047098b7e1e4c138870894c32c5c64c891687770eec86788a50bba411453048a5a19e2c1231cc63918b50eee1dd88a5162641142df8b110f264d7407784231f6e2bd2589cb6514c216fc3c9935d01de108c7db8b5094c3114c1fd902b01de2d446679022914b2c141ddc8a5176a048c9508013077629848c388670aca0b7456d8ad3162652b21ddcbb50bfa4a840098db519460bb47e48561181a1a8c0e083ba9947114c56b9031241a1d3456d8abd0d7a3fbc811827f2025327e2ce8eec976b0bec0c58fbd277d22964528a6115a9229645285fd02224a840098465084236d456a82ed1f921584606806b07771194088842109ae502c950946f0fd615bc24e83bb0ba61e3c07e8bb4914b0bec60a8ad4887b10f41ba88a5089d3276170949d0e02506ca7b4c9b85c2114c319951b20452a6e316845305c22c4ca8d8d0515361eb244ec143214512de94385dd1f7642f431485ff0bf6227425b919e99330b8458a84038c66100a58bcb5b05c211542f282fb1f7617bc88e87ad0d7a2c5a64ac2b51579228e3008f931145324630084212a6242bc1a2440381e60ad47fa82ff0822100c8474c8f901a2b2a15fc2bf14d918e631c90830bba4944a1480e321ae40cc66f45cb8b962452645d0cb2a41321e97c8acc990b14942a74c83983a299485a93da98f72f3c0034c71a57a544c48e42b394da0acc58a4b178e062c5a636c0d9004d2c5e16c81470c660b8458b902298d71804a7f4bd597aa2c82455c1470c660b844554c4998921c3258bc0ef162d319e2ac8c7698bb18cc62e4c6385c6424a092c60120461e4c48386bf0d7a16fc39586b30e1e3e4c31293a115ea137c0924c6188423ec4a784a6594ca307262fc2e10f7531769cf825b2889316e16a8656915722ac180411fa4ce0a1c08f4c3d8c622fec11b86469873093458342fd85fa3b7a619c241152130c607d951898330f7c87f4c1583162d7a606c60905da4bfa4edc2b313b530260a28be0980f1ffc24e47ef86421fba27bc62909ee13fc7ed9001229529862fe811d05da502c6128a610aca0202602cff12785300e7948a3297ff40048c346a38222118c1578c0317fe1a8a601c4d9039601ac9184643a0da190a092cc2707b2049205bd1bf016e009a600c4551f6a42d45904bfb828e055a353c6a729a92a6e3818a9a97ef0f64345872b17e52fd60ad818302192fce216807120e919e6176811d0c120fa47d78c25089a19e46b94bf1881a45a25f7c18106252fb60bd82e719aa0c54128887a97d730041b84be983260c425f3c1851b792f8e408919497c302cc19a83cd23712f7e22a87fb0b8e52a25eec0ab18fd13ce1738310832f05d4003401989e64cba008c64b0bfa1b9c00c8491032e00440ca86270a26020c107477989ca15643bc853297b705445ead09f01b92f26749830b1dbd2f062ac881e977f14bc8c34bbb8c622ede22a943b20da4f12392c4510c621c92455c8ab05952ed6312813d18220aba5afd175089a3eba5a9d3cf16873cdc5904b3988a6483252fc0ab048236923ddca5f24191b1e0a3845305be1b1c1808b3302ae034c06287ba96671aec35e8f4b0e9a316a46fd0bf0a121e0c46f4b3180e249fa590c14727892c5e9f2829e96271d2c3a687010d7a2a6e7f78032952f0b8423f4a818026461a03ec2ed0c123d84088878f00fa03ec8c2923094ff150ca014a7b856e0c1253cc22f1d4d29be35e8fef14dd29de72a8fa7077929be0aa8fc701de16fc64743cf879e5282535c74d28f529a61628ecc94cf331ca6d9096887f4f1421f943a94cb02ac0a84a6387ae1ff2530d10510cd297e12693de8067051ca7b8455208243bc1b890ab006511fe31694ed08a2109c7f993c320a21d2c3a687570bee17e47fd8fef0e2e198ca2d82ff094e146423f43b98dc2516a04fd2db1621019e033844f0772027a52dd1c10651295e1fc8a51871e11ca0f8cc531c4e07c47784a15998e3bcc347c2311cd507ce0f9868e8ccf199c3b347538ea63ac4706827d1d85283e0f98a4e8ea71d4c70c82771db1283690b92250cb5282e62f8c07024e3292503cea31d11278e1148e6693b33a4c471c8e31cd507ce0f989d9039a278c74481d31c7d278e0ea8ce283e7386470081f303b630d40e68de093bf276470c8e0103e630d24ecc9d91896079c62349d983da470a1dece6b27323a4a18fc31f06420ef404049a1812e3e9c306c60d0cb1265e90881b092ef18dc2eb865692cf32245e78de892cb35a44ff48e7a6c227ea471c229198d208e41188e311ce08a466248e79cd2238e11b822b1931237613f8d6291a3036c5278d971aee23440ef8fe51ba92346a128d968ff3))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3bc0228c39008a0b8484989fe824b0184087817d21ea3efc022806107be0fa4587804500c230e408a845f05c20c0431988ab0e1a096c7fd86610bde1e5a087d04300c101f621883a680c3018403e80f481fb4f8424e407d824a0b1c07e82ed021e0444304940b261e11940e0807d181a457c7d893e1200107060e0810f058e049407e82ed0c12004ca7f915f0aca08644314125858e03f402281c1021e114c07780ff2046004c35e915f0e9a159423783d115f503f608780fd024601145878a9b161903f602282c721ea099c08782c721ea03f48538453024a18cc4508c9b08a6011456482711f6e3c745788707204e1dca07ec045021e114c0e080ef01fa408c64d86bd116222cc3a682f70ee62e6217bc54b05eb0fac15994a6858f0bd436382c685eb0bec0c4810f008a27fc9e684d2858f011450e42b386fe3edc19583eb01ee0cfa087c0451206043c0228061084e30cc15941718c123f5431a8547058e43dc808914b05a9043e0b8810e8383011458381c100c2114c62f8124818318d49cd80c1214e159c2eb8c5a838301145838045038203d415f806108a61eec16f89fe857f309403e80131f5d01f6304811505da502c918930f01fe04f4351807f1ece01f215ac423146107060e0810f80c2043c7fb874b1e96022402289fe838301140b88c3900c2070421382b388a60114a08826785c22c3a0e0c453008a252c62f894482e30bec0c58b5f01e904960228b0e821f011448140f5808a2b62030c0451601013e3a292c6808b013c821804f024a05c4022810f01ea16fc2ee80611fce2c242ee85bf1fce0b8c0a28fab0cca0e0c2a88cdb25b501860308b0b0bba018458885bf008a1154126934481eb05c4300804f021e04547a292a108be049417d83fb07ee42b431280f707ea0d6c90e8513288a09a42dd82f50b9e3d8445194f32792059c83840618bc2174c0304045808a070482240618c0204547a2845f260a51d495080130cde11cc85f90af0ace15bc1af8c1b0fd60ab2022c60101ea04547a2845f208a16fc3c980ef07f204f4022806106ba021422f8e11192107062ee8a0082e3013c092810f13ea2b5c0b881c1049a099c6168c6301de420c7088b5484cf22045b2887f233907068678ada82e305c412687a915b905c60a292a10bfa219c009866f08e60b7412693cb28fe04147a283b115a5043e092804f01eb0bec85b404f824a03d402785dd208a420c077810f0382433c15a887f02e107064048171a50e0c74390410fa10603bc2ee8171214e464486782b3021e4e5c0e08b5c82e3043c04882fb030e4a1c18e8577096e140c15f937905ed043e943831d102e1c82027c0f5024a05c4027810f04ce420a087d083219e03bc64d8a02809f043c45289fb009e0bec8678b7f0c023172027d08328524a1c18e804f0f123cec2ee9253219e180417d92ba84cf03bc2694171824a03d456a826702e10ad6171814a84cf420c0778ad723321af43a68b3882e3433c0b841c1828a1a1ca04410f89d2043c7de90a702e2070485490c3123d070632082dd05c620020b8c1711441043e2748ad481eb049407a84e905f606249df40f5824a07040878ad501ea10e430d8ada81eb03d44fd84530246099c31c8a1e84cf437454088670abe158c16e87ef0b79043e09281c101ea0bec0c489f515aa043c2298ad7281e1eea087c0130bfa114c56b87bb049a483481883db05ba1d343a886770d7a1df42a891990b1e03bc26f813b028218940878267157a09ec1388d591c8e362a07ac3b7056a2b542e4886701ea0b7485487c881eb118c2fe8a81215a1a9407a42b5876e195450f82b51441195623185fd150242b435286550ba61ffc80840f58caa03d21dbcad508a62b5c8188c9511f10ad632e8a1911a6202c403933908fd070695081c1076e2b520e0c12503820ad446946558bc251922e4c5c918e2247c0848799163517269cb8b5b122e172458a46399536288230dd2bd15b90afe15f89168b7b27cc4ed82ff0e2a409c236842313f2186c2e985e1180d134e2298b33233110e617d881c877703f4a1943b791f217947fb874d0d7a436c8cc42b59fee1d3435e84531915070609289fa8297466460b86bd080a29aa092c2fb029604940e0909518ae119486383ba8383425404881c1056a0edc3e443bb8bba51bc31c41c198ae070423943b798ae420c0778473078e51ac0e08c1d01562f6c0388870856b090460e424981562f6a0e0d2870bba51bc1c686551e663eea092c14b212a052c092904315b63eac1248d8d120a0b840e0840315950706300811d1e8a11942f283fb07ee3e849a1810101f20fd41ad921d115631dc289825b0aa20ab40e08c1b004e02d4a794249876e2c42092c14b20860edc23283bb0c02047409282e1193a527c630870f0d621eb418082ff223a09347a382b508222b1c2f283fb1f2603bc6138aee824b0edc22a949f0e1e2c2c483824d04920c1452e82b5190e04921ddc3bb15b90ede82184650bfa3d0c7de801310ce19bc0b4816d09ea0edc22743bb85c2527c3878301049a2b5a1a0c24d05e30b8421c4219a9863c5a0a5c3bb0e0a052c0b8d08301de326a0a5c64108ca369c0a581110c66051c17085dd0f962b5430084210e42189426993b307ea22ac63b830121ae096c2a8870d0b7a3c44380849d059a08641be414b8e12) (ReplayFast.packedGroup 6 0x2cec597863502632f843048ad681833ca4030807d214e0ac402282fb050a15dc0988a1310062014504863504320cc4918939b0182512c13342b1808a4e9402282b700c201f485382fb06ba051415882df0dee16fc16a948a85633ca402282b106ba100c82e85032746018423983c70c6a051403e8ad724621824199935115f1100e03e835d00c2140c31a815b208638442018ad68a07410c585435d9e520a1402282b704320d72201d23104ce512c9cd4285a0860a121aec13113f10ac615b821915e90a164fe8131a12a01f6030807d008a0ac4142842d058641540778c1d048642e4208813085630a1405a806100fa410c1ae8b0a850b410c1428f4707510a16030807d06ba241a0bec4e5146901f679482fb216e144c8218061008a43d428882c300fa0a1410c817d16590a160be8b3a80fb11cc1e38e110a2203cc28980450586047403090f52086315c22f82fb050a16fc1fd8f9518b6494ca1490d70c163ec421082b106660b7420185030e1a1c3c38887370d7a1acc0a88129018601c403e42858f2a03cc022842d0586455430c91530d621ad4206879f0d7a1bec28b824d048e09040a882850a8e033c52d835280fb2e3403e90728a8f05f45ca4511808a5004289806121ea410c02285110a8e08661ec82188a8f05f44994513808a242417d90d48a2324349d289488687132c2ae431f863e0d0a281cf13008913ae2508510852308bc14844d3846e1ba220bc70b082d12de2bf8f1887530ea4022447785d23f221cdc02f07350a0e2fd8282806300c444a443d894a21f221dd003008910e63b38044825f10a4097433786360cda21bc3d3086d10665fe8e44876f0d1c9c143ab87b221721d3c63307550e0e04e85b0864b079419243818bfe0e02089c41902250d1626384ea858f0f3460f42c188aa1fea030c0611e8505f6833804482cf3edc14b902a8263011416183050e1e1c4435e873314ca44c430c40b5a9d20112013c027016a1e3a092c3a310490186821806080cf0324629406180c22c24030806702fa049482785bf13fa527416f82c707fa3d2c0628400824b05f402289fd20fe0adc563406180c22b6c030804502ce11cc1e3806702fa045412681250582413c07f85bf07f204f4191806d06ca38441d48b9b02622e8a160c47307d2019c0be816700c2049423983c7028a093402282c105c6318c18086cf01de1c4420283f907f61ccc19185bf23a2381415b8b2a8583011459e8b9b056e0862092c11508e60f1c0228a4d024a413c07f85bf07f204f4191836514663844702868b1475049623983c7008a284415b8219180501860b3847300ce05f41608125209e16fc1a2806115b90d161f48455008a288450b85f30c5a13942148540824b11cc1e38045068a018458d8e111e520adc0924345808a11cc1e38f290662086450b4331856e2812160c16708e60f1c033817d022a0b0407f83f9027a0d9412682c7066104c60598e0502610cc682785bf01fe0fe41918455008a27e470287a11f8e280a160c04502ce11cc1e382c100c238447948125056e2b32092c06108be08640928b8c85833ca4033817d02ce011422a8473078e27cc15b85c7043222bc3168a3484334e74022416782ce051c10c82df2796384457e421980ce05f45008167808a019c0be949f0f161ca40b3821901fe093416387c7142e13941ec903484330114a4f870f049a0b1c53d8a0482cf0114a4f872902fa48c4199816701fe0fe48c28323104e01b410c89f9049a0b1a10cc4e508520d520b3c045293e1c3c0be824d058e29ec4f94067808a019c0b38219128e252407a93328433059c033804529d22c2a0b3c06702ce2414022949d1ff64ccc483416780ce0d1402282c308e60f1c79494e9273a2e6a033c0671202019c5848067008a0b0c6008a8e80cf059c48281670432093402282fb0306527c38793a106020b0416e88f9021e0cfc22f8609023a1d646ba8f4500ce236a10cc24d008a527c3878a7b11ed059e02282fb03060b0c1a293a10e221ccc359838309ca059c10c8b4f1f6e40ac0778d868433043c19f845f0c120bb408e8d751e8a502c0338c611819059e02282c327421c441c184e50d661ccc126801302ce16fc1fb83fb20564944198873f169e41c4176821882cf011421682c322a649043cf80ef1f6e2caa033c11d0c1230347b081c30f1e40040b38066868b0114161824d06890e1697982fe87071ccc90991310c2d0d7e2c38ef086bb11cc2f486ad071a0fda1adc28905160fea1a2d53306090cfe2f58f94824b02cc22a814527421c3438793c708761af421e88af0b7e227207acffb2939011602280f4821f0404a1941039f9e295c640810280c311540a282e31fce18b42df83fb01de3f02022c045024a2c34030810f2a222c3c22a82e1028e297c548410f808a049458689ff021e30e4163c2df293e24d20e0cf4b293904960928061008a0bec0e082c7161e060c23b42c78382011487a8b0e83830114030812503820b8464141c181de415467d8902824b01840928fb70382011484a83f908e638441c28b0f04cf117c31a860924624e6c22784d701d20d1400a814e8383018484a9043008a018461c82e106021c3458389ff28c20514332838319ba2bea092d0a7024a0454030845f008a0bec7948e11161e18d43048c5b1836242a092c125021e)) (q (ReplayFast.packedGroup 6 0x1c46298495807e554221dc4e100fa048c17a80f31a921e248a6843a85eb138417a82db01da0afa17ac2d505b6003c17a8f4321a201f42608dae87c74fe464242f580fa0b5417a812305b602442af800f1b5d0cc67008cb1066206721e5c78922990bd616d82b1801e3d0a11ec0ed05b5061e11d8dc080fb0ac4562849909c20ac411e807d030e0f2c1f185c9092a0bd42df90368b934d8444744958616331c5e783bc87c7003c17a8d6504fa36ba1e5c0ab09c10c765e48dbc830f08f41e5818700fa0ac44fd811502f60b9c08b93850e8a05ec806844d05ce1d6408a8bed08ca34cc2e78495063a51741fb889b28f9061e1588ad480fb0f8c1588b03030e51bc1e583bb09c202ac11e807d0562172422a860b058216fc36287a70c0a411458a418780fa0ac411e83cb0b92173459b8ba9030e2d6a2e6c4e1056201f45808bdf158917260bd89fa87970ac447f423d847a0ac603e84e107960ac469b85e885630ac469b85c920863ca4708882f0b9a17742eb89388bbb05143168bb68b9b410c4a3860b0b9a2b5a2e4c8f7208617242398e11078e175c49c8bdf126d17264a38bdf12890ac669b82b0879701f427085c90796185c01284990b6217740cd875310bd185e82180250c2e2c8c5928245004a3ca47088b1d01822c7a30bc3cb01560b5424c845f198e3204699863704d24062305d51d058117260198025212a27da03ec4e10b9201f45824605836a0b6c7138bf9198e3b34699827d28b10bd65e98dbd18fe37643278d32816b0eec17a407d816a34dc03e45d7828a02cc1ee86970d324f1c35e8431278901f62eb807d0122253203ec91100fa16fc1fb925320a61d4a2ebc0b50bae17a67a1800f0bc302ac0818cc68baf252c488894d0b8e01f6821807d129117262e48b048b9f05ec088903a8b9302d469b80b5266a23622dec0c3198d061e0a28187160516c66af919c8b1f009456f43cb8ade140a0c3c455030e171c16e876b07961e9407790068adf4c74a4e4563902215648e4883108221cf43d891568abf0af45ac455d95ca15645704547a276309a281c02515d110e6272842907b217cc5e0868b066a1de439580c906ad100e0128ae4879704547cf83fb0c0a16d415543a9a65252e215fc025157d0ac699a88ce847b009457141878b8e05320b9c025159d05c60128912829b11547f440b5804a2baa022c17f1b7900ce47d8025808a0094019812305f602d40c393d2816b0afc0b880b5029a0ac40198045058610e43ab871727ae05cc2f48ad727fe05ce0198045058610e43ab8717060a1d347f786bd08a630f456d414d816a2a1487a804500660bec16c84390eae1c5c16183050476401416e8123004a062c6d840b588721d5c38b874d0d7a114c019804505860bec1d4823d200a0c1416e823b01b20f2c08e80b50eb21a6c66b83cf1e2200cc02282c30246009417d8173028605340ab821d014a19120b9c18b02e50f3e3058968816b00cc05a8a5c879700cc05a8adc875300cc05a8a9482e300940b88ad521ea00942708033008a0b0c6008b0286631bfc11c8ea6857f0bec16a80451a2200ca158c03302460ac20b8c033016a0f3a0adc5bf21c900ce0ad8331214e05c421c874d0d7a114c15f815b004a0bec81180ef070a05c421c874b0e9a3fbc35e8701057e2b6c9798032866305c421c874d06621af422982bf02b6009417d90cb070b06247ec433182e21b1c0b884390eae1c5c02282bf06620e12171c1151e5d05c60b8840305c6197415f802505f6062417d93e682e305c415f802505f606240ad90df0a050b7e7e18b2082e3011415f802505f6062420183a9079605c458242b781662bda0b8c145004a011417d80d9109e2b1416f8f13056e4e9c3ce87110b7e1014208873302e2187457f84e520562bb2201c025057e27ea1d4c025057e0bec0c4804508060ea42a38b5d162a0b7c0a28025008a3c4c37b870d0e1e1c442df8f4b0d7a0fec0b080ef02a24ffc81580c715ae187c5a54547804a0afc50c43cba7d227ea1d4ca19021a2d6a15fc2bf0752199c02243a9857e138412083a8857f0afc1e584390a271d3435e845316410f2e1e782bf02b6144c1e580ab05f6140c87a82d90c120bb40888671089a05e46638c3123450f2e0ad854702b602ac8538025008a0f2c38786bd06e22c0a107c689012647dc1074513879e004c7d78502887702ac66342bf82b6138454a843b057e144a2a3c60905da1a8a289c513214e2b6a289c4390e9a1af4229902301de0114288d40721c910ee21c874d0d7a114c009902301de3ebc02284390eae1c5c06c874d1fde210455e82b7087651449d082dd15b62b5c88890f707f503f631e930f01fe03f2281c02515a9100e15b8b14879f009458243cba7622964182435d8c5a50ea142c559079d056e022815b0cce0a120adc15b050a0d742bb8f4708a601142128c8d28210d7601282fb120e305447c415b86ba056c1e586c7004a0bec3e887d3127a05c4012891687970094363894282b7011401282fb02b6061c3c0435d91f2241c46782b1804a0bec60a4285804a23fa10cc5bf0202509a060c3cb0ef101f629d86430581018653f8394804b0304158806100fa0ea48539043004903060608219028a0ac4030807d214e0b7c9e582679c222b0a10ccf2900c201f485382b1018205148218e111652) (ReplayFast.packedGroup 6 0x331c99b86c6868b000c98382090dae0e742d28254868707ac17ec38f05fa3bb40928cf085fb012c8d141e99de625d4713822f1cd608e40f441eb98a6195477341e9979e331a0e9c0351f1506ee100805b0a0246849a04037978a02b2001ce93006e3bb40e98ef10376000c0f483431d26162c1c9918f1dce07440fe84a30692390c26484ef0ec21d8c36e871d037e000419341d3868a06ee0018a771c4e3a4c0dd8ef103d600dc77682fd000506ee713800314ee3a4c0f48003037600dc77683ef1cd60d0c74983f11c86074c2c984cf17f20e4c01f8ee703461fcc3698347082a143c6788f6722ba04cc9c585fd25f90fbe01b8eed00060fbc74943f1899e20620ddc0371dda000c0f48e931dea160c0dd8a77008612fc0d881d103fa390c1f78e6b13b2147c20e43ef9f4e0d0a0ddc0371dea06ec1a285ad1dda3a4c2c1897c868b2f5c0f441bb806e3bb40018e931c4e06ec77881eb05fb034c663839307de3b9a0ddce27006e3bb474981bb019a33c20ddc0371dda3a4c77a800303d206ec72181d301a6331c1c98fa71dce39ac3f983470e0d06ee0dd81e8806f000c1c88cc71d261024001803707221c54749403780060bf40f480430722331c1c68ee7006e3a4c1a28ef50b2a1a4477884a3087a39ac04780ad0d5a1a4c1a3867f0d32390c42c8cf1076a45741f8909520c910f60f483451dea000c1c88cc708923a4a1a2c0030722331c1c68ee7006e3a4c1a28e6b266e10221a2c08f0b9202b217ec00307220e347738e931caa154c17e8ef500060e4472a8cc7071a3b9c01b81e91d2603140568cf1011e15cc73542fd80060e4472a8e27198e0e34773803703d23a4c1a28ef103d6160421e86d90daa1a5437880c5015a33c404782fc868b000c1c88e551c4e331c1c68ee7006e07a4749869b0da61b6436e8695018a02b467880050376390c0e992a483770814a7240039d2606ec77680030687034c663400383763bb477986e51de212847498587000607a41a186991c86077c2648781019a19dc67891411cd50d0e37281bb0b5e3bb47498ef31de2161c00181e91dea14641a1836d068a390c0ef841d824a0de63448cf0868b3bd477681fd10c20de21a1cef31dea14640dd86e50b5e3bb47498ef10b0e07a4001866109d61da43a1841d1c86077c1a183cd0689107602d8ef5008607f404283470ded06ee77986e51de212847498587000607a40dd8cc7046e107477a86991c86077c26486771cd611262b98408883b3bcc0f480030dca06ec66386671d2608dc77885870a32131c27587690dba14ac3a186a51c86077c42c841d068606fc6788e6b073e014c22446a58086017c0fe80848ccf07a474986a50ccd06ee7798ef103761dbc3c0cfb306d91dbe2508e930b0e1a6472181df099219dc7d98e6a83773bcc7788e931dea1e04721876f03be13ac3b486dd03751e060218ef31d26017c0fe8085068e1bdc3b7c7f506d91bde37d83448dcb07a4001820b1d264b14721808b03d2000c10589628d230da4348408b83b63b32001ce930006022c2d78ef31dda16244c746778a3a482437240039de63a4c0458eed0b12389c11a84ab0ede390c0e986771dea033467891411cd6147429f87690eda14ac0d392df00061fc233bc1d3046a12aca6b87690eda1b740d392a500021fc2330cef51dda0de6678943f0ced022e7798e931c4e08d437b8cc7006a0de4721876f1de2161c0f5843d252a1b6428c851d0d2a3bd473580ad011608921bcc0351d2608d425581e903a61fc436986db0a561dc41bc86608edf30440f44661818a53643308e6a8def3bcc7498e27046a07a41c78ee70dee3bc40f58a5a8def389c7798e93046a1bdc72181d314b51bde02f82050ded1b3e1c8870e83d3314c74981e90e1d1956a62847b28621b3a0f4c1e918a63a4c02480c9234633c20f4cc531d261dbc3878e931c4e07a41c883931dda3b9c1a586550fe51dbe6298e930e1e3a4c629876f0ef30354776476f98a63a4c7798e27046a00bc0f487f10db21c8c1c7874586523b9a2a9c693034e1a6a17ece6b1b7a154c17e824e80771904104815d2a0e04640d886d7068e09b430785df009a3b9c77b803b1a911cfe0688cc68e2b4a5c471470f819e331a386ce430e17078c76641f983f23b320f0c1e11d991a462cc86908e134ab40018f048e0f486c36986dd0a5610747ce8e4319e208149a047059f663bd232ac0c90caa0ef237dc1f51d991bde01f92e28dd312040e546cf8af24aaa363c0c319e11a961a384a909f608dc39180d30d5a03143b78eed011e33c43528e6a8d6312fc99246ad806e3d6419346a586d215cc77884eb1de91a8e1a483268d37389c0d181e783ce3b3234cc1fd25691a46267820b21d91a2e047808d0caa39aa343c0d11dd919de1d189be8ccf0d94773466583de3b32330cef50ae633c232ec9b500e2231232ad29719e119161da8f3c8c1701bc3054643a676266a31cc9870c3f0b844ca461ba98a3bc230cc24d130d185e96b89948c1701c453946058166262a2f4c95b12ba13944ac45e18346389a2eec9cb0ab227022e7c2e5171517367668e272a1607b495b8c528b931a44956455f800e1f3a2a3c0ab17d51306038842b0e561acc2a3443b95464d5c4f243cb8466357203ec43b00fa0bd427081230bc202ac66384c107963eda260c123164e))) (q (q (ReplayFast.packedGroup 6 0x2632034c0691c450d16294856c864f348c68a822f1a890a9672d8ec9045e383a0ecc1d91dc907c60f88ee3069e31320f8c349069631420e9c1d31dd507a6297866e83cb4f7450041d99c3a08bc73141d39cca08bc70f40bb817633a20dec52d22e506e60658ce8826b04d421041ad8c32263a0c7c5d30c4503860c780e083472f640d681b10bc618a20c7c0d5019e3302017c02f189e033460940bb8c0a254a031c0bb00c63dca070cc0b01a6315205cc5190249018e03180ba80a73d94a02403b896200f41939431109500d625585310fb500be06a80c919d900ae26587472571000e00180530056165c290802f0d6212fc629854f00763bc401a81d103ca06c4721800b256500d6001802b005e1ac46298035198e0d140018053005600bc3588c530b2e12fc290854f00763bc405c815d1c8500ee267803a806b1ac46298393260e463c7738ef103f611ec721871b09924aba017c05300061734713802b00a6000c0178c5303b239ac0708cc7006a08b40e98693034e3c140d184a51dce3bc410683670f09038695b8e431c4e1a2467880e11de213240f894af037903862cb8162806f193490c402f9c4e00ac036818f1c8607a477680371cd600bc663822d03a61a4c33f80e0805f00bc1c98ee709620d2c19381b90e3500de01592971f4e00da0f4ce2700560e341c88ee7198e12c40ec8e6b045a074c919929a83b31d6c015418f9c4e00bc03680530056000c26c884506f6076494c81cb04063bc4766875f1cd6063c1168cc703e21c8c36c81a5095e09ec1378ef71a923e5c75c41d98056014c1c8902d006f331c1f88cf0805707a400180531de600dc77880010056314c10381d90dae0e720ecc2070b3a0952056c51d04623e0a015c0371de20764721800300a63bcc0008cc70d8e000c0298ef3006e3bc40008cc70056450473580ad0d2619fc38c41d98006014c77980371de2000466381e903f64a7c3634001800207e462992b70e1900060008e271f6639ac25081d918a64adc1038e430dae3b9c12a85770b3a3bb41a481f706f107660008e270172390c0ec82a51dd907661c7815d89da3b9a05cc1fb253e33c40658c9f04a900067d98e6b0a3a08bc05c8c53256e390c0ec92b71c8613247d98e6b045e14742508f8319e2016c28083b51dda161429f87690eda1b740d387f10002444a05cc4a107361b6436d87230ee211ec29f8ee70b0a02361c78eec806f3bcc02980030b36133c05c8e4305a2331c046834702ba0e8c02981d109720d8c7358231011e00ac01b4347811a000c2e68052811b000c02980b91c860b4466384cf0b363bcc0468e27097208240ae83631cd60d1c1d1cc530d220d9c1ce434780560d1c34980ac86c714b44cb40ad811e08c40564347868e3d5c27d80d11dce0d8c776408d8006014c05c8e4305a2331c267859b1de608e401a92930db21a540e980ad1cd6023479e8cf1076a43fa168cef3260e17349838e271f6639ac11784ab260e389c0dd8c53041a293a0ddd29b0da606e636e80e180ae06e205cc053099e000c2cd8bf904064b640e5806b00d2388c05c860918c1014e0018ef500a606ec3588c5301c23bc41688e4303ca0c9466384ed1dce0d161c68686864b131c629839107263bb477394c50afe128c428847a85a3000c02981bb0d62314c0fd918f198e03442048eec81c3000c02981bb0d62314c25f8ef5260e082466381b10dae1a2c015804d1dce35241a28e6b05a2390c02b80e10dbe078495c40e183220c6438e867d1ef6038477b8f511d710b460dd805300064c1c6638f9b05a233c20ddc0531dea389c4ba83251de206ec72183a319e24a5c735822d198e0e441c981f11dda3b9c391857f06921d9442543a39c4e0c9477881bb1c8607640298ef525521b7c38e81f1198e031c776838d0e8907c6252839107263bb4773803d0d4506ee77a83251de2131c71384a512ea014c00183a31cd608b4663839107263bb4773857f007a0d24193871b0e461d0c3b284b709de33c40dd81f087470c947788e2700a63bd4001929719e23e9c0518cc707e2080496384dd078a102477683a30cca25aa204c5a304a90fc60618c52864b25d471380531dea000c2d083251c860d14735822d198e0e441c98eed1dce0d840b18c5286c312c401e81d700ae0d2ca5892a4868b000c029929719e20d1466382d18b422fe406180c718a63bb46de820d06d2212404382d1026a134485743459f4e014a192c4b30b422fe47cd820309aa33c43af8e6b045a331c1c88eed0196314c1b081cd21f60454711418f87361b6434a872303a611ec77380598726331a029cef500063bcc4ba8325068a39ac118822f198e389c02493072712081c72393251de21b5c240849f00a64b1c38640539dce0c647798ef51de23bdc1f88e43031e014c02c808519e2468428043f198d243ea1a2cef3068a081c5eb93251eb61b5c7788483093e130c7218ee71f223bdc18c8cf100b21c2c0c7c18f0af2131c28c92a52a961b7c3a487350b8214f21a2cef31c4e08e43fa8cc685fb016428c92a50dbe0d1477382fd071e15ec77643458e3a0ca2192c9751dea3bcc0018c5303d20d147358231198e4c1c77884a10af20c940fc81ea864b4c1c77886d7071e07ec7768e43069e0c921a2cc531de614640018f5b1c860d1477884a10af207940f582fd07df) (ReplayFast.packedGroup 6 0x389c029800100ce3ecc66380050402314c8a086c680cf00141018ef103a200047798ef50a3215e404581e080a700047138ef300ce014c7788a4f011702b401a4053800a3bcc0298a4f006b08e466340019de62fe400280350aee00040458e930b0e3bc4034c1ff00d1022e00080350aee39ac7798bf9000a07ec0d38ef5256e314c0348ef1011607e452741a783f615dc5fc857900d23bc2000c0350aee39ac00180251de60014713822f00023a4c2c485870afa2a1c7768ef11dea069c102831118a6075c6788f8505d2534a0d3c1e7149d000601a85771de600140df820304023bc462985790b0a3bd47768001198e030c67883b5113105be0018025150d019e71381bb000900d6002816f00ce00d40fd81fd01733a4c62983170622075c67880b90e1d00d603381d102de3bcc735851d000600940028e27045e12ac0f08e9303d62acc22981a71dea00d410b805f0622445c27982e913da475455c40359cd60744779822f0a3a081401a41a7849e1bcc37781a70a561c220f5c0051de639ac28e816f00ce389c11781e11d2607ac0f6821700be3b3418b8311222e0a8c2798eb9030a09bc09b829b150507b610285990ef2314a0f5ce931de612ac11781d1000600942d48205049e314c37981a7253907860e88201006b00d462940679cd6000c0128ef3000a019c749836d03d64a7c678887303c214ac77886ef0df6093a0f5c0671de63a4c1b68003004a3bd40f08ef1094207ac12786f10e9253620f5c6fb1d25078600281bf03c22fe403441e180ce0db40df8e6b000a3a4c779851d0dae3b9c25481e1253e33c443992090dd9078636b8ee71de616a45ec877f198d022e1188001198d019e0028ef31cd6019c0df4069897201a497440678a3a1b5c8e2808b00ce3b9c7788c53198e520425482310e3d06fe7358e271de608bc0028a4f03773b340f681ef037505be0018025000a06fc0b781fb05a106fe001802504a60b420ddcef1258a314a0dcc0cb1dd905be7798e6b000600941bd8e26817301940b7937e811b05bc9e8402f805e06e461f406989aa4b0c0358068811707ec9928481258d019e8fb8bc3002a1ba2029c203258600c6005954e800b022c0e880031de6390c0128031011a3a4c0028067198e08dc0298ef10b0e0e8c678838306cd014e7798e93198e08dc001802503a20314678809d0172082c6298053044a3bd205ccef31d26331c11b8003004a389c94991410daa3bd4378857d049d019e7218067054a0842033ce931de6019c2be870480cf3a4c0e8806719e20a9471380b90706314a002c08d1d26000c0128ef301160744735836d0a3a0014663928f052214ac71380cf0dde314c127820b06bd0016046836d1d26000c0128e431de6022c0e880051de2161c0f083a306f2314a002c08d06da39ac7498e431de6022c00285891dda0e3c77381bb041e33c20ddc36d1cd607440eb841518a61b4c10585e0800b1474001802503a2093c37986ef0de219fc29587490436001423c81be811b00c4779808b03763bc40468e6b03d615e49338ef483d707440568cc704a2076454740ad89423ecc79f8ef5009600fc0f5408d9c86132412881d1011a15e42c28ef51dda00046638231015a33c4a699065181a2a12046c4a104a20744547822f0462389c6638207009202348d181f719e106ee0458e431de60744104820d1c4e314c0dd8e6b05fa0fba0ddc4ab045e06ea17ecef31f663bd499b82fd19e100c67218ef3011607440188ef109920d0c74985870812331c11b8003004a1f52204c0311de20d0c721808b03a210241528ef31d26161c25084c91cd60db433b440980620d0c108808a83c33bcc7498587000600941b681e086870d0c6638003004a0fc60558a86868700c400180251de6022c1a18207007e3cfc7138e6b06f708bc543408d98a653141a7808c86873bc472183430af2000477a4343894207440008ef50a320d0a0ebc0c91d2500c600180251de600c474981d7198e08dc5434367819e314a0ebc03103ae0a94001802505a30db454341d79de63a4c00180251c4e08d454340b9846a000c01280531dea0354776859903ad019e0e880b91c4e082c03340b98006009411a824f0de61bc433f874908f24a9a018c003004a3bcc04582091c4e00c46638239150d00c6018857704ad00c60528e430116083462980570476000c01280b919e200c41b3845305a254545b483d123422dd2018c093041a314c1048003004a3bcc0e885a5150e468c8a69337009600c205cc08b1c863bcc0e881d30b4a166c77680b91de90c9e677822b19cd0a9604b91f6837306e474641d98156263a0ebc4cf0c89074e201898e80630a940e981d9064e0d2c018929100ed022e0eb8e4301163bc474981df06f60fc40ef8a4e87e33a4c779836d046e0f1666391cf1785022e0eb808b1c85014e2be805287473d9442c437b9de63a4c7138235149d022e0458ef31d26293c11b8235198e2f64713408b81163a4a0f0cf650e31075e0eb81e1198e1f6400141e19c860784629950b06f612e4992437b8e163bc21b3cb7d004a271a0ebc25506ce390c7d98ef51de6025c8fb80af1c4e012c01f84ab1dce314c0eb81eb1de216941b08eec86cf0d9c72186d71dce4c1c7788ef323ee000427685a718a60faca6e43679de639ac713822f1a7d0d8e5718347804a)) (q (ReplayFast.packedGroup 6 0x241ec807d020f415454380ef048a0922079c2450511002679480bd2086053c0b78071004a117c5c28b7508b617cc1e6833500120b141028ad714e20cfc0879055023a2a1c9c780ef052602ac8bc823b17b500260128889110e01c42168147034e2c8c07990c90252408405380a90d5e1ad421787410a2e041c085835706a60024271951e834f009482a8a8701de02ac094901f041d05be012846716d62dc45b3807d150e14cc05587ad0d7a083a0a7d043017a3ca40b789ab135222fc4d789ad029e2fdc4d890f5133505be85b88bb208604cc794847302de0f1c161939d03a505be4db82c3133a19e401281a6817b384405e90b6829f26a445f89af135626b40ff8956817b053c05e904303722b3a05ece110266410c0a7816f17ea05bc01288bb004a02f4161842d037e01c415183d927421adc2728bf10e210a8e239867915ad06fe0128f2908e619e44ce416f804a2734151816f0373309409f8899181902f605e895a829f38440a78aeb2086053c79481b915ce18c479481bf05a22494490843912450b4657282d117ee2b82168cb6701eb03d429941bf935222fc4d58bf7135906e64948b8717062de45fb8b6e829f384482180251e520b4423983c705fa18b40a781b90586418c46241b9804a06fc0dc414f804a053c2ee834085fb00944dd88cb13a627144e78bf305861cc438b93a085a327344e889d5137223245fb89c2857b2dbc5bc85cf0c66052405985591782104491c42ab8f4a1a7c06e42a3804a269214dc3d31fad0a460128982851302ac5ea424f944600944ac41dd8292158c0ee8b40844b0b9463a41dba0f628ca0bec2c102fa1642041c14701060d743d1877d0f4a1b0c16081db1471020e4f78563155d0176043845f067e043c041805d271e45e414a829307f5085e2188fc68423119c03e816704220f6459f421187ee0c8c5a390ef167e130435f420fa83a0542102cb81057a2c8a0ffc4e5058d07ee16093b90b2107e683d89fc83db25240f688d483ef051c5dd41f18aba2baa0b2c149074e05920f6c54711e105ae0388a30817b19040b580bc83d703fc81a416b849a009417d81230586060c5fa830508ea1c444ac872b0d6605aa0f3c167131102f601282fb017a231a0f0c28905550776126802521b225520edc55907a616320ebc48b091a18fa0dfc5f326661ebc399904d131106ee012861e8373009483389ce834f419c4dd416b858605aa0b7c02512be232417d818308ea1cb44dc416b89ca01c41ec94aa82bb0ee47e34159804a2652099c025132103560128992817b00944648bf5116d02e6012898480ef009445d4073800e30aa02cc06f00e624ba02bca7511c101460128962800700944c4400181aa00040168258800300b46298003004a000402880571dda2da4068805906e5015e000802d000600941c883f1198d014662980d5026633c401680511dda03446de8cc7031606240b58093229a04f2028c2091c4e314c0998cf11f36390c00092971cd60e44663836f1dea0ed402b402d98a6000402880b9005a165c2d182510b423bd47768ef100ee293c0ac9297017a39ac713822d037505660658cf080ef02e4000802d0b423bc40fc8c52805b02e412a80b900a2314c001800103a2080c0fd8ef11c4e06fc94b8e6b005a3bd403b851f198e1a2c0558f8f073500b60008521205a05640b781a71dda41a430480d1005a153c3388cc70026024c8a69346817302e4028cc530002390c02881d70b2e168c12885a11dea3bb477880cb19e24a5c735815d0372331a0ebc0511c86314c0008e9303ba075c77881db1dea033c0dd41db98a6014474980010b2a1de20ebc0010b3e1de20ddc325198d05761b78e270dae0572028c0d500a209520dcc001231e468c713804b06c23b9a099c1bb0371015e267884480a3390c6298003000207440df80d5252e39ac0288ef100ae3bd403b8cc70d1602ac2384077864a000202bcc53037e03540288ef10002390c02b8eed000213b477383930e7d015ea699065076a533480b884480a3000494b8e6b03a2390c02b82091d9a389c0288ef525720dbc3718cc70d1a024c8a68393072235247738eed069601da028c051099e04cca668635108a41c424390e681ab314c0eb8eed01aa3a4a0ebcc531d261b3c00041bf99e2314c0dc8cf118a606ee00083910b7902f60fd8f6b09ba122c25f81b1001a4a7c03281bb0a9e168c88d80bc837707ec93484bf0362013482a41a78a4213642b682e902b103160f880c482df14847d2405fa58e136c02f92c30c4d053e5c0802513950386640814e81a74d2480a40c788c619b477d40c59dd2313c1a68ee0815b031405680c6818b031462c40c799d2031c74640c5994e033466040ad81a60314676408d8a12141c042408b83b6077c763406781c230fc65380d11d19014e2e89048800b49e47884001800a00040298f5b1d26019c0fe8c5301163ecc387408b80a6001403380011eb63a4c0fe8c5301160c5c04683108117014c002806703fe3bc477980011eb616a474985870806000a033c053000200147ad8e9310c233c406283c480a700049338053000a00047138ef31d2608d4033808b1dea15f405685a9151d02b67498205062e0c44629808d81920234678408b9c4e3bcc0298e93046a05ba033ce271de6014c7498235149e389c0f38e9280a7) (ReplayFast.packedGroup 6 0x22ea05ec2451d4d02ce12181d2810727444e189b90216232202ec631028e1102004c05d004a002469b8e1115c2039405e805d004a0024708808108e60f1c69b8123010617f4060814522f61aec0798be1002609b48c588470dce18ac2eb80b3028a117c325900105ba487439c8161020a1c0c366923905960b3439e8555225610c41bb815702aa086c05486a681e7017479480091a6e163a041c05d004a020c0048d3715cd039605e805d004a020c0048e112086425469b8f2917020394950801281cb00945c08a2716d62dd42fe8c08817b017401280830012384482190951a6e074c05e8b77110a16c45128b7b05ae2de407281dc817b002469b904308e60f1c02e81d3004a02f42eb8a86817b002469b909501060174012904303a602f440785b125420b5a072d0450c0204549f140bd97122f8c5144083817a020c31a805d01820514012800908e60f1c70890431a6e3ca454380e5004a175c57040e596d604c45ba4083801234dc16b80e5018202f402e8025001211cc1e38e111a6e3ca40418b7916ce115461486310f2610a427290410a822d0407787a5081a43ac397941e8107009423983c7010610a42728ae908aa30a431890410a821e6c2f7917a8107009423983c716de11546149013167e020c3cd40e5817a002470890431a6e3ca422f8ad7022a182416b8c1b06b60ab2060c05d004a002484a8d3713ed02f602e846705ea030402e8f29001234dc84a90431c2202f40128473078e039454380ab041e1aec360869d07ba02cc98e8b7a81cb00940798c2901ca2deca17814c81cb00943188455028a039421484e50a82410420891250f3503ce15e8b8a81cb2dc42b18b6e818300247088d37208601740128b751e52425405e802522e22e1205ec025049e28945138a2b01820914543405d80ba002469b898680bb00247089043212a30744a9805d049a181476d405d937e09049db401193a200945c340099e52002482184731c223d0c02e817f061a003c18480bd010200441e380f301ea041c1e3810f08aa039449d88f501662c8484f83dc81cb0514072856311d9043e4a68be31271041e46b80e5119903d61e38081002203cc0f6894681e722dc46588c31182231446485590c5a02cc930881f0ac61e6c2f7843528ae188a05ec0091e86017418490431e523844040830d0022119c05e80f300fa03d4038842b1e86003c186817f08e60f1c8218ad7020e04242f283f721b618a41918c2709be0d62083ca1f01ca2792079c00900ba3d0c18490431e523844040830d002203cc05e40f59e86003c186817f08e638448218f2901e62b5c1e380f502122a745a48145016647247a683dc81eb279c0728a3281e7119c274807c817b00247a1805d0612410c7948e1101020c34008800f02fe11cc1e380bd15ae267c91f89a712aa02cc1728164817b02f482286010b7e189c26f80f3131601c42158335058e42cc4b0895f0e4e1ca42ac87371fde085c1d240f3937e0b1c4ad40bd937226cc4dd8959136a156493085630f3610d4a7d899c80bb002402e90cf0bfa3eec16b405d85aa0024708904300ba431c05e8171117e230c46588c50c86093463340bd80ba00248638e11208603cc07a8f2908e60f1c8638025167e01c405e40f5a0862b5a079c64315ae266c4d386f91892267a02ece112086017401988bf1186232446588c5049a156431682f080bb002402e80f309d20094a9085e501de0842079d04309d22b5a02ec00909d202e44cd40099c22017408380091e86003c186847307da2414480846701ca1382041c60922f5017602e8009020e4cd47a1800f161a115423983ed078e3ca40a3808302120704a364083948605ac07989ee80bb0024083805d01063d0c186847307da2be40728a8a81070174004810708aa3d0c186847307da4cd4794808301ca27840a2810903824722072c0ab048a14ec65883911235020e4fe81450212042c8e482df155101760048f43001e2bf40048f430612003c23983c7085a020c99a810708be017400986710ce636ac301855116323e7c077878901ca113c1ba86b9143d01767a1800f061a11cc1f68f2900ba03d460e80ef0156295c1fd8a0b052a4ddc11f824514f903d660e80ab02a21aec35f86c11e961cac34e80f507a62fcc1ee80b3146503d62ba8a448107002415880f5020e00240418ba1173e3d0c0bf856f1471020e07a810700123ca423983ed1e8605fc08781470106292c55d82c11f864da2041c0830ade290a087cb9714922eb45d98145021210da07ac1070012119c07a82d305e903d608380f50012119c17a8f43061a05fc23983ed078e3ca402e810f02522e345ce8a3d029e2ac2094c12900e2311c3c68a37048a27a20a7c4e503f504a63c68a2c821f2e8c83d8a3a81eb0024794904301ea042c1e68f4302fe043c5fb8bf3149a1ca439586bd0ef605f44f8410f9e8605fc0fc8a4681eb410c7948f4302fe043c7a1817f025203d451a8aad028a2eea094c1db1735043e5c98b950f1a28ba083c8bb1322002415890430012041c794898b266a0f34085895f12b617a45f9872b0ef616444a8410b866a0f3422c842d021202cc61182c7227e184420941079e522622004ce11216e053c019814f004a002457340bd804a041a004c14f017a002487a81728013053c0129043017a3ca4233816f00e2)))) (q (q (q (ReplayFast.packedGroup 6 0x846213820f8bca436c0fd4205a04e2ce20ffd35d226207ee8f993c282fb109c0be41f992fa430c4f640d593de430c4bf402380462b5c31881f9084a05f421280d511d107e65518ad1134505ae088817b1ae1046e2288ab71642272a079c9d301d62aea06acc2903d9022616284e680472a1456b80f51309006601180d50031008e01192a100320094079899300ee009421393c30e963d2c044895281e7008c950801900120bec0b540238032009401189908033046c07992a1003107de2df935c8033006408d41ed88a230120f3c60909ee42349a141dda4ce2efa0edc23f188d046e7de811a8387036428241738bca3e8208dc02315cd043618483070fed00667de801881fb036480040d580120d1a011c0d50012008c1a340d58012183c0798ae3004703f401180d481fb183c0798ae9004703f4011860f01e604340128009130a03fc1c2410d804a04344a940fd8046009422893cf0e9a3fbc0b990130b7e1e4405c8c0d05da1d64304811108c631a4630882703860bb47e482610c12044423180fd2462306c618915f1ece0ec408d41738046183c079800902d7305405c40238c1e03cc011898680bb0c6c1f9805c821b1efc086416188a2001c091412181fe4f82079c01901e60484549414598523f72090ca9102e207040048a9e81e703cc00c817315b503ce0a2899101e6051400c8009160206fc56c93fb0aa215944ff812115f503ae22a80ea81e703cc0a2801902c2076c0b58ad1114e22a452182eb05e60444a7c41db82f605ac5688a4282c305cc00c40f381e6051600c814502c2070607f851082fb1144448943c828b05f400c81bf020e05120dfc2eb05e605ec0888177205e0c54226918304a219cc2b2851a828b051400489fa837304446b8417d820e05f20d3c455075905f60a28019001205f46b8811113f505f6318814702f62edc51f4145828a11541d6801902e6002456a417388ee0a2c827417185d21d6423b8261112e4fec6d584d901f905ae3188145176e2b5a00cc0191326006445d8019132200640b593cf0e9e1acc395874d1fde1144809816f83ce04be038812e82d700640b0416582ce26d432e812f87ae04ba0b0c0091319054610c90e4829f27b40b383d513cd04fe29d81239e6a4f3a085c0071bad035e0528535046e08e493882951d123a8c0938bd7188d02a62908560803300240548a93003223bc479802382461d9a00cc0a915261154011800900322ad47fb86310e9a1af47f7837121de410432380a501de16fc29a816707fe50d4555832316622aba00cc01902463fda00cc167001220cc41a8aa700e2035c00c83b7185e0c1c27c8495196a339206bc009106a20cc1848018817b1da46b286f5050e09746d040a98152008c00480bd127e051c22993c50d7a1d341d98167125d02f605e8453084a041c59086bd0e9a11ac1d983d112621dd449c40bd801223fa00cc33f003102a605480bd02ce1ff41eb8af0817b059c531810715e502a601180a900122c0c00480ab06e21aec7a580bd05ba0ba417591dd143102f6004816715da0c5412883b6815300245818009030a0c24186845502ce2bb4038857716421b0434e80a9078e0f3457b88650b564fec33a85490a8621dc82f40a98156035c058813f15a9008e0048023017a2a4c0548ab711e22acc9e790e50e9a1d3c35e872b0d66059c8778aa901de12d2054c455001202a447788f30f82115c1ed8767084a051c31890e50e4a1d2c3a6874f0b8a170429a85370d7a1cac0b3837111d6029405384e5288e0c8c1a88407066e1102054c4550012042c22b842707b63c343a5874d0e9e1af4395814f107220dc0a386310e4a0dc487785350a6e029405380a901e2059c555944700e20c8c93f8353080e0ce43418440829f042c786874f02ce0414544410b80122ad40b38aa709ca2a7c174810a820b0f6403887330e561acc082412987fa0dc409486be821701c46ea83b7185e083418a40bd8046002405e810b127a2514098c5130ecd042e584810b160e041e0558106821711540048b210d763d2c56b8b5f27f628fc15b9126817b008c05e800903ee042a075cb390e9a1af47f7843e817b091405580bd08a6109c1ed846b0eae1a8407580dd024e36ba05ec0bd001202ac098901702ce2ea45c7850f09ca0f6463c83911b8d04c60558dd718f631fa05ec0ab0a7602f41ed8dd718fe0e446e740bd8a7602ac0048b010012375c63f901724f20e440b38dcf0a1e0f645a5845d112617ac8e340238012061405e8a9302ce008c55b88f115522acc9e790e507ae01c43a781298e561acc09740239526002401188ef11e61094a278123a1ca1d342df86bd21b643ba011ca93004614d4270842707b61c92011c023023f3fdca4f874c820b04bc1d54023801220cc41a8a9f27f606e47d7813f0ad20ed401140bd801202f408f810b020a0024581411f817a00244a38ba7021f02ac0a3845323da055a085cad1128104161ed87fc817b02f429a84550c624fdc59040f380122c0205ec455001202f4079893d16a62512079c0bd0012061418680f3001206140828ba50ffa0f5c0b38b90820b029408281079aaa4f3a082d2790012227c56b93fb03723ebc606813f0ad212b401140f381e62b5a05ec30d017903d6a388ff681e74fec08f9164817b14ec05e40e59f861002060c9530606) (ReplayFast.packedGroup 6 0x21600484e9153d016e010802305b213a400485e5232218a402d8507061a021c48b8a6d0c16076a02dd1910c52141c04388fd185d00e6311862909fe0e02010c03900320564010403980720084012845101e900e695080388043008402d8a86807300e4042801902b1021600c803900b62baa01cc451010a049c004805b03160064042802108a2008c2bb88fb084e4f0c3a68fef28b60234213935d094e4f0c3a68fef0e962f44228845704da051c0fd862f01e214fc01c80bc811b26bc31c912c810b0084011808d05c2021401287e30fbe11fa042c2e1004a18c404288bc811b016c47d842709d2083c4cd4085804a1edc3dc84510236516c2bb86011ffe230421193c320a21d2c2fb85f91ff6198c28c815c80b7008400c805b010a02340e092a1157502360bd863108a24754046814501a902360bd817d13c90216011802100b60c340428019011a260447a8abb1fee43943a7872b0d66059c0978aac811b008c010808d12ea1144931874b1ff6451c3a686bd0c623f742e0812308ae051c02e8157014a146429a857710521b842ad94351515023602d802300420c34548808589d2021202dc02100460064075810700b6437c552405b80b6437c21d87ad1fde30a4a21405b91be061c09b808d0a120c1c527922300b504de46f819c820f06e4075c021003203ac54a845123aa2782075c02101d6006454a40eb80422a14010802301d6403422682e7022e04747dc863108a21ef4548926302463f743a585350b7e03647fd914b228e15440a8833f06fa0712075c46501d617948c88629082e071c52785072136021c61b8c3503aa312a042c5e5232218a420b8a0e8043008416c405b9da210640ea8e2a804300843188019029e016c0bd8141020e021409b814513a504de0a481a6810b016c184808502c207f4010816100b604dc00c814f02820c343188175014a0fec2df8fdd07fa274a0b0c2e30041021620b802100b60c3407f81750062059c1dd808521d5050602d830d0042008c0be8783011a0cb43c1830d14a607240f9408d852a0a4c314908d17ae04f202dc14f0042008c00c81cd00b6085c0a081870a12141c5eb94dd212e02342d080fb843a057a046c0db0dfe1e1a02dc14f004218c4011801902221ef43e1830702ee016c0b08b0e80b7521c7f1818700b603ec0464217820e05244d381a7834e2d8a0e6d0df0041041e4b0810714950686938892b0446246a0cec141030e14245eb81cd03e6294a0c3c6270c520a5c8cb4141a3064b940a0414f829e00843188451004600640c3830d061206740d09223225a546c08d8e972886516c2df823723220dc44c841a186120c3408a817d01fe3cbc0d0817503fb0a1c0fe82a6834318c405283fb0b7e3f741fe8990833b0c24186819d2446294c11f8e96833b11448ea830d02fa06740d0841702ea00c401f8167010906864ef829321d506764eb912d13b905d60ba875b12560b249384187829e00842288023003206740a7802121be488c0c38314833b0b7417c88df23aa44b44ff4175833a0684649414f82d60082040c081029d008601084510032241c21393c30e9a1af40b7cb211329008601082d882371e6c3da87a4804300844c2811b0432051c10b411b8042084447c4021804211448ea821b12a50086011817502360474184830d0c62114445d8427278607b43a6874f0b7e3fbc39586b328b600840b789908043540c8c8862900420a1c961801500620874269833082eb08640a3811b023a0c241868217240e540c14582872322021c4ef88da8237090c0ba84510235090e0ba821ba182233c10cc0ab27e905d610c82e709d218c40ba81611321086627482e702ea08642288ff7000e0e5a10cd00d0286085e0d38902823747544a940238012008c581811b003200240118b0483f323bc4f5878d156905960048362829f1d64a5c411b8046002408d8afe81d7047417380ea8237008c2708023001226343168147176d03ae30082af2a060a2c075402380462c24011899315a22a4a079c11702ee09ac63740eb82ee54bc18a40d78f7a001a011c0eb03a6035c07580f30046046c09f862d08a247540a28a42823705f40a740d781d6074c07580f3004611448ea84e901ae290c0fc810712b5035e0758a8f00460b9c08e80f301d613a43168451042e109c9e181ed0e9a1d3c35e8fef0e561acca2d8219061a046c0b2842727ea035c0fd421982ee4cdc0034217918a041c4a2417d861241141458c6a829f3f6414b904481d7008c27480f308a203ac093c02501eb448c4c840eb81e6008c07a81270c5a11448ea813f028a257407589ee827f05ec86f412781ea03cc316814515cd03d607982d901ea18b42288903024614ec47240f581e6008c228842727861d347f7943d0e9e1acc395935d23aa03d406a8951029e07ea07ac451084e4f0c3a68fef28b650f43a58ffb0e9e1ccc35e862d023a0b9c54885f3228a15f42bc861d12ea109c9ae85bf08a207ec093890f016222740bc40f381e600644e780f5027e4a844a4413f803203cc08f89ce81eb006407981471572069c5d740f381e613a401140f3803203d40e080f281eb18c422880f511ea04fc4a540f5884e4d749e1874d0e9e3fbc39586b3287a2aec4c081fb02ce0f54556402380462b5c95080f5117a05f44bc40f5842e03d447c421791d2)) (q (ReplayFast.packedGroup 6 0x2c0108025002221b444540118042023404d80b3014e023404d800b004204442328011010201541f5832b205602e42e98060814f023404d80210166023400580a700231f1c00840a780160084046846502224ed401280d50136180487e85d314fe02d2046c00b004a02340538882811b00940058453011a02de3b3874d0d7a2c84543408d8016009405b800b011a114c079842307661d3435e902301de420c01283fb0b7e4d745a340f3804a2cfa046c0210016119401280d5011a02de5b680a787ae029a046c09b0c021c8405b814708a60f5c1d994fd01190356982888c816f00940058ade8137002c0128ae50016009404d40a7a2322a1a04dcad1150d0236005845308de1d3c395874d1fde00840888465004a04f4036842106660fec2df904116de108c1a9832307f101960cd819501e90156012886e801700840bd811100160bac0bb82f3028652eca668453037e026c1d4813b093603bc44e86bd0e9a1d9c05388a6801700840bd80b71b5e026c0328453028e002c3b3874d0d7a01540ab80ab154901566b482dd157a0c5415d93588017008403280b70136043c56c817b02221194a4385b901aa023402a87bd0e76002c079934b1b7a0c1c468410f804205ec0788dbc816f064c0108fe301de019473e814315ae029e2298fd11671026e0b58020810317fc881403382f6044409c803280cb00840bd811105ce05dc08b8759201a02043eb80651fb204e406c809a810304fc010403382f6403408882e702ee045c3ac808101b202da010c0a7101a008401940a78042029a03bc3bd1342395202ed1e104a21b42010c02100ba3fdc28987f880174644284825126d6130c0da80550016073c98c405d80ba5334482807700ba008417588670741024608e82e708ca180463e808f98c20aba02ec05d08a6240c3b3874d0d7a056202ec0210122017448e87c7122a108c0ff405d80ee008423282e7023a1804a8182af00ba023c63e8c6080bb096c010845315a22ce402e874d129a3fbca9b9012811f251c3e392530cf624b202ec633036e11942108333028e114c59c874b0e9a1c0435e8fef059e055c04789050322114c22b805d28b61dac29c853725be16fc2e186eb0c4a1d7426f85f90aae1332053c021057d01de01088f6804700646de40218032119c42a80190042008c1288be88047008403b802300320094053810f14d21aaa093d5091d99029e09888e48047064c0108023014e049c54991e91545049e00c84670156299c01640a78046049c053810f1526431c54840a78042008c48181291209008e0108023032609440934023804600842bb842708a6051c318935d1fee07ec9fa85bf0e961d3407780ab014e041c3808fef04b6191c7a782ce804723e423380210046240c9e7874d0d7a114c0accb2111c9008e00c920702b100860108b390e9a3fbc35e802305d620ac568949b15250576077810482b3021c016402388ce008a0aac57703e1038604a80e082a301240d140b9864202e2059ccf3016503a622380e8829f006493b414d80324cfa0a4c01919f1051600c823c8283006417a413780122fba097c01926b504a600c8754824f00641884123a14e126208dc5fb031d041e00c829e820b006415040f580320a72078c01905b503ae00c82d481ab18dc14140c180324d2205ec01917f102e61dd82b281670eec17b408d8bfe42ba042c26d0365016e0048e928047008c02d8ff70e9a1af42298b21151d016e480802380b602347fb874d0d7a114c042802302de2a52042cc97218e0212046cad111c9008e2f98ff70e963fec3a786330a66197c2a88ad1020a008a042cad1152101de00c8be880b7016c010c021151d016e0108a9300b60084542405b8042016c108801909e63fdc3a68fef208216fc03b8a9100023b34106950880ef0f6c21381fb00023bb404383651e91016e01088e480472a2c8d08a8880432b44087890080330024010801905a60d8a010c019214e008405c8023003201dc010802521ea1fbc02d88bb13224e544a940778032429c0108025010a023403b874b0eae3fec38b933301660bfa03bc42500420094236843300ee53b44ca407780ee0082046c08d02660082059c2c31195023600c802109d2008c01286411b3a1fa4390408583760082011c023004200944c2801905a602340108085004a13a40608132811b02343048019023a0bb40f09054811b00641698021010a0094046899109d202e2046c0250c3e0c04a068994810b0094059824d12f9008600c802105a6261a02dc01905a6177c2fe81e7275900860108023a14e0062010c45300320b4c54380210046114c0428926804300641698453028e23ec7fb874d0d7a42440aa401980420024581801900b60084588405b811a016c01092dc80b7008405e8b4702d6016a05ec02115d204fc02d408d804a00844c94085884a46ac590405b80422a4c482810f1325008e5a18ff6804300840048019160a023402d80210012008c04289eb12f62ad40fc82e518520532042c021001202144c680ab18520ff2042c02100b60214011c0230042016c0b584e10012263422a862d00122c0447f8193164202ac35d86c502ce3fec3d38aed228e191c03881290aa214d40cb83c7061a16aa042c0190012239c0048b01223e1ecc47f8fd313f5016e950802100b60212046c02102c9) (ReplayFast.packedGroup 6 0x429c1e485e7234e3c4432c404f802e00e42298033168643448348767161d00e600b9069132a01a401c800b009e1d2c98e8952809f1094a27898e807317cc005802312a64c743bb80390e961814767833b131100ce005801720d225d44f090c31529002e0058975002e008c173805d0016263c00b90d1006605ec02782e7023a002c0378179089622ec4c88633084e3c341ed874b0e9e3fec3958533228a262c2a8916f234241dc4c4406f816200cc0bd804f001609141ed88bb00de3c32019c04f002e008c173805d023a002c0bb80b10066263c45d897507b63c34122806f921e1d2c3a888ad00e20a143be80a501722622027c10f002d008e00b9069009e008c0058994809f013c011800b00d3005c8688990809f008c00b804f17da002c45d8963058a36bc0078ecc809f008c005898f0046013c00580f51e1a17cc3a787330112258a027c2e702f6095418a4039a0f622ea011c04f004600e2027c017214e126408a802320d2119c02782dd00d21f9c03b806b84760c2c6e0406988ce021418580770122293a027c023062208ec00b90a7093204548348467063a02444eb4023802e41a401190d1003213c443c800f009e293c4c0895112fe0b9488a82bb24420f0c8a982771ab5013e43c800f1b5e35940cf826f12e60f0c4a74023802e003c00c90d109e2008c0278daf00ea293a032c2dd060e05d45e780619aca37041138d8880ab067c4eb404f801e00640a292890f1245345ee4023802e003c7ec80ef2212008c16e83070296278400c84f1028a05d40188bcf2592406c8158a1b0c9e194c2308be51a65008e00b800f22123f6407b81150032013c07340178046005a020c19f12c5005e4c980170c8201aa00bc09b00aa0b9c00c806523c2005c040809a802f005c04d801900aa002c02080651322109409f846726ba16fc713802d024e536c2d09097043a4c52020c055013604fc0058017008210949e7874d1fde0064228935d0b7e041408088b5011d010600c896f118e08fc213806f1cfe37dc9ae8c3f03de16fc04394db008244047478369212e02b202ac01700ca026c03480190c82119c02a8251025e02d421280a901fe029c03081f7020d02a63208467030a035418782dd023d015604d80a9022a03fc053813d00aa17ac5dc40a9802e026c034801908a21904233818526aa02d405b936f0241029e00b809b00d21904233817101fe02d40ad81048137190401180170135017e3c3805f0fed02460168bf90a2a542a047cc891e7e37a2032c64100d6005c3208023132201949e7408d88c60f8c9fc844d0152153a030c28f00c1020636b856a80eb524c9ba8a9880d7008c4ba40658e9a3fbca1e898e80bf025c8a640359de600d471340279aca375c11c8c7e802f009c04880690c02009c31185bf09d231f443a920708ce005c02f845103da18b44658961133225cc4dd82b900ea020202fc4270846230200bc4e90c0231f43118cbb022a21d49038641018202dc00b805f11be0c2c4ef93030559009e01380a700ca01a6320802280cb263c4ba853b132a1144a2d87a5204e0f6ca3940278c0217940b98065011e1194173811d1af2540c157842104be01ac0468069114604140808026811f19040118fbd011d039e08a80e7054d023e04792ca824322dc8ea88ca823f232c81c8960822f52dc8248264821f002c834899481f341240a740f5801622ea044c42d011103ce2c28e8e81ab061405a8d67061d030608a8c6b208a481c00b40b9a85a262a05bc96d12e225cc960894e816b27244e8895d2582274a059c01100f9026e4c98983246e2642047c4511325006e00d8868811b18040474055820a01540834081884e04247bb924a80c30a341fd4055851a54d201cc46717cd005e7cb8f53002e04f2011c02300aa00e40098dab15b500e602a803921862c4202ac0550072430401187c703fe10942118b4d10ea2e6202ac039004643043e381ff293e101421186c9237a0b744338af480730044500801108a61f1c0ff8425084628c440a8813293e1d3459c846f145e0f1c1e88783145a046c53f803921fe16fc9ec40238102018401180550136430c56d80ff01820234588408180c2008c07f8fb7002228cc1eb91191525018601180ff01823edc82785bf00aa026c994812100c2430c0ff90e508462e643548b4c80c303fc7db904f0b7e026c00881ff21ca0ad202ac0b700aa4a8482785bf01fe3edc1fc8323018201840468b610ece1d3c56b86811c0a2d3a030c45300220184861808117622ecc05c877280c329245228a330172018202ac0b700aa114c58687670e9a1af45908a9280ab02dc008845300aa1794a90902b07ee03bc19180b50102430c3b983d70166253205ac8d7146602d403040b780464a8482780ff0b7e3edc05b40b987b613948cd874e816f07fc820928d040a1e92011c4670022008a05ac3d7016713043a740a785d2219a04dd46f09d21794a9091910292046c07c826a811b225c91884dd265204848e340559f7a219c16e80131b560154854890521521f1c0a580ef07f616fc2e540559f7a004c6d5801100aa047c469405fa40e1804822811518fa04f402f82ad1ea6005e00b83e68103430c5cd4061948a11a45194041808601040824023830a008a02ac01111ae2034508402184fa33da008c0110016114c01280b68023))) (q (q (ReplayFast.packedGroup 6 0x17c09580910012017c0378123012e461c31e822080bf17f431390ad09863d0c23980910282017c00f90430bfa0024231810f05ba026c27e850d023e03f40638055014a01247858e11070e113c0a1816901d2018c0c18c6d00f203bc0698025035a02ea069d2d319d604fc0d689f708aa03940a940c7837a0ebc063409b813632ec856409ba15a007c26185d50012017c0488f4308e60a6404d80b7021e133c0698463020a487204dc10f091618f404d811f02d21a4406b80550092060c086813c828300249af40919c223d0c2fe928100be007c23186270202024407e921d02da04165468182812317f43139043230e3f7c416405f803e410c2fe810500be4a04048405f803e077499a90ad0bfa002423180b100aa0484261815101c2026431384fd00bd04ae095852d0a4201ba069c46302da04ac90e84b9023d007e03492fb2086002403484970332065400f8491091242b404880d3229a013a09fcfab15d104ee019802d0d62380a020d217008104e60708f8c82630f6c1e989bc8107020c4af412f88be01c2084c035179e53aa053ce03006501c6051852f168901961de836d23ae2762022c03300b204c403889f3008a0192038c12f158e09141488abf02623ca469b8ac111ee01c408480a704cd04c60988ac4825f01940979043158904c6032812f80162af204dc63d013504b613683c88257442c03740d78332035a069c01901a504a630b801a82473224019412180aa47dc03740fb9e1647da076cd8f079631ca073cca10456334206dcc7f1bae08dc6cb40d98032308206bc4cf01b1029e14d86971e961cdc3d5409b88c613d48c340878b7618fa02fc0fd089d0166043801900c9015e00093251d25011e2c58ef08083414c1ca40399972319413c8cd28037074c00d800b15ad006e4c78aff0152006c5638d37006602ac0048cc71e52125462993f3128e01c45c9401b803600e458580330156051c22a8beb11aa2c841fe86bf0b7e1cac3598ad7208a290c216902b07f60fdc51780ef064601c40959021081e184c1aa40399a6e2bfa00dcaff15ae05fc019811d0c62115459086c501ae545a00bc00f0036130c5e18cc7001e005c01c80331cd608c412a854b1de500e600d84c30362003400786ff0c19005e007801b098606c40068bc30066005c37f89d8802f003c00d84c31786005a00dc01b097e06c436b925c804f016402b401b801e196a00bd2ed00a9003e00c800f002e006c01380170242003c00c8033008e00e45e58d5900821e1c5e380da8083003c5e5803301da03840208cf729c2194c327937b0fed011e0198b3504c6320406d4039802e003c01980ed008e362c13b82751b2a33f43298038808f00cc07680170242003c11994c9001e00cc01c86510082036c5de8e6e8083003c01c8651006603847d38bcd1f1900e602f8032804f005c007803301da006400d8875001600cc0a080411ac9006e01992691eda06bc3244017802e105c00d803301da009c3a94017882e003c01980ed003200e42da8047204a005a023c0390b6a124c246841700361bf41838121001e00cc00c80090016011c0738853043e029c7d4845d139229045d580ab0449011e01c85b50926105c00d800f006603b400c80170f12088404d4039882e006c007803301da0064134937d003a005c32980fa803700647b6800f006603b4640801b008e005c7a980388037095400c8f6d0dfa048400780330a96006c2a58019190200c441e8307001e00cc131855e82430024090800f00320b9c43d4121930a004456a40d98a5a02da002c0d90009034e06c80d2823f03645ff411381b217b2087c0d90d09043606c8112820f036497b410581b2176a080c0d90c9503fe06c915881ef03642b340f581b2405206ac0d920bd030606c85b6817303643c740b781b21272013c653004d018616e8060816b12249f840b192ce00ca054c26d00f9029e0af8032802f005c053827b11b9029e6d682811ab5005e00b8d08807b12c401e81ef0692491c0d2409b861a01d4019409181b2405c2a784970a422ffa047cc0f046e311a044c00f01e1021e0a28032810b042c0194081800e372203acd891aca08b463f406980d200943f0406980d2211a037cde9006501a6034806f006603b40cc819503361d4c329807504760c1c23e80811c1a39641178ec0810306640ca848e80eb01bc034803301da06540cd87530ca6066448c8a1b1bca09bc230927280df03c4034c069107600cc0cc81950336389c75c83bd04de5412034c199033604b2032c2bf130501764ec8032804f00cc02e830d004d01760d0803280ab208c0194051872211ca027ccb3006500e6a648d6480672a144ba8025150e002c27040239d3e3aa4780858b1dfd00860288a548037051400d8021000e1fdc6b08dbf04a20152010c01b179e1e1c12888b880370c1c3e2810c802f008467f400b802e00e4868800b009e006c16e84532186259200dc0170066119c005801b030a0c4c00c81451b5e12649448d650f1209f410e8dd90ca6042a00dc017004600cc85381230036003c884806500d20c5200dc039002e008c0058033009e006c02e8fd880d30804073405d8246429c18b897704a24df480c88208037005c091803300360c2c03b401b802e00e409190a7022a008c0058033009e4344834875900ba0f3c00d882112ee) (ReplayFast.packedGroup 6 0x5fc0098e11017d004e009803100ea030c01e40138016011c0bf800908be468c07080fb27e6002c013801b08be321400981d7068a38440f2809f19e9003e00780c480c7003c0314053801e014a027c00f009d03b600780ec805f003c01740ff801e268207ec00f0c3503e600781268117003c0454067801e019a056c00f015903de00789d880ab003c02a40f3801e048a02ec00f00b903c60078cc281d7003c72040e9801e3882073c00f1d1503960078db281bf003c77140d9801e196206bc00f1c4d03560078d5c81a7003c75a40cd801e3a3a05bc00f1ddd02ce0078ec68163003c71a4089801e3a32043c00f181501de0078d6e80df003c71d4065801e30fa02bc00f187501360078e7e808f003c189403d801e331a01cc00f1c8500c60078cf0805b003c1884029846e029a00bc235014d004e04480328017003c005803300260db45e780388027002c0098017001e00cc00c804923464c1c053802d19e23bc49c48207094200c412a804d0aee3b3409380291c85005e00780130cd208ec97681ab04a2015a009c00f00160424019400b8eb6003c00b8bf9005a09b401980650276425c358800b012a3c2c29280130b66021c90c4017802e011c3ad800f005a2fe409d90970d620e4c1c880951c4e3b9c05085251d9a00f477885a12051011e3ad800f006627641de80490722468c7498cf1019a3bb200bc00f006602c403b8017141a216c0324017801e02c401980770622005c18b854d0a961d6c4ec8391008e01bc00d4047801e00b402b8eed0416011a058c00f047615342a5805701531d6c002406f801e005c0d5819508c618d49af82eb0cae15142ec80d5016e19bc7ef84d909ae085409a8184800b003c0198e03001e002c05880bd000a32040a680f90c9a2a82002c0690162152c0058cd7000a01bc05e8138800b003c17384f3023a00141e7825480df02c41c9864d07ed01a600780610066095c1de4061801e00cc2a594ea8017003c069800b006653ac2a58256806f003c02e839100dd002e022800f00c202c42a5801b0a9a002403480331c060e441c580a1001600b45fc90970d1204c404a943f077e135c07f400b801e00cc70180b100c202a4059800b17f2045c01b81388197003c5fc4061819620ac069803306160182069c09b0065032e019809b001e3fe412b40c7801e380a000c00f000103060078a768177003c77a40b5801e3a4a01ac035179e02c600794eb006500d600780350065029e0078ef28147062c04040a1801e3bb204dc00f07790246007832719d102260079438810b003c6db4083801e0db2040c00f1b7901f600794ea80eb003c6294059801e00d200cca15001f003c04480ea801f003c03e8059003203c4019810b00ea194c9c08daf1bb209fc685407d81d6006403e8b5720a60fda03ec081001e00cc03e830d021502061c983f70ca603c203ec00f07ca188400783e508c229e2007c0330eb601f405180eb043a2f3c29780a1010209440074081861a46bc1cc907106561f7203ec0eb0eb61f940784079803e01f2035c4bb00e500267a1818108e601ac1c683f90f1201e4019849900121bfc701406b8066126403580798302040a039c5270a9d01ae0048034807300e474940538a8a014c2ef811280c7018c2c480f280c73ba42c38e8c809f330c4f18e8e809b1ba45e1400f801e03c2008cae30022261a01cc92b009a039c663801900b203646698039036a12149738062809b08dc1148ef31ce6016406c8f0300d60134435804e80d708dc779801901b23c0c02c82291ce606d424292e71d8209cc76b403980b20134435803880c732fc1398cb880bf062c08540078102001c03980cb19c1013e76082791a9d009e004802700a211cc1c6875b1036029a013c05f004e1824303841b083e4cd400f800908c6013c93c803101c234dc8218f2908e6073c24a8f15070e3cc406083110986084c12a404f8066009c02f812f0c12002402a804f1ebe3d0c1858cc70d1e3ada02fc063004e1824301805e80c7009c7a1800908c601c4031830b0cd6020a031c027266a384405f90430c0e007c00483110232049c06f8cf080bf00240a7812d0089009e02f84832216007c031806b026e19c40098079098612e426281ab00123ca48b1849518a6049c013407980660024a75406b80be01ac18580630906442c042406b80c6002402f8483221601bc26184c507ed018e9fc805f80be01a4821806327e602d2031c009032a066493c804e80bf410c02f905905ba01ac02f800926be00cc3ad8635266a118c031807923ee276203cc1392459018e785805c80bf0024231806300be0c44058807924ce19b4041c0551e16048203cc0090cde07a4009808300a9017e02f807923a6020e239838f0ad501e600f8f290066018c60c8d37266a002466381d900f202ac0414079801250e202fd22f00c6002402f804e80c7153c7c3863d0cdd017e7948d37245e00cc004805f06163efc1c894ea80bf19c433a863b01fa041c26c8255092a084a00fc01f00be018c080830b1e85018e02f904304b2007c0318091230e1b9c08d80f680c7410c00f805f04b2024484290ad0bfa026c03c825900c60bbc0c190eb217e0454a33890a81373efc8e587dc812317f431d863d0386189a03cd0430bfa118c842918702da05a47f54063841a189a02fc0910012)) (q (ReplayFast.packedGroup 6 0x74010400780a6015c03a8053004a030c03580cf00ae001c00484df246e1b2c022874f0e661cac0f5402580ae014c002802e803b007405a401f8aee058a009c0130059006e2bb8064800315dc00040178b2e00b200ac509005900462d0802c8017004405a40058066001406285a30016016401c808080170134002c0170016010c0ca802700162f5c002806d078e006c06580c30222007c07b80a5015e1a2400a80b905ba0374012869d0e260c02013c2410049007e0058bd7000a032c23280708037006c01b87f501d9006e00d804907c254fc0238ce4803702bc04b804a800b00140049043004e0f7c01682450a76006c00f80cf09ca00a41c88ea0803700b4122801a80970e44085404981b6019ca9f4029809e019c014401b803615c2023c09d236d00be03a8dce803b091c012401981420f3400e401180220062012c01100d1006612680688023004400c8467004a01e40674025800e002401780470c2a0092017c007001218c422a8011208600b42728429005e127c9fc8f9507ea0cbc26180a70b7e037c07485370a820c640c683290bea17c48fa402f8032001c30780112086002422f804924fa487424691b11f3e03bc0719251005e1e4a024c0070022410c01684e50012006430780450b8e02dc1548f5d01a609c43c94019802200cc00280ab002e00240368019208600b4122853b07b2029c024805b17b616fc358815c803300cc00b80190022410c037802d00be091403f80a300b5012600b80ab048a4f5403682aa808f01841fb402580c20fe200cc019004a027a00cc4e90022410c023802d00320bb402880328033011c067802500320044239862d005a009c00884391c220122008c0250022032c040401d87ae007201cc04b072201ec051803900f9012e03d84730186020c01680170146012c84b868900fe028403e809907ae0f342cb83c10039020e2bb80c480f71fd400b4067897e019c019407587ae01aa02bc057005901ce013847280df009c7df4053a08600b2028c5770a760144053400380a6000a006c1990019019e002807280cb00147bf400386d6000a030c32b0005015e285800280ab01ec0014053867a000a028c0050119011e0038008805f30a42e38044804f0fa4001401b805e006a003c033000b001c002802701fe020a013c055000b011c7d38017007e001c028854b000a15341c8838b17ae215c8c7803d015e02547858053004e18d4067801b048a281a02ac00700ae0152015c37300060184032802b188501961a4834f188101861b980031d3a31141a58e9a808f011c003c0a30072031400380610a5e03642d180a080af14bc06c4007800e410c062400780ae000c1e683d907ae2bfc2a580071e4e007202bc3c7018a028c2a580070a1651041ce837306fe425a014c0cd005203c2026c0170097081c0514039840e005a004c009132500c6026806f01160332015ce99069a3a7200bc017007200ac0078031018900ae00b80a30406074401580c48093262c0128100808308240514039802e001c062402f8252009406b401d809600944de4017802e007401c802f012647dc0604039802e0e4400e4017803a005c02482a52346029c01c8091019202d201ec443017a010201cc0650456015a00ec0bf00ce0194043808f0482091405580a7003a0e342cf803187d603f4001402b80ea00e42cd80bb0b4a02842bb85a1014e1464092803101a200f4015839f0815022e04580ea80df07d40f180b0809b02cc02681df00dd022604480cd0692039a007c373001e000a004c0090a05035e0048154819700240c440a38012094a02fc0090305012e0048b72803b00244d6401980122baa006c52704424a5c006801d063d004e06b85430726001c88580f6800f001c009804b012a02ba009c013000e111c00c401380be410c1c984bd0a8616840659053264a004c00480cf01f2489c05140cba216031a02fc1950332017c0ca819900f9017e1c980c6800f035c02f800720a602f41c4400780be001c065405f81ae001c02f875b018d017e82980d7097a0e3402f800720860cac00180fb04124c9407991e5209e0024067818b08b903ce00492270f9a03ca07dc44500e203da079c18b1baa30bc1a78dce81af035c8298007017a0066038801881471f3405140d7800e016202fc009000e1b5c02f838d04a603ca065c0cb01f5017e02f86d7000e008406b80bd01f70e2402c40d7808a067c06b405f8dae001c06380070eb63dd2003c393071e410c07d84c5054a020c983932500be414c02592a12346001a02fc009019e03e491387cd00bd001e004818b000d04060048ae081f70e4c0258f3f00f903d61b9800281c337546e783491b8901fe03f8002819f04cc0048ae68007000c0048ade818b002412b40c38012062a010c009004100460048010817f02d4067803c81530024051409f80122b3a035c00906c501a6004898680a300240ca819900d100b600481d28017030400b400980160024019807d179e00b4005c0510016410c054809f00d63e5403940a9801202a2028c0510015005e05a801701ad027e00480c7006500b6019800900b1004e31486270bfe03d2004c0090dae206a004c00b00260024878800b005a00cc023c75b01ed00b60978054804f113c3268c848027294440d40098016002401681ab0352081c128800b008e) (q (ReplayFast.packedGroup 3 0x1c00782070402014c0008005018601dc07280d501c200ec04240078006020c029801301460004002800f040e01fc003839d018e005c0068018800f00140098001000600e40704003800200140048013001603d4003807f00aa008400181cb0061001e0048006801700240098001000a009c0444009800a0004004824500c63a9a004c0091f4e026c0048005048a00041c9802b007e006c01e852323690026002800900ba4504056400980020014011400780a602a2000c009000e001400080a107b201ca004c009041a002c0034009800e0084125801f0169001e0038041002200d2003c007002a0022003c0070013) (ReplayFast.packedGroup 0 0x1980030146000400280830026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29717 : (runProg 6 (evenMask 217) (s29717,get4 s29717 0) p29717).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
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
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h23 h27 h29 h30 h64 h72 h78 h86 h87 h92 h93 h102 h106 h108 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u38 := (R u102 Z1943 102)
  have u42 := (R u106 Z2155 106)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u106 (R u102 Z2360 102) 106) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u105 := (R u109 (R u107 (R u106 Z2129 106) 107) 109)
  have good : Claims4 f s29717 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4200 u23 23) u87 87),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1021,(R (R Z5233 u23 23) u87 87),Z1021,Z1021⟩,⟨(R u43 Z2212 43),(R (R Z6712 u64 64) u128 128),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u107 Z3035 107),(R (R Z7433 u64 64) u128 128),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R Z188 u72 72),(R Z4512 u27 27),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1327,Z5416,Z1327,Z1327⟩,⟨(R u113 Z2506 113),Z6933,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3326,(R Z7644 u92 92),Z3326,Z3326⟩⟩,⟨⟨(R u106 Z505 106),(R (R Z4975 u23 23) u87 87),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z5578 u23 23) u87 87),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨Z2667,(R (R Z7179 u16 16) u30 30),Z2667,Z2667⟩,⟨Z3589,(R (R Z7847 u64 64) u128 128),Z3589,Z3589⟩⟩,⟨⟨Z822,(R (R Z5101 u78 78) u86 86),Z822,Z822⟩,⟨(R u109 Z1930 109),Z5783,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2847,(R Z7325 u16 16),Z2847,Z2847⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4268 u27 27),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1091 u86 86) u87 87),(R Z5257 u27 27),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨(R (R u107 (R Z2241 u105 105) 107) u108 108),(R Z6767 u16 16),(R (R u107 (R Z2241 u105 105) 107) u108 108),(R (R u107 (R Z2241 u105 105) 107) u108 108)⟩,⟨(R (R Z3099 u108 108) u128 128),(R Z7456 u30 30),(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨(R u65 Z237 65),Z4700,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1359 u92 92),(R (R Z5450 u27 27) u86 86),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u49 Z2523 49),(R (R Z6970 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3399,Z7678,Z3399,Z3399⟩⟩,⟨⟨Z559,Z5012,Z559,Z559⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5612,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2708 113),(R Z7217 u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3637⟩,⟨⟨Z895,(R (R Z5133 u27 27) u78 78),Z895,Z895⟩,⟨Z2000,Z5851,Z2000,Z2000⟩,⟨Z2879,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2879,Z2879⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4374 u23 23) u27 27) u87 87),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u8 Z1215 8),Z5304,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u45 Z2312 45),Z6822,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3158,(R Z7534 u30 30),Z3158,Z3158⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R Z4912 u78 78),(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨Z1431,(R (R Z5512 u23 23) u87 87),Z1431,Z1431⟩,⟨(R u113 Z2556 113),(R Z7003 u30 30),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3455,(R (R Z7729 u64 64) u128 128),Z3455,Z3455⟩⟩,⟨⟨(R (R Z617 u92 92) u108 108),Z5049,(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,⟨(R u107 Z1827 107),(R Z5665 u27 27),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2762,(R (R (R Z7256 u64 64) u92 92) u128 128),Z2762,Z2762⟩,Z3716⟩,⟨⟨Z970,(R Z5175 u78 78),Z970,Z970⟩,⟨Z2046,(R Z6064 u92 92),Z2046,Z2046⟩,⟨Z2947,(R (R (R Z7376 u16 16) u64 64) u128 128),Z2947,Z2947⟩,(R Z4061 u86 86)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4436,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1284,Z5345,Z1284,Z1284⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6913,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3234 u64 64),(R (R (R Z7596 u64 64) u92 92) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u1 Z414 1),Z4949,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u29 Z1576 29),(R (R Z5544 u23 23) u87 87),(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨Z2640,(R Z7064 u16 16),Z2640,Z2640⟩,⟨Z3501,(R Z7776 u30 30),Z3501,Z3501⟩⟩,⟨⟨(R Z748 u16 16),(R Z5072 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1873,(R Z5705 u27 27),Z1873,Z1873⟩,⟨Z2816,(R Z7303 u16 16),Z2816,Z2816⟩,Z3793⟩,⟨⟨Z997,(R (R (R Z5208 u23 23) u86 86) u87 87),Z997,Z997⟩,⟨(R u102 Z2078 102),Z6420,(R u102 Z2078 102),(R u102 Z2078 102)⟩,⟨(R u106 Z2986 106),(R (R Z7410 u64 64) u128 128),(R u106 Z2986 106),(R u106 Z2986 106)⟩,(R (R (R Z4134 u23 23) u78 78) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4206 u27 27),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1028,Z5238,Z1028,Z1028⟩,⟨(R u43 Z2217 43),(R Z6721 u92 92),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u107 Z3044 107),Z7440,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R Z193 u72 72),Z4575,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1339,(R (R (R Z5422 u23 23) u86 86) u87 87),Z1339,Z1339⟩,⟨(R u113 Z2510 113),(R Z6937 u30 30),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3351,(R (R (R Z7651 u64 64) u92 92) u128 128),Z3351,Z3351⟩⟩,⟨⟨(R u43 Z519 43),(R Z4979 u27 27),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1654,(R (R Z5582 u23 23) u87 87),Z1654,Z1654⟩,⟨Z2672,(R Z7186 u16 16),Z2672,Z2672⟩,Z3596⟩,⟨⟨(R (R Z827 u72 72) u78 78),(R (R (R Z5106 u23 23) u78 78) u87 87),(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨(R u102 Z1975 102),Z5787,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2856,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2856,Z2856⟩,Z3858⟩⟩,⟨⟨⟨Z35,(R (R (R Z4313 u23 23) u86 86) u87 87),Z35,Z35⟩,⟨Z1098,Z5274,Z1098,Z1098⟩,⟨(R u43 Z2250 43),(R Z6774 u16 16),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R (R (R Z3104 u92 92) u108 108) u128 128),Z7466,(R (R (R Z3104 u92 92) u108 108) u128 128),(R (R (R Z3104 u92 92) u108 108) u128 128)⟩⟩,⟨⟨(R u8 Z258 8),Z4712,(R u8 Z258 8),(R u8 Z258 8)⟩,⟨(R Z1408 u92 92),(R Z5477 u86 86),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u49 Z2528 49),Z6974,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3417,(R (R Z7686 u64 64) u128 128),Z3417,Z3417⟩⟩,⟨⟨(R Z586 u16 16),Z5019,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R Z1756 u38 38) u42 42),Z5621,(R (R Z1756 u38 38) u42 42),(R (R Z1756 u38 38) u42 42)⟩,⟨(R u113 Z2718 113),Z7227,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3653⟩,⟨⟨Z923,(R Z5148 u78 78),Z923,Z923⟩,⟨Z2020,Z5866,Z2020,Z2020⟩,⟨(R Z2888 u128 128),(R (R Z7357 u16 16) u92 92),(R Z2888 u128 128),(R Z2888 u128 128)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4384 u23 23) u87 87),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1219,Z5310,Z1219,Z1219⟩,⟨(R u109 Z2325 109),(R (R Z6839 u30 30) u92 92),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3183 u30 30),(R Z7568 u92 92),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u8 Z359 8),(R Z4919 u78 78),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u29 Z1477 29),(R (R Z5518 u23 23) u87 87),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2579 49),Z7012,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3462,(R (R Z7737 u30 30) u92 92),Z3462,Z3462⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5053,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1849,(R Z5673 u27 27),Z1849,Z1849⟩,⟨(R u102 Z2772 102),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u102 Z2772 102),(R u102 Z2772 102)⟩,Z3756⟩,⟨⟨(R Z984 u87 87),(R Z5184 u78 78),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z2054,(R (R Z6168 u64 64) u128 128),Z2054,Z2054⟩,⟨Z2968,(R Z7384 u16 16),Z2968,Z2968⟩,(R Z4074 u27 27)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4456,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1305 u93 93),Z5351,(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R Z2456 u64 64),(R Z6918 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3248,(R Z7601 u30 30),Z3248,Z3248⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z4954 u27 27) u86 86),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1605,(R (R Z5549 u23 23) u87 87),Z1605,Z1605⟩,⟨Z2647,(R Z7109 u30 30),Z2647,Z2647⟩,⟨Z3519,(R Z7782 u30 30),Z3519,Z3519⟩⟩,⟨⟨Z753,(R Z5078 u78 78),Z753,Z753⟩,⟨Z1882,Z5756,Z1882,Z1882⟩,⟨Z2830,(R Z7308 u16 16),Z2830,Z2830⟩,Z3810⟩,⟨⟨Z1001,(R Z5215 u86 86),Z1001,Z1001⟩,⟨(R u102 Z2086 102),(R Z6456 u92 92),(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨(R u106 Z2991 106),(R Z7414 u30 30),(R u106 Z2991 106),(R u106 Z2991 106)⟩,(R (R Z4142 u27 27) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4216,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1037 u92 92),Z5245,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u43 Z2224 43),(R Z6732 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3061,(R Z7445 u92 92),Z3061,Z3061⟩⟩,⟨⟨(R u1 Z206 1),Z4584,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1343,(R (R (R Z5428 u23 23) u86 86) u87 87),Z1343,Z1343⟩,⟨(R u113 Z2514 113),Z6944,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3372,(R Z7656 u30 30),Z3372,Z3372⟩⟩,⟨⟨(R u107 Z545 107),Z4990,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R Z1673 u92 92) u128 128),(R (R Z5586 u23 23) u87 87),(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨Z2676,Z7191,Z2676,Z2676⟩,Z3616⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z5112 u23 23) u78 78) u87 87),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u102 Z1985 102),Z5811,(R u102 Z1985 102),(R u102 Z1985 102)⟩,⟨(R Z2866 u64 64),(R Z7338 u16 16),(R Z2866 u64 64),(R Z2866 u64 64)⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4324 u27 27) u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1105,Z5282,Z1105,Z1105⟩,⟨(R u45 Z2299 45),Z6781,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7488 u64 64) u128 128),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z300,Z4726,Z300,Z300⟩,⟨Z1412,(R Z5493 u86 86),Z1412,Z1412⟩,⟨(R u49 Z2532 49),(R (R Z6981 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3433,(R (R (R Z7696 u64 64) u92 92) u128 128),Z3433,Z3433⟩⟩,⟨⟨(R Z591 u16 16),Z5027,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u106 (R u102 Z1775 102) 106),Z5635,(R u106 (R u102 Z1775 102) 106),(R u106 (R u102 Z1775 102) 106)⟩,⟨(R u113 Z2726 113),(R (R Z7237 u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3660⟩,⟨⟨(R Z932 u86 86),(R Z5156 u78 78),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z2028,Z5871,Z2028,Z2028⟩,⟨(R u49 Z2902 49),(R (R Z7362 u16 16) u30 30),(R u49 Z2902 49),(R u49 Z2902 49)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4404 u23 23) u87 87),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1245,(R (R Z5327 u23 23) u87 87),Z1245,Z1245⟩,⟨(R u45 Z2332 45),(R Z6851 u30 30),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3193,Z7576,Z3193,Z3193⟩⟩,⟨⟨(R u8 Z366 8),Z4924,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u29 Z1492 29),(R (R (R Z5523 u23 23) u27 27) u87 87),(R u29 Z1492 29),(R u29 Z1492 29)⟩,⟨(R u113 Z2603 113),(R (R Z7033 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3467,(R (R (R Z7747 u64 64) u92 92) u128 128),Z3467,Z3467⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R Z5058 u78 78) u86 86),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1858,(R Z5679 u27 27),Z1858,Z1858⟩,⟨Z2787,(R (R Z7292 u64 64) u128 128),Z2787,Z2787⟩,Z3761⟩,⟨⟨Z989,(R Z5190 u78 78),Z989,Z989⟩,⟨(R u8 Z2058 8),(R (R (R Z6289 u16 16) u64 64) u128 128),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2973,(R Z7388 u16 16),Z2973,Z2973⟩,Z4102⟩⟩,⟨⟨⟨(R u8 Z159 8),(R Z4478 u27 27),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1310,Z5378,Z1310,Z1310⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6922 u16 16) u92 92),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R Z3260 u128 128),Z7628,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z460,(R Z4962 u86 86),Z460,Z460⟩,⟨(R (R Z1620 u87 87) u93 93),(R (R Z5556 u23 23) u87 87),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨Z2652,(R (R (R Z7144 u30 30) u64 64) u128 128),Z2652,Z2652⟩,⟨Z3546,(R (R (R Z7790 u30 30) u64 64) u128 128),Z3546,Z3546⟩⟩,⟨⟨Z772,(R Z5086 u78 78),Z772,Z772⟩,⟨(R Z1888 u108 108),Z5760,(R Z1888 u108 108),(R Z1888 u108 108)⟩,⟨(R Z2837 u87 87),(R Z7315 u16 16),(R Z2837 u87 87),(R Z2837 u87 87)⟩,Z3817⟩,⟨⟨Z1005,(R Z5221 u86 86),Z1005,Z1005⟩,⟨(R Z2100 u72 72),Z6520,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨(R u43 Z3002 43),(R (R Z7422 u64 64) u128 128),(R u43 Z3002 43),(R u43 Z3002 43)⟩,(R Z4156 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4236,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1042,(R Z5253 u27 27),Z1042,Z1042⟩,⟨(R u107 Z2237 107),Z6752,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z3075 u64 64),(R (R (R Z7452 u64 64) u92 92) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u65 Z227 65),Z4620,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1353,(R Z5440 u86 86),Z1353,Z1353⟩,⟨(R u113 Z2518 113),(R Z6962 u30 30),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3393,Z7667,Z3393,Z3393⟩⟩,⟨⟨(R u107 Z554 107),(R Z4998 u27 27),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5596 u27 27),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2682 49),Z7198,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3620⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5126 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R u102 Z1993 102) u110 110),Z5815,(R (R u102 Z1993 102) u110 110),(R (R u102 Z1993 102) u110 110)⟩,⟨Z2872,(R (R Z7344 u16 16) u30 30),Z2872,Z2872⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4359 u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1114,Z5295,Z1114,Z1114⟩,⟨(R u45 Z2308 45),(R Z6808 u92 92),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u109 Z3139 109),(R (R Z7511 u64 64) u128 128),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R Z4905 u78 78),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨Z1427,(R Z5505 u86 86),Z1427,Z1427⟩,⟨(R u113 Z2552 113),(R (R Z6991 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3439,(R (R (R Z7704 u30 30) u64 64) u128 128),Z3439,Z3439⟩⟩,⟨⟨(R Z613 u108 108),Z5040,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u43 Z1793 43),Z5647,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨Z2745,(R (R Z7247 u64 64) u128 128),Z2745,Z2745⟩,Z3682⟩,⟨⟨(R (R Z957 u23 23) u27 27),(R Z5163 u78 78),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z2035,(R Z5992 u92 92),Z2035,Z2035⟩,⟨(R u113 Z2934 113),(R (R Z7366 u16 16) u30 30),(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R Z4051 u78 78)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4416 u23 23) u87 87),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1252 u72 72) u87 87),(R (R Z5335 u23 23) u87 87),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6892 u30 30),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R (R Z3208 u110 110) u128 128),(R (R Z7587 u64 64) u128 128),(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z4936,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R (R (R Z1569 u78 78) u86 86) u93 93),(R (R (R Z5529 u23 23) u27 27) u87 87),(R (R (R Z1569 u78 78) u86 86) u93 93),(R (R (R Z1569 u78 78) u86 86) u93 93)⟩,⟨(R u113 Z2614 113),(R Z7054 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3495,(R (R (R Z7768 u64 64) u92 92) u128 128),Z3495,Z3495⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z5064 u78 78),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1863,(R Z5699 u27 27),Z1863,Z1863⟩,⟨Z2795,(R Z7296 u16 16),Z2795,Z2795⟩,Z3765⟩,⟨⟨Z993,Z5195,Z993,Z993⟩,⟨(R u8 Z2068 8),Z6320,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2979,(R (R (R Z7397 u16 16) u64 64) u128 128),Z2979,Z2979⟩,Z4116⟩⟩,⟨⟨⟨Z175,(R Z4496 u27 27),Z175,Z175⟩,⟨Z1317,Z5399,Z1317,Z1317⟩,⟨(R u49 Z2490 49),(R Z6927 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3317,Z7639,Z3317,Z3317⟩⟩,⟨⟨(R u106 Z495 106),(R (R (R Z4967 u23 23) u27 27) u87 87),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R (R Z1624 u87 87) u93 93),(R (R Z5568 u23 23) u87 87),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨Z2661,(R Z7174 u16 16),Z2661,Z2661⟩,⟨Z3560,Z7813,Z3560,Z3560⟩⟩,⟨⟨Z776,(R (R (R Z5090 u27 27) u78 78) u86 86),Z776,Z776⟩,⟨(R Z1913 u38 38),Z5772,(R Z1913 u38 38),(R Z1913 u38 38)⟩,⟨Z2841,(R Z7320 u16 16),Z2841,Z2841⟩,Z3826⟩,⟨⟨Z1009,(R (R Z5226 u23 23) u87 87),Z1009,Z1009⟩,⟨(R (R (R u106 (R Z2203 u105 105) 106) u108 108) u110 110),(R (R (R Z6600 u30 30) u64 64) u128 128),(R (R (R u106 (R Z2203 u105 105) 106) u108 108) u110 110),(R (R (R u106 (R Z2203 u105 105) 106) u108 108) u110 110)⟩,⟨(R u43 Z3016 43),Z7426,(R u43 Z3016 43),(R u43 Z3016 43)⟩,(R Z4184 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4202,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1022,(R (R Z5234 u23 23) u87 87),Z1022,Z1022⟩,⟨(R u43 Z2213 43),(R Z6715 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u107 Z3037 107),(R Z7434 u92 92),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z189 u72 72),Z4554,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R Z1330 u30 30),(R (R (R Z5418 u23 23) u86 86) u87 87),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u113 Z2507 113),Z6934,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3327,(R Z7647 u92 92),Z3327,Z3327⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4976 u23 23) u87 87),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5579 u23 23) u87 87),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨Z2668,(R Z7182 u16 16),Z2668,Z2668⟩,⟨Z3591,(R (R Z7851 u64 64) u128 128),Z3591,Z3591⟩⟩,⟨⟨(R (R Z824 u72 72) u78 78),(R (R (R Z5102 u23 23) u78 78) u87 87),(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨(R u109 Z1931 109),Z5784,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2850,(R Z7327 u16 16),Z2850,Z2850⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4280,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1093 u86 86) u93 93),Z5268,(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨(R u43 Z2247 43),(R Z6768 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R (R (R Z3101 u92 92) u108 108) u128 128),(R Z7457 u30 30),(R (R (R Z3101 u92 92) u108 108) u128 128),(R (R (R Z3101 u92 92) u108 108) u128 128)⟩⟩,⟨⟨(R u65 Z239 65),Z4704,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1397,(R (R Z5451 u27 27) u86 86),Z1397,Z1397⟩,⟨(R u49 Z2525 49),Z6971,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3412,(R (R Z7681 u64 64) u128 128),Z3412,Z3412⟩⟩,⟨⟨Z565,Z5014,Z565,Z565⟩,⟨Z1731,Z5613,Z1731,Z1731⟩,⟨(R u113 Z2712 113),(R Z7218 u30 30),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3639⟩,⟨⟨Z906,(R (R Z5135 u27 27) u78 78),Z906,Z906⟩,⟨Z2006,Z5852,Z2006,Z2006⟩,⟨Z2882,(R (R (R Z7353 u16 16) u30 30) u92 92),Z2882,Z2882⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4375 u23 23) u27 27) u87 87),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1216,Z5307,Z1216,Z1216⟩,⟨(R u109 Z2319 109),Z6823,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R (R Z7538 u30 30) u64 64) u128 128),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u8 Z354 8),(R Z4914 u78 78),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1432,(R (R Z5514 u23 23) u87 87),Z1432,Z1432⟩,⟨(R u113 Z2557 113),(R Z7004 u30 30),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3456,(R (R Z7732 u64 64) u128 128),Z3456,Z3456⟩⟩,⟨⟨Z618,Z5050,Z618,Z618⟩,⟨(R u107 Z1828 107),(R Z5667 u27 27),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u102 Z2763 102),(R Z7257 u30 30),(R u102 Z2763 102),(R u102 Z2763 102)⟩,Z3719⟩,⟨⟨Z971,(R Z5176 u78 78),Z971,Z971⟩,⟨Z2047,Z6072,Z2047,Z2047⟩,⟨Z2953,(R Z7379 u16 16),Z2953,Z2953⟩,(R (R Z4066 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4450,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1301 u93 93),Z5347,(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6915,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R Z3235 u64 64),(R Z7598 u30 30),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u65 Z434 65),Z4951,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1582,(R (R Z5546 u23 23) u87 87),Z1582,Z1582⟩,⟨Z2642,(R Z7066 u16 16),Z2642,Z2642⟩,⟨Z3505,(R Z7777 u30 30),Z3505,Z3505⟩⟩,⟨⟨(R Z749 u16 16),(R (R (R Z5074 u23 23) u78 78) u87 87),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1875,(R Z5706 u27 27),Z1875,Z1875⟩,⟨Z2818,(R Z7305 u16 16),Z2818,Z2818⟩,Z3794⟩,⟨⟨Z998,(R Z5209 u86 86),Z998,Z998⟩,⟨Z2080,Z6444,Z2080,Z2080⟩,⟨Z2987,Z7411,Z2987,Z2987⟩,(R (R (R Z4135 u23 23) u78 78) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4207 u27 27),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1031,Z5242,Z1031,Z1031⟩,⟨(R u43 Z2218 43),(R Z6722 u30 30),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u107 Z3045 107),Z7442,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z194,Z4578,Z194,Z194⟩,⟨Z1340,(R (R (R Z5424 u23 23) u86 86) u87 87),Z1340,Z1340⟩,⟨(R u113 Z2511 113),Z6938,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3352,(R Z7653 u30 30),Z3352,Z3352⟩⟩,⟨⟨(R u43 Z521 43),Z4982,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1659,(R (R Z5583 u23 23) u87 87),Z1659,Z1659⟩,⟨Z2673,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2673,Z2673⟩,Z3613⟩,⟨⟨(R (R Z829 u72 72) u78 78),(R (R (R Z5108 u23 23) u78 78) u87 87),(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨(R u102 Z1979 102),Z5788,(R u102 Z1979 102),(R u102 Z1979 102)⟩,⟨Z2859,(R Z7332 u16 16),Z2859,Z2859⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4314 u23 23) u86 86) u87 87),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1099,Z5276,Z1099,Z1099⟩,⟨(R u43 Z2251 43),(R Z6775 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3105,(R (R Z7467 u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨(R u8 Z261 8),Z4716,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R Z1409 u92 92),(R Z5478 u86 86),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u49 Z2529 49),Z6976,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3418,(R (R Z7687 u64 64) u128 128),Z3418,Z3418⟩⟩,⟨⟨(R Z587 u16 16),Z5022,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u106 (R u102 Z1768 102) 106),Z5623,(R u106 (R u102 Z1768 102) 106),(R u106 (R u102 Z1768 102) 106)⟩,⟨(R u113 Z2719 113),(R Z7228 u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3654⟩,⟨⟨Z924,(R Z5150 u78 78),Z924,Z924⟩,⟨Z2021,Z5867,Z2021,Z2021⟩,⟨(R Z2890 u128 128),(R (R Z7358 u16 16) u92 92),(R Z2890 u128 128),(R Z2890 u128 128)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4388 u23 23) u87 87),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u8 Z1220 8),Z5311,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u109 Z2326 109),(R (R (R Z6847 u64 64) u92 92) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z7569 u30 30),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R u8 Z360 8),(R Z4920 u78 78),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R (R u29 Z1489 29) u30 30),(R (R Z5519 u23 23) u87 87),(R (R u29 Z1489 29) u30 30),(R (R u29 Z1489 29) u30 30)⟩,⟨(R u49 Z2588 49),Z7014,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3463,(R (R Z7739 u30 30) u92 92),Z3463,Z3463⟩⟩,⟨⟨(R u109 Z657 109),Z5055,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1850,(R Z5675 u27 27),Z1850,Z1850⟩,⟨(R u102 Z2774 102),(R (R Z7271 u64 64) u128 128),(R u102 Z2774 102),(R u102 Z2774 102)⟩,Z3758⟩,⟨⟨(R Z985 u87 87),(R Z5187 u78 78),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z2055,(R Z6236 u16 16),Z2055,Z2055⟩,⟨(R Z2970 u42 42),(R Z7385 u16 16),(R Z2970 u42 42),(R Z2970 u42 42)⟩,Z4082⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4468,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1306 u93 93),(R Z5353 u27 27),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R Z2457 u16 16),(R Z6919 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3250,(R (R (R Z7604 u30 30) u64 64) u128 128),Z3250,Z3250⟩⟩,⟨⟨(R u65 Z446 65),(R Z4957 u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1608,(R (R Z5550 u23 23) u87 87),Z1608,Z1608⟩,⟨Z2649,(R (R Z7117 u64 64) u128 128),Z2649,Z2649⟩,⟨Z3521,(R Z7783 u30 30),Z3521,Z3521⟩⟩,⟨⟨Z755,(R Z5081 u78 78),Z755,Z755⟩,⟨(R Z1884 u108 108),Z5757,(R Z1884 u108 108),(R Z1884 u108 108)⟩,⟨Z2834,(R Z7309 u16 16),Z2834,Z2834⟩,Z3811⟩,⟨⟨Z1002,(R Z5217 u86 86),Z1002,Z1002⟩,⟨(R u102 Z2087 102),Z6464,(R u102 Z2087 102),(R u102 Z2087 102)⟩,⟨(R u106 Z2992 106),Z7415,(R u106 Z2992 106),(R u106 Z2992 106)⟩,(R (R Z4144 u27 27) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4218,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1039 u92 92),Z5246,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u43 Z2225 43),(R Z6739 u30 30),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3067,(R Z7448 u92 92),Z3067,Z3067⟩⟩,⟨⟨(R u65 Z221 65),Z4604,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1350,(R (R (R Z5429 u23 23) u86 86) u87 87),Z1350,Z1350⟩,⟨(R u113 Z2515 113),(R (R Z6945 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3375,(R (R (R Z7659 u30 30) u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨(R u107 Z547 107),(R Z4992 u27 27),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R Z1674 u92 92) u128 128),(R Z5588 u27 27),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨Z2677,(R Z7192 u92 92),Z2677,Z2677⟩,Z3617⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z5113 u23 23) u78 78) u87 87),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u102 Z1988 102),Z5812,(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨Z2867,(R Z7339 u16 16),Z2867,Z2867⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4350 u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1107,Z5283,Z1107,Z1107⟩,⟨(R u45 Z2300 45),Z6789,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7502 u92 92),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u8 Z309 8),Z4728,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1424,(R Z5499 u86 86),Z1424,Z1424⟩,⟨(R u113 Z2549 113),(R Z6982 u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3434,(R Z7697 u30 30),Z3434,Z3434⟩⟩,⟨⟨Z592,Z5028,Z592,Z592⟩,⟨Z1784,Z5643,Z1784,Z1784⟩,⟨Z2731,(R Z7238 u92 92),Z2731,Z2731⟩,Z3665⟩,⟨⟨Z933,(R Z5158 u78 78),Z933,Z933⟩,⟨Z2029,Z5872,Z2029,Z2029⟩,⟨(R u113 Z2924 113),(R (R Z7363 u16 16) u30 30),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3885⟩⟩,⟨⟨⟨Z88,(R (R Z4408 u23 23) u87 87),Z88,Z88⟩,⟨(R (R (R Z1248 u72 72) u86 86) u87 87),(R (R (R Z5328 u23 23) u27 27) u87 87),(R (R (R Z1248 u72 72) u86 86) u87 87),(R (R (R Z1248 u72 72) u86 86) u87 87)⟩,⟨(R u45 Z2333 45),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3202,(R (R Z7577 u64 64) u128 128),Z3202,Z3202⟩⟩,⟨⟨(R u8 Z369 8),(R Z4925 u27 27),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1558,(R (R (R Z5525 u23 23) u27 27) u87 87),Z1558,Z1558⟩,⟨(R u113 Z2604 113),(R (R Z7036 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3488,(R (R (R Z7762 u64 64) u92 92) u128 128),Z3488,Z3488⟩⟩,⟨⟨(R Z693 u16 16),(R (R (R Z5059 u23 23) u78 78) u87 87),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1859,(R Z5690 u27 27),Z1859,Z1859⟩,⟨Z2789,(R Z7293 u16 16),Z2789,Z2789⟩,Z3762⟩,⟨⟨Z990,(R Z5191 u78 78),Z990,Z990⟩,⟨(R u8 Z2059 8),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨(R u106 Z2975 106),(R Z7390 u16 16),(R u106 Z2975 106),(R u106 Z2975 106)⟩,Z4104⟩⟩,⟨⟨⟨(R u8 Z160 8),(R Z4480 u27 27),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1311,Z5385,Z1311,Z1311⟩,⟨(R (R (R Z2482 u108 108) u110 110) u128 128),(R (R Z6923 u16 16) u30 30),(R (R (R Z2482 u108 108) u110 110) u128 128),(R (R (R Z2482 u108 108) u110 110) u128 128)⟩,⟨(R Z3261 u128 128),(R (R Z7629 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z471,(R Z4963 u86 86),Z471,Z471⟩,⟨(R Z1621 u93 93),(R (R Z5557 u23 23) u87 87),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨Z2653,(R (R Z7151 u64 64) u128 128),Z2653,Z2653⟩,⟨Z3547,(R (R (R Z7793 u30 30) u64 64) u128 128),Z3547,Z3547⟩⟩,⟨⟨Z773,(R Z5087 u78 78),Z773,Z773⟩,⟨(R Z1889 u108 108),Z5769,(R Z1889 u108 108),(R Z1889 u108 108)⟩,⟨(R Z2838 u87 87),(R Z7316 u16 16),(R Z2838 u87 87),(R Z2838 u87 87)⟩,Z3818⟩,⟨⟨Z1006,(R (R Z5222 u23 23) u87 87),Z1006,Z1006⟩,⟨(R u45 (R u43 Z2113 43) 45),(R (R Z6532 u64 64) u128 128),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R u43 Z3005 43),Z7423,(R u43 Z3005 43),(R u43 Z3005 43)⟩,(R Z4172 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4246,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1065 u23 23),(R Z5254 u27 27),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u107 Z2238 107),(R Z6764 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3076,(R Z7453 u30 30),Z3076,Z3076⟩⟩,⟨⟨(R u65 Z231 65),Z4656,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1354 u92 92),(R Z5442 u86 86),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u113 Z2519 113),Z6963,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3394,Z7668,Z3394,Z3394⟩⟩,⟨⟨(R u107 Z556 107),(R Z4999 u27 27),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5597 u27 27),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2687 49),Z7200,(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3632⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5128 u27 27) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R u102 Z1994 102) u110 110),Z5816,(R (R u102 Z1994 102) u110 110),(R (R u102 Z1994 102) u110 110)⟩,⟨Z2873,(R Z7347 u16 16),Z2873,Z2873⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4370 u23 23) u87 87),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1201,Z5296,Z1201,Z1201⟩,⟨(R u45 Z2309 45),(R Z6809 u30 30),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u109 Z3143 109),(R (R Z7522 u30 30) u92 92),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z348 u72 72),(R (R (R Z4907 u23 23) u78 78) u87 87),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1428,(R Z5507 u86 86),Z1428,Z1428⟩,⟨(R u113 Z2553 113),(R Z6993 u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3451,(R (R Z7711 u64 64) u128 128),Z3451,Z3451⟩⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z5041,(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨(R u107 Z1815 107),Z5649,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2749,(R (R Z7248 u30 30) u92 92),Z2749,Z2749⟩,Z3683⟩,⟨⟨(R (R Z958 u23 23) u27 27),(R Z5164 u78 78),(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z2041,Z6036,Z2041,Z2041⟩,⟨(R u113 Z2937 113),(R (R Z7368 u16 16) u30 30),(R u113 Z2937 113),(R u113 Z2937 113)⟩,(R Z4052 u78 78)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4420 u23 23) u87 87),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1254,(R (R Z5338 u23 23) u87 87),Z1254,Z1254⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6901 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R (R Z3210 u110 110) u128 128),(R (R Z7588 u30 30) u92 92),(R (R Z3210 u110 110) u128 128),(R (R Z3210 u110 110) u128 128)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R (R Z4938 u23 23) u87 87),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R (R (R Z1570 u78 78) u86 86) u93 93),(R (R (R Z5530 u23 23) u27 27) u87 87),(R (R (R Z1570 u78 78) u86 86) u93 93),(R (R (R Z1570 u78 78) u86 86) u93 93)⟩,⟨(R u113 Z2616 113),(R Z7055 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3496,(R Z7772 u30 30),Z3496,Z3496⟩⟩,⟨⟨Z724,(R Z5069 u78 78),Z724,Z724⟩,⟨Z1866,(R Z5700 u27 27),Z1866,Z1866⟩,⟨Z2804,(R (R Z7297 u16 16) u92 92),Z2804,Z2804⟩,Z3767⟩,⟨⟨Z994,(R Z5196 u27 27),Z994,Z994⟩,⟨(R u8 Z2069 8),Z6336,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2983,Z7399,Z2983,Z2983⟩,Z4120⟩⟩,⟨⟨⟨Z176,(R Z4504 u27 27),Z176,Z176⟩,⟨Z1321,Z5411,Z1321,Z1321⟩,⟨(R u49 Z2495 49),(R Z6928 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3318,Z7641,Z3318,Z3318⟩⟩,⟨⟨Z499,(R (R Z4969 u23 23) u87 87),Z499,Z499⟩,⟨Z1625,(R (R Z5569 u23 23) u87 87),Z1625,Z1625⟩,⟨Z2662,(R Z7175 u16 16),Z2662,Z2662⟩,⟨Z3564,(R (R Z7814 u64 64) u128 128),Z3564,Z3564⟩⟩,⟨⟨Z809,(R (R Z5097 u78 78) u86 86),Z809,Z809⟩,⟨(R u109 (R u102 Z1918 102) 109),Z5773,(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨Z2843,(R Z7321 u16 16),Z2843,Z2843⟩,Z3828⟩,⟨⟨Z1016,(R (R Z5230 u23 23) u87 87),Z1016,Z1016⟩,⟨(R (R (R u106 (R Z2204 u105 105) 106) u108 108) u110 110),Z6616,(R (R (R u106 (R Z2204 u105 105) 106) u108 108) u110 110),(R (R (R u106 (R Z2204 u105 105) 106) u108 108) u110 110)⟩,⟨(R u107 Z3028 107),Z7429,(R u107 Z3028 107),(R u107 Z3028 107)⟩,(R Z4188 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4204,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1025,(R Z5235 u27 27),Z1025,Z1025⟩,⟨(R u43 Z2214 43),Z6716,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u107 Z3041 107),(R Z7435 u30 30),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z190 u72 72),Z4562,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1333 u30 30),(R (R (R (R Z5419 u23 23) u27 27) u86 86) u87 87),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u113 Z2508 113),Z6935,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3328,(R Z7648 u92 92),Z3328,Z3328⟩⟩,⟨⟨Z512,(R (R Z4977 u23 23) u87 87),Z512,Z512⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z5580 u23 23) u87 87),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨Z2669,(R Z7183 u16 16),Z2669,Z2669⟩,Z3593⟩,⟨⟨(R (R Z825 u72 72) u78 78),(R (R (R (R Z5103 u23 23) u27 27) u78 78) u87 87),(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨(R u102 Z1970 102),Z5785,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2852,(R Z7328 u16 16),Z2852,Z2852⟩,Z3849⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4296,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1094 u87 87) u93 93),Z5270,(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨(R u43 Z2248 43),(R (R Z6769 u16 16) u92 92),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R (R Z3102 u92 92) u108 108),(R Z7459 u30 30),(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩,⟨⟨Z247,Z4708,Z247,Z247⟩,⟨Z1400,(R (R Z5453 u27 27) u86 86),Z1400,Z1400⟩,⟨(R u49 Z2526 49),(R Z6972 u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3413,Z7683,Z3413,Z3413⟩⟩,⟨⟨Z573,Z5017,Z573,Z573⟩,⟨(R (R Z1752 u38 38) u42 42),Z5614,(R (R Z1752 u38 38) u42 42),(R (R Z1752 u38 38) u42 42)⟩,⟨(R u113 Z2713 113),Z7223,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3641⟩,⟨⟨Z907,(R (R Z5136 u27 27) u78 78),Z907,Z907⟩,⟨Z2017,Z5863,Z2017,Z2017⟩,⟨Z2885,(R (R Z7354 u16 16) u92 92),Z2885,Z2885⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4376 u23 23) u27 27) u87 87),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u8 Z1217 8),Z5308,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u109 Z2320 109),Z6824,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R Z3181 u30 30) u64 64),(R (R Z7545 u64 64) u128 128),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u8 Z356 8),(R Z4917 u78 78),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1433,(R (R Z5516 u23 23) u87 87),Z1433,Z1433⟩,⟨(R u113 Z2558 113),(R Z7005 u30 30),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3458,(R (R Z7733 u30 30) u92 92),Z3458,Z3458⟩⟩,⟨⟨(R u45 Z622 45),Z5051,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1833,(R Z5669 u27 27),Z1833,Z1833⟩,⟨(R u102 Z2768 102),(R Z7261 u30 30),(R u102 Z2768 102),(R u102 Z2768 102)⟩,Z3733⟩,⟨⟨Z982,(R Z5177 u78 78),Z982,Z982⟩,⟨Z2048,(R Z6108 u16 16),Z2048,Z2048⟩,⟨Z2957,(R (R (R Z7382 u16 16) u64 64) u128 128),Z2957,Z2957⟩,(R (R Z4068 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4452,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1302 u93 93),Z5348,(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z6916 u64 64) u128 128),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R Z3236 u64 64),(R Z7599 u30 30),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4952 u23 23) u86 86) u87 87),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u29 Z1588 29),(R (R Z5547 u23 23) u87 87),(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨Z2645,(R (R (R Z7067 u16 16) u64 64) u128 128),Z2645,Z2645⟩,⟨Z3506,(R Z7778 u30 30),Z3506,Z3506⟩⟩,⟨⟨Z750,(R Z5075 u78 78),Z750,Z750⟩,⟨Z1876,(R Z5707 u27 27),Z1876,Z1876⟩,⟨Z2821,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2821,Z2821⟩,Z3799⟩,⟨⟨Z999,(R (R Z5210 u27 27) u86 86),Z999,Z999⟩,⟨Z2081,(R (R Z6448 u64 64) u128 128),Z2081,Z2081⟩,⟨(R u106 Z2988 106),Z7412,(R u106 Z2988 106),(R u106 Z2988 106)⟩,(R (R (R Z4136 u23 23) u78 78) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4208 u27 27),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1034,Z5243,Z1034,Z1034⟩,⟨(R u43 Z2222 43),Z6727,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3047,(R (R Z7443 u64 64) u128 128),Z3047,Z3047⟩⟩,⟨⟨(R u1 Z195 1),Z4580,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1341,(R (R (R Z5426 u23 23) u86 86) u87 87),Z1341,Z1341⟩,⟨(R u113 Z2512 113),Z6940,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3357,(R Z7654 u30 30),Z3357,Z3357⟩⟩,⟨⟨(R u43 Z525 43),Z4987,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1665,(R (R Z5584 u23 23) u87 87),Z1665,Z1665⟩,⟨Z2674,Z7189,Z2674,Z2674⟩,Z3614⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5110 u23 23) u78 78) u87 87),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u102 Z1981 102),Z5801,(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨(R Z2864 u64 64),(R (R Z7333 u16 16) u92 92),(R Z2864 u64 64),(R Z2864 u64 64)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4316 u23 23) u86 86) u87 87),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1101,Z5278,Z1101,Z1101⟩,⟨(R u43 Z2252 43),(R Z6777 u16 16),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u45 Z3108 45),Z7484,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R Z272 u38 38),Z4720,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1410 u92 92),(R Z5480 u86 86),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u49 Z2530 49),Z6978,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3420,(R Z7693 u92 92),Z3420,Z3420⟩⟩,⟨⟨(R Z588 u16 16),Z5025,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u106 Z1771 106),Z5624,(R u106 Z1771 106),(R u106 Z1771 106)⟩,⟨(R u113 Z2720 113),Z7234,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3656⟩,⟨⟨(R Z930 u86 86),(R Z5153 u78 78),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z2022,Z5869,Z2022,Z2022⟩,⟨(R Z2891 u128 128),(R (R Z7360 u16 16) u92 92),(R Z2891 u128 128),(R Z2891 u128 128)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4396 u23 23) u87 87),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u8 Z1221 8),Z5312,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u109 Z2327 109),(R Z6849 u30 30),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3189,Z7570,Z3189,Z3189⟩⟩,⟨⟨(R u8 Z363 8),(R Z4922 u86 86),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R (R u29 Z1490 29) u30 30),(R (R Z5520 u23 23) u87 87),(R (R u29 Z1490 29) u30 30),(R (R u29 Z1490 29) u30 30)⟩,⟨Z2600,(R (R Z7015 u64 64) u128 128),Z2600,Z2600⟩,⟨Z3464,(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),Z3464,Z3464⟩⟩,⟨⟨(R u109 Z659 109),Z5056,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1853,(R Z5677 u27 27),Z1853,Z1853⟩,⟨(R u102 Z2777 102),Z7288,(R u102 Z2777 102),(R u102 Z2777 102)⟩,Z3759⟩,⟨⟨Z986,(R Z5188 u78 78),Z986,Z986⟩,⟨(R u8 Z2056 8),(R Z6244 u16 16),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R Z2971 u42 42),(R Z7386 u16 16),(R Z2971 u42 42),(R Z2971 u42 42)⟩,Z4084⟩⟩,⟨⟨⟨Z141,(R Z4474 u27 27),Z141,Z141⟩,⟨Z1307,(R Z5358 u27 27),Z1307,Z1307⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6920 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3252,Z7608,Z3252,Z3252⟩⟩,⟨⟨(R u65 Z449 65),(R Z4959 u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1617,(R (R Z5554 u23 23) u87 87),Z1617,Z1617⟩,⟨Z2650,(R Z7139 u30 30),Z2650,Z2650⟩,⟨Z3525,(R (R (R Z7786 u30 30) u64 64) u128 128),Z3525,Z3525⟩⟩,⟨⟨Z756,(R Z5083 u78 78),Z756,Z756⟩,⟨(R Z1885 u108 108),Z5758,(R Z1885 u108 108),(R Z1885 u108 108)⟩,⟨(R Z2835 u87 87),(R (R Z7310 u16 16) u92 92),(R Z2835 u87 87),(R Z2835 u87 87)⟩,Z3813⟩,⟨⟨Z1003,(R Z5218 u86 86),Z1003,Z1003⟩,⟨(R u102 Z2089 102),Z6488,(R u102 Z2089 102),(R u102 Z2089 102)⟩,⟨Z2994,Z7419,Z2994,Z2994⟩,(R Z4150 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4220,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1040 u92 92),(R Z5248 u27 27),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R u107 Z2235 107),(R (R Z6747 u64 64) u128 128),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z3073 u64 64),(R Z7449 u92 92),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u65 Z225 65),Z4612,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1351,(R (R (R Z5430 u23 23) u86 86) u87 87),Z1351,Z1351⟩,⟨(R u113 Z2516 113),Z6959,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3378,Z7663,Z3378,Z3378⟩⟩,⟨⟨(R u107 Z548 107),(R Z4993 u27 27),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R (R Z1676 u92 92) u128 128),(R Z5593 u27 27),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨Z2679,(R Z7193 u30 30),Z2679,Z2679⟩,Z3618⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5114 u23 23) u78 78) u87 87),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R u102 Z1990 102) u110 110),Z5813,(R (R u102 Z1990 102) u110 110),(R (R u102 Z1990 102) u110 110)⟩,⟨Z2869,(R Z7341 u16 16),Z2869,Z2869⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4352 u86 86),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1108,Z5284,Z1108,Z1108⟩,⟨(R u45 Z2301 45),(R (R Z6792 u64 64) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u109 Z3134 109),(R Z7503 u30 30),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z341,Z4732,Z341,Z341⟩,⟨Z1425,(R Z5500 u86 86),Z1425,Z1425⟩,⟨(R u113 Z2550 113),(R Z6983 u30 30),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3436,(R Z7700 u30 30),Z3436,Z3436⟩⟩,⟨⟨Z596,Z5038,Z596,Z596⟩,⟨(R u43 Z1789 43),Z5644,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2734,Z7240,Z2734,Z2734⟩,Z3670⟩,⟨⟨(R Z934 u86 86),(R Z5161 u78 78),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z2032,Z5972,Z2032,Z2032⟩,⟨(R u113 Z2928 113),(R (R Z7364 u16 16) u30 30),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4412 u23 23) u87 87),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R (R Z1250 u72 72) u86 86) u87 87),(R (R Z5330 u23 23) u87 87),(R (R (R Z1250 u72 72) u86 86) u87 87),(R (R (R Z1250 u72 72) u86 86) u87 87)⟩,⟨(R u45 Z2339 45),(R (R Z6873 u64 64) u128 128),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R (R Z3205 u110 110) u128 128),(R Z7579 u30 30),(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩,⟨⟨(R u8 Z372 8),Z4933,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R (R (R Z1566 u78 78) u86 86) u93 93),(R (R (R Z5527 u23 23) u27 27) u87 87),(R (R (R Z1566 u78 78) u86 86) u93 93),(R (R (R Z1566 u78 78) u86 86) u93 93)⟩,⟨(R u113 Z2605 113),(R Z7037 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3489,(R Z7764 u92 92),Z3489,Z3489⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R Z5061 u27 27) u78 78),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1861,(R Z5691 u27 27),Z1861,Z1861⟩,⟨Z2790,(R Z7294 u16 16),Z2790,Z2790⟩,Z3763⟩,⟨⟨Z991,(R Z5192 u78 78),Z991,Z991⟩,⟨Z2066,Z6304,Z2066,Z2066⟩,⟨Z2976,(R (R (R Z7391 u16 16) u64 64) u128 128),Z2976,Z2976⟩,Z4108⟩⟩,⟨⟨⟨Z161,(R Z4486 u27 27),Z161,Z161⟩,⟨Z1315,Z5387,Z1315,Z1315⟩,⟨(R (R Z2483 u108 108) u110 110),(R Z6924 u16 16),(R (R Z2483 u108 108) u110 110),(R (R Z2483 u108 108) u110 110)⟩,⟨(R Z3262 u128 128),(R (R Z7632 u64 64) u128 128),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4965 u86 86),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R (R Z1622 u87 87) u93 93),(R (R Z5558 u23 23) u87 87),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨Z2654,(R (R Z7171 u64 64) u128 128),Z2654,Z2654⟩,⟨Z3553,(R (R (R Z7795 u30 30) u64 64) u128 128),Z3553,Z3553⟩⟩,⟨⟨Z774,(R (R (R (R Z5088 u23 23) u78 78) u86 86) u87 87),Z774,Z774⟩,⟨Z1890,Z5770,Z1890,Z1890⟩,⟨(R Z2839 u87 87),(R Z7318 u16 16),(R Z2839 u87 87),(R Z2839 u87 87)⟩,Z3823⟩,⟨⟨Z1007,(R (R (R Z5223 u23 23) u27 27) u87 87),Z1007,Z1007⟩,⟨(R u106 Z2201 106),(R Z6556 u92 92),(R u106 Z2201 106),(R u106 Z2201 106)⟩,⟨(R u43 Z3007 43),(R Z7424 u92 92),(R u43 Z3007 43),(R u43 Z3007 43)⟩,(R Z4176 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4248,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z1089 u86 86) u87 87) u93 93),(R Z5255 u27 27),(R (R (R Z1089 u86 86) u87 87) u93 93),(R (R (R Z1089 u86 86) u87 87) u93 93)⟩,⟨(R u107 Z2239 107),(R Z6765 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z3077 u64 64),(R Z7454 u30 30),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u65 Z232 65),Z4694,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1355 u92 92),(R (R Z5445 u27 27) u86 86),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u113 Z2521 113),Z6967,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3395,Z7673,Z3395,Z3395⟩⟩,⟨⟨(R u107 Z557 107),(R Z5000 u27 27),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5608,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2688 49),(R (R Z7201 u64 64) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3633⟩,⟨⟨Z883,(R (R Z5129 u27 27) u78 78),Z883,Z883⟩,⟨(R (R u102 Z1995 102) u110 110),Z5849,(R (R u102 Z1995 102) u110 110),(R (R u102 Z1995 102) u110 110)⟩,⟨Z2876,(R Z7348 u16 16),Z2876,Z2876⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4372 u23 23) u87 87),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1212,Z5297,Z1212,Z1212⟩,⟨(R u45 Z2310 45),Z6818,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u109 Z3145 109),(R Z7526 u92 92),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R Z4909 u27 27) u78 78),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1429,(R (R (R Z5509 u23 23) u27 27) u87 87),Z1429,Z1429⟩,⟨(R u113 Z2554 113),(R Z6997 u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3452,(R (R Z7726 u64 64) u128 128),Z3452,Z3452⟩⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z5047,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R u107 Z1818 107),Z5652,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R Z2755 u38 38),(R Z7253 u92 92),(R Z2755 u38 38),(R Z2755 u38 38)⟩,Z3684⟩,⟨⟨(R Z959 u23 23),(R Z5173 u78 78),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z2043,(R Z6040 u16 16),Z2043,Z2043⟩,⟨(R Z2942 u105 105),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R Z2942 u105 105),(R Z2942 u105 105)⟩,Z4056⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4424 u27 27),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1278 u27 27),(R (R Z5339 u23 23) u87 87),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6902,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3211,(R Z7593 u92 92),Z3211,Z3211⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z4939,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1572,(R (R (R Z5531 u23 23) u27 27) u87 87),Z1572,Z1572⟩,⟨(R u113 Z2617 113),(R Z7056 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3498,(R Z7774 u30 30),Z3498,Z3498⟩⟩,⟨⟨(R Z746 u16 16),(R Z5070 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1867,(R Z5701 u27 27),Z1867,Z1867⟩,⟨(R Z2810 u23 23),(R (R Z7298 u16 16) u30 30),(R Z2810 u23 23),(R Z2810 u23 23)⟩,Z3769⟩,⟨⟨Z995,Z5205,Z995,Z995⟩,⟨(R u102 Z2076 102),(R (R Z6348 u64 64) u128 128),(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨(R u106 Z2984 106),(R Z7401 u92 92),(R u106 Z2984 106),(R u106 Z2984 106)⟩,(R Z4124 u78 78)⟩⟩,⟨⟨⟨Z181,(R Z4508 u27 27),Z181,Z181⟩,⟨Z1322,Z5413,Z1322,Z1322⟩,⟨(R u49 Z2496 49),(R Z6930 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3319,(R (R Z7642 u64 64) u128 128),Z3319,Z3319⟩⟩,⟨⟨(R u106 Z500 106),(R (R Z4970 u23 23) u87 87),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1630,(R (R Z5570 u23 23) u87 87),Z1630,Z1630⟩,⟨Z2663,(R Z7176 u16 16),Z2663,Z2663⟩,⟨Z3566,(R (R Z7836 u64 64) u128 128),Z3566,Z3566⟩⟩,⟨⟨Z810,(R (R Z5098 u78 78) u86 86),Z810,Z810⟩,⟨(R u109 (R u102 Z1924 102) 109),Z5779,(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨Z2844,(R (R Z7322 u16 16) u92 92),Z2844,Z2844⟩,Z3829⟩,⟨⟨Z1018,(R (R Z5231 u23 23) u87 87),Z1018,Z1018⟩,⟨(R (R u106 (R Z2205 u105 105) 106) u108 108),(R (R Z6628 u64 64) u128 128),(R (R u106 (R Z2205 u105 105) 106) u108 108),(R (R u106 (R Z2205 u105 105) 106) u108 108)⟩,⟨(R u107 Z3031 107),Z7430,(R u107 Z3031 107),(R u107 Z3031 107)⟩,(R Z4196 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4205 u27 27),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1027,Z5237,Z1027,Z1027⟩,⟨(R u43 Z2216 43),Z6719,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u107 Z3042 107),Z7436,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z192 u72 72),Z4573,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1338,(R (R (R Z5421 u23 23) u86 86) u87 87),Z1338,Z1338⟩,⟨(R u113 Z2509 113),(R Z6936 u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3339,(R Z7650 u92 92),Z3339,Z3339⟩⟩,⟨⟨(R u43 Z516 43),(R (R Z4978 u23 23) u87 87),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1653,(R (R Z5581 u23 23) u87 87),Z1653,Z1653⟩,⟨Z2671,(R Z7184 u16 16),Z2671,Z2671⟩,Z3595⟩,⟨⟨(R Z826 u78 78),(R (R (R Z5105 u23 23) u78 78) u87 87),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u102 Z1973 102),Z5786,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z2853,(R Z7330 u16 16),Z2853,Z2853⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4312,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1096,Z5273,Z1096,Z1096⟩,⟨(R u43 Z2249 43),(R (R Z6770 u16 16) u30 30),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R (R (R Z3103 u92 92) u108 108) u128 128),(R (R (R Z7460 u30 30) u64 64) u128 128),(R (R (R Z3103 u92 92) u108 108) u128 128),(R (R (R Z3103 u92 92) u108 108) u128 128)⟩⟩,⟨⟨(R u8 Z249 8),Z4710,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨(R Z1407 u92 92),(R Z5476 u86 86),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u49 Z2527 49),(R Z6973 u30 30),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3415,(R (R Z7684 u64 64) u128 128),Z3415,Z3415⟩⟩,⟨⟨Z579,Z5018,Z579,Z579⟩,⟨(R Z1755 u42 42),Z5620,(R Z1755 u42 42),(R Z1755 u42 42)⟩,⟨(R u113 Z2714 113),Z7225,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3652⟩,⟨⟨Z908,(R (R Z5137 u27 27) u78 78),Z908,Z908⟩,⟨Z2018,Z5864,Z2018,Z2018⟩,⟨(R Z2887 u128 128),(R (R Z7356 u16 16) u92 92),(R Z2887 u128 128),(R Z2887 u128 128)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4382 u23 23) u87 87),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u8 Z1218 8),Z5309,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u109 Z2321 109),(R (R Z6828 u64 64) u128 128),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R Z3182 u30 30) u64 64),Z7567,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u8 Z357 8),(R Z4918 u78 78),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R Z1437 u27 27),(R (R Z5517 u23 23) u87 87),(R Z1437 u27 27),(R Z1437 u27 27)⟩,⟨(R u49 Z2576 49),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3460,(R (R Z7736 u30 30) u92 92),Z3460,Z3460⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5052,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1837,(R Z5670 u27 27),Z1837,Z1837⟩,⟨Z2771,(R Z7263 u30 30),Z2771,Z2771⟩,Z3735⟩,⟨⟨(R Z983 u87 87),(R Z5183 u78 78),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z2049,Z6148,Z2049,Z2049⟩,⟨Z2959,(R Z7383 u16 16),Z2959,Z2959⟩,Z4072⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4454,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1304,Z5349,Z1304,Z1304⟩,⟨Z2435,(R Z6917 u16 16),Z2435,Z2435⟩,⟨Z3237,(R Z7600 u30 30),Z3237,Z3237⟩⟩,⟨⟨(R u65 Z440 65),(R Z4953 u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1604,(R (R Z5548 u23 23) u87 87),Z1604,Z1604⟩,⟨Z2646,(R Z7098 u30 30),Z2646,Z2646⟩,⟨Z3517,(R (R (R Z7781 u30 30) u64 64) u128 128),Z3517,Z3517⟩⟩,⟨⟨Z752,(R (R Z5076 u27 27) u78 78),Z752,Z752⟩,⟨Z1879,Z5754,Z1879,Z1879⟩,⟨Z2827,(R Z7307 u16 16),Z2827,Z2827⟩,Z3800⟩,⟨⟨Z1000,(R Z5213 u86 86),Z1000,Z1000⟩,⟨Z2083,Z6452,Z2083,Z2083⟩,⟨(R u106 Z2989 106),(R Z7413 u92 92),(R u106 Z2989 106),(R u106 Z2989 106)⟩,(R Z4140 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4214,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1036 u92 92),Z5244,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u43 Z2223 43),(R (R Z6730 u64 64) u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3052,(R (R Z7444 u30 30) u92 92),Z3052,Z3052⟩⟩,⟨⟨(R u1 Z200 1),Z4582,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1342,(R (R (R Z5427 u23 23) u86 86) u87 87),Z1342,Z1342⟩,⟨(R u113 Z2513 113),Z6942,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3359,(R Z7655 u30 30),Z3359,Z3359⟩⟩,⟨⟨(R u107 Z542 107),Z4988,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1672 u92 92),(R (R Z5585 u23 23) u87 87),(R Z1672 u92 92),(R Z1672 u92 92)⟩,⟨Z2675,Z7190,Z2675,Z2675⟩,Z3615⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5111 u23 23) u78 78) u87 87),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u102 Z1982 102),Z5809,(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨(R Z2865 u64 64),(R (R Z7334 u16 16) u30 30),(R Z2865 u64 64),(R Z2865 u64 64)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4322 u27 27) u86 86),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1102,Z5281,Z1102,Z1102⟩,⟨(R u45 Z2298 45),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u45 Z3113 45),(R (R Z7485 u64 64) u128 128),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),Z4724,(R (R (R Z294 u72 72) u78 78) u86 86),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,⟨(R Z1411 u92 92),(R Z5491 u86 86),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u49 Z2531 49),Z6980,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3432,(R Z7695 u92 92),Z3432,Z3432⟩⟩,⟨⟨(R Z590 u16 16),Z5026,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u106 (R u102 Z1774 102) 106),Z5634,(R u106 (R u102 Z1774 102) 106),(R u106 (R u102 Z1774 102) 106)⟩,⟨(R u113 Z2725 113),Z7236,(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3658⟩,⟨⟨(R Z931 u86 86),(R Z5154 u78 78),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z2025,Z5870,Z2025,Z2025⟩,⟨(R Z2892 u128 128),(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),(R Z2892 u128 128),(R Z2892 u128 128)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4402 u23 23) u87 87),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1223 u23 23),(R (R (R Z5313 u23 23) u86 86) u87 87),(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R (R u109 (R Z2328 u105 105) 109) u110 110),(R Z6850 u30 30),(R (R u109 (R Z2328 u105 105) 109) u110 110),(R (R u109 (R Z2328 u105 105) 109) u110 110)⟩,⟨Z3191,Z7574,Z3191,Z3191⟩⟩,⟨⟨(R u8 Z365 8),(R (R Z4923 u23 23) u87 87),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R (R u29 Z1491 29) u30 30),(R (R (R Z5522 u23 23) u27 27) u87 87),(R (R u29 Z1491 29) u30 30),(R (R u29 Z1491 29) u30 30)⟩,⟨(R u113 Z2602 113),Z7023,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3465,(R Z7744 u92 92),Z3465,Z3465⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R Z5057 u78 78),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1856,(R Z5678 u27 27),Z1856,Z1856⟩,⟨(R Z2782 u86 86),(R (R Z7289 u64 64) u128 128),(R Z2782 u86 86),(R Z2782 u86 86)⟩,Z3760⟩,⟨⟨(R Z988 u87 87),(R Z5189 u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z2057,(R Z6248 u16 16),Z2057,Z2057⟩,⟨(R Z2972 u42 42),(R (R (R Z7387 u16 16) u64 64) u128 128),(R Z2972 u42 42),(R Z2972 u42 42)⟩,Z4088⟩⟩,⟨⟨⟨(R u8 Z158 8),(R Z4476 u27 27),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1309,(R Z5362 u27 27),Z1309,Z1309⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6921 u16 16),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3258 u128 128),(R (R Z7611 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z459,(R Z4961 u86 86),Z459,Z459⟩,⟨(R (R Z1619 u87 87) u93 93),(R (R Z5555 u23 23) u87 87),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨Z2651,(R Z7141 u30 30),Z2651,Z2651⟩,⟨Z3545,(R Z7789 u30 30),Z3545,Z3545⟩⟩,⟨⟨Z758,(R Z5085 u78 78),Z758,Z758⟩,⟨(R Z1887 u108 108),Z5759,(R Z1887 u108 108),(R Z1887 u108 108)⟩,⟨(R Z2836 u87 87),(R (R Z7311 u16 16) u30 30),(R Z2836 u87 87),(R Z2836 u87 87)⟩,Z3816⟩,⟨⟨Z1004,(R Z5219 u86 86),Z1004,Z1004⟩,⟨Z2092,(R (R Z6492 u64 64) u128 128),Z2092,Z2092⟩,⟨Z2999,Z7421,Z2999,Z2999⟩,(R Z4152 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4234,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1041 u92 92),(R Z5249 u27 27),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u107 Z2236 107),(R Z6748 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z3074 u64 64),(R Z7451 u92 92),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u65 Z226 65),Z4616,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1352,(R Z5438 u86 86),Z1352,Z1352⟩,⟨(R u113 Z2517 113),(R Z6961 u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3392,(R (R Z7666 u64 64) u128 128),Z3392,Z3392⟩⟩,⟨⟨(R u107 Z551 107),(R Z4997 u27 27),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R Z1677 u92 92) u128 128),(R Z5595 u27 27),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨Z2680,Z7194,Z2680,Z2680⟩,Z3619⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5124 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R u102 Z1991 102) u110 110),Z5814,(R (R u102 Z1991 102) u110 110),(R (R u102 Z1991 102) u110 110)⟩,⟨Z2870,(R (R (R Z7342 u16 16) u64 64) u128 128),Z2870,Z2870⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4357 u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1111,Z5294,Z1111,Z1111⟩,⟨(R u45 Z2306 45),(R (R Z6805 u64 64) u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 Z3137 109),Z7507,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z344,(R Z4904 u78 78),Z344,Z344⟩,⟨Z1426,(R Z5503 u86 86),Z1426,Z1426⟩,⟨(R u113 Z2551 113),Z6990,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3437,(R Z7701 u30 30),Z3437,Z3437⟩⟩,⟨⟨Z602,Z5039,Z602,Z602⟩,⟨(R u43 Z1792 43),Z5645,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨Z2736,Z7246,Z2736,Z2736⟩,Z3680⟩,⟨⟨Z936,(R Z5162 u78 78),Z936,Z936⟩,⟨Z2034,Z5984,Z2034,Z2034⟩,⟨(R u113 Z2930 113),(R (R Z7365 u16 16) u30 30),(R u113 Z2930 113),(R u113 Z2930 113)⟩,(R Z4049 u78 78)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4414 u23 23) u87 87),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R (R Z1251 u72 72) u86 86) u87 87),(R (R Z5331 u23 23) u87 87),(R (R (R Z1251 u72 72) u86 86) u87 87),(R (R (R Z1251 u72 72) u86 86) u87 87)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z6877 u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R (R Z3207 u110 110) u128 128),Z7584,(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4935,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R (R Z1568 u78 78) u93 93),(R (R (R Z5528 u23 23) u27 27) u87 87),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u113 Z2613 113),(R Z7053 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3491,(R (R (R Z7765 u64 64) u92 92) u128 128),Z3491,Z3491⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z5063 u78 78),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1862,(R Z5698 u27 27),Z1862,Z1862⟩,⟨Z2792,(R Z7295 u16 16),Z2792,Z2792⟩,Z3764⟩,⟨⟨Z992,(R (R Z5194 u23 23) u87 87),Z992,Z992⟩,⟨(R u8 Z2067 8),(R Z6312 u92 92),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R u106 Z2978 106),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u106 Z2978 106),(R u106 Z2978 106)⟩,Z4112⟩⟩,⟨⟨⟨Z165,(R Z4494 u27 27),Z165,Z165⟩,⟨Z1316,Z5389,Z1316,Z1316⟩,⟨(R (R (R Z2484 u108 108) u110 110) u128 128),(R Z6925 u16 16),(R (R (R Z2484 u108 108) u110 110) u128 128),(R (R (R Z2484 u108 108) u110 110) u128 128)⟩,⟨Z3263,(R Z7633 u92 92),Z3263,Z3263⟩⟩,⟨⟨(R u106 Z489 106),(R (R Z4966 u23 23) u87 87),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R Z1623 u87 87),(R (R Z5567 u23 23) u87 87),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨Z2659,(R Z7173 u16 16),Z2659,Z2659⟩,⟨Z3557,(R (R (R Z7796 u30 30) u64 64) u128 128),Z3557,Z3557⟩⟩,⟨⟨Z775,(R (R Z5089 u78 78) u86 86),Z775,Z775⟩,⟨(R u45 Z1905 45),Z5771,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2840,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2840,Z2840⟩,Z3825⟩,⟨⟨Z1008,(R (R Z5225 u23 23) u87 87),Z1008,Z1008⟩,⟨(R (R (R u106 (R Z2202 u105 105) 106) u108 108) u110 110),(R (R (R Z6568 u64 64) u92 92) u128 128),(R (R (R u106 (R Z2202 u105 105) 106) u108 108) u110 110),(R (R (R u106 (R Z2202 u105 105) 106) u108 108) u110 110)⟩,⟨(R u43 Z3011 43),(R Z7425 u30 30),(R u43 Z3011 43),(R u43 Z3011 43)⟩,(R Z4180 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4252,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R Z1090 u86 86) u87 87) u93 93),(R Z5256 u27 27),(R (R (R Z1090 u86 86) u87 87) u93 93),(R (R (R Z1090 u86 86) u87 87) u93 93)⟩,⟨(R u107 Z2240 107),(R Z6766 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z3078 u64 64),(R Z7455 u30 30),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u65 Z233 65),Z4696,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1356 u92 92),(R (R Z5449 u27 27) u86 86),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2522,Z6969,Z2522,Z2522⟩,⟨Z3397,(R (R Z7677 u64 64) u128 128),Z3397,Z3397⟩⟩,⟨⟨(R u107 Z558 107),(R Z5001 u27 27),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5610,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2694 49),Z7215,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3635⟩,⟨⟨Z894,(R (R Z5131 u27 27) u78 78),Z894,Z894⟩,⟨Z1996,Z5850,Z1996,Z1996⟩,⟨Z2878,(R Z7349 u16 16),Z2878,Z2878⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4373 u23 23) u27 27) u87 87),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u8 Z1213 8),Z5303,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u45 Z2311 45),(R Z6820 u30 30),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3153 u93 93),(R (R (R Z7530 u64 64) u92 92) u128 128),(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),(R Z4911 u78 78),(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨Z1430,(R (R Z5511 u23 23) u87 87),Z1430,Z1430⟩,⟨(R u113 Z2555 113),(R (R (R Z7000 u64 64) u92 92) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3454,Z7728,Z3454,Z3454⟩⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z5048,(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,⟨(R u107 Z1819 107),(R Z5663 u27 27),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R Z2757 u38 38),(R Z7255 u92 92),(R Z2757 u38 38),(R Z2757 u38 38)⟩,Z3688⟩,⟨⟨(R Z960 u27 27),(R Z5174 u78 78),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z2044,Z6044,Z2044,Z2044⟩,⟨Z2946,(R Z7373 u16 16),Z2946,Z2946⟩,Z4060⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4430,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1283,(R Z5340 u27 27),Z1283,Z1283⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6905,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3232 u64 64),(R Z7595 u92 92),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z406,Z4943,Z406,Z406⟩,⟨(R u29 Z1575 29),(R (R Z5542 u23 23) u87 87),(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨Z2628,(R (R Z7058 u16 16) u92 92),Z2628,Z2628⟩,⟨Z3500,(R (R (R Z7775 u30 30) u64 64) u128 128),Z3500,Z3500⟩⟩,⟨⟨(R Z747 u16 16),(R Z5071 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1869,(R Z5702 u27 27),Z1869,Z1869⟩,⟨Z2815,(R Z7302 u16 16),Z2815,Z2815⟩,Z3784⟩,⟨⟨Z996,Z5207,Z996,Z996⟩,⟨(R u102 Z2077 102),(R Z6412 u92 92),(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨Z2985,Z7406,Z2985,Z2985⟩,(R (R (R Z4133 u23 23) u78 78) u87 87)⟩⟩,⟨⟨⟨Z187,(R Z4510 u27 27),Z187,Z187⟩,⟨Z1323,Z5414,Z1323,Z1323⟩,⟨(R u49 Z2505 49),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3322,(R (R Z7643 u30 30) u92 92),Z3322,Z3322⟩⟩,⟨⟨(R u106 Z501 106),(R (R Z4974 u23 23) u87 87),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R Z5577 u23 23) u87 87),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨Z2665,(R (R Z7178 u16 16) u92 92),Z2665,Z2665⟩,⟨Z3581,(R (R Z7841 u64 64) u128 128),Z3581,Z3581⟩⟩,⟨⟨Z813,(R (R Z5099 u78 78) u86 86),Z813,Z813⟩,⟨(R u109 (R u102 Z1925 102) 109),Z5782,(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨Z2846,(R (R Z7323 u16 16) u30 30),Z2846,Z2846⟩,Z3830⟩,⟨⟨Z1019,(R (R Z5232 u23 23) u87 87),Z1019,Z1019⟩,⟨(R (R u106 (R Z2206 u105 105) 106) u110 110),Z6664,(R (R u106 (R Z2206 u105 105) 106) u110 110),(R (R u106 (R Z2206 u105 105) 106) u110 110)⟩,⟨(R u107 Z3033 107),Z7432,(R u107 Z3033 107),(R u107 Z3033 107)⟩,(R (R Z4198 u23 23) u87 87)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29717 ok29717)
