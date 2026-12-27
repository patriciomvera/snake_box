import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s39312 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326217) (lf 882809985133166640) (lf 57349)) (node (lf 303139) (lf 139649520484419) (lf 303139) (lf 303139)) (node (lf 8412634141899923931268) (lf 9297969747952281223198) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1585320401457348696) (lf 950360686377500692) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 9740205152083120300038) (lf 3375425) (lf 129757942218856) (lf 9740205152083120300038)) (node (lf 1044928033423917192) (lf 1135023667417153620) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8634004080183119200394) (lf 918826689403387944) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 860261) (lf 15839420524) (lf 860261) (lf 860261))) (node (node (lf 9961593089371192508422) (lf 3506545) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 31339638579221) (lf 9297996761853464100880) (lf 31339638579221) (lf 31339638579221)) (node (lf 5436465225) (lf 864790090944610356) (lf 5436465225) (lf 5436465225)) (node (lf 7449944113) (lf 17180983304) (lf 7449944113) (lf 7449944113))) (node (node (lf 954862087049461892) (lf 102265520603164) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 855786745484361882) (lf 864793387331960860) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 2023623) (lf 927851480844189768) (lf 2023623) (lf 2023623)) (node (lf 16980599027) (lf 91270471270436) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 1335443) (lf 3391773) (lf 9002839868166017318962) (lf 1335443)) (node (lf 125905692598437) (lf 918841538850160698) (lf 125905692598437) (lf 125905692598437)) (node (lf 15503777927) (lf 9371810767442782191646) (lf 15503777927) (lf 15503777927)) (node (lf 1925351) (lf 1044951123033391140) (lf 1925351) (lf 1925351))) (node (node (lf 13490266249) (lf 3457353) (lf 8781695128555888640080) (lf 13490266249)) (node (lf 15772115115) (lf 918813493921284112) (lf 15772115115) (lf 15772115115)) (node (lf 130306155323595) (lf 927840490828185652) (lf 130306155323595) (lf 130306155323595)) (node (lf 7315742795) (lf 1062965524495695952) (lf 7315742795) (lf 7315742795))) (node (node (lf 9346855575561) (lf 3441021) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702591025317) (lf 9371864802941729341456) (lf 134702591025317) (lf 134702591025317)) (node (lf 114912858284177) (lf 7379562422871689527354) (lf 114912858284177) (lf 114912858284177)) (node (lf 16577880243) (lf 7231952416195958210572) (lf 16577880243) (lf 16577880243))) (node (node (lf 12416376969) (lf 756691603313459230) (lf 12416376969) (lf 12416376969)) (node (lf 8523341855) (lf 927851479636181020) (lf 8523341855) (lf 8523341855)) (node (lf 761883) (lf 9371900865823608832078) (lf 761883) (lf 761883)) (node (lf 141304224768237) (lf 129753378816036) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 11074084997) (lf 3326245) (lf 114361557975096) (lf 11074084997)) (node (lf 26940786663461) (lf 918841539252813888) (lf 26940786663461) (lf 26940786663461)) (node (lf 128106595147973) (lf 1134993975838244894) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315693605) (lf 14161362986) (lf 7315693605) (lf 7315693605))) (node (node (lf 11476885643) (lf 3490133) (lf 11476885643) (lf 11476885643)) (node (lf 16040583339) (lf 9371657637358869921808) (lf 16040583339) (lf 16040583339)) (node (lf 8707800064226900869260) (lf 954868685662224448) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315742797) (lf 630578717843881992) (lf 7315742797) (lf 7315742797))) (node (node (lf 9731956877) (lf 734173610343907344) (lf 9731956877) (lf 9731956877)) (node (lf 1396149973103820822) (lf 927828389891653660) (lf 1396149973103820822) (lf 1396149973103820822)) (node (lf 1744981) (lf 927843784262795322) (lf 1744981) (lf 1744981)) (node (lf 139104664576181) (lf 9529851918) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 3959676955) (lf 954852741804097566) (lf 3959676955) (lf 3959676955)) (node (lf 175926223028272) (lf 1144030862041055260) (lf 175926223028272) (lf 175926223028272)) (node (lf 1728715) (lf 1004403881100640264) (lf 1728715) (lf 1728715)) (node (lf 141304358985975) (lf 8560118003799113007142) (lf 141304358985975) (lf 141304358985975)))) (node (node (node (lf 10134560903) (lf 3162419) (lf 114361960628286) (lf 10134560903)) (node (lf 57728186064937) (lf 954873085252239432) (lf 57728186064937) (lf 57728186064937)) (node (lf 7969930299079227113608) (lf 7084387486198430908456) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7047274567) (lf 14161428530) (lf 7047274567) (lf 7047274567))) (node (node (lf 112711552835723) (lf 3514795) (lf 112711552835723) (lf 112711552835723)) (node (lf 1466419) (lf 954857688666898448) (lf 1466419) (lf 1466419)) (node (lf 131405666967751) (lf 1144030865128407124) (lf 131405666967751) (lf 131405666967751)) (node (lf 1957999) (lf 8560036922513145774088) (lf 1957999) (lf 1957999))) (node (node (lf 12013756563) (lf 954870333050617872) (lf 12013756563) (lf 12013756563)) (node (lf 12416622761) (lf 102266124582940) (lf 12416622761) (lf 12416622761)) (node (lf 9003002017000365523092) (lf 918839883542921280) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 206715971502136) (lf 1071938082557001748) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 10551960982613777399830) (lf 1144021519011135528) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 46734412161093) (lf 837764099294576670) (lf 46734412161093) (lf 46734412161093)) (node (lf 6241755165) (lf 1004410478438940684) (lf 6241755165) (lf 6241755165)) (node (lf 141304291885248) (lf 1098976173398310960) (lf 141304291885248) (lf 141304291885248))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293453) (lf 1071961172301299760) (lf 77978150488493595035746308)) (node (lf 1351843) (lf 864790088797028387) (lf 1351843) (lf 1351843)) (node (lf 5302198343) (lf 7527109338470707314718) (lf 5302198343) (lf 5302198343)) (node (lf 876645) (lf 1044957719029415956) (lf 876645) (lf 876645))) (node (node (lf 110510650499207) (lf 3506497) (lf 130857722298476) (lf 110510650499207)) (node (lf 1400875) (lf 139648916504672) (lf 1400875) (lf 1400875)) (node (lf 42336231399437) (lf 9298086847040151207976) (lf 42336231399437) (lf 42336231399437)) (node (lf 7047028777) (lf 16376291444) (lf 7047028777) (lf 7047028777))) (node (node (lf 10671497359) (lf 3408249) (lf 10671497359) (lf 10671497359)) (node (lf 64324987412501) (lf 7600923328666862616592) (lf 64324987412501) (lf 64324987412501)) (node (lf 5436465169) (lf 900818887963639860) (lf 5436465169) (lf 5436465169)) (node (lf 7315529777) (lf 1153051256106614792) (lf 7315529777) (lf 7315529777))) (node (node (lf 253975) (lf 109964249595932) (lf 253975) (lf 253975)) (node (lf 1126002723126591642) (lf 954865381221548060) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1777753) (lf 1135017065582428232) (lf 1777753) (lf 1777753)) (node (lf 17114816747) (lf 828752495148138532) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 872488965) (lf 3522845) (lf 130853829984306) (lf 872488965)) (node (lf 125906229502117) (lf 102265520914490) (lf 125906229502117) (lf 125906229502117)) (node (lf 40136939708425) (lf 9298059819944828796958) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990891) (lf 140752454975524) (lf 1990891) (lf 1990891))) (node (node (lf 2885787659) (lf 3391821) (lf 1153055658985029712) (lf 2885787659)) (node (lf 130303739125901) (lf 1134986279256293392) (lf 130303739125901) (lf 130303739125901)) (node (lf 130305886871693) (lf 1144013272942362676) (lf 130305886871693) (lf 130305886871693)) (node (lf 7181262891) (lf 1062977069569114216) (lf 7181262891) (lf 7181262891))) (node (node (lf 44531361898505) (lf 3359103) (lf 44531361898505) (lf 44531361898505)) (node (lf 1098979476296319124) (lf 9298113855443775946768) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 114912791199888) (lf 864793389479493690) (lf 114912791199888) (lf 114912791199888)) (node (lf 8389566579) (lf 127552744914956) (lf 8389566579) (lf 8389566579))) (node (node (lf 12416360585) (lf 94568603738142) (lf 12416360585) (lf 12416360585)) (node (lf 17114341567) (lf 1144024264971190300) (lf 17114341567) (lf 17114341567)) (node (lf 1007691) (lf 9372081013107238862932) (lf 1007691) (lf 1007691)) (node (lf 141304224653533) (lf 8707800041680603316260) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 13221601413) (lf 3309863) (lf 17181376568) (lf 13221601413)) (node (lf 31339370061863) (lf 954868685058244672) (lf 31339370061863) (lf 31339370061863)) (node (lf 128106595147913) (lf 864785697729937448) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906709733) (lf 140752455024682) (lf 15906709733) (lf 15906709733))) (node (node (lf 15944059559947) (lf 3473751) (lf 15944059559947) (lf 15944059559947)) (node (lf 16040386703) (lf 7084306408210998558736) (lf 16040386703) (lf 16040386703)) (node (lf 1695823) (lf 927851485944463432) (lf 1695823) (lf 1695823)) (node (lf 139104127639725) (lf 639585917098639368) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 14026940559) (lf 107213927612432) (lf 14026940559) (lf 14026940559)) (node (lf 1515577) (lf 1144001175226662940) (lf 1515577) (lf 1515577)) (node (lf 102762974726248130400632852) (lf 9298113878533520130106) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104664330421) (lf 101164599672846) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12550660251) (lf 1134996726899245086) (lf 12550660251) (lf 12550660251)) (node (lf 141300197744825) (lf 774711505487986718) (lf 141300197744825) (lf 141300197744825)) (node (lf 1663131) (lf 1004417075240370184) (lf 1663131) (lf 1663131)) (node (lf 141304358953151) (lf 1153025969352065062) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 11208351879) (lf 3391797) (lf 134153170223166) (lf 11208351879)) (node (lf 101716168335525) (lf 927853686511222860) (lf 101716168335525) (lf 101716168335525)) (node (lf 8560262142083443753096) (lf 837761896110571560) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040927463) (lf 950363987328352312) (lf 16040927463) (lf 16040927463))) (node (node (lf 774698310208405636) (lf 3260771) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 92487031319405306755432466) (lf 6862999522521609830416) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 131405532684431) (lf 7084387492795500675124) (lf 131405532684431) (lf 131405532684431)) (node (lf 7449927759) (lf 855758700152225800) (lf 7449927759) (lf 7449927759))) (node (node (lf 46731190509587) (lf 1134986279256612880) (lf 46731190509587) (lf 46731190509587)) (node (lf 34638576115755) (lf 113261241024540) (lf 34638576115755) (lf 34638576115755)) (node (lf 581655) (lf 927847082797678656) (lf 581655) (lf 581655)) (node (lf 2056315) (lf 114359142055956) (lf 2056315) (lf 2056315))) (node (node (lf 10671579287) (lf 105564659515427) (lf 10671579287) (lf 10671579287)) (node (lf 97926681115941660810297348) (lf 927836091842150430) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16980353229) (lf 1099000914021089292) (lf 16980353229) (lf 16980353229)) (node (lf 3162371) (lf 1044936275599491120) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1335429) (lf 3293455) (lf 1044949469739221040) (lf 1335429)) (node (lf 1351717) (lf 927848737702264884) (lf 1351717) (lf 1351717)) (node (lf 5302181895) (lf 9297996769550045495326) (lf 5302181895) (lf 5302181895)) (node (lf 942187) (lf 122606552743972) (lf 942187) (lf 942187))) (node (node (lf 9731907717) (lf 3195205) (lf 17181868148) (lf 9731907717)) (node (lf 10994736881380117200906) (lf 1144052856904466556) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 59928820162573) (lf 9371900844932887904296) (lf 59928820162573) (lf 59928820162573)) (node (lf 128108541542568) (lf 2097247) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 113810124955787) (lf 3506553) (lf 113810124955787) (lf 113810124955787)) (node (lf 64324987297813) (lf 9371810759746200797200) (lf 64324987297813) (lf 64324987297813)) (node (lf 53331750395921) (lf 927840485727911988) (lf 53331750395921) (lf 53331750395921)) (node (lf 1657385142991847472) (lf 7674485122781442850828) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 1237127) (lf 116561319460892) (lf 1237127) (lf 1237127)) (node (lf 35738356244511) (lf 900825483422728220) (lf 35738356244511) (lf 35738356244511)) (node (lf 6510288969) (lf 954875277631717452) (lf 6510288969) (lf 6510288969)) (node (lf 9372081034555501134010) (lf 97867541135396) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 1409392645) (lf 3473695) (lf 8560226096787239862322) (lf 1409392645)) (node (lf 8412526040113556504708) (lf 1135014320964337722) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259970569) (lf 9298077834343338311710) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990819) (lf 14161330214) (lf 1990819) (lf 1990819))) (node (node (lf 5033517067) (lf 3440975) (lf 1153052362329145452) (lf 5033517067)) (node (lf 1062944631225090188) (lf 6641539514444890226704) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 121510062301325) (lf 927843789363068986) (lf 121510062301325) (lf 121510062301325)) (node (lf 15906726059) (lf 140753059340392) (lf 15906726059) (lf 15906726059))) (node (node (lf 44533509398541) (lf 3473791) (lf 44533509398541) (lf 44533509398541)) (node (lf 4228325427) (lf 9372080975723843518480) (lf 4228325427) (lf 4228325427)) (node (lf 696403) (lf 7822320309438543102010) (lf 696403) (lf 696403)) (node (lf 8389566549) (lf 7674728317161321299980) (lf 8389566549) (lf 8389566549))) (node (node (lf 1777801) (lf 837759151492251678) (lf 1777801) (lf 1777801)) (node (lf 140200551866527) (lf 1135019264605519900) (lf 140200551866527) (lf 140200551866527)) (node (lf 1827037) (lf 1004379691844468744) (lf 1827037) (lf 1827037)) (node (lf 1153060609606910172) (lf 828753594659766310) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 7231862348606289805445) (lf 3244331) (lf 8707746009480191049784) (lf 7231862348606289805445)) (node (lf 57727112241161) (lf 105559559266368) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107668906181) (lf 1135001675372658728) (lf 128107668906181) (lf 128107668906181)) (node (lf 16443613413) (lf 116011227922480) (lf 16443613413) (lf 16443613413))) (node (node (lf 9887580933094851559428) (lf 3490139) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 130853293572238) (lf 756683908678221840) (lf 130853293572238) (lf 130853293572238)) (node (lf 61028197523471) (lf 112161729544268) (lf 61028197523471) (lf 61028197523471)) (node (lf 130307497500845) (lf 6125057697579801018376) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 14026940553) (lf 878304191582781456) (lf 14026940553) (lf 14026940553)) (node (lf 532537) (lf 864783491727163420) (lf 532537) (lf 532537)) (node (lf 134705007206597) (lf 9372080998813587701818) (lf 134705007206597) (lf 134705007206597)) (node (lf 1135041812513849524) (lf 129751902421006) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 51129237020685) (lf 864783498371137576) (lf 51129237020685) (lf 51129237020685)) (node (lf 1597507) (lf 7379454321087469649950) (lf 1597507) (lf 1597507)) (node (lf 6510321749) (lf 1071979315988381704) (lf 6510321749) (lf 6510321749)) (node (lf 140204310388927) (lf 129753781469226) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 7305658333200028598407) (lf 3424567) (lf 129755526299716) (lf 7305658333200028598407)) (node (lf 128105521160359) (lf 1135019269370642508) (lf 128105521160359) (lf 128105521160359)) (node (lf 5167996939) (lf 7527136365566029725736) (lf 5167996939) (lf 5167996939)) (node (lf 16577847527) (lf 14161526846) (lf 16577847527) (lf 16577847527))) (node (node (lf 918828891447050372) (lf 3244397) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 133603213598867) (lf 810727104206766096) (lf 133603213598867) (lf 133603213598867)) (node (lf 8781650092566125265038) (lf 7822257255745224917044) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 17114718439) (lf 101164197019656) (lf 17114718439) (lf 17114718439))) (node (node (lf 10182981059645083369476) (lf 89620801110044) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 67623924949035) (lf 139649520484380) (lf 67623924949035) (lf 67623924949035)) (node (lf 1777863) (lf 9298113881832055013440) (lf 1777863) (lf 1777863)) (node (lf 8389615675) (lf 7674701299961603538964) (lf 8389615675) (lf 8389615675))) (node (node (lf 12819095695) (lf 112163273670732) (lf 12819095695) (lf 12819095695)) (node (lf 112713432342661) (lf 1144008873956327454) (lf 112713432342661) (lf 112713432342661)) (node (lf 778319) (lf 14966439950) (lf 778319) (lf 778319)) (node (lf 3285391) (lf 140749836845104) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1597575) (lf 3424531) (lf 140753326932016) (lf 1597575)) (node (lf 88255274414891845003001860) (lf 1144021519816441908) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15503794375) (lf 7600923336363444011038) (lf 15503794375) (lf 15503794375)) (node (lf 1925349) (lf 14161313828) (lf 1925349) (lf 1925349))) (node (node (lf 110512261111941) (lf 3162439) (lf 1153052359242137662) (lf 110512261111941)) (node (lf 102815948431499) (lf 810727101253779472) (lf 102815948431499) (lf 102815948431499)) (node (lf 100344827885064449117683724) (lf 837768498280611892) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 128108407095464) (lf 1062953972912513086) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 13892706439) (lf 3244411) (lf 13892706439) (lf 13892706439)) (node (lf 99517816152213) (lf 900799096754339856) (lf 99517816152213) (lf 99517816152213)) (node (lf 5436416017) (lf 9371900851529957670964) (lf 5436416017) (lf 5436416017)) (node (lf 16577896691) (lf 9395634188) (lf 16577896691) (lf 16577896691))) (node (node (lf 10134659209) (lf 138551552344092) (lf 10134659209) (lf 10134659209)) (node (lf 69823350956063) (lf 105559559241756) (lf 69823350956063) (lf 69823350956063)) (node (lf 1777877) (lf 1144026463994642508) (lf 1777877) (lf 1777877)) (node (lf 1711436586065756252) (lf 8560118002699601379364) (lf 1711436586065756252) (lf 1711436586065756252)))) (node (node (node (lf 4630683653) (lf 3195173) (lf 1153049059901898802) (lf 4630683653)) (node (lf 15503532199) (lf 1144021520219095098) (lf 15503532199) (lf 15503532199)) (node (lf 99135754527523827993837576) (lf 9371873817837565493278) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7047258181) (lf 1044951123167608870) (lf 7047258181) (lf 7047258181))) (node (node (lf 13624254603) (lf 3375445) (lf 13624254603) (lf 13624254603)) (node (lf 12819194023) (lf 7600770206279531741200) (lf 12819194023) (lf 12819194023)) (node (lf 130305886822541) (lf 1144016571477246010) (lf 130305886822541) (lf 130305886822541)) (node (lf 16846250155) (lf 140753326932051) (lf 16846250155) (lf 16846250155))) (node (node (lf 10035389090457605750796) (lf 139651063988259) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 3825524759) (lf 837756396002066460) (lf 3825524759) (lf 3825524759)) (node (lf 1745107) (lf 7822338323837052616762) (lf 1745107) (lf 1745107)) (node (lf 7852433461) (lf 1153035863212032012) (lf 7852433461) (lf 7852433461))) (node (node (lf 1269787) (lf 900827138461597726) (lf 1269787) (lf 1269787)) (node (lf 35738356228145) (lf 1135020364117164060) (lf 35738356228145) (lf 35738356228145)) (node (lf 1810587) (lf 950350789967396872) (lf 1810587) (lf 1810587)) (node (lf 1720444884832075870) (lf 97867675353126) (lf 1720444884832075870) (lf 1720444884832075870)))) (node (node (node (lf 2617368583) (lf 3178801) (lf 8707908139066776682552) (lf 2617368583)) (node (lf 31338833158153) (lf 1144019869408149568) (lf 31338833158153) (lf 31338833158153)) (node (lf 119311039013001) (lf 7379508369780556333096) (lf 119311039013001) (lf 119311039013001)) (node (lf 16443547813) (lf 127558314950704) (lf 16443547813) (lf 16443547813))) (node (node (lf 9887797112474035109892) (lf 3408225) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 4362477609) (lf 837764098355052560) (lf 4362477609) (lf 4362477609)) (node (lf 100949364644900102929432590) (lf 1135020367338766414) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1067481769849749676) (lf 8560027915313891016712) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10134659219) (lf 900827137522073616) (lf 10134659219) (lf 10134659219)) (node (lf 3825639465) (lf 92365419511836) (lf 3825639465) (lf 3825639465)) (node (lf 9003002018649834406084) (lf 9298059838636526469184) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17114783975) (lf 90169885884436) (lf 17114783975) (lf 17114783975))) (node (node (lf 1279072873654468620) (lf 927848736896958504) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1614019) (lf 756691605259616286) (lf 1614019) (lf 1614019)) (node (lf 6241820749) (lf 1004384090159480844) (lf 6241820749) (lf 6241820749)) (node (lf 9445881518900173848766) (lf 11945787440) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 9740061023700435124228) (lf 3440955) (lf 129756331606096) (lf 9740061023700435124228)) (node (lf 128104447385737) (lf 1135020368882270286) (lf 128104447385737) (lf 128104447385737)) (node (lf 15772262603) (lf 9298023796645367906344) (lf 15772262603) (lf 15772262603)) (node (lf 15503777959) (lf 14161674320) (lf 15503777959) (lf 15503777959))) (node (node (lf 17043571204103) (lf 3375473) (lf 17043571204103) (lf 17043571204103)) (node (lf 8929061900174174208146) (lf 7379535378184181071888) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 53331750412365) (lf 7379562419573154644020) (lf 53331750412365) (lf 53331750412365)) (node (lf 7449976937) (lf 114358336749576) (lf 7449976937) (lf 7449976937))) (node (node (lf 12147925125) (lf 11544059932) (lf 12147925125) (lf 12147925125)) (node (lf 94905178124557991190806554) (lf 954862082686615580) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 2023635) (lf 9372081002112122585152) (lf 2023635) (lf 2023635)) (node (lf 8255332411) (lf 1153049057888632852) (lf 8255332411) (lf 8255332411))) (node (node (lf 1581215) (lf 13087637600) (lf 1581215) (lf 1581215)) (node (lf 125908377247941) (lf 7527082316872943042590) (lf 125908377247941) (lf 125908377247941)) (node (lf 2089183) (lf 1062972117136277518) (lf 2089183) (lf 2089183)) (node (lf 3178761) (lf 15570108464) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 90117) (lf 3178765) (lf 936853181466918960) (lf 90117)) (node (lf 319523) (lf 139651064365182) (lf 319523) (lf 319523)) (node (lf 8412670170696942895236) (lf 9371756724247253647390) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1585320401457348688) (lf 14161182740) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 9740205152083120300036) (lf 3408193) (lf 130857453863016) (lf 9740205152083120300036)) (node (lf 8560118005452542083208) (lf 1144030866671910996) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1679437) (lf 9371864816135868874792) (lf 1679437) (lf 1679437)) (node (lf 860233) (lf 15839518828) (lf 860233) (lf 860233))) (node (node (lf 9961593097067841052678) (lf 3359091) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 64325255864371) (lf 9371783738148436525072) (lf 64325255864371) (lf 64325255864371)) (node (lf 44535523123217) (lf 9298023803242437673012) (lf 44535523123217) (lf 44535523123217)) (node (lf 7449747505) (lf 1153025967338799112) (lf 7449747505) (lf 7449747505))) (node (node (lf 1237015) (lf 107214866432028) (lf 1237015) (lf 1237015)) (node (lf 1126004372998078634) (lf 900822184887795740) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1630359) (lf 954873078608461896) (lf 1630359) (lf 1630359)) (node (lf 16980599019) (lf 7674593222366639472676) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1597587) (lf 3440925) (lf 104465550524466) (lf 1597587)) (node (lf 99517145063557) (lf 927848738104918074) (lf 99517145063557) (lf 99517145063557)) (node (lf 8486430125394151096454) (lf 7527172388865490616350) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1990887) (lf 1044957720103157796) (lf 1990887) (lf 1990887))) (node (node (lf 7379454313395251101828) (lf 3244363) (lf 1153049061915164752) (lf 7379454313395251101828)) (node (lf 8633913990596238000266) (lf 927820693310242832) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 114912724082829) (lf 954862088592457780) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315742763) (lf 1062972121565462608) (lf 7315742763) (lf 7315742763))) (node (node (lf 26939175854093) (lf 3473789) (lf 26939175854093) (lf 26939175854093)) (node (lf 134702322458773) (lf 7822347307946563190800) (lf 134702322458773) (lf 134702322458773)) (node (lf 114912724066449) (lf 7527136375461634375738) (lf 114912724066449) (lf 114912724066449)) (node (lf 16846315699) (lf 7674674273965792755724) (lf 16846315699) (lf 16846315699))) (node (node (lf 1220745) (lf 878294296917508126) (lf 1220745) (lf 1220745)) (node (lf 12953575611) (lf 954873077803057180) (lf 12953575611) (lf 12953575611)) (node (lf 680011) (lf 1144027563506270286) (lf 680011) (lf 680011)) (node (lf 139105067245805) (lf 134151425392676) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 13221568645) (lf 3162407) (lf 127555697705016) (lf 13221568645)) (node (lf 31338833174565) (lf 927847087293972544) (lf 31338833174565) (lf 31338833174565)) (node (lf 110514274869385) (lf 1144001175227203614) (lf 110514274869385) (lf 110514274869385)) (node (lf 7852564549) (lf 14966669354) (lf 7852564549) (lf 7852564549))) (node (node (lf 13624500363) (lf 3359063) (lf 13624500363) (lf 13624500363)) (node (lf 16040419471) (lf 774711504548462608) (lf 16040419471) (lf 16040419471)) (node (lf 8707854109071898132620) (lf 105564659777600) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8389501005) (lf 76974940848136) (lf 8389501005) (lf 8389501005))) (node (node (lf 114908697059469) (lf 711647910458277904) (lf 114908697059469) (lf 114908697059469)) (node (lf 1396146674166186006) (lf 954849988058529820) (lf 1396146674166186006) (lf 1396146674166186006)) (node (lf 64327135043605) (lf 9298086856935755857978) (lf 64327135043605) (lf 64327135043605)) (node (lf 134706483601589) (lf 855761998687109134) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 3959644179) (lf 954870333990141982) (lf 3959644179) (lf 3959644179)) (node (lf 1441187619047669808) (lf 138546787385372) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 2056403) (lf 14161084424) (lf 2056403) (lf 2056403)) (node (lf 141304358985967) (lf 127554489745446) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 11208302727) (lf 3195187) (lf 127556100358206) (lf 11208302727)) (node (lf 57727649128457) (lf 109964249792584) (lf 57727649128457) (lf 57727649128457)) (node (lf 8560226109437932765320) (lf 7527109343968265453608) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7047274535) (lf 1071972721737187378) (lf 7047274535) (lf 7047274535))) (node (node (lf 95117487743109) (lf 3539297) (lf 95117487743109) (lf 95117487743109)) (node (lf 3959857203) (lf 94567664451600) (lf 3959857203) (lf 3959857203)) (node (lf 114912858267791) (lf 138550008840288) (lf 114912858267791) (lf 114912858267791)) (node (lf 8523735147) (lf 1153012773199069192) (lf 8523735147) (lf 8523735147))) (node (node (lf 7748434236364146507923) (lf 89619862126608) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953526441) (lf 105564659515420) (lf 12953526441) (lf 12953526441)) (node (lf 729159) (lf 9298077853035035983936) (lf 729159) (lf 729159)) (node (lf 206715971371064) (lf 140747420860436) (lf 206715971371064) (lf 206715971371064))) (node (node (lf 10551960982613777399822) (lf 98967590559796) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 55531042054213) (lf 864785697058848798) (lf 55531042054213) (lf 55531042054213)) (node (lf 8389369885) (lf 1044951121422778380) (lf 8389369885) (lf 8389369885)) (node (lf 141304291885248) (lf 12348489776) (lf 141304291885248) (lf 141304291885248))))) (node (node (node (node (lf 1106053) (lf 3162383) (lf 140750239547440) (lf 1106053)) (node (lf 1368227) (lf 864790095440904244) (lf 1368227) (lf 1368227)) (node (lf 6912811079) (lf 7600896314765679738910) (lf 6912811079) (lf 6912811079)) (node (lf 942181) (lf 140752454844436) (lf 942181) (lf 942181))) (node (node (lf 11342520455) (lf 3522881) (lf 134156257230956) (lf 11342520455)) (node (lf 1342104577679573002) (lf 139646433230915) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 59928820162629) (lf 9371873823335123632168) (lf 59928820162629) (lf 59928820162629)) (node (lf 128108608430249) (lf 16376389748) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 113810124972175) (lf 3424633) (lf 113810124972175) (lf 113810124972175)) (node (lf 31339638464533) (lf 7822284257551779889168) (lf 31339638464533) (lf 31339638464533)) (node (lf 53331750395977) (lf 918833286473154612) (lf 53331750395977) (lf 53331750395977)) (node (lf 7047094321) (lf 639588116121894924) (lf 7047094321) (lf 7047094321))) (node (node (lf 188423) (lf 112163272884252) (lf 188423) (lf 188423)) (node (lf 9224227823600260169882) (lf 102261024309276) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510288981) (lf 1144024264971386952) (lf 6510288981) (lf 6510288981)) (node (lf 17114816699) (lf 11006246948) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 1409359877) (lf 3359007) (lf 134152364916786) (lf 1409359877)) (node (lf 6641602578041397330052) (lf 102261024383034) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 57729796874309) (lf 9371846796239801221150) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925315) (lf 122606686961702) (lf 1925315) (lf 1925315))) (node (node (lf 2885804043) (lf 3457357) (lf 1153051262549065832) (lf 2885804043)) (node (lf 130303739076749) (lf 1143993478645252112) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510062301381) (lf 864793394579767354) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040960235) (lf 1062977070374420584) (lf 16040960235) (lf 16040960235))) (node (node (lf 44533509398543) (lf 3383707) (lf 44533509398543) (lf 44533509398543)) (node (lf 9002839869819446395028) (lf 9371900831738748370960) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 114912791167120) (lf 9298023806540972556346) (lf 114912791167120) (lf 114912791167120)) (node (lf 7852679253) (lf 129751768203276) (lf 7852679253) (lf 7852679253))) (node (node (lf 14563844233) (lf 107213927727134) (lf 14563844233) (lf 14563844233)) (node (lf 140200686117023) (lf 927853678659469340) (lf 140200686117023) (lf 140200686117023)) (node (lf 614427) (lf 1144052852273938528) (lf 614427) (lf 614427)) (node (lf 9445872513900345131228) (lf 9002947946860493013028) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 11074183301) (lf 3522857) (lf 7674701319752812838968) (lf 11074183301)) (node (lf 26940786663433) (lf 954868679756505152) (lf 26940786663433) (lf 26940786663433)) (node (lf 119311039013061) (lf 918828893258481704) (lf 119311039013061) (lf 119311039013061)) (node (lf 16443580645) (lf 122607894986800) (lf 16443580645) (lf 16443580645))) (node (node (lf 42333143932939) (lf 3359067) (lf 42333143932939) (lf 42333143932939)) (node (lf 16040583311) (lf 7379454313390888255504) (lf 16040583311) (lf 16040583311)) (node (lf 61028331806735) (lf 109962706288712) (lf 61028331806735) (lf 61028331806735)) (node (lf 130307900154029) (lf 78074452492296) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 9731940489) (lf 878300893047848976) (lf 9731940489) (lf 9731940489)) (node (lf 4362543157) (lf 94569274605596) (lf 4362543157) (lf 4362543157)) (node (lf 134704738771141) (lf 9371900854828492554298) (lf 134704738771141) (lf 134704738771141)) (node (lf 134705544077493) (lf 9002839848374808018958) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 12550627475) (lf 1135014319085289502) (lf 12550627475) (lf 12550627475)) (node (lf 17248559295) (lf 6641584558137745408030) (lf 17248559295) (lf 17248559295)) (node (lf 2056347) (lf 1044957718224109576) (lf 2056347) (lf 2056347)) (node (lf 141304358887615) (lf 8560226090190170095654) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 13355835527) (lf 3506485) (lf 17181425726) (lf 13355835527)) (node (lf 92919941079177) (lf 954875282128011340) (lf 92919941079177) (lf 92919941079177)) (node (lf 1663051) (lf 9297996775047603634216) (lf 1663051) (lf 1663051)) (node (lf 16577798375) (lf 1004407182856798264) (lf 16577798375) (lf 16577798375))) (node (node (lf 918813498284261508) (lf 3309923) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 102816485367955) (lf 7084360451406527102992) (lf 102816485367955) (lf 102816485367955)) (node (lf 8781650092566125297862) (lf 7379535397975390371892) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8523735119) (lf 1044909887320358920) (lf 8523735119) (lf 8523735119))) (node (node (lf 46731190509573) (lf 1135014318145765392) (lf 46731190509573) (lf 46731190509573)) (node (lf 34638576050203) (lf 116559775957020) (lf 34638576050203) (lf 34638576050203)) (node (lf 12617996333166321254422) (lf 9298086860234290741312) (lf 12617996333166321254422) (lf 12617996333166321254422)) (node (lf 8523849851) (lf 129752305074196) (lf 8523849851) (lf 8523849851))) (node (node (lf 10671579279) (lf 105564660326464) (lf 10671579279) (lf 10671579279)) (node (lf 97926681115943859833552900) (lf 954857689606422558) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 138553297895628) (lf 950349690858405902) (lf 138553297895628) (lf 138553297895628)) (node (lf 3195139) (lf 1062950674377408560) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1597573) (lf 3375377) (lf 140751447654448) (lf 1597573)) (node (lf 10773132748219717271556) (lf 98966986031156) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 6912794631) (lf 9371783745845017919518) (lf 6912794631) (lf 6912794631)) (node (lf 942147) (lf 950357388916310052) (lf 942147) (lf 942147))) (node (node (lf 110510650499205) (lf 3227973) (lf 8707800055974254477374) (lf 110510650499205)) (node (lf 12550774955) (lf 711647907975233552) (lf 12550774955) (lf 12550774955)) (node (lf 59928551661581) (lf 1134999473396383784) (lf 59928551661581) (lf 59928551661581)) (node (lf 1049465172316979368) (lf 2097375) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 13892706443) (lf 3539321) (lf 13892706443) (lf 13892706443)) (node (lf 11363716797751741530132) (lf 7527172381168909221904) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 5436448785) (lf 9298086853637220974644) (lf 5436448785) (lf 5436448785)) (node (lf 1657384043480219696) (lf 1152999579327774732) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 10671546515) (lf 10939531292) (lf 10671546515) (lf 10671546515)) (node (lf 69823350956091) (lf 918839882200645660) (lf 69823350956091) (lf 69823350956091)) (node (lf 794713) (lf 9298113888429124780108) (lf 794713) (lf 794713)) (node (lf 2072701) (lf 7674647265562168016932) (lf 2072701) (lf 2072701)))) (node (node (node (lf 2483134469) (lf 3490079) (lf 1153035865762168882) (lf 2483134469)) (node (lf 1368103) (lf 1144016568389681187) (lf 1368103) (lf 1368103)) (node (lf 57729796874249) (lf 9371864810638310735902) (lf 57729796874249) (lf 57729796874249)) (node (lf 1597603) (lf 14966636582) (lf 1597603) (lf 1597603))) (node (node (lf 9597722763) (lf 3457359) (lf 1153055660864077932) (lf 9597722763)) (node (lf 129753983303820) (lf 6862900443329807499280) (lf 129753983303820) (lf 129753983303820)) (node (lf 130306155323533) (lf 954865387127341114) (lf 130306155323533) (lf 130306155323533)) (node (lf 16846282987) (lf 140753059438696) (lf 16846282987) (lf 16846282987))) (node (node (lf 44533509398537) (lf 3506559) (lf 44533509398537) (lf 44533509398537)) (node (lf 3825623079) (lf 756691601501437980) (lf 3825623079) (lf 3825623079)) (node (lf 680003) (lf 900822186498523194) (lf 680003) (lf 680003)) (node (lf 8389566517) (lf 8560172032700990390284) (lf 8389566517) (lf 8389566517))) (node (node (lf 1777849) (lf 878304192522305566) (lf 1777849) (lf 1777849)) (node (lf 17114325151) (lf 1144026463994478620) (lf 17114325151) (lf 17114325151)) (node (lf 1810643) (lf 950340894362599432) (lf 1810643) (lf 1810643)) (node (lf 1139548161054703836) (lf 11140464678) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1105927) (lf 3260715) (lf 8560226100085774745656) (lf 1105927)) (node (lf 31339370061861) (lf 107215269396544) (lf 31339370061861) (lf 31339370061861)) (node (lf 119310502109321) (lf 1144008874627416104) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906676933) (lf 122608297689136) (lf 15906676933) (lf 15906676933))) (node (node (lf 81000833945388945089052676) (lf 3539291) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130854635782286) (lf 9297915697060171284496) (lf 130854635782286) (lf 130854635782286)) (node (lf 100949364644900102929465414) (lf 1135019267827138636) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104127393965) (lf 738665108900970504) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 936828446616682632) (lf 864780748316999696) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 466985) (lf 918826688060915740) (lf 466985) (lf 466985)) (node (lf 121510330671253) (lf 7600959383852160712768) (lf 121510330671253) (lf 121510330671253)) (node (lf 1103514964915290292) (lf 134149948997646) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1279038238836817932) (lf 878307491728326696) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 565315) (lf 7527028273677414498334) (lf 565315) (lf 565315)) (node (lf 6510321741) (lf 1099000913752653832) (lf 6510321741) (lf 6510321741)) (node (lf 9445881521099734106334) (lf 17181261866) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1122313) (lf 3506487) (lf 130855037943876) (lf 1122313)) (node (lf 128104447402121) (lf 1144026468625399884) (lf 128104447402121) (lf 128104447402121)) (node (lf 7181295691) (lf 7600923341861002149928) (lf 7181295691) (lf 7181295691)) (node (lf 16040911047) (lf 14966833214) (lf 16040911047) (lf 16040911047))) (node (node (lf 918828891648401540) (lf 3309933) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 837768498751226002) (lf 9297969740255699828752) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 8781650092016033906830) (lf 837768493180338228) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040911055) (lf 7674674271766769500168) (lf 16040911055) (lf 16040911055))) (node (node (lf 12147925139) (lf 107212987154460) (lf 12147925139) (lf 12147925139)) (node (lf 11585104751532957909018) (lf 837768490630152220) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 2023641) (lf 9371900858127027437632) (lf 2023641) (lf 2023641)) (node (lf 8523833459) (lf 1153035863748902932) (lf 8523833459) (lf 8523833459))) (node (node (lf 105014032031887) (lf 113262785298510) (lf 105014032031887) (lf 105014032031887)) (node (lf 125908377215173) (lf 6862999530218191224862) (lf 125908377215173) (lf 125908377215173)) (node (lf 1040479) (lf 1004410478573158414) (lf 1040479) (lf 1040479)) (node (lf 3293443) (lf 12751192112) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204363) (lf 3227925) (lf 140753461166128) (lf 1204363)) (node (lf 10773348927598900822020) (lf 864793393975787578) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13490512007) (lf 7822284265248361283614) (lf 13490512007) (lf 13490512007)) (node (lf 1990885) (lf 14966620196) (lf 1990885) (lf 1990885))) (node (node (lf 11342585993) (lf 3375433) (lf 8560226106682844512324) (lf 11342585993)) (node (lf 129205167038635) (lf 837748699420655632) (lf 129205167038635) (lf 129205167038635)) (node (lf 100344827939109294114947084) (lf 864790096044884020) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1925227) (lf 1099000917376532542) (lf 1925227) (lf 1925227))) (node (node (lf 13892837519) (lf 3375485) (lf 13892837519) (lf 13892837519)) (node (lf 134702322573477) (lf 9371846788543219826704) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510223377) (lf 1135006070466150452) (lf 6510223377) (lf 6510223377)) (node (lf 16846332147) (lf 855760899175481356) (lf 16846332147) (lf 16846332147))) (node (node (lf 12416376981) (lf 139648916504604) (lf 12416376981) (lf 12416376981)) (node (lf 4228341791) (lf 1135012667535654940) (lf 4228341791) (lf 4228341791)) (node (lf 1777865) (lf 9372081008709192351820) (lf 1777865) (lf 1777865)) (node (lf 1711436586065690716) (lf 104464611000356) (lf 1711436586065690716) (lf 1711436586065690716)))) (node (node (node (lf 4630814725) (lf 3227941) (lf 8781713126461723738162) (lf 4630814725)) (node (lf 15503515783) (lf 900825483422728227) (lf 15503515783) (lf 15503515783)) (node (lf 99135754527527676485877768) (lf 954849988864278558) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7047258149) (lf 1044957720237375526) (lf 7047258149) (lf 7047258149))) (node (node (lf 10403045515) (lf 3391829) (lf 10403045515) (lf 10403045515)) (node (lf 11476983951) (lf 7822131135164449013776) (lf 11476983951) (lf 11476983951)) (node (lf 130306960629901) (lf 900825490133680192) (lf 130306960629901) (lf 130306960629901)) (node (lf 15772246187) (lf 140753327775852) (lf 15772246187) (lf 15772246187))) (node (node (lf 10035389090457605750792) (lf 89619861569552) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 4228276263) (lf 864777994168942620) (lf 4228276263) (lf 4228276263)) (node (lf 1728707) (lf 918836585008037946) (lf 1728707) (lf 1728707)) (node (lf 68727329300565) (lf 1153049057351761932) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 2080612379) (lf 918821190502735902) (lf 2080612379) (lf 2080612379)) (node (lf 1441187619047669808) (lf 1144027563506122780) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1827019) (lf 1004396184519131144) (lf 1827019) (lf 1827019)) (node (lf 1720444884831944766) (lf 9002812839971183280166) (lf 1720444884831944766) (lf 1720444884831944766)))) (node (node (node (lf 4764852231) (lf 3211569) (lf 8781695115361749106744) (lf 4764852231)) (node (lf 57728185999397) (lf 1144021520621748288) (lf 57728185999397) (lf 57728185999397)) (node (lf 128107132035209) (lf 7600869298665473605672) (lf 128107132035209) (lf 128107132035209)) (node (lf 15369543845) (lf 129756532932656) (lf 15369543845) (lf 15369543845))) (node (node (lf 9887797112474236461060) (lf 3440993) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 3288670225) (lf 864785696119324688) (lf 3288670225) (lf 3288670225)) (node (lf 100949364644899552838074382) (lf 1144027566593523790) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1135037413930401964) (lf 1153011673687425032) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 10403094675) (lf 918841536031588368) (lf 10403094675) (lf 10403094675)) (node (lf 4362543145) (lf 1134999473395925020) (lf 4362543145) (lf 4362543145)) (node (lf 8117540287063797563540) (lf 9371846814931498893376) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 139654554599654) (lf 9932505108) (lf 139654554599654) (lf 139654554599654))) (node (node (lf 1279072873654419468) (lf 92365419511843) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1630403) (lf 9297915704756752678942) (lf 1630403) (lf 1630403)) (node (lf 8389369941) (lf 1004393985764278284) (lf 8389369941) (lf 8389369941)) (node (lf 9408965512754617893054) (lf 1044932977064558640) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 9740205138888510980100) (lf 3506491) (lf 130855843250256) (lf 9740205138888510980100)) (node (lf 128105521160329) (lf 1144027568137027662) (lf 128105521160329) (lf 128105521160329)) (node (lf 13758980235) (lf 9371810772940340330536) (lf 13758980235) (lf 13758980235)) (node (lf 9076870068535266164902) (lf 14966980688) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 43432789811215) (lf 3441009) (lf 43432789811215) (lf 43432789811215)) (node (lf 1089973376418857106) (lf 7527109330774125920272) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 5436465229) (lf 7527136372163099492404) (lf 5436465229) (lf 5436465229)) (node (lf 7449976913) (lf 127552476479496) (lf 7449976913) (lf 7449976913))) (node (node (lf 14295408773) (lf 13087637532) (lf 14295408773) (lf 14295408773)) (node (lf 105015911276715) (lf 98962489376796) (lf 105015911276715) (lf 105015911276715)) (node (lf 1728663) (lf 7600977402648716738632) (lf 1728663) (lf 1728663)) (node (lf 8255266875) (lf 8781713109969049321492) (lf 8255266875) (lf 8255266875))) (node (node (lf 12953313425) (lf 138550009159804) (lf 12953313425) (lf 12953313425)) (node (lf 117111747289221) (lf 7600869293167915466782) (lf 117111747289221) (lf 117111747289221)) (node (lf 1826975) (lf 140752454795278) (lf 1826975) (lf 1826975)) (node (lf 3211529) (lf 15838576688) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 90119) (lf 3195149) (lf 1044939574134423600) (lf 90119)) (node (lf 352291) (lf 837768497676632116) (lf 352291) (lf 352291)) (node (lf 8412670172895966150788) (lf 7084387480700872769566) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1585320401457315920) (lf 14966489108) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 9731907719) (lf 3440961) (lf 134155988795496) (lf 9731907719)) (node (lf 1044936279962468488) (lf 138551552344160) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 59928820162635) (lf 7822347321140702724136) (lf 59928820162635) (lf 59928820162635)) (node (lf 860201) (lf 15973638254) (lf 860201) (lf 860201))) (node (node (lf 9731956875) (lf 3252619) (lf 9731956875) (lf 9731956875)) (node (lf 29140480991253) (lf 7379562399781945344016) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510223439) (lf 9371810779537410097204) (lf 6510223439) (lf 6510223439)) (node (lf 7315726417) (lf 8560226073697495678984) (lf 7315726417) (lf 7315726417))) (node (node (lf 188435) (lf 105564055535644) (lf 188435) (lf 188435)) (node (lf 1126004372998078618) (lf 918836583665713180) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 2023575) (lf 9298113886230101524552) (lf 2023575) (lf 2023575)) (node (lf 16980598971) (lf 8560036937906308562980) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 7158066364012550996100) (lf 3473693) (lf 114361155321906) (lf 7158066364012550996100)) (node (lf 125906229469349) (lf 954870335869190202) (lf 125906229469349) (lf 125906229469349)) (node (lf 1646665) (lf 7822320294045380313118) (lf 1646665) (lf 1646665)) (node (lf 1892547) (lf 1062965521542905892) (lf 1892547) (lf 1892547))) (node (node (lf 1138699) (lf 3293515) (lf 1153051260938453072) (lf 1138699)) (node (lf 95119232770189) (lf 954842291477118992) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886871749) (lf 98967590010932) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449960491) (lf 1071972723750453328) (lf 7449960491) (lf 7449960491))) (node (node (lf 44531361898509) (lf 3506557) (lf 44531361898509) (lf 44531361898509)) (node (lf 828761849185206420) (lf 927820694518611984) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 114912791199944) (lf 7600923351756606799930) (lf 114912791199944) (lf 114912791199944)) (node (lf 9224480056519836713138) (lf 8707691942095406694412) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1515669) (lf 94568603475998) (lf 1515669) (lf 1515669)) (node (lf 140200686117051) (lf 109957605818396) (lf 140200686117051) (lf 140200686117051)) (node (lf 1007699) (lf 1135023662652194900) (lf 1007699) (lf 1007699)) (node (lf 141304224719085) (lf 17181212708) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 10000375941) (lf 3211559) (lf 129754720993336) (lf 10000375941)) (node (lf 22542605918217) (lf 927848738507571264) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107132035271) (lf 9372080983420424912926) (lf 128107132035271) (lf 128107132035271)) (node (lf 7852564517) (lf 1004417077522071594) (lf 7852564517) (lf 7852564517))) (node (node (lf 7453250302387237781643) (lf 3408215) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12819161231) (lf 6641584550441164013584) (lf 12819161231) (lf 12819161231)) (node (lf 8707854107422429315212) (lf 1135012670757371968) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13429788191944845590604) (lf 7010393326728413020168) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 9731956873) (lf 878288798419763216) (lf 9731956873) (lf 9731956873)) (node (lf 1396149973103722518) (lf 86867861291036) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 102762974726248130400632900) (lf 9371873833230728282170) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104664461525) (lf 936826793187737614) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10671579283) (lf 89620801650718) (lf 10671579283) (lf 10671579283)) (node (lf 175926222979120) (lf 139646433230876) (lf 175926222979120) (lf 175926222979120)) (node (lf 1728667) (lf 14966390792) (lf 1728667) (lf 1728667)) (node (lf 141304358985919) (lf 129753513033766) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 13355786375) (lf 3227955) (lf 129755123646526) (lf 13355786375)) (node (lf 57728185999369) (lf 1135017070347386952) (lf 57728185999369) (lf 57728185999369)) (node (lf 8560262138234951729288) (lf 7600896320263237877800) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449927719) (lf 14161477688) (lf 7449927719) (lf 7449927719))) (node (node (lf 112711552868493) (lf 3162467) (lf 112711552868493) (lf 112711552868493)) (node (lf 3959840787) (lf 1135001673762045968) (lf 3959840787) (lf 3959840787)) (node (lf 131405666967695) (lf 139649520484448) (lf 131405666967695) (lf 131405666967695)) (node (lf 7449960527) (lf 828737101985349640) (lf 7449960527) (lf 7449960527))) (node (node (lf 1220629) (lf 79171280199696) (lf 1220629) (lf 1220629)) (node (lf 105565532881064) (lf 109962706092060) (lf 105565532881064) (lf 105565532881064)) (node (lf 729111) (lf 9371864829330008408128) (lf 729111) (lf 729111)) (node (lf 206715166064696) (lf 101165002326036) (lf 206715166064696) (lf 206715166064696))) (node (node (lf 10551960982613777367054) (lf 102266125443130) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 46734143692805) (lf 900814494077878302) (lf 46734143692805) (lf 46734143692805)) (node (lf 14832804045) (lf 1044957718492545036) (lf 14832804045) (lf 14832804045)) (node (lf 17249059008) (lf 855785088431358000) (lf 17249059008) (lf 17249059008))))) (node (node (node (node (lf 1138821) (lf 3211535) (lf 1044942872669356080) (lf 1138821)) (node (lf 1400995) (lf 864790088998453300) (lf 1400995) (lf 1400995)) (node (lf 4899528711) (lf 7822257243650597011486) (lf 4899528711) (lf 4899528711)) (node (lf 827459) (lf 950350791846445092) (lf 827459) (lf 827459))) (node (node (lf 13490004103) (lf 3547567) (lf 17181802604) (lf 13490004103)) (node (lf 1342130966965346338) (lf 139651063988320) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 44535388872717) (lf 954855486422417448) (lf 44535388872717) (lf 44535388872717)) (node (lf 128108474212521) (lf 2097235) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 13892722831) (lf 3449251) (lf 13892722831) (lf 13892722831)) (node (lf 64325255864357) (lf 864770299735310352) (lf 64325255864357) (lf 64325255864357)) (node (lf 5436448841) (lf 9371864822732938641460) (lf 5436448841) (lf 5436448841)) (node (lf 1657385143260479568) (lf 78074720927756) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 1237139) (lf 113262784528412) (lf 1237139) (lf 1237139)) (node (lf 1564735) (lf 1135009369000722460) (lf 1564735) (lf 1564735)) (node (lf 5973385289) (lf 7822347340931912024140) (lf 5973385289) (lf 5973385289)) (node (lf 16846315707) (lf 1044925280483147812) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 2483101701) (lf 3408159) (lf 17181327410) (lf 2483101701)) (node (lf 8412490009117514285188) (lf 107214866743354) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 44535120437257) (lf 7822338308443889827870) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925283) (lf 950357389050527782) (lf 1925283) (lf 1925283))) (node (node (lf 5033287691) (lf 3490125) (lf 1153052362060709992) (lf 5033287691)) (node (lf 95119165653132) (lf 6198817656675055681552) (lf 95119165653132) (lf 95119165653132)) (node (lf 130306155323589) (lf 900822191598796858) (lf 130306155323589) (lf 130306155323589)) (node (lf 16846266603) (lf 1099005866588143720) (lf 16846266603) (lf 16846266603))) (node (node (lf 26939175837705) (lf 3408255) (lf 26939175837705) (lf 26939175837705)) (node (lf 1098977826827436180) (lf 1134986279256850448) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 114912656949392) (lf 9371810782835944980538) (lf 114912656949392) (lf 114912656949392)) (node (lf 7852679221) (lf 17181016076) (lf 7852679221) (lf 7852679221))) (node (node (lf 14564139157) (lf 810737553727979550) (lf 14564139157) (lf 14564139157)) (node (lf 12819325087) (lf 954875276826345500) (lf 12819325087) (lf 12819325087)) (node (lf 1007643) (lf 122605076635662) (lf 1007643) (lf 1007643)) (node (lf 1153060609606975724) (lf 1153035864822644772) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 13221666949) (lf 3162411) (lf 1153025970560024632) (lf 13221666949)) (node (lf 57727649128487) (lf 954870336271843392) (lf 57727649128487) (lf 57727649128487)) (node (lf 128107132035269) (lf 927836092513239080) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241477) (lf 1728560) (lf 15638241477) (lf 15638241477))) (node (node (lf 15944059559941) (lf 3391835) (lf 15944059559941) (lf 15944059559941)) (node (lf 104465014505614) (lf 7600815242275805528080) (lf 104465014505614) (lf 104465014505614)) (node (lf 61028197556295) (lf 1135017068803883080) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104127590605) (lf 7010402333927667777544) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 114908697043081) (lf 837759150552727568) (lf 114908697043081) (lf 114908697043081)) (node (lf 466997) (lf 810740295393411100) (lf 466997) (lf 466997)) (node (lf 119311307415701) (lf 1135009369001033786) (lf 119311307415701) (lf 119311307415701)) (node (lf 1135041812513980628) (lf 114358739402766) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 12550627467) (lf 1144021518340046878) (lf 12550627467) (lf 12550627467)) (node (lf 17248559289) (lf 6862945487022662680606) (lf 17248559289) (lf 17248559289)) (node (lf 9224371956932425629850) (lf 1062965519663857672) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 140204578889919) (lf 11408900138) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 11208417415) (lf 3359031) (lf 114362363281476) (lf 11208417415)) (node (lf 128104447402149) (lf 954875284275494988) (lf 128104447402149) (lf 128104447402149)) (node (lf 5302231115) (lf 9371783751342576058408) (lf 5302231115) (lf 5302231115)) (node (lf 15638257863) (lf 1044957721445335096) (lf 15638257863) (lf 15638257863))) (node (node (lf 7527046280383705464964) (lf 3342691) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 133603213615283) (lf 7379508356586416799760) (lf 133603213615283) (lf 133603213615283)) (node (lf 8191291231262545068174) (lf 7527109350565335220276) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 69826438291535) (lf 140746615554056) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 46732801187861) (lf 1143993478645571600) (lf 46732801187861) (lf 46732801187861)) (node (lf 67624193450027) (lf 11543511068) (lf 67624193450027) (lf 67624193450027)) (node (lf 1777875) (lf 9371873836529263165504) (lf 1777875) (lf 1777875)) (node (lf 8389615731) (lf 134150351650836) (lf 8389615731) (lf 8389615731))) (node (node (lf 12819095707) (lf 105564659540032) (lf 12819095707) (lf 12819095707)) (node (lf 117111747322053) (lf 94568603975710) (lf 117111747322053) (lf 117111747322053)) (node (lf 1826911) (lf 950360685974847502) (lf 1826911) (lf 1826911)) (node (lf 3227907) (lf 1071957873766367280) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1138823) (lf 3457297) (lf 1062977062656868400) (lf 1138823)) (node (lf 10773348927599102173218) (lf 107214464090164) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 98531217785703672605851654) (lf 7379562407478526738462) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 106994141370981130044981282) (lf 950360687451242532) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 11342520453) (lf 3293509) (lf 1153035866567475262) (lf 11342520453)) (node (lf 11611234443) (lf 756683904920027152) (lf 11611234443) (lf 11611234443)) (node (lf 100344827939109294114947140) (lf 1144006672785342504) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1049465172316979368) (lf 1004417078864248894) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10671480967) (lf 3187075) (lf 10671480967) (lf 10671480967)) (node (lf 101716973740197) (lf 7600959357463881646096) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510223433) (lf 954862083492184116) (lf 6510223433) (lf 6510223433)) (node (lf 7852679219) (lf 90169349013516) (lf 7852679219) (lf 7852679219))) (node (node (lf 10671546503) (lf 13087014940) (lf 10671546503) (lf 10671546503)) (node (lf 4362592287) (lf 927847081589604380) (lf 4362592287) (lf 4362592287)) (node (lf 729161) (lf 9371900864724097204300) (lf 729161) (lf 729161)) (node (lf 14020088513050675347548) (lf 9002812838871671652388) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 4630618117) (lf 3522847) (lf 8707908135768241799218) (lf 4630618117)) (node (lf 10847144904496058220550) (lf 1144016570873266234) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 99135754527527676485877828) (lf 7822347315643144585246) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 8929278100447367282850) (lf 1004407181648838694) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10403029131) (lf 3490127) (lf 10403029131) (lf 10403029131)) (node (lf 1062944631225090188) (lf 7084261372214724771856) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130306960629957) (lf 102266124894266) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040943819) (lf 1071986467847127148) (lf 16040943819) (lf 16040943819))) (node (node (lf 10035389073414974177288) (lf 3539327) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 4228325415) (lf 94568603435036) (lf 4228325415) (lf 4228325415)) (node (lf 942163) (lf 9298059835337991585850) (lf 942163) (lf 942163)) (node (lf 7852564565) (lf 8560226075896518934540) (lf 7852564565) (lf 7852564565))) (node (node (lf 14564139145) (lf 864780749256523806) (lf 14564139145) (lf 14564139145)) (node (lf 1144019871287689374) (lf 954876376337989660) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1810635) (lf 1004384089891045384) (lf 1810635) (lf 1810635)) (node (lf 1153060609204256988) (lf 1044926379994775590) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 1006706695) (lf 3309867) (lf 8707800052675719594040) (lf 1006706695)) (node (lf 26940786647049) (lf 1135012670153392192) (lf 26940786647049) (lf 26940786647049)) (node (lf 128106595131529) (lf 6862999535715749363752) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906676901) (lf 116012436029488) (lf 15906676901) (lf 15906676901))) (node (node (lf 9887797105876965343236) (lf 3318163) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 130854635749518) (lf 9371702673355143708688) (lf 130854635749518) (lf 130854635749518)) (node (lf 100948774286038799349235726) (lf 954876382243618894) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1135037413930598604) (lf 6789140484234552836104) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 3422724115) (lf 864770297789153296) (lf 3422724115) (lf 3422724115)) (node (lf 35737953542185) (lf 927833887449874460) (lf 35737953542185) (lf 35737953542185)) (node (lf 134705007206549) (lf 7822320312737077985344) (lf 134705007206549) (lf 134705007206549)) (node (lf 1135041811574325428) (lf 17181032462) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 10478164980977407000588) (lf 900827139132686376) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 581699) (lf 7600815249972386922526) (lf 581699) (lf 581699)) (node (lf 8389402717) (lf 140752454746120) (lf 8389402717) (lf 8389402717)) (node (lf 9445881521099733975230) (lf 1153035865225297962) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 40134925950981) (lf 3359035) (lf 17181474884) (lf 40134925950981)) (node (lf 101716168319113) (lf 954876383787122766) (lf 101716168319113) (lf 101716168319113)) (node (lf 99740291179273090748661770) (lf 7822284270745919422504) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040911015) (lf 14161576004) (lf 16040911015) (lf 16040911015))) (node (node (lf 1171471) (lf 3342701) (lf 1171471) (lf 1171471)) (node (lf 1089973376486105250) (lf 9371756716550672252944) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 1712209) (lf 9297996781644673400884) (lf 1712209) (lf 1712209)) (node (lf 17114718415) (lf 8560117987306438590472) (lf 17114718415) (lf 17114718415))) (node (node (lf 14295408787) (lf 92369915805724) (lf 14295408787) (lf 14295408787)) (node (lf 11585104751532957843482) (lf 864790088797028380) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1777815) (lf 1135012667535917120) (lf 1777815) (lf 1777815)) (node (lf 8523833451) (lf 8707908119275567382548) (lf 8523833451) (lf 8523833451))) (node (node (lf 8191210140077751713934) (lf 116561320181844) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 117111478853765) (lf 7084360459103108497438) (lf 117111478853765) (lf 117111478853765)) (node (lf 778271) (lf 1004417075643023374) (lf 778271) (lf 778271)) (node (lf 3350935) (lf 13153894448) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335435) (lf 3277077) (lf 140753863868464) (lf 1335435)) (node (lf 99517413531813) (lf 878307492936286266) (lf 99517413531813) (lf 99517413531813)) (node (lf 15503843527) (lf 864777996316704798) (lf 15503843527) (lf 15503843527)) (node (lf 1876163) (lf 950363985986175012) (lf 1876163) (lf 1876163))) (node (node (lf 13490069641) (lf 3408201) (lf 1153035866970128452) (lf 13490069641)) (node (lf 129204227498123) (lf 864770297587531792) (lf 129204227498123) (lf 129204227498123)) (node (lf 100344827939109294114897932) (lf 900818893063913524) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449976939) (lf 140752455188542) (lf 7449976939) (lf 7449976939))) (node (node (lf 7600770206283894702214) (lf 3391869) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 134702322573461) (lf 7600977371862391160848) (lf 134702322573461) (lf 134702322573461)) (node (lf 114912858317001) (lf 1144013269855109172) (lf 114912858317001) (lf 114912858317001)) (node (lf 16443662515) (lf 936825693676109836) (lf 16443662515) (lf 16443662515))) (node (node (lf 1237129) (lf 139651063988252) (lf 1237129) (lf 1237129)) (node (lf 8523341883) (lf 1144019866924613660) (lf 8523341883) (lf 8523341883)) (node (lf 761931) (lf 954876377143345230) (lf 761931) (lf 761931)) (node (lf 1711436585663037532) (lf 114360215797796) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 9463472261) (lf 3260709) (lf 104465953177656) (lf 9463472261)) (node (lf 1035920284480454790) (lf 900825489529700416) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 99135754527527676485861384) (lf 9298113863140357341214) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7852630117) (lf 1062972118746890278) (lf 7852630117) (lf 7852630117))) (node (node (lf 11476787339) (lf 3424597) (lf 11476787339) (lf 11476787339)) (node (lf 16040419495) (lf 711647912404434960) (lf 16040419495) (lf 16040419495)) (node (lf 8707854109071898132676) (lf 918839888643194944) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9224444023324234301610) (lf 140753462091886) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10035389090457605734408) (lf 79169333723152) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 4228276247) (lf 900806791724777500) (lf 4228276247) (lf 4228276247)) (node (lf 1990867) (lf 9298077849736501100602) (lf 1990867) (lf 1990867)) (node (lf 68727329169461) (lf 1153051256375050252) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 3959660571) (lf 918841536971112478) (lf 3959660571) (lf 3959660571)) (node (lf 1441187619047669808) (lf 116554675683356) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 2056415) (lf 122604673695752) (lf 2056415) (lf 2056415)) (node (lf 1720444884026638398) (lf 101166210285606) (lf 1720444884026638398) (lf 1720444884026638398)))) (node (node (node (lf 4765048839) (lf 3244337) (lf 1153049060304551992) (lf 4765048839)) (node (lf 57727112224777) (lf 918844288233209928) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107668906121) (lf 810740298346299432) (lf 128107668906121) (lf 128107668906121)) (node (lf 1892455) (lf 17181597744) (lf 1892455) (lf 1892455))) (node (node (lf 95117487743115) (lf 3473761) (lf 95117487743115) (lf 95117487743115)) (node (lf 4362477585) (lf 900814493138354192) (lf 4362477585) (lf 4362477585)) (node (lf 131405666967755) (lf 116559776055380) (lf 131405666967755) (lf 131405666967755)) (node (lf 9298226494919463764140) (lf 747672308155727880) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 12013707411) (lf 927848735286345744) (lf 12013707411) (lf 12013707411)) (node (lf 106115288703145) (lf 1144006672784883740) (lf 106115288703145) (lf 106115288703145)) (node (lf 9003002018649834406036) (lf 7600977398250670227520) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7852597305) (lf 1044916484390125588) (lf 7852597305) (lf 7852597305))) (node (node (lf 1302559) (lf 92365419733032) (lf 1302559) (lf 1302559)) (node (lf 1663171) (lf 9371702681051725103134) (lf 1663171) (lf 1663171)) (node (lf 6241820701) (lf 14161117196) (lf 6241820701) (lf 6241820701)) (node (lf 141304359002305) (lf 1062947375842476080) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 79791760605864921497911300) (lf 3522875) (lf 134154378182736) (lf 79791760605864921497911300)) (node (lf 828755251310133384) (lf 116559172075604) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 15772278987) (lf 7527172394363048755240) (lf 15772278987) (lf 15772278987)) (node (lf 1908841) (lf 15570985064) (lf 1908841) (lf 1908841))) (node (node (lf 43432789794827) (lf 3457393) (lf 43432789794827) (lf 43432789794827)) (node (lf 1482805) (lf 7822257235954015617040) (lf 1482805) (lf 1482805)) (node (lf 44535523155985) (lf 7600923348458071916596) (lf 44535523155985) (lf 44535523155985)) (node (lf 7449976881) (lf 129751499767816) (lf 7449976881) (lf 7449976881))) (node (node (lf 14295670933) (lf 98966985670684) (lf 14295670933) (lf 14295670933)) (node (lf 105015911211163) (lf 1135006070465789980) (lf 105015911211163) (lf 105015911211163)) (node (lf 1827015) (lf 918844281589432392) (lf 1827015) (lf 1827015)) (node (lf 114248139091603013227069498) (lf 747687701318516772) (lf 114248139091603013227069498) (lf 114248139091603013227069498))) (node (node (lf 1581201) (lf 138551552737404) (lf 1581201) (lf 1581201)) (node (lf 8412670172896167502018) (lf 7822230222052832739358) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 12986944728738600517712) (lf 950349691261059092) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3227913) (lf 15972810800) (lf 3227913) (lf 3227913)))))) (node (node (node (node (node (lf 155659) (lf 3244301) (lf 1062953972912341040) (lf 155659)) (node (lf 417827) (lf 878304193998700596) (lf 417827) (lf 417827)) (node (lf 1630279) (lf 7379535385880762466334) (lf 1630279) (lf 1630279)) (node (lf 843877) (lf 950363984912433172) (lf 843877) (lf 843877))) (node (node (lf 92918464454791) (lf 3473729) (lf 17181769832) (lf 92918464454791)) (node (lf 1044936279962452104) (lf 139646433230883) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 59928551710789) (lf 927833888658145320) (lf 59928551710789) (lf 59928551710789)) (node (lf 7047028777) (lf 15973736558) (lf 7047028777) (lf 7047028777))) (node (node (lf 9731956871) (lf 3375481) (lf 9731956871) (lf 9731956871)) (node (lf 64324987412517) (lf 7527136352371890192400) (lf 64324987412517) (lf 64324987412517)) (node (lf 53331750412305) (lf 7600959377255090946100) (lf 53331750412305) (lf 53331750412305)) (node (lf 7315726385) (lf 1153049057083326472) (lf 7315726385) (lf 7315726385))) (node (node (lf 2080563207) (lf 107215269134364) (lf 2080563207) (lf 2080563207)) (node (lf 1126004372998013082) (lf 927843783054671900) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 9076798002143725928598) (lf 9371900862525073948744) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 17114816755) (lf 1153012775078117412) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 1089541) (lf 3490077) (lf 129754318340146) (lf 1089541)) (node (lf 99517413499013) (lf 102261024309283) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729259987013) (lf 900806793335734302) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892515) (lf 1071972720797663268) (lf 1892515) (lf 1892515))) (node (node (lf 1006739467) (lf 3375437) (lf 1153052360450097232) (lf 1006739467)) (node (lf 130303739125925) (lf 79171279880208) (lf 130303739125925) (lf 130303739125925)) (node (lf 112713566560397) (lf 1135006073687605300) (lf 112713566560397) (lf 112713566560397)) (node (lf 8255266859) (lf 140751447679056) (lf 8255266859) (lf 8255266859))) (node (node (lf 26939175854089) (lf 3539325) (lf 26939175854089) (lf 26939175854089)) (node (lf 1098979476296319140) (lf 954842292282884112) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 941365585509941392) (lf 7822284280641524072506) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2007157) (lf 114358605185036) (lf 2007157) (lf 2007157))) (node (node (lf 1777813) (lf 94568940027934) (lf 1777813) (lf 1777813)) (node (lf 12953575583) (lf 1135017065582231580) (lf 12953575583) (lf 12953575583)) (node (lf 679963) (lf 1144030862041153620) (lf 679963) (lf 679963)) (node (lf 141304224719069) (lf 8560226089090658467876) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 11074117765) (lf 3227943) (lf 134152767569976) (lf 11074117765)) (node (lf 57727112241189) (lf 954868679756480547) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912455614601) (lf 837764099965665320) (lf 114912455614601) (lf 114912455614601)) (node (lf 6778560549) (lf 1044957720505810986) (lf 6778560549) (lf 6778560549))) (node (node (lf 1155085) (lf 3424599) (lf 1155085) (lf 1155085)) (node (lf 16040583335) (lf 6862945479326081286160) (lf 16040583335) (lf 16040583335)) (node (lf 8707854109071898083468) (lf 1144019870012129344) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127639757) (lf 1152998479547695112) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 114908697059465) (lf 878294295977984016) (lf 114908697059465) (lf 114908697059465)) (node (lf 1396149972701069334) (lf 1134993975837704220) (lf 1396149972701069334) (lf 1396149972701069334)) (node (lf 102762089264516544363790356) (lf 954865382027067450) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104664461493) (lf 140747018207246) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10671579275) (lf 107212987695134) (lf 10671579275) (lf 10671579275)) (node (lf 12953575609) (lf 1144052852273938460) (lf 12953575609) (lf 12953575609)) (node (lf 2056395) (lf 1004407179635572744) (lf 2056395) (lf 2056395)) (node (lf 141304358953199) (lf 17181229094) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 10134610055) (lf 3277107) (lf 130854635290686) (lf 10134610055)) (node (lf 89464347826477860678565896) (lf 1144024269602144328) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 8560262142083443769480) (lf 7822257249148155150376) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 6912794663) (lf 14966784056) (lf 6912794663) (lf 6912794663))) (node (node (lf 112711552835717) (lf 3228003) (lf 112711552835717) (lf 112711552835717)) (node (lf 7718002739) (lf 1144008873016803344) (lf 7718002739) (lf 7718002739)) (node (lf 131405532717199) (lf 1144052855360962684) (lf 131405532717199) (lf 131405532717199)) (node (lf 8523735143) (lf 9127198728) (lf 8523735143) (lf 8523735143))) (node (node (lf 29139004465171) (lf 107212048171024) (lf 29139004465171) (lf 29139004465171)) (node (lf 1531963) (lf 112161729380380) (lf 1531963) (lf 1531963)) (node (lf 680007) (lf 7822347334334842257472) (lf 680007) (lf 680007)) (node (lf 1693417238545760312) (lf 104463537258516) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 86441664369572064459407374) (lf 107214867365946) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 97926681079912863791333380) (lf 918828892587393054) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16980353237) (lf 1071979316256817164) (lf 16980353237) (lf 16980353237)) (node (lf 17249042624) (lf 936849882931986480) (lf 17249042624) (lf 17249042624))))) (node (node (node (node (lf 1204357) (lf 3244303) (lf 140750642249776) (lf 1204357)) (node (lf 1466531) (lf 878307492533633076) (lf 1466531) (lf 1466531)) (node (lf 6912860231) (lf 837756398552432670) (lf 6912860231) (lf 6912860231)) (node (lf 876647) (lf 1004393987374891044) (lf 876647) (lf 876647))) (node (node (lf 110512261111943) (lf 3178821) (lf 17181818990) (lf 110512261111943)) (node (lf 1342130965958639626) (lf 1144052854756982908) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 59929625501773) (lf 9298113868637915480104) (lf 59929625501773) (lf 59929625501773)) (node (lf 128108541542600) (lf 2097363) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 10671480971) (lf 3473785) (lf 10671480971) (lf 10671480971)) (node (lf 64325255864341) (lf 9298023783451228373008) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510223437) (lf 7822347327737772490804) (lf 6510223437) (lf 6510223437)) (node (lf 1657385143260282928) (lf 7010402336126691033100) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 1302679) (lf 116559171977244) (lf 1302679) (lf 1302679)) (node (lf 4362592315) (lf 1144016568389681180) (lf 4362592315) (lf 4362592315)) (node (lf 729173) (lf 927853679867445324) (lf 729173) (lf 729173)) (node (lf 16846250171) (lf 140748494602276) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 4630585349) (lf 3440927) (lf 1153025970157371442) (lf 4630585349)) (node (lf 8412526037914533249156) (lf 1135009371618508858) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 48933166948361) (lf 918821191845249054) (lf 48933166948361) (lf 48933166948361)) (node (lf 1990851) (lf 1004403883113906214) (lf 1990851) (lf 1990851))) (node (node (lf 2885902347) (lf 3359055) (lf 1153055660595642472) (lf 2885902347)) (node (lf 129753983303844) (lf 774706006990241808) (lf 129753983303844) (lf 129753983303844)) (node (lf 114912724033677) (lf 918836590108311610) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906726091) (lf 1099005867393450088) (lf 15906726091) (lf 15906726091))) (node (node (lf 44531361882121) (lf 3441023) (lf 44531361882121) (lf 44531361882121)) (node (lf 1098979476296204436) (lf 1143993478645809168) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1728595) (lf 7600959380553625829434) (lf 1728595) (lf 1728595)) (node (lf 68727329415253) (lf 1153025967607234572) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1515657) (lf 878300893987373086) (lf 1515657) (lf 1515657)) (node (lf 17114325179) (lf 112156629106716) (lf 17114325179) (lf 17114325179)) (node (lf 104576584825608356753915930) (lf 116009617580070) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1153060609606975708) (lf 1153055656032239652) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 13221798021) (lf 3195179) (lf 7674728341350577111096) (lf 13221798021)) (node (lf 57728185999399) (lf 105564055797824) (lf 57728185999399) (lf 57728185999399)) (node (lf 114912455598217) (lf 94569275064360) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638241445) (lf 1826864) (lf 15638241445) (lf 15638241445))) (node (node (lf 42333143965709) (lf 3440987) (lf 42333143965709) (lf 42333143965709)) (node (lf 130854635782310) (lf 7822176171160722800656) (lf 130854635782310) (lf 130854635782310)) (node (lf 43435743043599) (lf 954875282731991116) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104127590573) (lf 1152999579059339272) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14026940557) (lf 837748700024881168) (lf 14026940557) (lf 14026940557)) (node (lf 4362543145) (lf 837761893560287260) (lf 4362543145) (lf 4362543145)) (node (lf 134704738771093) (lf 1144016568389992506) (lf 134704738771093) (lf 134704738771093)) (node (lf 1135041812513980596) (lf 127552879132686) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 837756402512576650) (lf 878304193193394216) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 140750441922744) (lf 7084306415907579953182) (lf 140750441922744) (lf 140750441922744)) (node (lf 1810525) (lf 1062972116733624328) (lf 1810525) (lf 1810525)) (node (lf 140204578824383) (lf 127554758180906) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 13356032135) (lf 3408183) (lf 127556503011396) (lf 13356032135)) (node (lf 101716168335497) (lf 112163273048140) (lf 101716168335497) (lf 101716168335497)) (node (lf 7181279307) (lf 7379562412976084877352) (lf 7181279307) (lf 7181279307)) (node (lf 15638257831) (lf 1062965522885083192) (lf 15638257831) (lf 15638257831))) (node (node (lf 918828891648401546) (lf 3178861) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 133602810945683) (lf 7822230214356251344912) (lf 133602810945683) (lf 133602810945683)) (node (lf 8781650092566125297806) (lf 7600896326860307644468) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17114718443) (lf 97865662087176) (lf 17114718443) (lf 17114718443))) (node (node (lf 10182836931262867980292) (lf 1144021517400522768) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 32439015923739) (lf 138550008840220) (lf 32439015923739) (lf 32439015923739)) (node (lf 1827033) (lf 954868680561950784) (lf 1827033) (lf 1827033)) (node (lf 8389615723) (lf 17181081620) (lf 8389615723) (lf 8389615723))) (node (node (lf 10671546511) (lf 107215270019136) (lf 10671546511) (lf 10671546511)) (node (lf 125907840344261) (lf 1135001674701570078) (lf 125907840344261) (lf 125907840344261)) (node (lf 794719) (lf 14161133582) (lf 794719) (lf 794719)) (node (lf 3252619) (lf 1098979471933243440) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204359) (lf 3522833) (lf 140753058463792) (lf 1204359)) (node (lf 10773348921001831055364) (lf 1144013272338382900) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 13893181639) (lf 7527136360068471586846) (lf 13893181639) (lf 13893181639)) (node (lf 1892581) (lf 1004403882979688484) (lf 1892581) (lf 1892581))) (node (node (lf 13490004101) (lf 3342661) (lf 1153049060707205182) (lf 13490004101)) (node (lf 15772000427) (lf 94567663894544) (lf 15772000427) (lf 15772000427)) (node (lf 100344237589254090412032012) (lf 9372080988917983051816) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 128108541313192) (lf 1044957721847988286) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 113810124955783) (lf 3219847) (lf 113810124955783) (lf 113810124955783)) (node (lf 134702591025331) (lf 7822320286348798918672) (lf 134702591025331) (lf 134702591025331)) (node (lf 53331750363153) (lf 9298113875234985246772) (lf 53331750363153) (lf 53331750363153)) (node (lf 13651140117478999998514) (lf 7674584201973245181964) (lf 13651140117478999998514) (lf 13651140117478999998514))) (node (node (lf 1237141) (lf 138549404860444) (lf 1237141) (lf 1237141)) (node (lf 8523358271) (lf 954868679756480540) (lf 8523358271) (lf 8523358271)) (node (lf 14564368585) (lf 1135019264605683788) (lf 14564368585) (lf 14564368585)) (node (lf 1711436586065756268) (lf 101166076067876) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 2483200005) (lf 3178789) (lf 8781695112063214223410) (lf 2483200005)) (node (lf 11342766215) (lf 1144016568389754938) (lf 11342766215) (lf 11342766215)) (node (lf 99135164195684672269221896) (lf 927828391100006430) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1876069) (lf 1004417077253636134) (lf 1876069) (lf 1876069))) (node (node (lf 11476770955) (lf 3539279) (lf 11476770955) (lf 11476770955)) (node (lf 129753983254668) (lf 7379409277394614468624) (lf 129753983254668) (lf 129753983254668)) (node (lf 121509793800333) (lf 1135009372222488634) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040943787) (lf 1099008065611399276) (lf 16040943787) (lf 16040943787))) (node (node (lf 82209907429028706310520840) (lf 107215269134371) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 4228325399) (lf 810734797835190300) (lf 4228325399) (lf 4228325399)) (node (lf 679955) (lf 7600977394952135344186) (lf 679955) (lf 679955)) (node (lf 7852564533) (lf 8707800028486463782924) (lf 7852564533) (lf 7852564533))) (node (node (lf 972878684649324680) (lf 878307491057238046) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1581121) (lf 113256140750876) (lf 1581121) (lf 1581121)) (node (lf 2056413) (lf 1004392885984198664) (lf 2056413) (lf 2056413)) (node (lf 2089087) (lf 140748628820006) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2617319431) (lf 3326251) (lf 1153035866164822072) (lf 2617319431)) (node (lf 57727649128485) (lf 1135014321366990912) (lf 57727649128485) (lf 57727649128485)) (node (lf 128107668971721) (lf 7084360464600666636328) (lf 128107668971721) (lf 128107668971721)) (node (lf 16443547845) (lf 127557509644336) (lf 16443547845) (lf 16443547845))) (node (node (lf 9887797112474236461066) (lf 3375457) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 35737416572945) (lf 810742500590780432) (lf 35737416572945) (lf 35737416572945)) (node (lf 100949364644900102929465358) (lf 113261241172046) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1135037413930598572) (lf 90169080578056) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 82814444134824463330082835) (lf 878307490117713936) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4362543157) (lf 954855485616750620) (lf 4362543157) (lf 4362543157)) (node (lf 134704470204565) (lf 900825485033406528) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114783987) (lf 1153035863346249742) (lf 17114783987) (lf 17114783987))) (node (node (lf 1279072873654468628) (lf 918841537642201128) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 614467) (lf 7822176178857304195102) (lf 614467) (lf 614467)) (node (lf 6510321693) (lf 1004380791624548364) (lf 6510321693) (lf 6510321693)) (node (lf 9445881521099197104318) (lf 1153055656434892842) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 40134926016521) (lf 3391803) (lf 127557308317776) (lf 40134926016521)) (node (lf 128105521160357) (lf 113262784675918) (lf 128105521160357) (lf 128105521160357)) (node (lf 13893214411) (lf 864783493874843688) (lf 13893214411) (lf 13893214411)) (node (lf 16577781927) (lf 14966882372) (lf 16577781927) (lf 16577781927))) (node (node (lf 17043571204107) (lf 3285391) (lf 17043571204107) (lf 17043571204107)) (node (lf 1089970077883973778) (lf 7084387473004291375120) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 44535523156041) (lf 9371783757939645825076) (lf 44535523156041) (lf 44535523156041)) (node (lf 1144045712696983758) (lf 107761266884616) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 117110136283283) (lf 107213658325020) (lf 117110136283283) (lf 117110136283283)) (node (lf 11585104749883086422042) (lf 927840484519739420) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1728711) (lf 1144019866924875840) (lf 1728711) (lf 1728711)) (node (lf 8523833403) (lf 8781695095570539806740) (lf 8523833403) (lf 8523833403))) (node (node (lf 1302673) (lf 11544060000) (lf 1302673) (lf 1302673)) (node (lf 125907571875973) (lf 7379508364282998194206) (lf 125907571875973) (lf 125907571875973)) (node (lf 1827023) (lf 1044957718626762766) (lf 1827023) (lf 1827023)) (node (lf 3514795) (lf 13959299120) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597579) (lf 3375389) (lf 101167015591986) (lf 1597579)) (node (lf 95119098552453) (lf 900827140340645946) (lf 95119098552453) (lf 95119098552453)) (node (lf 13893165191) (lf 9298023791147809767454) (lf 13893165191) (lf 13893165191)) (node (lf 1876131) (lf 1004407181514620964) (lf 1876131) (lf 1876131))) (node (node (lf 110512261177481) (lf 3424585) (lf 8707908152260916215888) (lf 110512261177481)) (node (lf 12550758539) (lf 900799095143366672) (lf 12550758539) (lf 12550758539)) (node (lf 114912724082885) (lf 918833291573428276) (lf 114912724082885) (lf 114912724082885)) (node (lf 8255283307) (lf 1044951125986181200) (lf 8255283307) (lf 8255283307))) (node (node (lf 1187857) (lf 3416479) (lf 1187857) (lf 1187857)) (node (lf 101716973625493) (lf 918813495263854608) (lf 101716973625493) (lf 101716973625493)) (node (lf 114912858316945) (lf 9372080995515052818484) (lf 114912858316945) (lf 114912858316945)) (node (lf 16846348531) (lf 140746883989516) (lf 16846348531) (lf 16846348531))) (node (node (lf 1515671) (lf 756691601501478942) (lf 1515671) (lf 1515671)) (node (lf 69823216705567) (lf 918844280247222300) (lf 69823216705567) (lf 69823216705567)) (node (lf 1007709) (lf 9298113889528636407886) (lf 1007709) (lf 1007709)) (node (lf 141304224768245) (lf 127554355527716) (lf 141304224768245) (lf 141304224768245)))) (node (node (node (lf 10000343173) (lf 3309861) (lf 107764488110136) (lf 10000343173)) (node (lf 1384489) (lf 900827140743299136) (lf 1384489) (lf 1384489)) (node (lf 114912455614661) (lf 9371900839435329765406) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315693637) (lf 140752454991910) (lf 7315693637) (lf 7315693637))) (node (node (lf 13624270987) (lf 3473749) (lf 13624270987) (lf 13624270987)) (node (lf 12819193999) (lf 9297870661063897497616) (lf 12819193999) (lf 12819193999)) (node (lf 8117504253868195217548) (lf 927847087897952320) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941613) (lf 5239505895649074839560) (lf 1941613) (lf 1941613))) (node (node (lf 79724190736521) (lf 107212047613968) (lf 79724190736521) (lf 79724190736521)) (node (lf 4228177943) (lf 918821190502694940) (lf 4228177943) (lf 4228177943)) (node (lf 1728659) (lf 7822347331036307374138) (lf 1728659) (lf 1728659)) (node (lf 139104664576213) (lf 1153012773601722382) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 2080595987) (lf 927848736225869854) (lf 2080595987) (lf 2080595987)) (node (lf 175926223028280) (lf 1135023662652096540) (lf 175926223028280) (lf 175926223028280)) (node (lf 1826971) (lf 950357387037261832) (lf 1826971) (lf 1826971)) (node (lf 14093884496544365527102) (lf 7674674288259443916838) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 9597689991) (lf 3309873) (lf 8781713129760258621496) (lf 9597689991)) (node (lf 31339370061833) (lf 927851487487967304) (lf 31339370061833) (lf 31339370061833)) (node (lf 8560262142083443769540) (lf 9297969753449839362088) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449944167) (lf 17181696048) (lf 7449944167) (lf 7449944167))) (node (node (lf 112709673787531) (lf 3490145) (lf 112709673787531) (lf 112709673787531)) (node (lf 1369129474381381648) (lf 927836090902626320) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 114912858300559) (lf 1135023665873649748) (lf 114912858300559) (lf 114912858300559)) (node (lf 1135037413527748780) (lf 91268592222216) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 12013723795) (lf 954852740864573456) (lf 12013723795) (lf 12013723795)) (node (lf 12953526453) (lf 98967589650460) (lf 12953526453) (lf 12953526453)) (node (lf 9002984002601856041108) (lf 7822338327135587500096) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 206715971502168) (lf 1062930883168043028) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 10551960965571011592206) (lf 107213658783784) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1613893) (lf 810742501530304542) (lf 1613893) (lf 1613893)) (node (lf 8389369933) (lf 14966423564) (lf 8389369933) (lf 8389369933)) (node (lf 17249059068) (lf 1071954575231434800) (lf 17249059068) (lf 17249059068)))) (node (node (node (lf 9740205152082650513412) (lf 3350935) (lf 17181573200) (lf 9740205152082650513412)) (node (lf 1044936279962468516) (lf 116561319559252) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 13893197963) (lf 7822320299542938452008) (lf 13893197963) (lf 13893197963)) (node (lf 860263) (lf 15571083368) (lf 860263) (lf 860263))) (node (node (lf 9961376916589078724614) (lf 3482023) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 31339638579237) (lf 837748701971038224) (lf 31339638579237) (lf 31339638579237)) (node (lf 53331750412361) (lf 7822284277342989189172) (lf 53331750412361) (lf 53331750412361)) (node (lf 7449944145) (lf 130851011411976) (lf 7449944145) (lf 7449944145))) (node (node (lf 117110136283269) (lf 107214463729692) (lf 117110136283269) (lf 117110136283269)) (node (lf 138001528610987) (lf 1144013269854748700) (lf 138001528610987) (lf 138001528610987)) (node (lf 1826967) (lf 7822347338732888768584) (lf 1826967) (lf 1826967)) (node (lf 17114833147) (lf 6789149506826970382372) (lf 17114833147) (lf 17114833147))) (node (node (lf 12886196368) (lf 139649520787582) (lf 12886196368) (lf 12886196368)) (node (lf 7822338331541218279556) (lf 810734800788160542) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 12986944728738600517712) (lf 950350790772703252) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3293449) (lf 2097200) (lf 3293449) (lf 3293449)))))))
set_option maxRecDepth 524288 in
private def p39312 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17cc2c985d72419495e0be855ca4ab1654929c6830ec917f62c885150bf9494608590f6a49f19bc349524da1760092925c7810f5d49261ce87baa47f1dac91f90bea48f164428b85fea3b7043487b4929925624a48ed5245a3662f2241ac88d1069490e417834110e3243443852418d8642ca8f5c92b23d548fe87191d8a47b1dac918523b8eee48c291cc7850f5d48de1708384a46b2204444892b11c220ac46f81e10b421802919d1b103c148c61cb91d7a3ae476a8d6d1ad125148be44083bca3e347c4415522d8f121e1c31a522b8a7a1e1c3925229925620ac86952278bf21e2c1d887daa44b14e42f2855ca44741041858f9ca44314e42ae521f87da156290ec51f08ee12fa90dc189239d48662ea85ef1102235c48d83c10c061c243cd52178c921b5a90ac0c703b1484e29c8558a423238446f519f8d56467a907c15d05e548368f28600a41706f40eb5209871a0f02903c82b125622041e052058cd2480e3248692a40317e407d8c4d075e1bd43ed51ff834a41228fec2e3205947ee37786f10c69208e2988822a3f31dc43cc51f785c6408a8fac5ef2182235c495882b217d47ce2f991eea3e324ac46b51eb8be647aa8f7c60123db235c49591eb92521eea8f4c8e1104e075a8f3c2e321c147961df91e391be238444451e191ae477e4958928a3bb1dac8edc5f3072e1eea8e4c16d239147662f983a10f75475e494892b11020efa8eac1c10ee2474e2fa818905c60e6c1b98877123e20b40f051c3872e470a8e8c91f1239473e2fa83910382078245ec921117a15228e6c8d92181472e3cc9101218122f648688bca39317748e3c5310b1615248e2d1072181470e2f9876b2356247448f892d0f7547061d787d49047152445e890d1046075a8dfc6690fa546f63cc86012203440448e51bb8b5a1e62419c8e1106546e648f8820a36f1d8c8dac8df11c224428d9c39521a646c61df91af905646b64958880a3571dac3cc42178076085a8d4c5e507da156a421c07d108624543fc51a78cf219dc2c351a5a31e1c74011863480df082c33c806ea3470a5c31a486190c220da8d0c66f22f9467e32486d891eb1ac405b82a9054503ce16f88f5107103be077800d01e5465e1079196a33b195c3a7519b8d4a4652427c0590402213c11a86070c1e08548c89194909f08044218845122a245c41b884f042a18248ca519980ce161a8cbc15d063a44f28cac0ab051d464e1e9849307d546464268836a31f083c18b871d05ed225646a8894a31b456c41b518b8c3618a436c51898832119a8c3c4b70b99461620d8024a3070f4c2a183e8a173083c85c5181814e048c068517f8b2e161a8bec6490d2145ee11f8690a2f3192c348406f80de08f2886c04d221945de0e681cb004945d61d18380900b245c40251738bd21eba8b8c8510fde44da3f4c7e9001145be09182dea2db072c1c2516b908624548b4c85905bd1fae3f58008a2cf195436b48f1920a23c2202c3d9097210128b2c3d30c86150c1f55163896a12942e64861922a21823dac5c709851eb63d685b70f6945860358586a2bf0f64202515d8cd21a4a47ac91710b51fd63fa88f4a2b7245442151598412013c32d822e908f19a434847ef8fde211a8abd1550d46215c476c6150fea23b2274c3db00d613a43398422a2ab1a8c14651538daa454635686af0b99453e421891510b145364228867922e213a3f8c7f110cd452e4268802a2930f64027865b0801451e3e587e4a28b0f64027865b0805213648a884c90c7211448b8862898f014c11e44c1898e16d426051438b36119a404c8d510114506403913f920a224a89ec71d05f144ee104804f0cb608b241dc905107544e632080370435239e35d80c305451b7e3f788e70c291b6e36d86190dbd44de1028059046944d6495882aa267193434751318ca61eaa897c56b105e2434463512d8e3a0c6c3a94b15962a1464286912c962b44bc89684fb162944be28985091af544b658e8501162544ae02b8663046944a6142827d0c9e1a3a893c0c30b99449638e864b0e99448e3b291218786447e485890d11094476341868517a1228647f88a08d331a0c5fb46978d32185c34b511b849a090476c50ef8bee43ba88cc4510882161a88bd1170e161c2482c51179fd21c147f55115a2161bda889c38922231e3c3c68634a21f437c0fa8469838e0092231c4690ae2118a886c3d90aae195c20247c98f921f92885c6b50d661732884c59b036d441e46c88bb923e22ea882c5d703aa17fc881c8212203247c46c50ff88da125a87ec47f09e543ee104820b050522d62fc85870f8217323e6c5f90b0e1f342e647f78fee22d287cc36102fa06da87bc5f7082e11dc28e84eca1eb0a4c16950f38f0a43c61498386a1df105c27850ed8f161f5a875c7850f6543a61618386a1cf17d40e0877703c643963dd90e39066238449950e1837a0dca1c1c6bb0b990e061c185cb0701437e0c981c503e94376110868d04fd436e325868ea1b30d5c1df50d78d8e1b3431a50d585ba144c0678138a1a717d40dd90c6a1a31b243678634a19f0d2c1c790cd85c60d02865c5810ae6028423250c985c60c4a863c395217d431637f86fb2101430e1b081b6a18317bc2c585d10c0142fe0c481e0a17b174c2888496a17702d405c85cca173057417b50b78402085a85ac04501d5) (ReplayFast.packedGroup 6 0x229423a47ed914611d220ac8990829055e40c815680131fb400452938eee070494945fd8bde17f299bc18903c317d40f045ff8bde17fa99ac3170e3a4cce0af82f6a43f165c2f2921e8f7b17cc3de50c78bea431a956c5e7255946fe2fc91bea41f083c9075165807245928cdc205233544b632c912ca27b083c89e50ed8bf243b287ec5f721f908c61048230845f082411743fd87b20ff2201c3d908051c9629e872482c714fc0b1422d841208b2115c209045508f6105823c8ac314e42b0455b8a72156a2afc5390abd12061ee848087ff0f641ff440187b21002276c5f709d9108e1ed84228547083415144ef8bee13ba275c5f709d513c62fb84f089e717dc27947db8bf21f6a3e9c5f90fa51f5e2fc87d685f3083c17c42fb841e0bea17bc20f05ed0bce10782f285eb083c17a47d58bf21f523ecc5f90fb148ae3ab922a91eb083447a48e7841a239a86fc5fb21bd07d62fd81f4a663077c2d584d4a65b4cbc65f846708ca148c1ef932d19794cbe20b852108cd4b3628292cd021a32fa996c6c308da1252995c47709854ca6325874d264f188c34852ad8a721d1495651bf8eb246fa992c5f7082e161a991c4070a2a1a1c21d5321861e0c447cb48bd8e7a22f298fd249195523c616d8710912723c4449531d8bc6482a985c73d26154c6e0dd923ea6332494456c8e1115922f629885e311794c5e4608924a62b031c0ed53138376075a988c6e10e194c3e3278692a61b1dac2f18798a37b17bc8de48bd8f3205b445e51c18bf21e2c8e0530b8bc6208a984c5930d0a4bc4300c5ef0c01237e46f88e112224b22983c771236124763b585e30e661d8c484891f123a1e62982c9090ebd4c0627f92da869f4bbc561834f0b124a6e1ad868505b24c0292bc8df11c222241ad83c4869f4bbc561834f25de4a6c56182d90d0a0f14442890d12163f8c56183652586495c2c78cdc87770e3c1dd530382ca4882891c391246615948915301878a2214486890b258546b68d683bca5ff1e0c3c08634a5fb16e42e587b2913f243444f52fb91c6482c414c88d10514be60dd90be925317bc3bb86011252235a432c90510c949263bb9248a3e7175c3bb81bd073e47cc97bc56521c947b62f991ed0bf94bd63bb839d23cd4bce0e28468a5534aa446f52efa5de330a978c8df11c2244496152ef8b264a7e2eb85ef253d4bb62cc9256a5d7031c24d52e98272097c09a52e78b264b962eb925a8a8f14c42a345598ab2487c1f986d8a35f17d48d752e3a372220a970c8f90e214b7e3558c4ca5bb1a1480b52db881210ea415c1bb10554a1e2f09286a5b31c4c96bc90b121a23ea415c68506a642fc415892b120e1d9296ac3e108694b4e0b681d6a5a349bc0db52cf8bd2179c65e83e119814b3628785150a0a32f465d90f7197d208e0b68822a5971c9c5e447f3801223543f952578e92495a5e4c5390bce2f22914c5f524ba48a446b50bf8bea0e8485f52c986a61d8a963c53102ca1522410c8d9123e20840ec529fa53e2b0a962c68925870d4c3b252c182ca031c0ea4f639ec606947f852ab9216243495552af8bc24aba460c8e11181205e4468816915f24ac45752bf8cd21bda95ec5ad0b3e075a95dc30903ad204e28385d70bde11b495b8813102a24ac47f88af11ba13542b185fea57314c42c7816d0e7217742a4521f8a72487a95bc0cf09fa04e28d4c53923514ad61cb83bea56717bc92e91e321b123f647f88fca56332f4957c0cf03b54ab61f98558a55722141e2529b8bde2b0c92e88df11c224441ad859325354aa647089110ec94a9e0dc81d6a54b0d3c1df52578a72179c92b52a38bd21ec2950c8df11c222241e2529f8c02237c47089110b264a761a9929b8d0a1d92919c5f524654a6629c9256a52f1d8c93fd27f12394a5686c927b23a2220a949c39f21cb17cc872521ba4361d8a948c76b25194a3e0bb83290e861d2c31a417782fe05dc012528d8e6646c2945c68308754a262f387b2a50f033c0ea528588ee1732941c5c9098946de2c990c10e7246da8f7c5ef0baa1dac8f7528182da177439c8822a4ff247c484527d904e2384492527b8ee249e63998798a1cb43940f052678bf21f7493352778b6e16e41c252758a621cc42a4455d8a721d242ae527388ee14b28d7c1e1235e0f0a938d1ad078149be0b281d6a4db1664912526b8df21e5290dc8bb121148060488085004946c62f785930baa46f2437c34106e621bc43bc91f10ed21b6495886c98a71bbc6264c51a3be241a627c409118724ac461856a989b1d5c3ac863498971ebc3d886ab0ca21b62624c3952362486a623c5ad23b12f262cc855c911722344454b4b926222ce47f88b295872d2c62481f9179207f45618c4f031206ec2fa85930bae180446b88d91256247c41588a9217e077c1c683a1073603d407d8c53188e31342fc878b24021bd42c084f121da13cc27a87dd08d611dc6288c4b0d86033c24d50bda17a16ac0ec52678efe1f52922c7490bce1eba624cc4906a22d2c9339244a4d31c9c1945267989e31241a88b4b0bde497446f88e1111207dc93352638bde498a933cac324cb0b741e25263a4ba237c470888906a20efa91fc5f5074248fa930c7330ec543361a690cca4bf0d448d9525d8b26175c30052498be6492292dc5ef0eee0e748f75259871e0efa906c351072e)) (q (ReplayFast.packedGroup 6 0x10d401581690e6a1cac206840b00f21fe43f488cb019611c4360849a87cb1a0c56d81f717c614542c585d10bfe237447e84830bd203f465f851f08ee13ac27686e10282455438640fd8d0606ec28a858b0ba217fc46d889f11ae22bc89a89ed13d2102421a843b259a0f9402a80fd00f21fe43fd87e9100a05a406a890ca7b732fc08d931f12294f5e08f81fea6ff330c66283f719761454660858b0ba217fc9bf88daa7a70d2492953cf8dea13ca9bfc8a926f14c5623b84f2a59b10249e752b18cb6457a892c325224a0cba8c9c8b311b932ae2b484d4894313e48e543f799822d8c1fb92ee88d34c4c5f143f79986162c2e8860111b222ec95c8c9b06c246e405093d307ee047c0ff818f221205949588cc30b16174430088d91176028495c8c9b06c24f4c1fb811f03fe063c88481650a8e0f7c2a4872702f205cc2fd851b2372235c8ef88af0b3627ac4f785e91956147465f93a108d21194346868b09424a9c8c944a18bd2170423c84a10b0e1eac62687e4a32717a42e6853d21ae4c54262446993d627bc20d846926fd32ae050859b13d627bc230846308361064346802525fe071c9bf43f795b64b3456d81f717c606ec2c585d10c0223648dc926f03ee2f8c0dd858b0ba2180446c88bb2572326c1b088a511ae44d4050859b0a6217bc4f589ef2212060c2c18585032206349b581e101ea0e341d088c30736331c655877f0fb61bd437786f1197e133c9eb8cbd2326053c9ec83870702073417680250c6a088c1fb8050a7b30af414f827d044600928c9c46102a60f7c8c953d78a4611840a983f101be00929e9c0a10b36330c2e8858b198a180446c88db117622a495c873126de326c2a483df06c20594884858327a54f561cd81c1266d4f4e23293d18cfa1d7a9e7c18912554f3637584d909ae15a49e5c5ab03bd4f2637087daa78f1aac36c53c5a37207529e1c58109e54f06067939aa77f012420053bd8e4642e29ddc4d316961ee29dcc46b09294ede1ef81650ab54ed62e384c4a767031c26253b181ea07d29d7c49b115620929d6c76b273d3cf63618f3ca7570ecc9d4c78b0fa93cf60678f3ca74f22cc41853a58ed647629d1d2ff0b994e863b4877f273e331a963c727258d4e7e37587b8a73717848dc88a527354e760dc81d4a73707549ccc5ab092d4e5e02280e8a72b16a43dc5393853e0e1a9c8c09907ea118285fd13523be311e62390bea71f15ac450843aa71b1c9c910538b9166135a9c4c76b0f714e1e0e481f49e6f1b0c79b53858c96436c311874ca6e320bc458892aa3b30e849b891d8a707150c3af53038eee1eea885c7272605139e88584e709014e0620b84eca6ff17ec2c184070aee105c2e68cbf08d6134c26a86eb01ea4dd4663537d88f612fa9bdc40909a94de639893778d061d7a98fc3b3075a4c7c6635375876607d29b9c4790b994dc6499883303c94dbe2e8873121824db68838544a6d7175c30081bb26d3235c89a81dea6cf477c3dc53659176236430048bf915622fa9b1c86d21994d862a388bb120323642ff47f789a61c343fb89008327064c012535f871a4d763b587baa6b717242795359a57a1e629abc6c30e1d1d5632b84008ea31d5430d8750a6ab486c2a4535388124d4623684d4a69f16ac26a534d8ba21cc49a5c5ff220e15229a4c19302c54d1e35f87aca68b1dfc3eb53438fe62322996c5970abe10fc99653418c9a100299fc5e323f14cf642f82dea677013c32d8230a6731dfc3ea5331a36a181295ac8db0c09497689a88d70c09491e4549252a46b1dfc3e951cb88da134a8e3c67d050d469624a85a90f3546560268400a327031c24b515788ee13b28aac6bf098544e632683fca2570594912511b8e4e1e52887c03f0086156a882c0650b0d43e60b2855ea1cf125426988af114d24ae2f893308ab314e42ac491f840a455a411c5dd104524662ea91ca922f17bc91a44c78416131a48ac5fb221d24362f79104921717448e3490586a24ad2481c59324b523fe10791a491ef0d2c86448eb873e439a474c5ef248d085e323821691cb17bc92e48e18406465246ac63f2325234e125911a91a3094489548cf840a4552466c201227122362cc90f883c717d40f146058bde1812174c20705d108d61018234851f0814147428b840a0a2a148c20505210a36102828c87cf0f4c1f343e987a60fa21f5c3d307d5085610082148437080410d44d58be213522a4c5310a91151629885448c0717bc30147bb8be61eea0f3c5f503cd077e2fa81de83cb17d40f247b98be61ee23dfc5f30f7d136e2f884da89b317c426c44d38be2134a26bc5f109ad0866100821884270804109487d911a21f2425c88d1095231647088c4904f23844134009920a002240dc90510351ff648287fc8fd7245c3f54891922e224241cc917107122ae47f88aa902b23fc40a4899921a22620abc90d02ad22a6486890a9147247c45148a5923e22a2434c91f10d11c5e4958716912f24ac4524875925621d243fc87f112d11d646a84749023235440847ff91aa1ffa40ec8f71039232e48a88ca882b245420a47e9922a1fa2405c91510151df648c877c8e2f240c38b461591d21852465c8e50c29232647586148b5f234c2d748c7919e16ba462c8d10b5d229646585ae914723342d7456b919215aa44cc8c70ad52066462856a88eb) (q (ReplayFast.packedGroup 6 0xd044398833266d51c63999306a8df0e6c866546d8baa4a5a462c8c5124950de41d8806a19350dc8645033962a14ac81952978e664a5aa35c7330e623452a34c7810ea5519e3118752846319641185465809a457aa31c59f0c0151863de945fa3c217faa2ec457088a161aa2dc66d0cd6161aa2cc6f705a1515e2e88548a8ab1e04a29c6590ea550663259418a8a3081410b544fa85217faa26c655055608c2a25c3e10a8d512639c8af2a88f1d8ca22d1b50bfd510e055828aa88316842cf90e4a87f0e8c878543d85260ab2a1dc293071150e614d8634a86f2304435543598a2492294bd29724f5219e433885aa86350c448494338e62163c3b15431a3a21cc499f542f837a178c0ec542d8a36180aa15c593121932f62eb859319794c4e2eb9312922f0e540c48917077d50a68f588d6a84f209c43d5107a20e4ae2a12d1b92399508e28880cf1219508608d90f6a8271774a0990c098971cc43cc46c78efe0f1c62592670f5e1ec436386511899507e99f941da3a220b29a3c727268d506e0b68739069a4d523f6c04701d11b9e05e80248dc71b9c37186df0fd9506632487aca82f223c1f3541589ca14aa8b3c6b122cd504e46c91b9262550461768634a81f08cc142540da17e235aa05c3dd0b99502639891b0a80f0a7c012540586ba0a12a01d3f30c0150061d183cea7ff17442ff53fda3e24302871d0e30f79312e3bf83c718961f5a9fdc47709894fe689a93d4a7ef16140fa53f5a1824fce1cd81c127e3235c89a9336a7df21cc4388833188f24bc62353ed808e08c29f5c68b0d1a18d29f4c23704f94f9e3288752a7cb1aac31a53e38dea33629f0c8c9112a0f9a9efc78b07094f763b587950ebe1be43dc53dba2820f9a9e5c0fb2796135a9e9c2a1070d4f4607d81dea79f47442ed8798a79344fc1f353b984364e8643f8840a707194c200537f83760782949c189252522fe2ec90ff117e15129bbc8ad12654cb69968544a6cb1dc444b53598a924cb645d9304a63f1cf40b68f6ca62316549bb4cab9956077a977cf23061a3c5a967d2b70dfa126a966c64b21b64ad6311874ea48f06240ef487d86e621f44934f3588f6131264dc5d70b26326a661d313197b440c3004c9b922248443004b638e361d3a56dc0b301d11eae454876288d31e2c3ed40cb99863cd40d281a3019605ec3d592ed08d21d14118872716c6175c2c9860111b622a41a793d1050d11a666187ab0196179c79a816516c6175c2c9860111b216649098c9b197a143c1ef91b90bae4f0456d81f708d132ee20b84ea9937032c3d58b631986175c2c9860111b64bb464d921f19760d349234f3581961eac2f385991986488439385931e6a32ec28a8683254f1b9495a4f3599861eac06585930bce1664910872725da326c8d48cbd0a1e174c2ff88db1e1322a4662c34d0ec51d9e34283590ecd1eae0658cc3198a1eac0b2817d16c6326c2ea85930e66180446c8eb9a37247449ac47ab8fce330c66285d5019616642f78b6325de164c30088d911b6237445288a911fa3cd465d85150d064f4c8aa8cbd0db61b0c75c90a50e1a149429686e1013615c478487ab029210a49dc84f2a2ab489489cc7270ebd3cd65b18cc3198a17542c9860111b2474445292ef0fce032c2cc91a9014232f436d850f0d86429479a87270f39424e2d4849a9e6b16648d48cbd0abe0f7c226849d265a033c56d4f31924a331e9088602998311b444b4cbf80920ffa5f1c409239527be2e8858b0a160f849b049eda6ca15224f5c1f513d3043c08a802491df4ed43d9446f88e211bc9a147ab836e060c44c46e991b61b96454875e8d431a8444b46c18d121d7a1fbc23700e10f8e35f871281fb47c42ff40cb99860fdc65d8515198217442c585ff11ae23648ef91b916c64bbc11f80cb02ca065c9bf80fd03fe1b046618cc107ee32ec5b192ef047e032c0b2937f01fa07fc56d85d10a2a162c2ff88d91176152439587310d06151c1f083e30346237447e88d723be22bc46d85310a5632fc77c840907ca1bac66393a1081232f445485150bde27b44f589e913de1b8437486e511964c7c47787db0d8a494c44c87590eae0cdc86b909281fb162c28a85d10bfe236445d8547259e0f8465e83df023e07dc5f181bb01fa243465f80c724391b060b2931f02364a9c0fa43e589b2049c38840cb96c64bbc66183f719761454660858b0ba217fc46d889f11ae477c4f589ef019601cc0ce809b012a022c0ff8683087610249ed40cba6fe2d8c9778cc307ee32ec28a8cc10196047c34183e5197a14b407783e1019e3cd489c8f3087cb330c66083f719762d8c977937f0196047c0ff818f0b1614542e885ff11b622a49e981b70ada15c434188dd11fa235c8ef85e907ca11dc3608cc70fca1d7c39387ab0ed2172c3dd838d023607d23d5c5fb0b9a1eac0f586bf262213ca360c5fb0efe17340f593ce87cb330c66083f719762d8c977937f0196047c0ff818f0b1614542e885ff11b622a49e981b70ae615b4341889f11ae477c2958cbf1df210249d0843507ca1f949c18f7287cb17ec46b88af07ca136426a86e108d61f6c0f685cc87cb237447e88d723be049c388931f2791032e11f85150b1617442ff88db113e22a446c88bb114a27b44f493d3019632f41f285718ae2160c0db40cb8d060f8421e85470a8a) (ReplayFast.packedGroup 6 0x29b45358024aa3716143e982c70fa9543e38e82f6a9fb188c86d54ed807a04fca764d7b8a1e35eaa6ec4fb0a0235f26bdc5050a2a35ea9d1c6ab0da94d5627584f325bf051c29652678bd24e8a8f4c4550c9a010c20151e58b2213fc2ff50338b221812818c5950d061b92817c5050dd61ee449889331166484426985630bfd3f9e2eb91e50c013b76021864d08aa100263fd0551fce1c1c82941958d62195415386d881e30a9402380f0802f1a0c4c4400ba4ce1d5c3ee81950f5a005c005861d0efe1ec42f394dd0ea506563ee819511ff0d8c1e7419591fe17a400b800b0c3a18ac36c92670b720f6401181950eb21d5c3ee877f0fae45f437a90f305f607f43639032962b0bec19649a791fa237247fc0170016499c3bf87dd0f5e18ac30e8759134e23fc1e749a7832a1f748164017832a083c00b89a6803b179c2f4915e802f08341048011003a005c106820904160ab40a082cc93cb109434749a78fba40bc106820f070227941cd81f9134d1b36008801d01d1005ea8782ae8017499c3ac87dd0efe1f5c1e783632a16005c36686f518b2002c363852503fa2c5483b46c78b0215cc3634c598ca6195c3d6400b8fba0f3c3bf87d70dea005c36692670eb20d8ca8585810ae6002c363c46508be0544294400b8fba1dfc00b86cd0fae0f3c36385cf24ce4b7c1b194fd00160d8c1a4835f035e3b4462c8c7f0e723b748184c7f991a4cc463f4edd8b1e4d5262cc68318b13b4676e8257049a098c7684edda3d209741238edca3d347a476954fd8eb21d5ca3a87ad0d564344a7e54758cb20c843a952df8efe1f742f3924525bd40c65a98b59069a5462366c5e90d9a1ec27c9c32f18a7057417d4017a4ce1f743bf8c5280171f743bf87d70dde499c3ac87570fba1dfc3eb8c4d001643443d6865928e9002e3ee877f24ce15cca0c81950eb21d5c2c087d7079e0d8c15e823d0016005c03186f50d8e17a4a6582fb1f2608ac19086550f593e4e1e78363158607f42948467162a3e4c77c825d206154662c9850f288d545e00f801301e1545656c8b61019e32baa89c68314c554462598528a9fb1954a7e822caa1b0104a84c655045954061ae83ce832b06543ee94dd86be0f3aa0dd34b0a2a143c52e534b94c6140453b51318b164d2a802c3691fa5278e40b88e2832b0b840ca92770bce173c93387590fba0f3c0fe834906c607e4a8589e3210e0b8ca0d49e3a00a278c3429130a00b542c8028c5522632f2c62e93d507365374805500590d633cc5788bff05b640124f1cc55261233ca09ec0cf0279065693385730fba06544f1820d25be0f642ad87dd2a11278e170838124ce1f743bf87d70f621aac2b98195226254042bc85f913c64b7c00f83dd0b9a07e40e749e383fa499c3ee877f0fae1ec43558573032a44c4a7e801d041254344f1950f8da6543aa86c2e107021f743bf87b12a1a1b4c3ee819524ce15cc3bf87d70f621aac89894fd05c20e04a868209003a07f4a87c0eb0559543617189e4a8371a146348b4f18ce164ca0d550ba8321a4296fd2670ae61f743bf87d7032a1ec489892deaa1306941e75507824604c407ec0fd03bd4e5e85d9396a263179c3a29131242524068dc8900a88b51143b2500587364012a82c08b004947a61288f7c90d7164c34292a90c010c4e18991e910d5540e85d94b501d154060108023189953fe0228180a9fb00440098c4c83b750dc85b41d383a616840ed54fb8baa53e62c98600a9ef05948d454f58ba617faa79c5d30a1e17faa78c11702220092a77c04929db02cc07554eb8e4e487a85ec8d9114a46e42eb90bca9d302dc07554e78416082414054e58e0e3ffaa71c04b009e156aa70c3f308c951060c4859307425104a6fd40d0c014cc62c985152662494aa6ec593105e44d445488d70eca1c2c30254db8dea43d2a6cc38d266d535e41888b3105e17d407d84091132168c26a54d58dea43b29e2c82d019e17849e254d3915249529bbc46d0dd6126c9bb87b8a9a319443a746c7879a499c3bf86c70eae1d64a67d0d10f6153363a786570ab5532e2db85b9070d532614982aea1c70e8487192f898a31dac3b18c510f71531e97f8b62a98b3474a61d29319e553063bf85cca97f14ac8d48528a97b13c42778583297717240fa51a98b2e46a2a5cc6af090152de2cb8466a96b0114024855aa77b0e1c9de8380a967192414054b1846e0b32a57cc4d0fb152b6082810700495136023944ca95748b4a54c7d518a7314c3eb54a78c360bd29fec18903760e849fe81e0a94b1ddca2754a38b8e12f2a50c5750b061192a4fc65708c9527616181f4a9371cf448549ed8ba227b2a4cd3a107cd525e1198344a69307149a4549585260acaa49c5e929231b4c3d845498b16177428880cf0bfe243446c85ab114a22ec24d93470a91523e36984c4a6ab1ce49aa50c9a57205b4864548d89ca14a2a45c03d01d5522623684d6a8eb0af4157535582da4d52940c58f250151bea37947527a9521e1498380a90b171c3eb54838dd61ef29f3c1cb05ed0656933877f0eae1ebc9f387b0832706540c9548182da177439c947ea5eb4bd443b892d249151fe2c79354a8fb1dfc3d74c4f8be2313aa3dc73124354e3e2f88409271d51de3619476a8f3033c2f081d8a8ef1dc43cd521ba4361512a37c18928dd51d64198872a8e7)))) (q (q (ReplayFast.packedGroup 6 0x17e42fd881d179e0e7c63d481d8bf217ec1c8839317b918de1d0839d180912162fc857f0ade2b544f09201036d0db602b8c88842b0e6c696402781560a3a003cbd5090a0bf47278007004e00b4109883722b608541b682b71bce322c6dd8de486db12145ea8e4f000e009c17e802d042620dc8ad883910b60854154836c891f17e43f2436d8bf20db416f83b7103a1f9475e436d824e37c41618e86842b01cc10082af055a08547438c8b0502123c3558c8b0bee17e437b865d06da234438586371c6d123e6e78141091e37226e7c11f026637262fd85f70166047402986ab0bf21bdc32e82351c6e17b6259948c842b08547434027800e393c5ea848505fa009c15782ad1d0e17b46458e7e8bdb37142fb85fb042a373c6e480b30bd9373e2fb84b3029a14a26e4c70b1c8a37d44278e36842b1aac2fb85f90cea1bda013c00717aa0bf401382a91bce322c6f2863b042a20dc8ad8dbb9b760af46ed4dbb8cc608d402c82c31bad009e00380271c9d20762fb85f90d6e0af437b82c30cba19a41b687071bf236b471e436d9c7636b46fb40278bee17e47418e870e0e1adc37b86691cfd001e5ea8e4f1bbe001c154802706da1bf440e8dce907b38cc15c8e7286db0db437e8dce86db05341b6481d8bee1bf4380836d0a56116c75540278552009c1b6c7030dfa3a8a013c2fd005a084c41f87ff016e0aa4013842506da207408f814300fa1bf402a8df8903b17dc294436d805a17dc2fd80e5103a01f437e805300aa0db240ec02d0bee17ec093807f0dfa014c1b6c11d1bf1009e2fb883d01ca14aa003cbd51c9e377c24282af004e20dc41f915b109a22543ff80071cee191c01d836d103a36ec2168e7b096620f26ddc5f70bf60f9c241883d1b76047c09381331bea02cc08e805300d2322471b4dbb80fa1c0c0028e451b6b1a94147483d8bee149240ec0730bee15f42b784610c6f12cc0a7852886db39dc01d86470d7e0db43818637096603942fb85fb1c8a3724352919b051e37d405295348c6f17dc2fd87030a4a39146e486a523360a3c6fa80a50bdb04fca9a436d9cee10941f483e70a6217642f68e430d4a466c146828f000a02c40578c890e06126c453889706da39cc6f882c51c65001e01380490972194c20086370e02001a013c2fd0426009c10a40078ca6012425c84011b761a9420282fd106e20f4426881d051e000c003817d1b6918de17e87011b761a9401686372322084a31bc2fd005a084c41f87ff0e0218dc6ddce47089a1c0c7224637884a012414780a5000a01f401bc11f01d5001e02484b9080a10042a080071b7611547234007851e001c0b840278c8a18ec3238637004e00b401b8e77097210046da910d1d5e3b746e94db59b6a11547044db1842636c410a4dcb8f4a1f7a6d8c6451bd218ec6f286471bc200b401b8db11b9637629d2c5f90fbd381602c8c88987317dc2fc85fb07360e7461c4df38bf217ec5e683a118d937466308bcd073231b26e5c55723d136b602c8234991719a42fb85f90d561bda644c6650469321e352886699071a94a994c7d8d9618d25eac4851c352b3602c86630469121624282a51bbd12162428dde8abb06ec2eb81d4891f17dc566850515a11216727821d18fa321c242848f28821572247c5f70bf2322c56a814f01ca05042478c828abb17dc2fd8bd5155a053c072814117a6123e27c8df4890b321c63e82ab043a08a411385ed0bf217ec2d8856f192a2f64568814f01ca05046408b591bf236b46fa848b090a123c0dd8df322be0e8499b882d2372228c0ea876b02ca15746494c8798fa08746438c890382372c1cf81e3106a24d49244dcb8bf232540e0839b0b2617e464a85f724ba322a647c58b27fd322610e85f70b7e16f42fc85b10ade322464a8c8b18da141c1c4838706320c6c1c69221031237446484c89855608742df85bd0b623224634838906361ecc0c493a519253226155821d074217dc6448c650a0e323c63585d50ed650a43014c8f8bee319428385bd0b621ecc3a48c670b26174492e85ad289d32262fb85bf0b7a16c42b7838906320c6c3d992211b9632246478507031237462c593ff23e207926e5c76b23de15948ec4c87855608742df85bd0bf217ec2d8856f17ba2f646438bcd07120e1c18c831b071a1ecc9108dd0990f17ec10e8bd90bee2f54283946498fb390c10e85bf0b7a17ec63e814b1b9604ac745943f1c0a321ca32cb330bf62f640de85d71042180a643c5f70bf203ec6458c8723e62d52745c5fb03fd38162fb85fb179a03ec6324dd197ae2f6c2c591ee9b970aac2fd8e0503fd31f67218c7d055608741148e05024e373c37e87071ba2211c6e54e05876e02ac43386a31d0531f62fd81ff0556087411482270b6215bc08f814f01ca31f4190831f2442457c7418dc51cf63a2c73b8e0500aa122ca914c7d8afa15fc2b781b702fa51942308e831b8a39ec73b842d091631f2a9ac05f023954ce055886790ce0b7aa98c033042554ae8c8828e9cdb54ac7368e4b04ae385aa97c18907424fbc1a3552d86163e8aa95d52b1cb2096c708552b84a609847114ee584ae097477240d3806a0f9c8a080d2aa5300b485b5527806642daa92c44f2291219e433828eaa4700ac216916500fa548643f8800aa3f02a4147525d81f6141c92e81e2aa3b102427f84d494d7) (q (ReplayFast.packedGroup 6 0x37940dd88eb15ba32c42eb860311ae44d47398e9581f6491a739cde51962175c0038cc9023e23ac56e860311ae44d42fb85f925f2336a658c8eb1b62332408f80070bf2339456e85f7074214ac74a48eb9b8236c466480071b6e2b0c2fb85bf0b7a17e4050827d046632c46728cd701f623ac7398cb49963001c6db8ac3014215fc4468de5037633242fb85f91962336c67080fb2182497646b8eafa26a491a658cdc11b62001c6db8ac3014209f4119857f111a37940dd8cc90bee16fc2de91f3196239ce1c282e12a5d32c66598cb10742386e2c5925c9bcb001c2fc8b6d28822dc26d8cde527fd332672784051c2e36dc17e82df10ba20ec70d95311b612b762fb8add1992335c2818cca9993141c28b8cc895bb17dc5718adf09fe2b7272fc4250a5510169ff8de5080930e6a068602880b397c2028dc127fe001c6db8ac30bee16f42dd857f0b6215bc3d987490e8e07f40778c39036e028401e852b080612f261cd3ff000e16f42d884050f6607f406385bf02ca0c741c28e471ce617e42fd8c3917e20e745f04c398bf206ec1d08c3915ce3394283942a880b37049ff83cf000e36dc5618e5f0f4a0cbc02281a3050e09f4324866f0d1e15f42b781fd25da3abc20284609cbf37049ff93a5079d38fe19786511c530c9438e874c9c130e8c47a4dc19d260f349ff4db7a7fe36dc70483cd000e38fc6dbce291b824ffc1e68db69c5337047148dd504aa397a6e0d3ff28520f346e08e5ea85337dc73653ff9c2e001c0655201a88231ea8a7c0490ca61012817c045065d021e04393e89d7b296c5299441136d3ace6b98d6f2882306a6a2cc750e6231e261cc5f70bf230e46a24eaf8bee5442755c31907093a8e16382849d3b083c10683889c2f385c7494e878d7a18d2468c20311a1218643082e89c7f38fc72f8241049609347148dd51c6a3aca73dc0472a1139de32780470459399e0a581fe9cb34a848604e53a32254c2725c71505d1391e2fc85fb16c22cd49498b709c8b1ff44284e3d9036214271ac64f04f238ce020822c9bef09cc6fb4e1f8ffe20fa70bc3b7091d384640581009bcf16fc2de90f0800f001c7274dbb852e0a5471b8dba9b8b2d1c31bcbc328822f1a003c637000e379c1148dc504c638441258e329c23001c11f8e431cfd36ee6dd823c9bcf386c12a8dc49b8f0a5401246379d2618dc3c993a48c6f18dc70f83cd0c6e387c6f385bd0b7e50fc2d887af1b8e0f1c74e4de79c3e001c11f83211c9e379c70d8df71c79370611f8e290482095c71f8df71d6536f6236876b205d36de6e08db71c2209646de4db784be094c6db4dc19c96385c12a8dc09c3f27840034df988b6028a6f4ca93155651045534dc78bf217ec6e38d51074230426e3c5f90bf60e741cd8c4493c308fc7278e6704c2097c1248e7f1b8a37dc719463793c218dc2fc85fb1b8e0ed47294dc79bf2278431b8007047e17e42fd8e35035e0ed46f48dc70cde095470f82290d2138d66fc89e10c6e17e42fd83b5000e38d412581af1b8d37e64f08637000e391411f85f90bf60ed47298e6b0492097c6fc4e459c9e399c1308e7e9c6f189411d80249b9319bc11e49e19c6e16f42df829307120bac1078007047e17dc2fc857f0bf615bc7228319036e07fc6e4814513c21894315823d28b139161498007047e39b415791a11c11390e33786909c6f16fc2de82930712001c2fc8317062a38dc3f18e5f1c5206bc12a8dd49c7b095c73f46378b7e16f41c690f10c6d38ee14b82ae9c6f16f42fc85b11c5f1f943d749e18b7e16ec0a589e09c572b041c88b028c6f17e42fd89d5042b18dc10a8c209c4720dc426919a9c1f464410d4e099c12392c70882431c5538267048e0f04a638ba704c2490482385a6fcce351b8e37de3378df580c608f26f9c6a3051d37a66e382631d2d379e70d8e4f048238ca6f0cde11bce383c12b8e3a9bcf09341208e229bc3384472c82471c55372e05e8dca907b510459944858242015403c40079bce001c0638485107a0ab410e85bd0b7e50fc6f08e729bcf12146f2c3cb1d2520f641e8485076e001c73982bf05720b041e58e5f1d7a37ec71f8e05229e45ba6edc5b10ade0c6418d9220907b20f42fc85fb1bca376c1cd8de5890a16f42df943f107a37ca6f0c5f90bf637cc1cd8ddb873a2f7241ec38d052a121410e835d1b9620f26ecc4830a49372e2fb85fb057609f40a29534907b001c242835d2a02087406382b7052a08342de85bf287e17e441e8dd9050e068c6e5832e9bb309cc32482370afe15bc44681b702e605e46eb8025064e18bc6e7c7a50e99322e2128524907b09fc64582d4890b001c06384851b9e0ab441e829313a920f62428007018e0bf41568e7305820afc7438e1b1be220f4a98918d1c09375e107823718a618bc0124dd3847209fa6e7c007090a3a2c08f82fd091e373a6e8c5911aa9373e72f8e2901e654c24eac3970bf217ec1c7839518252076a1b80d0890b16fc2de881d090a0c54a1d4485903a08741138209000e031c2df85bd1b9e0e2418c82eb0b7e16ec2bf85fb0ade07fc6e481b7023e051404e80c5004a12144ef8977134627542eb859129bd373e149881c9b9315fc2fd856f03fe02140db4dbb803218d25eac80901a127860a29201052a031240ec21d103a17e42fd83b51ce520762fc85fb1ba2) (ReplayFast.packedGroup 6 0x57a632982aeab8f1cccae355d7a5fe575aaf3c8050ff5159e2b388a2abcb1dac3b88d2cabc70d443b155e18c921a3a421c8d100ae210aaefc7470e8247ea3eac7e70fa957763a29220abb71d1436787b2abb30a2415655d78f621ebc39f90d0a5af1d8496b870ca39711b445788970ace472aaeac0472b094ad630b92b4aba73e5c80f83051ec921f643e91f8aba31874317874eab9f469c11e55a18c2e5682ae6c6250c5e1d6caa346278c3e189c34755cb8c3a189434755c9a8b61a3aae3c7311a31571630f86270d21570e11b9128a563013c95848c79132231aa85d1bf2a15186630c86210d21570618f95bf809608baaded3ef07420d02addc223065d56e622d8696ab6f08741974f939f260c9aadac41b22fd56ce104820d0559127614393eb2b55126624c859d093956c61cd83a11a9d56be10e82acab5b1f74abd55ab850e09f433790daab53087415b5341889a4d0293ac58f24e9569e32495a122f9417e7f5905f0e06415226fc4df0b99569632a822eab471ac436a55a18c421b52acfc41b011e1192acec2370501566e07d84d4a9a35644a68559985561b6a82ccfeb20b21c0482f55978092457aacac71d2ad5564e32886530ac1564630d86290da94d962fa9364ab1f163c2ca8d82ab1b4754634558b89f253d2ac4c0b701d90a6614c8386ab0f1afc15955858cb208baac1c349079d5606328874c81030d041a282e90cce0202623c82f188d55fe39382e1065155f620f84f2aaf71dfc3d855798bee105c8bf557785260b3aabac119004955ce1d290ecaae344048fc5565aaca246aab7c227056d55b61cf93028c2b018c0514487a3a222ec2ef858f0e6215142438614a6db142c1f0936d0bfd55ae32c874eaad31bd43ed85c72acf13bc27984170a5955968ef935caac717e43c59127070d121e2438794887b1a2421e556184120c9204cc099044609f22acc5970ab1557e112832eaabb42e4a87861b0c521b643d9555ba4fe1d82aacc397071e304a891c1c12245555e16c8ac2aaab0e6491985ad23ad554e0e08391235d55463cd90938b3e424a8f5c399078646bc44085ad23d5553e39986c30b7d46b61c991ad2851336e5f88cdb01f62b9a90dc34d243555363af954ba4fe1e52aa4d5490e661cc467f55499a061ce46b8554787b614ec2c355458ba617f2aa1c0dd01c60092aa0c2eb2a7f06340b1553d832201c2a9dc1072a73106c1fb5537883601c2a96c64d22bd47063f391c0aa47144c28784fb1649185629885d91145020e4c78991004902063f88614800302040008082aa331bac3de8b4b29114d960e09364aa230cbc192871d05f5542608990fc853f0a7c14980eca43716542ec83e10e72486a9c0c10d0a424e02a6ec7770dd64eeaa3ec75705ed51de36186830a1a11b420487f6a8cb043437a84f0a8b317cc8ef88c30b4a1eeaa25c5d92895445e2eb94de98ff445c63f544f8bbe51da8e9c1c123a5494e3ee947ca3b3164492949198312476239ec73d123150ee1ae8cc89c6f082c71b54378a0a5372a15c64b108d3b9612d8ee4a2631744898539184aa54a29b7c30f2a591c5e2cb93908a6f162c9b741578a6e055a29ac5350e2d11d61eb8474882b0f5420a479d8cae1e7210bc66922f903c605b80f08403080410b48d5806a23529b0c58b0ba24d82956c597255950a63bb83930f75504e3c29244a80f0bb491553a585c20ddc14482b2a6ef163c923536982da504a9abc5fd0a2a237447e8712a2ff14e48bf44e789fe102426940bf8b9a02fc273534d80ca110c21150e788da439a714ce29065d3706288849d1b82323a923d30b0b5a22f2850c1c90bf61e142f485cca13f11b4a8e4ee18752002a739c3d907b6189430e85971ce53b4608684f29d37189430e86909d2f13ec9bb4e7388be118404f86909cd71cc48574e4f8a4636da723c3d90c5e18742cc855b242605f43a741998332161a70dc9df1be302846ef4de5a13e404437e90a09b63174ca8c48d39da236c44698f8504aa3b826efc3d907b6166c232437d86fa17326edc7850f61372e6e584f90a16297a6e5ca6909fe29726e0c8ab11b936de1ec83db013a166c2304db19da23bac7c682451f6920862e88821191d332610e8286996329cc53383e115052b7610e8326955f144c9ab49e185260abc18d838091d7033c5f3479d8aae100a3cbc29304520ab2359c6690d6618d22dfc7970b3e1e722b7c593269910164f093ff1b8207f44758405000e17dc2df85bd0bf215fc2b78aaf15ba0e1418d8319036e38d40c48cb119ca336c6708b7115ce43040dd80fb26d132c61d08e6b1d361d7474b4add8bf232e465a8cb327fa2d82557d293038217dc2fc8ce519b63384573839b1c3527866e088eb080a001c2df85bd0bf24bb40be8ddb06520e143938e47037627849498ce5260e339a4f0ccb9247e32da475c0070bf627844758aaf03fa4ffa4f0c0070bf62cd2475c0070bf617dc5f48bed0a0e001c2fd8bed0bae180c46b91df11d6001c56193ff06be2782475d3ff06be001c2fd89ab0bf22fc420282090b7e16f42bf856f044649245f08387070a0bac18c81b70116501a202c0070bee17e42fd8cc911d62fc45f68be9166a175c283860311ae477c9248dc11b62001c2fd88eb199210146db8ac30b7e16f45f083871b9637c46ef81231c9d23ae664811f000e))) (q (ReplayFast.packedGroup 6 0x164cac7544b8b1a512a8aac59522a936ee1058dba87cb14241f255038a72540ab8bc5950d81375e0ae8dd6a9af140ca6b5715a7861f62b89c4790d7955c62ea95712c595c2e2ea96beaadb477cab650e583124392acdc0fb0a0e5c2c30285a10b3a158c0f193a72b355c462b288b6ae1f168430148b781f622dc26b4b238c064304591570d8dea5c1a9e5c0fb0a0e5c2c301838d11ae1f6c89a88af0dc24f2a819c51720655c2e2838603269e235ab84c6f309e55c1e1d78468ae0b1dac1a59230a6af1a1c9ab570385665694156570191ae180ab7fd1f10c055bf61ee83d909893d163b5879a9e233c440968f44adf714fc29e82f6ad931bd4b64557d88ee55f2b54c5152d51557e1ae955eadf3331c499534f915e44d407d81e503c615a49a756f781425bbaa32c52128c95bd632a821d0db15ae61b096b8ac170d84050960aade719c43ad56f18a1e424ab77c59b294206dab76d125050d5bae2ea927a99930d840508cc8add30d441ca83c2adcf03d4a8e4b238a0a2c8ab72c47b0189502e29d940aadc7068c14256e186b657dab6fc7311a955b7628d8604adb720eca9356d9960a141c6a956d78a2a146c58256d58d061c32b69c51709fe2c22b68c61d0c5e1d4ab67c53d0ea524ae07d850712551d9e3b38c60aac3083cab056cd961e4bb458556cb811a4422b64c10d0a3e5b1e23b84eead8b1b4c3d956c38e723312b60c7710baa58b4b5fd1010f355af62e88544ad7714fc29e82fa922f08dca9e41bf922e06fa930c35724c15ae60509108ad6f01cc0db52858bee4a12b59c50701f632ae45791350b5a16a465543fb87f6156a98ac6e1080e4c529e6c0fb279955d60899574a7975acc28393caad6b03ecb5a4f49824e3d22b5ad3cb2d6715a426c56b185b601dc775526ba4d61d7ab57c6f519755ab603b843a997711dc28e8cbaad570ebca544fcb88da3e9e07d8caa9e0b3c147d382451f955aa62828d52a49b15ec0c8924cad4f08cc37082d0ad4b0d34a6956a383764cda883d10721815a863938cc4ad3f516c3484cc38bae330ab4ec2e1068d5a6e33e870cad33164c88b5393a2ee4e4c01256978dd62e52b4ac7650ebe0c3c0eb56938bae4c22b48d2210ac2165c8a4568f8a86125287dc4112685189e31390faad1b194c8af568b8e4e578ab44d1d72cee0efab43c04b03015a161f08a6e8f3b01343ce555d82ba5572b41c5150c095a062ad8755244159fe204903311ae22bc25052a9a5522392a31d463077d21ce0b98872a013402c3e39008aa770274a9d54638b26518ab3ec59b02f60142b3dd26f2441518e440888923be4844a31567983760762141c361050554ee0c8953aacef220c8dc92bcaceb47c447249a7934e1c42b39c227055959c6125836c922f0d5c2c98916acdf1a1416c8710a8cb105ca32566d841e08341c052898e924a22b35c8a111b94f3e3b893ceacd3059498e5667915216543af5665ac2a24248e8954eacc70d4c5a8566185a6597e034823cacbb194c3289212acb7059498956598e66331245bc8b7106a077aaa6c76b2a99595e10e94c8acab49f43cd51578a3e455ab29d54305595946393855e9aff14542828d7eac9f593448846e58dca24bab1bc3592c6d593690894faa3331cc4983406b80d64662b25c05f00494b162ca92c4ac6b163c39892c887830f0497181d8a3d70d448f54219805a0862aa0d2712851518ea3187ba90e7072caa048638bb61ca639891f8837f58cc2c9962d11c6222c46d88a911ae21b489a8351072a06244399635218e0d143b283c303ca1ca40df80590cc609341748863046959261d7961c87f31d2c1fc8560ac8f1d0c39256458c76086ab21c88b1209590616e83c0ac7f0ebca43563d85d2182c10d563b8b1e1cc4af15639a1761202903d4b501d501461fa910f296a538c02841e1a40e0782aa8c6c30bc6033c28981d9104b209441488ab124e55425f1c4f717c549d62ed9274ac6f1a243b05121a2421d82b19c351189121ce0c4834110e648444199632ac6b578c4838911226a4844b19d0c70b421802b18c7510b8e16dc5b183f90ca212f2b17c769236158b62ea8600a88f164ca23562b86ae585416c92aaac5315943b144e189c2161ab13c5930ba6500ab12d46f171946762ad919d2441588e1a883c4a34b177c8d25621a4fa07623d5c5650f55587e27485869047163c39c8822a75f033c9d79478ac3b0a4ca6548238376208ab0dc35b05ae0f0a9a8c4f926a158662c98351122d585e8188920ac2b0d64afb56138d0a1a0c637560f87c2583a996c5d907c21a0c99655ed88da57b2b08c3612b6d583e2c785d90a894f663c583af08d24f641c3560d86c23322adac1912b693d1e78f8eed02423d1ab05c18322115816b02946b1a3547ae0c491eaac13369c9768d1ca93f22a46234e298b3602841b0821d0ae238a41979125293d448e16c868506b6448a996c5952659581e8c28464ac0b0bf4a3587391b49580e3a387410c6958061ab81c1072258042b29232ac030e441ab90d90f5622128dfd1bf0d1d57fe3f78806abfb0d5c91d55fb8cfa44e2afcc50d25a94bae15782ad0d7e4baaaf4d1492bd21002aaac1892aa957de3428760abeb44843b155f38f16558c1c386bb8d761202af8c4fd21fd57be1448374a83b50749ea55ed89fa13528c2c3db230957ae567873115a5) (q (ReplayFast.packedGroup 6 0x5e2e327969eab7f1964adf57898632483ab97c6392e5d3e0e0e4878b07620e1a470d15b109a44dc30788e09e0b5e247c182511e095e26108825d1e095e1e32486d4af0b17941f684bcaf030ecc08d87db0b8e172c279858303e95bb615680caac870a1c1428223046e4e4a478c68511e158e6294921f0a5554ae05a80eaa6c71a8c55280a92a554b4e99092d2a52f083c106838a90f3125437c84348f571dc4399835705c61eac2d09279252e246c2b293628f570dcc43787ab10f1542e3e582d0a893555c06553b9869a283a969d2d318014c86399873918794c5e8a080d8a5a71cc45fe44dfac721732223c4df0fad01962238065084508663228218a49b082c10682d0a367063492644df8e6251220f9c1f309bd19ae33591190d2d43168d990c520ee1be483c51b3a0f6420c38290889f2f1cc499f931724e93e4601d93b907cd3d963bf950a96572cac7b243039f2e0c0c1868f909f2f3e5c183901e96574c848234b29874a002a593c08d012e2c5e012917705312c2e1a591b295fb17749694aef8a125c6a567c5e90da643aa55dc2711b912abe0d9819f0b0d2a96320952692bf1bac3b58aaf26ce23e23ebcacf15de1f5c5858afd154a2cac1d2800b16521ccc4af875121212a963eb8b0b154a2c9c2c981f9222e2aea567cb17159e2a94b498b26962f1f5c5858afd12be25861d1950092bf2bf43eb8b0b12c2257c0fc8abb03120f2c1e68b27154a164ca20936b2e462cac07a88db0f161f74454929d159e2c5c1a68aef10e657643399393246f025491b4673811608dca9e82d50ce644a2aecc873014248dc9c981912a7148de0bc82232dd92c5e3eb8b0b164e164c57e81f9157651045958aa52e46236c454929d159e235c3ee8b2910da1e2c1e683cb031225844af93310ec61d9458b87330cfa02845778285050e08cc11b8223068645dc91b54f5837a50bc1ba9403818e576257ecb2715fa500c59587d707522c2a57ec7d71616500c595800b16522bf40fc91f11575500e57e87d716162a948f981f91575440688094f4a463175ca0150e18ee24382570d64311c51f5e593961915760d4459392310b261804471888b0fae0efc1c78afd15c25dee0e49780a4632c9c2eb8aa4a3df164c8f747d796521f5c59590dd8ed62c8e1a892308faf2ca4bbd83af0f162c9c59485d5076e25844af978515762c8c0c788db270e22a43f3859306a24c243eb96ab059249849988acf15c22bbc58b836121b95e160df8b26aef75dec57e5783a67e0594170872706554dce9b98634af030eb4879577f92265df6445964caef72c9ca5ed4bd2c9b0d4492c54bdac9a2222591c603164613d4a5e487d8ee221f290cd3d50ee244d490c556dae6a235a494c59312514bde97b956d11ad4fde9fb87daad03484447250c38af615b4861510fa21e5a02ac9c0e101ce00929f0c3d327c145c68b888e090c31824308886104351586ac98561244212e42cb93be9d0f14ec29e85c10b863a1a013c6a3004d5de6245842d07cd5dde34b864b266a0c5c38e869128b6165c3a9563d90a220ec432963cab2f1934acb57758c9e390a036c06f047a01b42c357738746521abb3c4552ecd5dc61538e34aedf19ac348576d8e321c84196417182aa05c270fc02f1c3e01f2bb5d4ef29da1182bb4c5cb03e952f61d986f5023652f2bb3c64d0d2946162cd9185004a023423043ab8756002a7e5c8af226a06ec7e540df813a166c2f283ed2352148cb3e846102ea461406f937c82df05540b75765848a09547db57639f4a3dbc182902caec33c042189074aebf1064232431d863a42e23a7c64b0e9d5d7638087072161546627d9518aeb7056c0e753598b1e4d62bacc8d70dd65cd292ec5d703764972babcbdb0d862f4a92ed25d0c055d562e99444aea7272c4d7834d2ea5387e70f8200a88b164ca2257538b261754a22455d8bae15748dc88d90c0551b65ec8bcb17b651b45e65751a2b208bc3278464accb1cccb3240fd8376164c2eb80fcae9f164c9b5574d9982278c09c549d876207249d490ed0b0a5272a90c63908620004a9083e684575694159822aae97440c98e46e98b261a0c37485fca1f7103c87d574980825d1e327822eae8b14fc29c8180ae87405c3ae901cae835d0480b86ff20255d06381870121455cfe38e82f483cf07040c4839b03cd24062ef80cf120250baadfc3232b7d5cf631c88d107ce2244422573b8a0e566ab9cc0bf27ed43a60e4878b21d2489a94cc599253101462cb80509f4740ac7d182ff208d5cde2c98604ae6b22bc8ef84daa99b16642f294cd24495cce8609101267d5cc6809905704a63eb2b88c3212b095c3e12b9526a59f3e247cc824d1efd3e9e45791351f4d33062e985110c052d2e2f885d31981136e9ca84d683cb141cb8d88d72e1e5c420f1c1e503c615a42d585ad09b62d2c3df48b788da13f407d85e1019e06ec0ef88b7105a20c44528815259d5cbe21883e6a4e30e5c93891dcae5b0e540c481bb03c15cae4459258ae530b74950942cae4f164ca3651f1a7aa47c4a7d5725871a47d2b91c5d70c015c868bb9284ae3f0464abe52f783821ddc97b8604ae3b1bac696571b915e44d4b5a57199166158c26c57118c0618142ce9710ab371754301534f8a0e4d3c46b959aaa73023ca9c5559872a5562a2bc58b28ad5af62c596bcab1f) (ReplayFast.packedGroup 6 0x29dc2c98762a4a7263453b85932e465e3446d502194ee27b62c9816513d93f862c989ec9f7729ecaec935c845f288c1178a7903f226fc8f88a76845f29dc511822f14f6240c2eb898c845f08bc5088a230756002c3bf87dd137e0e3492281c123ea29d27caca751e6f1c9c17cc5992f5d08be511822f14ea0bf417c95d11e6d0be6a3789bf07560be279bc34d14ee5c9c53c85e724a60be679b8a7a845f008c31782fd05f2288c00986250c3a00642a087392da20d34171902106c6276411e822f1f763e541208fe0a18f09e4ba44f37a5ea26324aec48314ee175c009862b003e18740c789bf0376431c4ae80eb019e5f6c28895d9072a0e6c5228a23165229e429486d51e6d431e2418a772fbe5f8446b9135218e07f452257e18c0629dabefc4f51b6e372abedc183131a4dfc416977da3725ea29e2c1bb278a4dfaaecc3a114f555b64d189c72d2625caa53c5c30b7a161a980c59126014ec60dc93b0a777179c9095379829e03ba9b3c6510c6908661868218a5b709d4b8852738d46547a917c4af01d547860918f54a30b16349bc43e587ca4b6a7dcd2112b353e063bb87bb23c253e2777c1a9241e3bbc7ec824b1f7123b6101866511d93966a53822e99cf3b5c1258f8099c70d4ca224cdf8bd24a1266cc6eb26cd334e28286eb2ad933361a880ca996f0e5c86c4ca785ba0e5c9f1922e97df0d8c561424384863fa24f1c5c9097915764f18bef0aba2b960fc80ca8abb5f8457282dd0ab92dbe439836113d205e4bcc455d86a2157472c8ce293f75df447149e396de06ec2ae8ce32fc22b9486088db1152235c89a85d10b1615044fe89fb03124be49ea90d323ea4dac9e88ce7196e032c1c680f519b21e2c37a90ed08d25b0c2c09309194e0f3427984f115865764939455d99c65f84572855d19a6330446c91b913c651e45b749e393c62fbc0dd8b6e8abb278c5f78cdf277633345b781bb19c6175c8d4817502f605942f283ed2fc22b944fe89fb2fb6180c2ae88d7018e44d48c2851d1d2a3362bedd7e115ca146c67149e383f2278ab0fd7db1981278e0658ce32fc22b9466f8b6f0bae587c4f18ca726fb0d2cb945185a6fa4612881c0cf1982440c0e949e399c65f845728b6f031e4eec666817d23524424b5c8cd300e6555c2888cc113c604f2b0fc3490196338cbf08ae516de175cb9453bbafc22b94671903311c6222c46d88a911b2229467185910b325f845728b6f27762fbc0c797df158607e4065961f06920d8492c8ca7196e4364af1838d0e4e4e1c0d2811b0abe489466c83df2f4a334ab0fd3bb17de5f7c56181f90196063c471888b0b325f940db80950116587c65388e311160d440c789fd13f649641df8cb7071a21ccbde561f8196063c67197e115ca145c21289fd13f60d2c86c925920820e341cb8cb7122a339c7c1811b0542587c29357e581965f845728b6f11c6222c46c91b902ca05f40d18ca706960f140e9812d1de15ebe0be855ea7775f845b781dd03fe235c89a93bb0376338cbf08ae511b622a42c889fd13f6062497c93d5266e4f449b58ce7196e0e3466c80f50f161bd4ab992c52fca0f345618ca705aa5ebc6fb888ca777338cbf08ae50bae4eec97c8ce6afd3059466157e183fa5f8406557e786a21d92bf2c5932e46236c45488d92372235c43691350376175c0c4834d198a4dac9e892bb01ea33641a186f504660b52bf1d30915855f8667181f72c322fbabefc8db11524b129f1d1df29054eee2c2818f17de4f5465b878b2e0e4f2c9f145678ed613ec23693ad0dd6159c9dd5541914e126aa6ec72725313a5e3758e970f712316462944ea717246ca274e97a9ba159e2b3892c89b70e4caa041e38dd6136c07d81e292bf4eb423686eb1d2e257c49881232715535ea6b88990b4e4f42118d4e304615f763418be4afb7440ca3c57d3a5f25f4c41657d988b614b21c1c38307150c7638e831cafaf16dc35e518b8b0a432c050910d2211433e43690cea2e71e048b9918aa1931ce41a690c8afab1d5c17a572f805e5cba7e0d6b919953ec67e082571f615f4e8dc9478835b06b40cd8586afa320cc9ea57cf803e008c0e7940aaf9b06ec98551f7871e47dabe5c11b270d44de02c913701fe20444245341895e4d02be4c64d277d5f1e3fc8078af8b00ac03f57c386ce0bea8c1c5992425392e01c9182976705547254b2180864e0a49acbb3126a2ecc0fb8b211b325f0647288e311165efe16e9622af7b27a448a57bb86a2593ca1957b9a276157a93ed11f2bc524d692f8c32906b49ec93e931c89b720d449a8831116603ec37584daaf6f191c1f493a1a7420802bdac1ff2f67063c9c3561fa352179429c83b10bf2063c2cc9387244a156c32b8c4d2c3e489aab6d56d191d2bb6b7b8aecaf630a4ca4a814105a54e569ca84e6af5f21cc1d19643012a022c9c957ad8bd21b4c6ed57158bae482a4f6c73113d94c6698c879aa90b5214b8a57ab8e7e1e1485c8384af5306eca3c57a78a064deabd2c5e1019e57c2bd1d2fb0bfd5e860de9478af3f1f7c4b0579d8bce1732bcdc18f075a4e1abccc095036d5e5e93791a8af2b0e04bc9c3870396543a92bd25711c95ade1e2813b06925ada904c0f5024648240fa5791813606dabc7c6bd2c055e3645494328d6b1ad424048ef8bd21b4c477548f8bd2523aa77c4af29dd))))) (q (q (q (ReplayFast.packedGroup 6 0xf640eb81650abe1c9c98386e914c922f60748ee1117a08bc26685d70b2614142ff88d723be20646bf95cb0a56299c34190769aff08bc26685d70b2614142ff88d723be206445e8a0311b246e40de89df0a5217a436992152df9277e2cd83d907b6117c23080a11d3522f60fe80e8906717e46bf48198eee4e7a2b3c5932461073e0b28727039d1336074822f0be226540de8833150a1dc42f18567151a39ac1d48e9914fe14c42c787311f2e22f499f8165142a246c49091d1112e22a426692c914f620644ef960b2a253a66542862b0c3a3e5453786d5118a1b0c0fc8e990736271a735c99510662a142f18771037a08bc2f88e6b14fe3e5453784fb23964e2a735c99510662a142f181bd01d208bc317861d0a62150439888c50e9a4cfc537891b226a22bc73595cb2a2642122b3ca850be24eb42b3892d14de47447ca87991d2f1cc453f4833932a03a47708a8d106629fc97692f5142920ce4ca85dd0a6206f431580e9045e17c431286f7151a1ddc375939f125a24c449988a3116620cc2368a6f1cd6572ca8990829cd7393c4b385092d6a07e44e34e178be21ddc74b4d7f875640824dec9bd13963e548cc89c294ef2a0c3988a9090d309dcae0472985ba0f0a1e0cd7f0e510eee16b925681d303a453b822f07760f047dd850506a20f641ed859b013a393c232898b0cfa5d521e0ca770776265492f81f7138d0eee53b83bb10d20f044b34d7fa4fe50ca1e0c9950bba06f42c783d907ba0b741a8838f2bea0f0439880c7019e2a14537948f13f129ae33e8df094c349f41e249d99152578a434c3bb132a0eec4348a7e91ef0e3c1e04869877603a41178013003e21a44b38a850fce142447b8727243e58e453780eb019e3ce247bc1bd267e073c4928165104e46a4a3c8a6e90d303a453b83bb0b2e0f642f3855b24261d24393816511ee21a4441964c91ef23dc50a43bb81d229dc1dd8fbb0b26264449f85972dba236446d91d1115227644cc944f0baa47e4393921f131527662c983d90bce5a2c90943bb94ee08bc2e88fbb127e141416e860311c6222c1a883ba839f178c98e8829124e47e2074ca7713b203a42f383d90b324bb42ad921302ca1c9c0e785932bc6242448888692422239447b897e839f276407485e707b2166490987270ab605949768a772a2628541ab8761121221a447b40e981d2506c2928a772b1e572c0e78a6306a20e3c7f38988839f0f64341909b039e29ac53094f294d7004c011801f003229ac6478a6191b622a41a891d893f753cc8c98be2839f5a1453f40e9ab9608bc3158625039e298434180e90dee1f947538a8281d329dc4ec85e9039e29fc6bf89fb0bf62984341836707b2004c1ee8023003e00643db877f01d2502c04181b911ca175c46c88dd237223f40ec8e17276527ee53f836713860e4497b8a830bf240820e7ca77045e073c531850513f6323a0e7ca7713b2563c1178e6b132a174427f85ff11ae237447e81cf01d2477ca14822f09fe17a41b383d907ba1a0c70b84c501ca25ea70bc62b003e1afc369870d05461b847d18a0281d317a41ec801307ba007c29580e8839f29dc4ec822f132a13fcac785ff11ae477ca1485e906ce0f7429d8023003e26740e78e17298139ae7358a769d4f1bac8564e6b9f76563c9a595130bba08bc204964d110622148dc88a9113e482c21a85432bc521e62828c8f11b6227c46c88a50ba21644204846d07c221e4b3f49d98c5e18743f389d90e9a572c7539513150a39ac53f4ea78fce572c7538a6524a71a0c8434ea7845e29dc3f389d90a0a563c2ea89fb0bfd27669298f95037a572c117852528363a9c85195130d06299452e877113b1494eae58e470bca265400b8dcb0a4a428a462c7710be211b44625233831e5732810c77f2f9d3eee4fd88e49f470ecc08482d29f2b17947234a7794a629dc4e99693130d2d2e398888d149929de1178a7712ae294c282859303ee26dc9f9860494f71e648e8930494ef08bc2848a53130e29dc53cc67d0d0637c451f4a778b26175c2ff88db115223648dc80cb037a0d9c31796950ebe51145078727069229d610e8f9281d312fc25e86d301d10f9628485950d0610241f24a698b164db252fc3a9079d29169ea897286070c0c7d14a23adf24922508c34b2465276627c8b4b11ae566a4dfc1c123e926363c286c6845f08bc53b45b1a8661cc49e78908845f08bc522898d11ca238c44585b12c9a288a2d8c22f148a263447288db1152164c1ec85b114f2596450883512bc650cc7ca45b1845e29144c688e511ae44d43c285b10d8e26fa4aec5990ab51b1e2fd81c9281516c61178a45131a239446d88a911b222ec2c985b10bd2179c5348a7512ba4ae45088a5f06a2578c3b2854314f60d844ec86890d8d29ee1ec903e94bf263447288d91176179c53a85e914d225742d888db1152164ca2586c794be166c3639546937f434c4df46c7845e29141ec83510eca19f436349f3a4de156a117c22f13e629e45948a7b03f226fca208a7693e70f6453b85ef0b265b4446b88d911b622ec4549253069227cc53a85310e624084b5e81f9137e0d4c0c4875f1186276433e84272dee297a4f9c22f2da2235c8ef879303f2391c4df8fbb074a532c14989f2a4a75b4446d88a907b2494c53a95d90e4e1ccc17c8a10ada326344728a76abb3) (q (ReplayFast.packedGroup 6 0x7f40f184cf11ca236c45488d7226a164c26681bb01d208bc34f877d13ae59644b5477d9d2a252a34fc8e511b622a446b91350bae06ec74a859307b225ac984894709a21ba43af8a6b12b11346393873105f21f5a267c0e9150a13340f181bb03ba08bc317801f0c3a00640fe811d12ce03ec2688a1506be06249e888b7105e29bc4548f950e9a29fc2678f4b0b1e46143af835314c619f470d44d185fa1cccae88f52899f3a5c54243d1843a44920f1c1e301d225441e88e470b6e16e4a1f897a881f0f6439387330e6225fc17c899087a307f407489990032007c011801301061cc44ca84cd045e24fca7d80fb0a0e235c65591b083c7265407484cd130e06fc4cc40e9899a03a40f1925f1329078e07481e314a503a60f18793099a03a411785f107a2164c4ec85050c0a235c46c88db11ba22a447e89e7126e261c0dd85d703124c24ba789d314f251143af93b925da293429887350e56230c20784d1099e1c34451869f0dbe1df24f3d61909992766a2084cc83c7254459489d9151a07f411784cd12ce14241d081e293b3254459484cd045e164c0fe85050c0a235c89a88af13b226749e6893e93b306eca208e9512dd273ea20899c92a303a44a884cd14725104516495181d208bc26689cf13b228b428285930fba28c42ea85ff11b622a446c91d111ae260c0fe895103ca3f2cb598a211f2a49ac3988a2493b303a42668a1d24be260a4e7c0e9145a03a44e78a1d099a48a44c149d781f6141c92e49cf81d213341178a2d0b26260c0dd972311ae44d44e789d71c9e3a544a849d781d228b41178505143e572c34190a303fa14aa4e7c59313065c8c46b850514423f2c0fe895089b31cc462844cd89b235fc4e784cd150a5dec4fc44cd89b235fc0fc8a53099a437454644cd9afe273c26c84cd13f1273e26c80e9145913666bf81f909b1252618e855a89b335fc07484d913ce13640748a1d06a213640748a1d1306239446d88a90b26578c26c80e91306239446d88a90b261d9439383d91292281c39991b7146228942f39182929318bc34289cf06c229d22bac9d911b513662ba84d90bf61db60c785992b991b1e2f3898c8aeb1db42ba86c70ed226345918a4d2812295a3b6c5750d8e1da44c684d9152229dc8d845758b9e13640e4822f0aea17ac241876d1292275c86e899893af275c86e8a8093af239446c91d113ae0eb4b0e89fc93af1cc49864949845e072426c85cf0aea17ac241876d149a295c49cc76b281115d60e48575075a43cc065457587ba14ec85085750b9e13641178939129248344c54949845e13e41ee853b214215cc2fd83db06a20e5c1d68aaf03ee166c293904a92730f7429d90a10b2629cc23684f92b16235c46c88db115e229445483510eca166c6588a67092a1be45f1476d94b624e45418a9114ee26740c7876d03ee25ba2bac4d90bf648ca26cc9d70f161b1c2e7859307b2180446d88a909b215d44c389992cb2578c79b897e8aeb1e2c36385cf0b26180426c88db1152275c0098023003e00644c389992c76020a26cca5d13ae136426689f51f2a27c226cc78b0d8e173c2c9860111ae22bc4eb84830bd613646e5878b0d8e120c2f585cf0b26180446d88a907b2578c393855f02ca440c26681f7129113663c586c70bca0ec40e485730aea165c91381f50dc203d426c4a5d94ba372e26680ca94bb1e2c36389d70b9e164c30088db11521334b1d89fc93af164c1ee853b2142372c520898b11ca236c4548351253a47643b289d714d629726e5c3b12f6608bc2c9958b11c6205c46b88af09f20f7429d90a101ea427ca4486e1244e15cc6e58a3f131243540fb89589b970f641ed8dcb029205142304dcb8a52277a26cc22f1b96522426c840914b937c617b97629b7b0d441cb94629aff35fc11789c70a0a164c07489b31b7a37c44e686eb1cd6272c2ea945f275939ae2c989730bae17fc46d88dd115223f43af93470e1937c66de859312e6175c2ff88db115251146f88351165226da6bfc9731afe08bc4e385050b26175c2ff88db115237c46dec6831b7a26e26f8c9cb0b260f64ba9875f0e4e1cc417c89c29b7b19f43428df1134535fe11789c70a0a03a44d98dbd1afe18ac4e385d703fa26ac24787e50c5e008c1d7963f052639ac16997b12ada0bdc0a086d32dea50f2735c1fd136e164c2ff88dd11fa18bc29d802307b61b843e3966f155e268c04d82f7043a471ca224dbd9afe07f41a889b69aff18ac07489b3003e189400c811d03fe2ca41e586f721ea26aa538c50903c529b6b9a970094cb098412d8ed293f716444fd4a4591c6205c09a49bd872e1ef2410c5d31b791db62c585070c06238c44588d923a222ec46b88af0a8a44c43cc85bf007216b42d4876f0eda18fc41092092a3a135420793e092ef1bac9ca48bd81ca1b4ca4a44cd8f161b1c1d8961c8757059488140e981d20d9c11784cd0b2622f428283ab133217542ff88d911b6474445496eb12f625fc31780230c3a4a744bb835d043a3e4ca88817d0e990eae28283ab11ae5cda1d5d13523be20644ce83ab148922f645e84cd0bae08bc07485930a0a17fc46b913514ca120c9ea81f91379299645e84cd0bae08bc07485930a0a17fc46c91d1237207f429489df037a29947238d7f28f229c48cc8a6c9aff25aca27895a94cb17ac2cc85d7037a) (ReplayFast.packedGroup 6 0x36d48c8886485d30c6c744429184160a2429e853b0a7203140e88e7d0cde09b4327869b1d0e18d473a92b10d9644ea0e8c727065d03163ae8e6480a7380c17480330152081417e8155018a36d442888551076084c10d823f04ae090430687f300a638c46e48e7c818b0c2417480c50c223a141b4837106ce07441488e69059637b2148c03302aa084414480c71c620ab473883c7052107460e8836f848238c20e8c03306de0dc405482fd0a5e54c44278837107e20e46d7884d1012216c147918122de1aa40e8972b0b5d0c26174821105c20d2419242e99c3203141b483090c163d64174430985d23d640548db510aa1b840628369061208a411384c70cde36e2263c20901520a2410280c70b8a170429e853b0a7214fc31a8e870d965a347018e711cea00c40aa83d30fe6014c7d1802486130c24561826104be39f471a8dc2861309ac86142e981520ba418486110d4a36d442888551cca20240548289040a031c29c832104d2380c744803102aa131c73a92b12276120c15980d5095a04c473c44c78e2a0f4c32187f30dbe19742634611818a0da4305ce71058e3a12184c2e9018a0da470e82c71c4e385438086fd1c4239ec71242e99c3203141b4837106ce39947018e7102aa0f1c718803101520ba46da88510fde59c40d78dc285d339c41048289018e14f429d8e85052208a415986ab1c3618d473e865d049a0ba43e58e8e85d302a41da82cb03ba37bc091913685233a1473880a9040a032c74787cb076a0b2c0ee8def024601641df80ff1102203c8ef80090f7e2802062c0a9018a0a4470c8e650642380c1848e88852302a417e803305220554701429190c258f414840c581520a2410280c705fa17142e0853b0a7e182c429883710ca23b401881550fe20ba4309861106660cc414888510012014c718820b0cea0b2411e80c5058e00941118e1c91db182c19983311bfe0b1c7034853909a0a2a305c60b1d090c2618487f18fe2214c145460b815236d4428884d10b20d446dc860b1c05219601982530425182e432883b0152081417e803102aa0ba419983310c16184c10d800900a636cc11f88ec9b6745bc6d98deb1c1a0b1470e4db98e0239f26d9c8ed04da38c2476cdc91c61215e726869b9ea60f7c063864f0b8214e42d98db9098a1a6c42b8dcd092623b41168ccf0096150c6d948ed818e0aca42bc0c70566031c2d983df0b82131429c822d1586012c12f8e011cd639ba34dcf530af615b44768e410c9e09b46e1823f0c8600d41e982090a7a14ec42b86690c6a1a6c718812d00ae547c42887fd00f136e67a9864307a608242bd856d1c363dfc42b88ed82ca06da42bc26d047e39040548e850d4a36d442b8f851b6636e418c88ed0e2a36fa7c2c0a906da38c27bfce651ea6082470d8e411efe370c096803501523a146da836d10a238c43fe866f098e480c212807c9eff097c6e14f539c82082413c8f531c363dfc7c2848d2b7239e27c2c0a922ca223c4268db51d093dfe7a9864307a63dfc24682791c8202a41028f850d4a36d44288e031cf20c6422d8e6124061c5432e86de9f470b140624f858412386c7424f7f9ea609e401a8e410152082470d864307a6193c1028e031d0a0c643528e61051e1c54428913f0dbe0f9c32e8f7d884a1a4a7a9ce411ea6399470183191cc237dc7acc3331c613d4e740854301522354447884d1be53cde03e8f258ffe4cf2790c52302a53b4e13b97469d4f14e429f96869d3710948a24e9980865a3274bc483291539ee13891a09c3719a470d4e6b8a86124c6674e4f88622a02725c7311945386e29e853b0c924f926e5c055024e01f26e0c1510a5935fe01e853b0a7e02ccb254d7d926a3592658ccb10a26143c58c4cb19626146c6be4cab9e4632ac7924b2b96564dbc7ac830d1ed932ae2458f2086ff192c3a9436d8d4a0db48a6828e86fb0dfc1be4c51805204bc03e4bb3ae1618125a5c1c927bd2a463c596aa95070ec48744a81805e5cf253cc02f2a4124062888900942b176c50a495980762562242c029090920ce5948832922f022c48b4a7780765eda53ac63f2ef129a62e98a6893e3191c4f84a73854e459a10cc25904310c261848bb294df1aac90b4a6b828653ba531c6431c951d3e38c874e94bb010496d4a25855639ea35dc0c30d7502062b48080944316d4af94a1f8ba6370250ac58f28f5283e0c495bc839b0734ab149fd8b1e5b0a4fac5912d0527c601d83ea93cf09fc0d7828093b3507c9ea49238a225d32455c5e1115616ac2d4965528f122ae2f080cf09364ebc45585ad12461e6a4ebc5930bae4fc4300496b807a2b6a4b3c2772e212566323949904012546024914f097252dc9c1494b8c8242da1fdc5e507f5090e4a58243259e09241278f8c9297252c7d8825304b63ed24a5cf7f1efa09847c242438482091c12149378c8254a245bd0b70c0e36b2211c4250845228e61d873118811a7e30d9326899f0ecc37a811b290a5e043e093f6899b1bd40c783b302365e040fa858126b508be2ee80cd02d607520f1c21d06c209f2074c4cd01d2078c11784cf11ca235c89a869f21a6295a34fc1e3099e13344a880e9045e497c34f477d86c25e4234fc1dd11ca07fc46d88a90bae164ca20965914b6283c8e085852612274c53c809b16961d7a267c4cd03c608bc92f8a52845f))) (q (ReplayFast.packedGroup 6 0x220c68a81b306f506fe2e581bf099e03a40c783310f8a07dc2db836f0f161e1c3bf8769140a2dcc6798ae919de178cb9d88d923a21e643988cf10dae203e0bd87cf82ea27aa198c36f037e1e2c3c382f5205a203c2ea83b320d607dc3e783312e51203e67987f1876618361c7906a837f1e2c1b787bf037e213c3e2878b06de18345b983510fe1183630687c5101e423a427c36f166e1e2c3df884e837f0dbc3069067037e203c427d26317fd203e3b485e32e5a434c3f9c82d23a21bf43cd41bf86de2dec0df8b368fe30e3c624906b07662cda3e7c38f15d11efe1c7839517e51d762cc837a8e7b0c047b7471585c631a234dd31d284e43821b7c69b06de1dfc3c387690b6e0d5c39983bf1106474493c85db0bc614ec0d281b3233a46c45de46d78b32467234dc38d0f161e1c17a91f7071a172c36b869b0d4b063c0fa469b86961a9434d878b0f0e0bd43bf85b70e7a08cc38a81a523391cf61a586a50d361b5c0f7877f0f0e16dc2fc873d0f82551c8ce81a502ea05ec7de820b13d11cf63bf87870b6e47fc8ce4715a03e0cec7de46d7872a1e2c1b78769251a303a34dc36f0f161da434d873d26ee2e2a34dc78b0ed21a6a352c78b06de16643b486a517161cf45c446a58b12491c34dd28d1a8d184e1648fc686f7178c3b485b7237247440eb910b0f310dbe1bd878b0efe0dbc1ca838f18210dbe1b7837b0c264acc3bf878b0ed2474c6a6463da3a63522309c77f25663102306c7cf0f8641aa29dd03d0f8a4122297c65529650dee1d9878b0f0e0bd48fb878b06de1dfc0fb8d4d1602175c9be436f8f161dfc3c38b8d05ea0e3c171902306de0ecc5a3437190ea22021b7c77f0f162e34171838f0ed207041b997d110f5086e04d828684070eb44f541f183e205240ff405380a61bf43848ea480a73ad43818ea080633a3c10180531c820dc4018837b0a7a14e419686511b9d00c60298e410062080c7478371043615e42e187db0a5e0dbc30b853d0a7e183419682fb047214ea306c53d0a72373a305c32f0f4a38fa29dc293158514be297821b0aee15e433d836f86e2014c72086b1041a14ec29e86350ca23a3c1b7955f0fc90dbe0298e41018e00c4101836f158514be1b88e8f0062080c10d80531c8214bc149821b00a6390410183711d1e182c3d296bb06590dee29e853f06f5182e32485c30a7a14fc2bc860b065e0cb430687db06f70dec17d460d879a1f82305c53d0a721d32297c6490d62170c29e853f0af22b0c36b87a5065e0cb41b182fb0a5e1f922d7c12d01b514be1bd87da840714bc01880531c822b0c15382028a5f14bc101c20305d114be11282030436014c720853d0a7215dc2bc85af0cf609a4297874d0f4a3a3a297c2031cfa39943ae8e888407080c1b8c21b1d0208f637e8e8484073a3c0298e41032a120c53985af0cde5dc4018821b0a721e947188dc31c063a14744812d005259c402b8845109222443ff916506e100c60298e41047e00c41258203047a0a9c306423d8a5e00c2101c0310482086c11e8031049a0924101821b018e380c7328e811d0a39f418a83210d3a19943058e611d1239d438a863d0a860f4c464889511a91836a868dc2806300c4718423d9c4e1bf47124031806208f43378e1904ae39f211ec031047e08f4031860d1c310dbe29e853f05260dbc58a461196e20e8459a460d84aa370a1b7c20d0a7a14ec14b9367056d00c611f836f1bea370c30680531c820dbc2d78e0304be098c01880c71d023a247328e7d062a0aec3058e611bde39d41038155014e01541e985430fd2223c46a460d8642370c12f8e648c17170429c85b32562451422684c28b5f083429e853b0d62195431a436f8cde0dbc1318e7c86df370c30b823f00a63904106853b0a7e01040318dc70459086e0298e410586086a1b4c24d1599086e10d836906de386437082fd0482084c41b883f1072456c405880910b637bc053812300b236b48c080d522de03fc080866721a611b427d93a709a50dbe029836f1c8114be1208e188437014c72082c104350dc603e8e9b1ce9086e10d831500a6390415e8370898f0934aff8acc86e33984738833b1c61086e10d8e6486df0af4718421b80a6390415e80531c820b0410d42918492098471c421b9c620cd473840c584fe090c5614053818e086c1a480c505120bf4029832f055a38644328837109a3a3c9398e810d5619443d286d680a7014c18d821b06920a441448e8906de39d442b875d1cf90dbe29c92b1228a12b422682e99d021c1c73e421b80a6086c73283151c31086e02980c506de380c0198211041e02a414480c705fa170c2d98e65062e0ba470d87b30aba131c1b888071076233410d86451d6d131e16e82db17de5bb21b8c0d50d863a02174c317006602a417e853d0a7e0ba4b22821b0c8a3ab21b7c21128050da601980311bf90a4614883099cf21c2474042919cf2014c10780c51c361c2c73e405380a63982062c0531cc20c24148831b062a02a414485391c623a147448e65049203141b68e7d1b861a6c8f48e748613386414882fd00a60c241b782fd015214f429f953105d30ba441b43098152398c7168e131b6a090472942e9909a5f0c14542919c06014c05482fd006239841488315062e3a1470c8e891b6a1914707429180a6398417e829105d202a47428e651c32) (q (ReplayFast.packedGroup 6 0x4f4466794db1b193ad675a8d931b223ab48f88c2c9d73241c6624eb59d5a30b47348ee11abd1ca6b6e91e30e5139ee73d8bac9d5b07e45d68e7b1abd2dbe3c58b6e9d4b1dc4a7a4e9ba9ae4dc25b7c1c90bf60ec49d58b6f21d93a1e2b290cf110139ee6c885d706a239ecb9487d69cf739a40fb8c2c9ce30e5c8f74e6f85ba4a82735c09d10ad39a692f8bac93e34e844f84e63841a083c8ba4e53808e5d1a725c49119551f463e887190eb51cf639e902c9c731e141c44e2d84da389e337965e9c4b0404408885e9c4309dc73b4e1d85d645b270ad5b1181e0e746214e13a5263392707c6351c1b179c3c0873f0f5d381e7f18f5b06023f620d5c5392f3906660d5974503313806a378d4e9bff16646fe44998a1a0f8424c4dfd8bce4cec11893ba9bdb08c49094695a8b61a526f5c133024e3c426e7c3a50d22211c3ac84689b9b193c3484dc98de21d64b834dc78a36164c94e91b52e6d31960b2957e98bf1e1c38c87da93bb172c2dc949093b717a4b62430d8b26331217fd03d1f360bfc186830b20d2465c7b342ffa07a3e6c17f9022923b0644b65487d8f0a4e4a12cc87d04b2097c7c6487d9fd209547cc4661869a247202dc05b17b22f342ea87710f26317c8cc94fb260e2f5c46c87270b3205f48e892252eae1e6a1b8c5d5289e143c79842e7871e479c1b890d880b7016c6348b4f037653ec46b9135266e0e3446c91b9247e31b492f8c6103125d3c2c985d503b20b9c63185f901ea07f456393d12a0e04846328e4d1dce1bd4abe819d0362573c16a42e7a8f207f4563405b8f2607748f88b5918be497c63b89db13ba0e6c02d8c8d02fa276439393d5105a21dc87082e103cf0d7c194405b8bc60e6c0e08771031217d4298858f0e623e5c99f8a7b10fa05ac0b4891b124a0b9c89a887526ca230c46081e706ea1aa4056805b0cc2151431c934298bf317c6e38c5c98bf317c29d8c6b28de2f6a62fcbcb18be47c462a4dc7992656345ec4dbf8bca3cd242bc59b265d1dbe28986c310ad1a863b786a10f3529165228c8e9b7306dc0c781fe9b6723646604daf8a861e52456c78b0715209e0678827115a4e64a3c4ccd8bc6144c06786c310ae51e265ec6830a321c42449c63f1402224c3624c998bae4bec86047158e2a31725f7c68d21952dbe2bc9738817f02fc0fa4b4b8bce577258ac3612f31281e0fc80cb075a16149c385730392133c074878b252e2c542c994fb11b6238c454888b2cb21d94af183c50cfa555c5b78727075a16149c387570ae6392c5038f8321720aec2af933b13cd2c560fc8ccc959b1f9c8764a738bc63ae2503c3b11695280631f803507cd249e31d825d216d23b6128884291ab1b4c74c48cd8bd2130a421c02910852326177872490cb1794942486181d252ac37b48578b5616b498c849a90a753b4780484f837a554241ac74b244120a61a695d28f131e1c3c491fb295d1fce0de85e32c424cfa3e1c68506611f06835900520590dee105820d059d0dbe8dc926e8663556c99f41bf8a1e4404a27419b83360dbc19881bf07521da43f9928d0fe60dec0fe85b70f0e1dfc3e086d70ea24c7c3eb87330a26146428490911b22360c6ce87c319751fce1bd84f503fa07e43bf87f315e2144c28c85091a16342468896311976487c3e1946b21211fce28d91f115611f062f1816510690dee3e081f90f0e1dfc835839b06f51f063bf878703f20dec3e185e30ed20e6c9ea90670fe63fca1bdc1bd0bc616dc4148165034e4c743e0837a90531b5c3a8882917fe4b4c9834829a6423db40b6947118750dee3b48bff2e6e46c446c837b25a520962c5930a837f06fc3e2c77f0fcd06fe2db878b0efe1e1c0df819b06de0cc417a87c52a921d44815930705c634023e2c2f5037a178c36b816503ae46e446c91fd29f634023e0c829124e49ea3aec5e328f21b0c0678824890f10645574331833606fc3c58769066233a49468d288663066c1b785e30f0e1e2c2e585c70ed216dc1988a05140e33cc2f7859303f22fcc0dd972311ae236446d88bb23a222a464c875d19e21cc4a2b8545090e1e540b283df19da1afc25e84c509ea039407380e115d21f0467786f52e3e009417a953e8f8349acb8d475d8b261e2c0fc8bf32e4623640dd875c8663066c1b785e30f0e1dfc3c587690b6e0cc40fc8c0f0e6606ec3cc8925104e230495c8d4724de1b5a1b7c19b0f160dbc5b98b8b0a77164c399964f19890f062ea930886df0f045bd836f23e2066a1e0c36f23aa066a1b7c36f03f2066c59b947116890dbe0cd81bf0f162e045ba947117310cc6399962e83371dfc0cd81bf173607e45a3878b171a14ec198419b833607e419881bf0efe1e2c69582e30f0e0bd42db836f069a069480f419b83360f04198453b8ed2474a1e0c77f0f161da41e0419b86621dfc3c5853b182206fc60f87870b6e0bd486482e3069a30f42cc86d7033640b231ec64d0c96484a0cdc77f0f161e1c17a85930b8617e43e0901f06c6066ca36858700de3bba29dc331197a1e1c3bf878b0ed216dc0dd931315fa059436b863c878335348e98c4086df1b5c6b8816d0ea255247b64331837e1dfc681833103f23002198c77f0f1633d45be85671a3506fe3bf81bf06de346c3bf836f037e2df43c58fbb19e906fe0df94bd06de2dec2f181bd071e0d44b2683c10a76) (ReplayFast.packedGroup 6 0x1dac2ef895e9ea75f4c3eb4f21819e17842368fcb2a81385e28981bb0eb934fe37a95729a6311b470b4d0fa7aa30fa606c1bb037a3032663d5670a5122ae36185131155021e10e80872ca5319e119969c976b16d42e387ae949751e43eb487ba83a513a39bc483078621ec5da873709060f0c5258d46976b3454b02875121220f341a6904690f7120c1e187371a8e21ec525c3a31d6a337243dc48307862ef40fc8c3b1b4a292c24183c30e6e351c1af81fd0fae29fc53e8dc910f634641498c8d0d0a0d4c16d8fe91b9e45f432782ae94974c6c6d34a478dfe3fe2498c32925820aca456cfff07963fca39bc73710f7120c1e18cdc8e6f120c1e18bbd0e6e0d241b1835f191a345434292f51b4e22b46d2960506611cde24183c3177a07e461d9293073651bc9ea8da71a2a20b445691b910ee47446d290e1176a4cfa396c6bf2b51135e2c9832a87870f0c0b384d7172e0e3c1a8872912621f5a394c5930e51135e0fc8b430b260cac0fe87d686574fccb6e42b1852e5c4a0b3c87b0786059c7dd80ca82cf0f0c43d8c67175a3eec0de85d703ee1f5c65988d711b221d48dc91d102ce35c40ec81d70ee21e6c99f80c702ca1afc3938f7f261231d410e83610655059e0fb87d71966236c45488d92372235c28d8cc7037a175c2f786d30b264c2463a81d9018e033406495a9037a1b4c1d981d702ca076406384cd1ace22bc43a8a4b148e2934524818f0bf633fc171834d198a5a540b392550e5a1cdc33f8d5501424424208837705120ac41108269059e0b3437086f123f603d40f5853d09ae11ac93344118b4a1dec9a1818b0822230a663cd73249224cc9088cb303ee1f5a659c5d72859319e1e1887b1f7631962b38c1a90f707e41e18cb30bae3b84663835f2d0221ec68788e511ae236489a8c6518cd343e2ae91f117d5331e2b38cd499670f0c0fc92e70ace30fa195d3a50655319e9ea8c3c98cb47448dc8771263a1e6463281bd06ee0a246484bb585c21c9cb348328915b17a436995ac87872eb41e18b89115a2e5c1a889310fae58645a181c9031e0eb40fa811b176a141c7379736926307dcb0c8b42915b263c4c881f9168651045e08b29177e175429d930916f22d5c68c8b6a8f0f141c1cb93e329061bac46b89312e325b721e1cbad115a175c3c38d270b2623941a8930911b6238c9988c671152222c6988765014219f465983c3198e1f5c16e8fa32c1a33c2642c361050d0f0e1cb8c850e020f0a663cd4b0bae5b2469f85050c06235c89a90d3194707dc6064c858bae438c3de8c0d1266321466347879a1e352c0fe87d71946175c9848c6706c6164cb6e88d7226a3b846a4853b19e20ea40dd81892e9e4f4465980f51a7e087423b86f521ee13cc69885810dd21f6c39387871f25343ea208ca383f23032642c51b0a2a14143eb8d3124a234fa456cbad190a3c844568ca303ee0eb4bda87d701ea046c7d88fb51ea615746878a0723813d4e07483ad031e072443982932cda3d4c4f54fb5823603a408a83ad039221cc3c2977b252e4e4c1c382bb069e36861b082231b413ec628d85d71ace3ee46c2cd910195328e2eb8c1b19461f5c65bc3512e51328e4e189c10bae3ec446b91df194630f48ee8d85187d328e45e8bea915b175c7da81c9031e07dc1d697b50fae03d408d90050a36180c471888b102e328cbbd8293196e470445685730eae42e416e96b69947175c9be8ca2a00b3dfc7f3d77b01953ee66b997590c053ed62eb8bad18362ff41a597290fae2fac45e8cd49f6317f43018c250a0a476c61a4d0f8aba43746704cb78bae343c283860311b632dc4548da92b8e3e627c2c0e72add368604a827c9b3f3e141cb8c3e9a2f1afcb2b4d0f9a1e3684b828d9e996f238c44588d723be477465b8d169f470d5c1e24f998b26578a7c2d2b317f93db607286d105613c8664292290376175c5d68a49149a06247b6974f01ea3d6c6b380fb0fae3c847bf930918ea34640654f2191ca236c45488d923720ebc6e4878b0b26293452485d70bd24c2463a809b1e4233fc43983612c8619f43af872721d6501c86b4f21869a49540ec8d55018e3c827bfccff0a7635c27b6d4411ae53d666b9923f1ae132166428bac9b1b1b84abb4d8789e603a2648d1b923a207643cd80c72b0d32160fc85d71eb232144e089c3187e2ca461e8c911b0b4c245eb8beb1a333724b2b963f0da21b2ca084cd5987a324629d8bfc990b175c0c483a31a3207f4b3687d72e9e03d407d8d8519223d6c0749309190a3354b1f82ed1b1936161d18b291d6a338268cc3a3031207f43eb974f01ea03ec68c8ee11b0a14ec68794db1945361668b8d9f069a43dc9988d849a3334646d0834d21ee4cc46c34f5b88ee1bd49e197069eb307e42eb87b72d32164c7ac8c3d0cc22ff48f7838d0fbe54049848bd69eb307e41d18eb517d53d4e07396729e633ee44924eef8a0a5cd275ac6d3159e521c1498eada25a0aba73dc0e50f2e31f4a4a4e6992c21edc3ef4d95895e0ada6c9c2a105a532463ef93092a0232426c8c2931f053636b2b90f50da247ea6afd77b19c134e6a4e8f82999f52ecab34bad9cf62eb46af4c2d923254bc07a823305992eb65d68d951b2251040fc8c2c975b36447568c2d1cd2357c75a8d391652364c1d294fb11ae44d45d681bb0312077c07a81fd0fae)))) (q (q (ReplayFast.packedGroup 6 0x161415081b7062e0e028a6c707210d44c61d98788870b1e2c1d7838487f718f4347417f82fe0fea782cf051df1209e06785130bc2499444188892372209c9db81d289c7138c2c350c388da430a790c10f1e4227a2895d22d0fb544061ed83dd1b0d43e63c290208f131e24a5450f1a1a24a22874c38f20790e0e88883830c69436686c87d6a1bb1c9c89550d9ac3e059a867c2a1213d2c2e5858d1c97130a4c5c450c389ee4dea85ec17b07f5427e1c093e7070d08c62f2971317ae08c2842d31b1a39412e4919706a05f46e48e891bb28f131966328d4ca04307241d6902085cf0e3c173967721b140b666091032c3e40ac46c81650b5a0f7c8e896510f3140ae06790bd1981408694b89eaa03f44449b9500582ea05ec4f44fb987ea157a3b7c0cf0ede55427dbc5b9037259ea7d8c5392cba454a7d1cd4d23ee346a7bfc4ed01d12ece28786c31766469495e83df21f13d661f9855e839f46a40e7921e9e4305dc1fd4eb3852621cc1b080869c7b03a4a564e2f8b72172c7174d0f9a1e0c9a6cfc107295a550c113943c9b3b142c96a4c91871e06f443b95ef1921364e00486df0316104c44c4d838526089c1574d3195e24bd457f4afd837a2bf268bc1791a2d021e04d8c35010d345e113832e9a2b17a490e4d0fa58e0c9266ac0c7199f0874a1e4ccd83920eb48784ca382365e6a646cb1518fb27a4bcd4c65a5ea346a61ac20b041209f2612c5f325f2062489743c3a37221dc1e14bd78da231f25e0c5730b0a1df25dfc741280d2eb6aef978e8f2f1e2c1d78dc92c7e0a4cb3682ed070e06e40ec80c70f2e0ab4491821d17135984abb4b798ae62c525b7d06b0772412258ac17916292a0632984628fb34344b2b47c58fb21f143ed4a7fa46a1b246264a7d876243b21c5c3b103920e2a525c4fd1e41270e25184b10b9927061578e530565263e15795d50565248e37a80e923f50f0e8e883c28677407c7de833b207923de16e82d915a107861ca818903c1215e02d8c928ebb016c5ed43ef82da526a085c10b22ad0f0e8709783263905c6afd8286827705c409d83c307de1f5c16e80cf10ae1d7449180f52f361cdc0ff475d8fae30ec1a8875d14fa369242bc7d7019e0b742f0835110ae5ca46a34857837a23da1f7c5e10906292c28788e511b2236c45288a907de07dc4e189c106a24c24a2291d917ae19f46128beb0136215c2cd8293186a11b43878cd525d64ac410f959f1b3e23e63c583af21e6072c9c9470f852621cc1b0808687df292c7dd8ca28787497c0b8413b82e21cdc1e1898f0fae0b7409d8da709b6351cb968c3b031e07241d681f501ea046c6ce86eb0a125cd444088f91f4659bc3878d1519ba345c646413b931e1f5c92f8c3b031e13341d98d9d0a1204ec1f78d4714fb5dec66e43ef871e0b747f9413b86a20ecc16e8a7d14fe2eb43f38da524ca221444388a9102a23f492a8d83019a351c9c390ed152203d416486e107de04ec7db87111502403a066c35124ca220c8dc91d1110221d42f181bd071e1dc498e927b285e43840668374949707dc61d498f83ee497c61d45eba90e1b4c75641718e6e35bc1e181711ae617ac4c7818f03ee292c7f38d26949735bc2c994f311ae477c241850f0bae06f49818d310eee0e346b387b902361b84667498f8e6e3aca410c3b12f6905c639b8d6f0786164ca7988d9237217ac0b881f70fae032cbbd97a11a4d05c639b8d6f0786164ca7988d9237217ac60d81bb1496306c6b78c651a4e0ebc0c4974f01ea05c437a90f5019505c660d8d6f18ca349c0c4974f01ea175c9848c75075e06ec2c994f311b622a446c91b911ae21b42418a4d149205c467f834d198a4aec1a18233059a0a4c0654171813637241d7877f10e60d84b21867d0ebe1c9ca0381710d1a4fac8fd8d9282e30d84439809b0a4a44a4339815304da40bc43e40cd8f3603340548df31c7a05c22f5c7371ae235bc3f383c30b2653cc24188d711b217ac8ef91d1289e349c4c7818f16de35cc410935d1ace0e34be5498f8e6e35c41e1859329e623648e8944f1a4e235c89a8c1b0376032c7ac81bb0786120c39b8d710bc62934524878b1efe4c2499b887318ea0e34548829306c248dc3cb8387010e54aa3aed26525c6333239bc75d0e6e07e45a147378eba1cdc5c48b29131e2f024c8c47d0d79263ea208bbc8e6f1d745df8737175a263c1b1835f16ae59945bc498f8eba2efc4c78bc107421d748f78bbc931f1d745df8b890e6e2eb42ef898f13220e943c58bbd261214ec5ab8b79246e21cc9c9808b27d208745b54b898eba2e240fe87d709ae2ef261ec26325851d76687875d03f21cdc5d68c3d0f0a3ec40fe87d7196623648dc8beb287e06e4a3c4fb18e6e343c0fe8fb117593ed6adb87a52cad30f668781f90e6e2eb42f081fd0fae033c66088d9237259e46668c3c9f631f5c660977d11b13d4e30582ae9a1f1d740fc8737175a343c5948c3b1b4e06ec0fe8f529d5b3ab48754e17843a56a46d9d4e9055d343e39b8bad03f207f461d8da51c2e1f5a606d1b91b651d760fc8737175a07f43eb8c0d0eba587c6a3475d8e6e2eb40fe87d7181a1d74b0f8c3a8ebb4a4c3ae8ee10e6e352c7708da7175a143c2f096ff1a1d1d7639b81fd0fae1d746d28c3d09ae35223aec7d7175a30344278d470a1e1d724afc5130d86) (q (ReplayFast.packedGroup 6 0x7dc651979b075a03a408a83f50f164a5c2c4977b069e134409d876f10e621f45bc8a828edf239446c88bb2572175c65b8ad689a30eb40e4878b252e372465180e92f3617ec29c85990bce40142688b4b0b9a1cfc80f8a208b130edc8e08d91140e15721fad79b022a328c07483ad11ca236c4548593076e0fd4bbd834f13fe0d44af1872709a2357ca408ca910e60d8443e850382f256ea268cca301d25e6c2cc85e7200a48821fac3ad03ee239446d88a90b260fd42c484d115ce587428194dd2bc51626107948713fd13461fa88e511b622a426885030aba58ec670450387ea07240c78ca301d221cc101822702f2239446d88a90bae164c1a895e30e4e0cbc1b0813b28664c2464b44d1994603a4439979b022a03d447288e3102e166479090d512690fd60fb88e511b622a42c9843709a20fd457a926116611346547853b142d10de47288db1152164caf195c71a3e27f46d443f5af36328c07488e511b622a42c98599200a0b9eb4582d7a44a157c49a83df205503363b78a73099a03a41d981f705ce033457f8b2506a20e3c16b8b2d25da04ec81e858f24390b5e1c783510b621f5cb26817d0b32178c4b1818f1102220c43a88af23a243848fc82e10e4e13449a49299244a16e458f81f513d603d41fa90c31631033617380cd0efe0b5a158c2b12c050b5e0c797bf25da04ec2ee858f110622148dc88a905ae06f4905947902ca221445492ed0276163c1a895e31f821c9cb0889db253a320216bccb506a2495494d87651a6631a433e8cc8819b5efc17383b3099a07dc44188852372474445482d706a203341b083b7071e1f9c82640cd819a163c431838f240503360de9479019a36946498d891b2d0b5e442889f1152063c6a08d4d06a250cc6a3817d05ae31a444696b900e634cc2ca850308121d8c21b872707be0be216bc887102a2214454888323720b5c9628d33235234ec8e593b128f10b9e0fb82e715fe2bc477790c9213a1f5a173c35107660b9c6528cb521921eac1c7903d19ba15740d98f3885cf0d449328351076613340c785fb1102220c442886d237222ec45487d50b12209c0de947905ce04ec2c785dd2502482c6888d0b071e578c16e85090da649543b28e511fca400c80385431a1206cc37c9001201210fc2c342e791520d442f38599037a51e41c782e71426342c16e92550da64484684482786a233cc95c82dd24aa04ec69985990bce209c69d91a9034a3f8a2c4c589076e0d941a890e88b130b741a88cf318d24b1495c91bb253634cc09d87270b12487c2f388271a751f560cd83b70faa1d5c17a8fa3110a22a444183510bc650cc6d387711921369e2f191d1237233cc6a392790e664af48178165299a34ea539c76f1a9e29cc0fb8b2e94e706f467283b72c9a220c44291b9115251e449a8a731b4e5824369858f2bc61c9c3f287ac9b4f593444288a906a236ac90980cc94e706f4b268883237251e449a91d114e64a046d58da70bd21664866476f83ee48bcbdf81f70ede48be5718d91165d1dbe4438815110a22a4bcd80f5194603a40c783b70ede21cc9178d910f1640841a890d502f249546688ccb217a5ae466e834f28661572917c887102a2214454979b01ea328c0748ce515125dec4f490d506a2484c49a90bd1b4d1dbe4438815110a22a4bcd80f5194603a41d681c906a21dbc3c59297245e3294a40925521aa04ec6658cd1246740148d4522f875a07243c5929706a2328c074979b076e5dec8e083850fce15cc3ab878914fa42e4164922f0442279c33e868d259a19343b2855f2b1d48be1db836505ba3fc23b7c351110a22a44418ce51a3a5deca4092551b56369c3b78d8aa43b447c1b08ad0827f04fc05987ed04f9485e07785e52a053bbe7778af0a42750cc6d552098b1e447a901d11f192547fe9c182b6a36747fc0fb91b2a3ff07dc57a51fd9f7632e28fdcfbb1605479e7dd8cf6a3c7179494c51db843a279a8e9c1a52dc518f631e8690a3972bfc6a092b71a7536262cc817d235248946c487272e2d471e2ca8d32a24342f42cc91a9243e02841f691209f832214454888323724bb409d85dd076e32d41a7920b24aa05947e0512182ca05d439381d3224236fe063867d1b7e581a84ec5991e73179c8664eef95fe1eac5964a738bc649ea3b7c5e30ede1ccc49a94f714e532fe3758eee96470d44394477585da2b723b9c3972905197e84e8cbf1e71062e6ed966d21a102061a8923b072e17742c7890516465a244408883110a16b43ba877302d605a443691df237222a43de81d90ec61d9432f80c90e6a4d0c040818b28b1447e94e911f254946ee1ad92ab2dc142a68519385215146d61a88a6098575ae461551b3966249ec58150cdac9a2204442886d11520b9e1ab838f05ce43340b2938d2c514676a9c97bc9f9701249174a218b9228823e8c6710fa1280630b946689fb13f47e5438b8f160e2a493c02d124d25ae2498a00827f04fc4b551978636565253ac02f14e918ee31d970e972f1cdc5cb50bd8b3242f28c9c049268130d661a9642964f59b4593449d986a12728c8c7492f5545d61b09236a2e759b49c9516d8afe46ca0f9c5f703e528862e08a20a26f02ac89b5167a2e61eb23d5c38f0f554596ada91768daf1c7436b5157a90e0a4c1758d9f05a53b3e0918ecea2a737241d7904b0c6a) (ReplayFast.packedGroup 6 0x4ea173c2e72aae060c47288e31116588a173c3c5071a03340c188e511b622a42eb85930102521cb0e966d05da0fcc87982e71b92164caf1872721d6434498489a285cf0edc17343f3871a521c176966d06a258744398593076e1f9c1f9878b238243b42b985810dea248c3b280e9045219f488e8b2708ca194ca6443f386a2164caf183970e4e311494c9433187d021ead7821d06c207fc0a78087043636dcae543c5a4c6060a1c2ce2f21e503360c188e511ae44d48698081019a060c47288e311160d441df89d52ab2066c3df838511b222ec95c838d0276179cbe785990a72236c45491b90bae164c7dd95e30eca26c4393972923b219f45e48fb727762acc603920f009a05d42e683f3243e39ac91594ad0d76248c1694385830602047dd853b182103360c188e511ae44d4869818311ca238c4458905070a060c47288e3111602041a883bf071a0f1446d88a911b222948dc85d70b26578c3b287270b56300c34c97290e161c1c2cd8ab117be519406690f317f62fe40dc8fb708da075cb478bfc8b57060c04083510b26239446d88a90eca578c393838511c6222c1df838d078a236445d88a52372175c95c813b0b322f249dd8fb702ca0f7c87981d70b565f743858707243e12545f3438583062394471888b01020d441df838d11b622a446c91b90bae164c1db85cb033647042b987570eca1d8c39392d31f6e0e1494b82f72172008c2af92250fce43b43c486f507e6196c34c8d7b0a4a3dcc1888fac8b97300c29d8c448b631d043ba4183a4be182c2d8836103061edc1db83510b9516c60c1808117fe18f42d8808117fe0d5c0c194811876182c3db83b7072e1c3c3f28bed023e179c11f89c7138a0a4c45e8ddb1c1a3f4c61790d10cba08e47e391372a323d540868c368e1f0edc0ff45b181022ffc0c185b1188118f6afe8c0e8c1702045ec8183072e182c040863d25da482461d463d86b602040c1923d1881182e040818317b20d6c3db83b706ca172e3f290488b63178c39991c287eb026c0f1836115ba345cb088dd702e60a5404343bd8f4a38ecb014183a4be060c1fa8081138e2af41a883bd25da16c41b0809b0b96303c1c78bed043a078c81e90490572021c15781730c15172e4e389c50e1e2fb22d8c08117b2060c1de92ed1876163c94d43bd830602045ff83bd0b96303a268c7a520521bf481343bd8306020462183f5157a0ef45ff83510efe271c4e283af1b92520461d85990bce13449dd9221009a2fb445e829311f254ecaf444d18e8a1cfc8678634877b02045ff83b706ca2f641de8c0f071e4a94743911e877b02045ec818318860d446e48685290230ec2cc85e70c7a410a0c1d25f09a20fd40408c43157a31042f18351077a1dbc60781bd0ee20e3c2d88c3b0b3205f416c8bd906c21df40c1886f24b20b8444191d124d24cfa3b7c351076e47042c2876f05b22f621dec08106a2310462184d10f2e303c1c785b1077a30ec441859902fa474499f8727244a513c617476f81362f04446876e8f2f0204620808106a2178c1e2888323721e5c5f6476f82ca30ec451947e89a30fd43b7925f0f9e0edc1a88081138a271c5ff8abd18821ccc2689481075e470461d85730b021f9c16c8a9121da2f645f682210dc21bd404d8293186e3db461784fb0d8651dc96b8c270cfa53823e7d72d076e0d4404089c5138e2ffc620873309a252048e08c3b0fce2a448da962b0b2a2f6461383f317dd1dbe0408b0b1885172e864909d187516266a6946f1a3513466208c0f0f562ffa21bcbad21d50fd604083b727ad0eee577850925c10d3e2a1813a819b0ebc3c2963f05265e4c5674081819a483404042d7819e424a040c0cd03ee0d4416b834f05fa0e5c91d91d715fe289c515876b010235349768d46869f0e5c1a88d3124760efc8eb968919e6220c44285ad0ed605946329481237222a46a394790b32179c910855b1a761c9c1f691c70ec50b5e651839706a2475c3b48ccd19ae329c57142038fce34e208ac1c904050336066811505ae0d3c26680e9076607dc47288db1152175c2c983511f76578c3b287270cfa5f0456c930924aa2b1c57c80a12c1a166c4a688e511b222ec8dc85d7031e2ba495c87d70bce3edc910967d0f9d0d3e08a82d7069e07dc47288db115223648e888a52372164c7dd95e30e4e5f0458087310fae16640be922517662bea1a7c3b3099a07dc47288db1152236445d88a52372164c7dd95e30e4e0eec1a78ae92cb22c021ddc3bb19ea1cc467843bba57259646a4434f81d2175c0c785991f6e07d41a7853b140a33bc802855f244a0f7cbd28cec869f16640748a2f1a8640142af922507be5e9469e42d7822a47f416b81f723f50b9eb458e2e85af0b5c47288d911760b9c1a792b923ce239446d88a90b26063c7dd95e3147228d439383bb02ca05e40b983f513d606e42e5942313b624d21fac351071a1ca21ddc8e511b622a42c995e30e4e3eecb0883bb18d90d3e7dd8d4a85cf0b5c0c785fb0b324bb42f395cd23ce4acc1c6859911ca236c45488d92372175c2c9818f1f76578c51a87271f6e203c91042d7869e0b5c7dd96df1aa10b5e1a7872705ce16640be81f705ae47ea1a7c8e511b622a47cc42e7876e1f8c47288db115223648e885d70b26479c21b91b306ae166482481a505cd04560c783b70392))) (q (ReplayFast.packedGroup 6 0x28d45478a89024641fc0548f5515063f4a49ad08f126a3f4a573c63b107e20248c08add8e023d54847814729192a3e01a8131091a4f6c06d4a89806a4c5c1f34a8388b60b0c8438a818df2423a539c2630ffa1c0403e8dcb211e184e02b86131ea928e62128f01025a28d4846803520fe123406d8807100644fc42683e70c12547c0ca8fd2946b00d4249896b2282036a517cf2d1ffe04b401a8fa504aa080470f883f000a2f52507cfd3015236d21d3cfa5040218ec1d340d3815200d40988a0f01a6200c843884d144228ae6da908e944f3cb401a8fff1f4a289c41f880923023d5450792df20fd283e0988a0f01b5289e100863b047e09048438fc70c92493a510c66904f24c3a0edcf2d00523ffc0968fa504aa191c0ed80da942f41fc014812d0926036c401880b0dfa423c29284c909ca3d5402a80a70201284e0028c509423143c50840d38856123431c80d29423145458943a78482421c6fb8fc6853f194c9df428b886610b484397c920e9024e7ff8093053e0a2c0a7907f0e121c2c38183a7211a421c847809f042d0e9e780828b084a3ffc049829f074e0d9c384870b0e064234843908f0c924f1c15482ab1fa63e9412a802d13fe281e0a08f548517024c5d7829f174a14340a7907e81270a7c1d38a070516027c0498fff16b20b645b68b99052650f4b8183a32ee60c541e74a079e5a0a2c5b6829f175e283c83f811f140e0e9a507c491091a4234590907485173cb414f83a716da3c04014811f05151efe36a978715010a7e5538fff074e1efc16e82db17322d6469f83a3178a41ac1e783a1053e046c5a24a078526031c14582ad006a549483a4a058e02421a4ffcdcb1c8a510a145c36705263f4c054828b229603424eac0c7211a0adc24988bc93631244249907f089e41d24b1c685210d23de24888f6929b423c49ac2c31ea92416053812101a123de0978aa0917b452483a48a39eaa23847e346678cce017411a429f9ffe3d5409181271e5a3c0401e826f053e0b32441c12b024e220a443c88705ba0b6c63b488791ee2c32442c395074235da441d07f1e020284296487bad2e2e723eac7d5071e0e5c5c747d597020e745ce43a78faa07dc3ea8aa70f7e0e9c5cc886f85ba3ffa1d3caa7074e046c7aa8fff079e049c09182db1e023cb45ac803d04de03ac05b82cc90c750dc6c0850d1b1d214e2868b1e8f7f14a483f95230f7d1dd6098812b02661dd2413c2011f49208e0c48a108fab1f545c58b452c662e623eacb450faa2e2c40fd29317891f5677087d48dff1bfc6ba480f8e622e5a3eacb4517862ebc43d8b8a8f9f14b483f47bf963e14a46c7850920fd1e5e1c98ab28f23177c7a2477d982e1b0c60f47759eaa214c79646d78dae15723b7cbc30d862eba387d14b1b691bfe3618d608daf1b0c66846b9a492304234cc6b90f211986a5184c1097a17049cb465d9a4e1cc469545cb84963e1a2b1c599267637b21e2c727062705945e442e799f60f8467c4183a1c6060ca97413785ce04dc18983c519c91256a3c8cd0878b32941d0834d0437086c2e54313892a0b9c1898737026e0f1441194c2892b0b9c1898737026e07f42ee81bb1046347457897d30cba42fc685881f0da60764063949486270b9c09b8313092a56c410d4495a98a56c41a685ca86270b9c09b83130f0a0e8c1e3c2931cc6158c317909e84370f1c10d431386260e8c14994cb070218f40b284948c7b166431e465da10a346a189c313151a2a242b14299a2ee00948888298862734741a68dab0e66178c2cc81bb07460a4ca65838105c20c4c0b2863d8dae48822e5d049079640f224ac1bb0c1642fc40f92bc85cf0204680813703760b9c09b80811aee18f46808599069a179c04081bb0c1642fc8718a0f0b3e16a4483881f114e4af495d81650b961d842ad85950df20f7c6ab91a91ac21bfc24a463d810235d498d8d768c170e8487245cba17e3ae22d5c4772f091596b8e8d2484370f348354137826e086c0fc8bed1886271c5ff89c525ea02fc60787370ac71e142cc85e705260e8ca4390f31bce427c30d87210e7e2b3c91093bb02f645948ca421b826e0204065821b18390b9e9408d6e843702046808d772ef6086a09bc081026e032c0fc8bec826f04dc17381f917fe310c97a8c0e878b353c8648d1c85cf02046808d7704374bd46944137852604dc1d1838105c207e45ff8c4118861ccc330834d261a159448d886d23be0d0c9c481838466363209bc0811aea34045278c1d14a635dc0fb8ca32f361ccc05f8661161a35a407a930d1ade158c2ca891b200a355c45791a92bda3582066c0f5026d02fe1a69480810f17ec05f408183063eec0c188e511ae44d486980cd010e02045f040cd878a060c2c988e511b622a417380cd06c2087410d867d2fcd0f160c188e511ae44d486980870306175c040930917990b9e040870e810f0d440c188e511b622a42c98765010e033404083c505ce1e142d58bbf071a59b41b08873076e19f40ff809b043630d411283db07ba03a44918ed08b570d841db87e520920ee47ff4087830648a41a883b70b5647041db8081019a0b9c2e580870306239446d88a90aba50cc5f545cb82fa2f040ff45ab810203341e282e7010e0e5c5f8408790e60edc149808685cf497c17344379b921e1414990d1086d0fce39387312532) (q (ReplayFast.packedGroup 6 0x19547ff864508e2109414580ed2a4a41d405282f71e5a034c84384f51ffe024c153836a88e3370414542f78556053407740d381da3ffc14580a52ee238d476e8fd3055641d479682f720fe2c4c21280d285ef0294076828b1c6a0aac7968edd20ea00d4bec845b023e11c2076cfff051603b483f82f71e5a126c83a8edd1649126e7d280330eea0a2c24680db07d3201c41d83a685ef3ffc076907f164a0a2c076907f1f4a3ffc05280930296126a076cfa51ffe0a2c052809301da3cb401982f708b62b9c84342f781260a2c05280ed1642289c83a428b9ffe0fa483f8b2507d241fc7ff80a50c763c0417b828b1e5a0fa483f86a71ffe04b401480a50caa0824153852514723f4c4019075015221341ec92b11b6a423c33493a31c1a4342353d14920ea12342168b9e87d33c047ff828b1e5a04b401482f70d4e10941f4908704c626c436e4811a21a3dba36ecf011ffe0bdc1458f2d005204b435383e9210e098c21280a50caa19140968029014a0a9c2928add1fa6200c7aa80a9109a523451543e9884a13d479680a50d7e024c33e844d032a41d47e980a901a2201c401913f109a547c6da860907d2323c356c8dd11fa1c32353cf011ffe0a2c796812d0052029417b8655229211c4843976114e6201c2928645a78e1222292c2a701a202a47e944719e5a02940ca85251fa602a40688803109a36d4847920509ca08fc13688a285170bdc7ff80a505565134a8b828b08e241fc31d846312a24ac420c86450d5a4914acc46458caa082470786dc8c77467c61b447185ee0294155937885170bdc05282ab01de3c04049814f051641fa17bcfff1e0202947478e931f4a0954238811f10221094353907f117a3cb45178a1320ea20fc1ec86530c76549ca9890870c8a0bf42289091221a3dbcbb1830b041e1c7482493350ea6516c2a8863505ee5cfc0e59150917b3c042388811084a3e947ff88bd210e095401688f7124d22f63538fff014a10947d28255005a3a3c7498c3f117a41d41ec88f72a52084c32282fd212244347b797630616083c38e90492eee1a2c86894d091ef20fc3ff8a06917b047c61346a7884a047c7ff8fa504aa00b445e8f2d145e41d422690870c7629cc41f88070d4d22f67ff8fa504aa00b40a18f551b961fec41c88bd124e421a45ecfff1f4a09548c9820120e92046408907f012622f428a809285170a2c45ec50f173d20462388f011ffe3e9401680a5117a3cb447b9087102218ea47bc0a508e222f47968f011ffe3e9412a802d0c922044a9382010426191483a82fd21224e0c8ca94fd001e37c245ec11f1e020a7c0a18f55117a2ff484348bd80aa0a7c83a8fff1f4a09545f78525055213241008fd3106e02ac70844719e023ffc7d2809308e23cb40968aa1117a1094517907511ee143c83f48f7884a113447b48bd81262a8454f850b0f9d11c67ff8f01014a024c45e842508e241fc3ba850f154111c67d28fff08e223de8438b4b124d22f67ff8f010a5a41fc3ba828b153d1b6e28d8aa0814b42347ff8b790db602940a88f00814b13d436d811f014a3cb48468fff11ee22f42128a3520ea113484382631363052456e8f54917b0294796908d142e22f247bcf2d005242347ff8fa504aa2a94408c83f101224140a48f548db73ffc0528f2d211a1b6c83f877509222a8236dc6db1e023ffc0528f2d211a204415b952520ea2a0c29648118db63c040528f2d211a2d9c4d8852c8db70294796908d1ffe04b447b8aa1152e41fc24989d520ea11348a640a597aa3ffc8468f010db603c40238fd3014a053c5bc40a5812603ac05280b31eaa049c02a8027154221544088101099213e4294907e8db73c047ff908d1f4a00b412a8937107e22543ff86db029e3ffc5988425140f372c50346db9e0242347ff8fa504aa24dc41f87ff112a00b407782af016e03ac024907514ea41fc37e908f291a14b47aa84251b95126e381908f093608fc10b449b9422109476e90750a1e2562076cfa51ffe00f435f80c709ea0534bec908704ae29dcac480ed1fa60294632908f278e14b436d8c59084a126a53bc14d2fb2421c12b84f50d7e031c1548fd318ca423ca46852d1eaa109422780ab093741d4a288a7712b220dc2e88c8f109a236414788a50d52126a632d7d9140930fe324907f278e30de381908e984f095470f8055140d2ff67d28f0100aa3ffc12a90752ec2387a5f7cfa51ffe19248c986d9278e41d4358908f0c8e3f4c711939096970954016883f0ffe372c3808f55291a423a238cfa51ffe464c83a86470a5a109427a8255005a1afc063952914ee256441b883f0ba2323c8ad884d0ffe23646e588a51eaa126ca468471211e36d4b388b4b1fa52fae0d080a308b2573a5ead08d1ffe2de47ff908d17aa116c8a64bd5829a14b25e0c03d029a37e2508c51b14212ece8468bada9ca421a5bcc70920fd2d2e15d8fc696633ffc846907f14ea41d4be48b258e16421a509c02910121ffc50980d095bb00a448295e71b951a9e3ff80d1000a01f21b5cfd306d62b72244c701211d0dae31c80a9151212242e980351d1a3a448c0880710061fbc89f884d06d20fa41478db528863f1c64786a7211e235c163889706d641aa589cfff1e5a41fc547c48d026200d454780db0c1218e44019087109a5dc4585d51f1fa52a0e21289b10c7e) (ReplayFast.packedGroup 6 0x10ac83784331ded10ae215842d1df5131e1608788848b091477344bb82aa0022217c26b04d210ba254c1291e810fae0d8819d0b0d0fa61f483ea8937193c4234471832607d221dd13f14c510be75183ce87d304cc0968f2683b7076c77c812b1d95036e02d8b5a81af035c00180da823b04741f49160880300c46ee43eb9d8604c477c43e980ce04721d3ce891cea150c701436b80c600f40a68bea84af095c76b82631f3d095e12b82551df50cfe673825504823b7a19cc3db1b0d0bde212840084e7109421697c920e1076e09981271e990366212913f0ffa25ac6289075089a41fa057cdf71e0102b602a81290201024e7ff80d920fe2c94049833901b241fc05780ad1ffe38d413c82ab240a3cb42128455151e41d2049c0d920fe3ffc5928fa51ffe024c05680af067209cc7e3824101b241fc24181db1fa60bdc79680330262036c40388031076213485b86092a3d0bde7ff82731f8e09043348483097241d44ac84252bc109ce33486490d56082c139920505920bda0edc33901b241fc05780ad1ffe024c24181db1e5a00cc09880db100e20ec3f782c31eaa0af47e38241116d076e10686690c921aac7478e93095212ec47a82a906fa0b0c43081db21ee09ec902433981b208b683f8c371ffd036605783390caa02b404984b31e5a12b483a80351ffe120c19f908f0d5603b48438639045a3f4c05480d91512201c21287ef06d63f1c1b48f55028e50521b5c0410412018c135867501460b1c28f8860845b02b419c833f211e03b484380af0caa010404984b31e5a12b483a80351ffe0a9c161822d1eaa09ac8c084c71f8d0cfe0578339015a024c2598f2d095a41d401a8fff09060cfc7e9977114090cfe054870f01b10ce6057809309663cb42569075015a3ffc1f48339211e02bc04984b31e5a12b483a80351ffe120c8c080d91eaa02a41454339815e024c2598fa51e5a12b483a8035015a3ffc24183a7106e20fc8ad8809230203647aa800501523f4c15d8fc704823222057cfff211a02bc8a6428b85863f4a081c18d2b9d034e15282c103b502be05680af211a3ffc0698b7901db116c51040d39ffe4234058c6fd211d02be8468fff16f242347ff8fa5015e3cb40588fc701a64532058c0331ffe09044a58837107e213440492730161034e6fb80ac8163460437e8934815f42347ff80ad0126120c2579075229a00ee7d2803b211a3ffc7468e910cfa02c47e38241129625644f888370b1a456c37e908f01a63f4c1578ac30cce09ec057904881a713d40398e8d1d22199c21d889b11860cfc160906a8163018c1398bc0815b02c40568f011ffe024c24180d320fe04cc0768f2d0052036c40388030fde1ff442681030516421c131843318a22b74309428b812602b40588fff1e02034c0768f2d0052120c83f813301b6201c3f78803109a040c1458fd32a3e183c19c8fc700ae092c11a43398cd21aac32a8209059209b490282f7a1ee0a8e1638860851702c404980ad1ffe3c0406980ed1e5a00a4241907f0266036c40387ef10062134081880b054e0b0c7aa8153057a01540538fc704962b8c56e84ff0201040e7968f011ffe423cb388fc7141e423c7ff8f0120fe04cc15382bb1eaa054cb6384cb15bd03b678080d320fe04cc049848309720aac5129075085a03b42318b6481db00bc11f826d1f8e015c03e87f90ff6456c44883e70c0e08d2069c093090612b425990751e5a00bc09680db100e200c3f7913f0ffa2134b97908701da3f1c02b824b2ce2423c0698fd32a3e183c11a40ed8cde09b48be40b19e023ffc84680b11e5a00a40498483025a036c40188070ffa21349398fd30dfa423c069c12d00520b0c7aa8055057a3f1c1258078816342347ff8b79211a02b47808fff012602c48a68fff211a1bf484784af20ea00bc023864f1cee38849f6823f04da3f1c02b80d31fa6040c07681db9ffe2dbc1e780ca8207047c0938adb1ea9034e05b86b705460b044b08b6f019502c67ff914d015a0a947e9809301ca3ffc78086fd211e12bc83a802f0c9e02c4069823f108d034e0568f01152a09b413b8fc700ae034c076c2cb1eaa2384be340d39ffe2dbc1e78a9c81633c04017863f1ffe024c24181271eaa0b247e38057049602c421283e710fe200403f40b19ffe02b478081271eaa0b247e386690c9e1a4c13b9049024e3d5419a82cb20d502be351863f106e20fc420884d112a1fd46f988cf07d61b1419c80af0162176c3b888c6815b3c047ff809309063e940168255015a034c79681db025a41d406d84ad100e200c83f883b0fde2134a9486070c121c0c8478b0b05860af47aa8dad1f8d034e7ff8fa504aa120c25984b920fe41d42168958815b3c047ff8fa504aa00b40498483211a252c41f8809015a16bc79640ad9ffe42345bc809309063ffc8468fa50c823c04016825512961bf4847883910b620fc44a8837101621347468e9109ea12bc83a83e7085e10a406980ed1eaa049c02a80271fa60af47e382c105be41ac19f83950ad603fc08188b3015a134a076cfa51ffe3c0412a8ac3005a252c41b884d05860b247e9827d0d460d8c14680cb05961832069c0931ffe42347d2802d04aa252c37e908f1072216c15780e505863d54093829305820b7c3068a9a81273ffc069908701260296385907e8127034c84380ed014a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c047aa823f014a3f1c13682bd015b3e947ff8127012602047e9953305be182414640a58cd200ec35586491ffe3c047aa812700aa08fc056845d045a0834052863514de467c8b390db21ee131c37b422d8c723ffa056cfff0cd200ec3248f0106661a3a052c093010200ec15482a7046a0b7c7968fa50c0e5b6c42e40039ffe000c05290870d2608b47ff8f01014a421c0018f5509123ffc093805504c6024c0408675057a0b1c7e980ab015a3ffc0498081007628943628f2d099210ba116cfff014a421c001822d0d270b24244422d9ffe029484384891ffe3c047aa8127014a08b400145ed814e10be712916e85cf3ffc04980811fa602ac080880b22d108b67ff908704c6024c040842f015b3e940798926814b000c01d866f0c9245ec0018f01014a02b411641958e0641fa056c66f015a3d54b2f8271058a0f3a056c0a5211e00ec324866f1ffe024c0408127015a065434940ad84e20f3c15c8fff012602046418fd2814b00ec17391a080073f1c7808fff0006423c33296710e06212483f87ff140a3ffc12580570126020401d8235023e04b479684b300fd000e7e380030d9a3c047ff80ad210e198c052824b00ae024c040803b046a047c09685ed1e5908d68b58234815b3ffc12580570126020401d80ad240a41fc21281331e4a00ec628807d1e5a00b45128fa48d9b3c047ff824b012602047aa81270fde421c366908f22d659c23f7cfff1e02049c1258093010245ac1b446cd842e00ea199c1270496024c04081959e4a1b72001c0031ffe065483f8703211e0b2c47f41958076000c11f8fc71e020654843828106663ffc796812d012602048b588d0832b3ffc02b803b015a423cb38884922b61ffc42c809301023ffc0a4823f007601fc2598f2d025a0b7a03fc52d084a113483a802f00fd02b635584e50cd21b3437b40038126020411f8f551ffe3c040ca907f0e16421c381908f007614bc09386ab0d9a19a437b868f0992109416f885d10b21ff44058dcb000602b236ec425089a372c0179074832b3d540ca8fc71ffe3c04093803b0a5e08fc02b809301021b74334868f084a113483a802f1e6d1b767aa8fc71ffe00ec84782d105aa59c470488491e5a1ffc24241959f8e3ffc7808127047e00ec843828106663cb431c8843032a12b4bb046398126020436e8fd2885710ac31c40b1a1a202c23f6c0632b9d0a8e33a820b0dea0a8a254c4a913251ed60408ac88f131bd41658860898f1bd4074820d098d1b361d483cf06c6085a362c6ab04121954430469b910a307231cd0771df210c48364433a5fe1c9486843e99af6218a1a7c3e9069e10ca254c081149d11761ed83dd1efd0fa61f48f0c88673d040928ff687d33c640958f2687cf003c179434f8262048c7a6433f88023932199d44d280a2892122c249049a410a077c3e91dce3c640978ff681631b3486b80ee815f091419f8fb280f71b3c53f403ba11a3ffc03d803b057a02c203dd08d00763f4c0578fff0e121c1c37e907f210e423c076826d08660b247808425089a3d5402a9075004e049c01788510ffa01ea057c0930102423401d8fa51ffe0abc38386fd0196421c84782e71586095405742e784e20b1c1e7428d90ba20ec9c842578e3255aa0edc2571f163b9c12e8ff8827f02042a292b905cd03660ed84a91dcd034e136845b0082185201dc34f211a3ffc06c803b229a42347ff8f2d01a63d548468fff058602c2069c093010208fc8b7885d10761ff45528fa504f21214780403b9ffe42348a680b71ffe423411f86fd0e12423c83f82c31eaa00ec13b80d280773ffc8c99075012602047d282011072216c16f814f024e3c0474b803a81b33ffc0498081211a0d3c11f8fd30d46036479680a926c6219c7d2812d1e0209e48a640d99ffe42348a6813f055e3ffc06c908d069e08fc13c82771e020f3c14686fd1eaa0b2c847413f9ffe42348a68fff01b23f1c846834f0e1241fc8c9907506663d540a18363027d0cce7e9823f051a2384780883704f2209a06cd08d01b22eb2146cfff012602048468fd30d46117206cc09301020d3c11f8fff051a3cb406582b704f23c0409680d910ba0b7a06cc09301023ffc7e3908d051a3cb41a7823f01960adc13c8f010dfa423c334805704ee0364894428d9ffe024c0408fc7211a0d3c11f86fd0e12423c83f8669232641d431f863904f209dc78091292092015c01784250d363d540a182c3291a3f4c24186a307ce223c44a887f109a23cc400828d0d8a5f1419a83328d3700bc0938f251b9518e68c990751ffe024c040834f047e3e9410080cb10720abc42d82c31eaa0b7c08f81271e0218e4441433386661a6a3bac0b70e1f052ca4546dd91c245a2353c3ed2265191605b82a50fd912a62548ff68c831dfca49463b884a14b21a7d08d1ffe45341a78fc68c73120c01d445d824e54ca1a7d08d1ffe0d3c78095b916f10d3e34b8425211a3ffc049834f1586117424d80b088bb3ffc8468fa5055e00b449b8837107e456c3ff96711b9625321a7c241049609247d28f012092193c52e95c11ede424434b845508ba41d42af834e80c301848824613836a0684a2d460d808256122d7c5b913c5091619f82451f1515ae2c992a88a4b16dc3da451f8b6e4ed2265c4a7230d10ce327915c867318bc1ee8923067110b628c8cb08857) (q (ReplayFast.packedGroup 6 0xf8e2eb8593010207e40fb96d70bfe237447e88db11521c4c34b961311261dfc89c83e30a5a41da1f1c5e913b61ecca2483e291271a5c3f390868e2707e42eb80810e26032cb0887270dd2240c6ad47138fca020434b9613210d0ac63ac875721a21dfca4989db0f8e0ac234ec7130d3a224a53bc0f50766245253ac1bd0bae02044638a73107e4362539d25b1a0929be0b28a5294c736cc15b4a538bae075ca1290d8947317f428a8687134d28d629d8d50945f1a5c2cd978a945741041308ff690cb14e44324a278a761572482c8e5032b065446c40f39e6203ca41fc16d193111be28a86832889055e0b48156881b45248ff440b8bae27bc1f0850b14d2102c2068169092e1cac39a846e8f374a7463045ad8372587a09ec51102790dd63b887bb125a46e443b91d106e90d7611c82bd2255074610e835d0bae074406395a90d7e1e6c2df8789257907462eb81d903a616b40b281d123611cb6a1787710f36031c39647898e4e059419745d98baa20fa098c5990f11035609880d486d709bc1b541c38b1a57e20abc1c302ad13de27b85d8885b047c21645f180522412264c737099110469768dfe853f12e414f42318be210420ccc621046100fe01f819881330d7404c48938926224a0f3c17d03cd28963ef950093d3046c07489e8808b089c1978045055928869848ac68f1f1e3c9e94a178a3a4caa498d30918d90dd63b581bd21c246ac7a2837505c21c9c35f82891261284e9848ad4941f143cb9b4a07831e5ae40b9817913d24672502c18f0ae6160458a89e9122e5ef24f8c58b0a62476419b8c4e93c70d2443549d58a0a162c3418409086a150c37449b18b164b924c9c58b24b525ae4ca808114a525365a48081184124de0408b8e85cb4f54621415785ca055a49acc1d01022d1247fc5b9250523de6bc8081178d23ce695979b194603d46b88cd31ad523460fe8abe917b5d2cb1647ef8b2622f439387ef0cb9233e0fb8b1087230e4490c48c78b163742462c20f041a0e2c50d48bd8baa46f2425c84b122522ce33e93588fdf05f42cc82f9244a0f7c8158d2287af0f5c29987ee91471cc47f744738dd2356219ec875112e11cc6c98851051e0ddc1ba833d21f6226244ac3df2f4a348a448c0812c322d1a447d30918f12216b0c8b3287f305f41fc48678e4e1cc4433449593b24f543938731105a1cdc8dc92990bca1252441c16502fa3e5c39b487f83f22d1a433d1e30e6d218e3748af890c349d439b485d8b2e3ee242cc5df1189210e8cc8736908306ec1cd91f4907f5afca7d483b8e96209e2cb8f5887f317941fc481195522a6c54c91d515252026a378b3a8f232cf49ea8b828bb30f842ec87909003404c807848d1e3d1fd61d794d48fdf1dc40de889682730b6c09c47979d9e3b1a3c8c40921cd1e260d1910e8dbb17d40c4912f27a91b660e08b808d9b10242ca85f503123a6a362d46f15311a4e45497e68ccb1a0c85442df81020b7a31ccbb9010235aa307cc1f01022d1a10ad559042918260b9953e8c0f167c30545eda69a0faa297d29d1591132660d8081168512260408b38885f2bdc0408a9a873f2ad40408a92866730540408b3c86172c140408a9e85cf165494542cb8ee229ea163c1bb18090a8e1a68b36851b0d345be428b869a2dfa11ac12d1e4508b606a8b1084331f5c39c8aea81ab035455a4195a3a201fa0a1c08105b20b7454a413187321e5a097c3df114a47448d240f38d861e4206ac39f15ed02b609581311d7d02960978f0a812704ec5cb407f8bb6312a01dc50f160d00160018f0100763ffc002811f025a049c0998f2d00fe3d52002cfff014a024c7e382c9211e281405280050126389c7e340938006024c04080051e023ffc1258ac918ee0294056907f0a0a043463940ad812602040a48ac8814b00147ff8f010126020401d8f5500aa029406a908704c61c0484786ab057a19d40568655144a0a8c79686f7099217b206ac0a5000a468401d40a59e023d5402a8fff012602047e3824b014a035484340a59e023ffc7e3824b000a00ec10b828c800b3ffc0018f0100760294002811f025a04cc796807fa0fe12cc0ff811b0a51001603f800520fe2c947ff407f814a08fc03f826d04e2412415d8fa51ffe000c780809301025bb4079802d00760804109821920ea0c2c84884b9102101fe002907f014a08fc7ff80031e02024c0408fc70e06423c065828b00ae024c040803b05be08d442e88590c0e183c41d884d2722547c7d282ab1e5900160528fff032a0b248478a05014a065415d819504da029401d82c9211e08fc7ff80031e02024c0408fd32dda321c16f81430966001442e87fd00fd065611f8fff1e023f1c02b8195210e198c0498081046906567808fc700ae00ec29780a5047e3ffc001809301020654116908e832b1aac33484e505861bdc16587890d8a254c0a196ec814b02948438fff091206547808f55057a19d401d86ab1ffe049c02a823f015a195417384c905461bda0cac0a5210e3ffc7808f55024e015411f809301023f1c06ac663046902967aa823f1ffe3c04052908f051a09b40ca803b015a1ac432480d509660aa436c40d59f4a00b47ff812700aa024c0408f2d014e45bc2f6885d10b613243fe88050dba376406a428d9ffe3d548478f01024e015404980811f8e08b63328234814b) (ReplayFast.packedGroup 6 0x46c35f96d501961b8436995668433107c48b41bf80ee10f209ec18f022207e404081b72d7201cc09e8c60832b06540fb81f901021f5c5758219239106561188ca3046201443c981f90bae02040fb96cd1612162c66986eb0a0a03d4a30838d2f6901460fc8081032a35e4028853b1a0901460df81f9010206540888d2d02fe047c3f18050837f07e404081951af253ec46d88a90b26296c0888d2d031e35cc9bb87311a0a21cc9648c7b22ea04520cac17f03f21f8c0c785fb010206542cc81cf03925e6c65180f501d240140df8d6b11ca141c46b88d911c622bc4528817067a0f146ac91a91ac6033c9a897a5026a101c1ef807322fe11943a7855e878b14e4861951d078a358a19ec8e511c6205c0fc8ca3010235ac28380e92f3603d42cc818f0bae21cc08a90bd162a358c19e8c78837f5e6c65180e9200a03d40e48599023e07e42fd808129f64a4446b88af00a233f41f18cf9235206fc67d43e38a72430ca8e8cfb078b11ac2f294cd0f1a1732028d79b194603a480283ad0b3207e40c78873022a42f402880810262149c83f4051812e217402881b7231e49da19ec0cf102604d497482632889073e0bf81f90222020469595e525221fbc674419582fe07e40888081039e23cc0ca8ca301d25e6c07a83ad03f202042c994fb2522236c47188a9102e0cf46b3816719fe141c0678813140e04d461e8c74832b04440fc808111e607e4651979b01ea047c04081310bae231c30088d7115e0f143b58194878b02046b3816726a635520cac5d7032a18020e7c1f902220204695865d2bca46c20bfc1f90102233c0e7859903f2063c04082312f360eb465181f701ea03a45848b0f11ca4a4480288d715d622bc439811502fe2c1c8618b05019658740284231822207e411841cf83f202040e788ce867b1dac482423183ee10ba0e7c1f9010207dc58789390fad06fe2eb902c82635b4cb6c411782ca5a8491241118b2606f40fc85d7010204c40fb8231022217fc46c88db23724744454811724f6073c0df961f2416358c0b28313a59633120dfc1f9037a04c40fb82310bae164c04081110bfe23648dc88db1152045c8e8927b161e06fc66241cf8bae5e5a08bc5d70b2602040fc813103ee08c408885ff11b622a446c91b9022e06f40c78aeb253a032c62b80a1039e33ec48094231a0605945e491090e4e0d246d841cf8102282c2cd81bd23520fb490f90bd039e05940ba87271a0607543af86d31b7d08c60fb8131022e164c0de81f9031e175c040813b062632cc41f8a7311b2236c45288a9253a315c050823119f6033ca11816522120d243b184cd0a8657c467e42318262045c09d81f903ee0c4c41f80811966236c4548593253a315c05088d92372175c2cd81bd031e08c41a492d08463020441f91991a0617a406586d3037a32cc46c91b9045e236c4548a09141a235c28d85310b26175c2f78763288a1cac39a867f14a607640b480c7019208c450b8cfc846308c419e4313810202fc57541118a3600ec8d490bd02ea04420ebc7e7000904c62c981f90bae02040fb96d70bfe23648dc813102ca5c52098c313027616640fb81d70d06175c2c9808103f25b5c2ff88db1152063c8aa852d078a179ca69834902610f163f3907e8387102c0e1431383ee075c2eb811703f202042c996d70bfe236445d92b90a8229d446d889f037a294c4ea84cd19f9075e2eb8593010207e4b6b85ff11b622a446c91d1117646e408b8cf924f64ae46628d5902761c9c189920a826316640db9155026106fe1e281d6822f07dc0de81bf25da29bc1f1411192a6141401d81111612045c87b43e3837e4bb409d81f707c6164c0de81f9031e175c04096b908e60d242678cb30a36032c46c88a50a5e1a149738c7b288e1dfc39389db18e2033ca11854321fe1334639452f9966236c45485930ec9133e9848ac888e7063c1f196b9037e4bb409d81f70b2607e40409109123a5584039809711ca236c454852f0a36032c239868513a64b9c63d84cf18e2033c53b8a44899f1dfc4e989db07660ac4aef87c488e702040fc859303ee063c1f196b911ca236c454852f0196146c8848097037e4bb409d81bd06ce17ec239877f0d3a1c9c194832f13b65aec9588a2f2d2631c406794230a86426c79985292a56133a34ec5930ebd11ce47288db115223648dc813b0b261f943af87272e2a1eb42a188d520e904f616d813c822313d428d85050076277c5848025022243da0dfc3e303f21f9c0df80a1000906fe0fb83e3084a164c0de81f9010206fc0b2817d02763e5c5878c791966146c16d8685121a4d8446e88fd0d3a23c20dfc1f707c6164c0fc85d7010211cc09d91a9007617fc46d88a9253a020463c81bf18e100ee28d803a88e707e42eb80812332223a1f1c3e302ca07dc2eb8593010207e4b6b97a287c711cc976813b0a621c4c3bf83e306c208fc2eb8593010207e40fb96d70bfe236c45488d91176229446b81bd06ce17ec2f788930e4e515cb5e816b14fe032c10e83252a225aec00d800f038a1de444b846b0b9a1e9c2f487ce8ef30f4c04087790ef61d7c33f86830d0228ec46593e1106e120c0679093129614b40758f1694ff175c374830a91270f8c04081f92c22032a239c3e30bae164c04081f903ee5b5c2ff88d923a207e42eb808101965844393933f08e5))) (q (ReplayFast.packedGroup 6 0x162c2eb860111b246e40dd822f23a2235c4578875226a14c42f79733117a1dc41eb890126ca50bc393873b0e5e05940b486a101920ca41708377040a0a3c428885500121b7c23a8187082624aa1f7c8410e6d026604c87370b16175c30088d923720044608855d037a272c45d835f0262236c45488d723be1ae494e8c450eba087468783a907de059462981a303aa186c3ab827d018e0d74ad743efac2238a439383ab8dd230a204cc7370b16175c30088db115200444218be11fc21cc40b292c9230a2f347148c0680171cdc04c81fd07de4da439b800b013207f41d58b2907de510457a43ef8022441c55843ab83fa026439b844723921cdc04c81fd088e0eac2c585310bde2bcc29b94fb1fc20f7c46b88db02ca22a40c492c911861d7c3b18ac50cfa109c1a48aec8757004455883ef157d06562fe8c28813307f400587370b1614c42eb85ef032a0d7c43980992182235c46c88bb02620e8c1d5878b165206249b588c301ea101c19c847322ea125e48b917288e7062486088d70a62162c2f788c3080e175c98484728673187419c4473a182236c454858b15a657ac4a38537230a1d7c1ef8acb158619f42cd8b2708c910f61768f53043a10d6114892317110eae1d185d70b160d7c86088d9117604c446d88a911ae21cc29885ef12de284c0c4896111864dac3ef8171080e03d448b887c84470644a9c867281331cdc00581fd032a21cc1af80110bae251456083a50f162ca455f87310dd22adc8e688bb24ea5af40b283df1b9224748b980972dde0eac892826d013106560fe800b0e6e162c88b858b0022175c4a2894106be21cc9848aad032a180446d88a9074605c443e823701164fa421a8285044a106c210868e82e3088c04a81710a0510d610c8917157203d46694219823208620cac0110bae4c247348aac82ff333c2ae413d8fbe5002098c20f0412343a005c13d0e6e04c40ca817f0376002c39b8131032a05fc0dd8435104a07f4574417f802205fa21ad10719e90f8e0088bf307de30420cac131027a1cdc0ca81bb00161cdc09890c111b622a41af858b0bae07f458087311fc214dc0b283df1442218c1e2c75f046319f4b7b400bae4a002a098c13104610eae6e69124846304f47708230867b1a141a9905c84631cdc00881fd23322afa09ec13d046207f458142318e6e4ff409e8195802207f4559417f817e2fca09ec73727ea004402881fd158104c69fa873682234ff439b405193621cda010c599111a2c54a824011810207e40088d85002213340108599022207e404081f715ee32cc46d88a911b2229428d85931a4a01449768ce92d4a3484b50921f112a4eea028c0811a561f9c09880512cb233a2028c17d00a104c6295907e80430044266811103f2020400881f715ee32cc46c88bb1a4e4ae467488db1152164c50e88c500420ecc503879a804304440fc80811a4a008400881f715ee32cc46c88bb1a4e4ae467488dd11fa236c44f88a911ae22bc28d8593143a23142fd85d71a4214ac341887907ca102469186e1086a17a41d983df0f8a27c43ac8757056227547b890d70cc1008608881f9010200440fb8af71966236445d8d27257233a446d88a90a36164c695856f02ca0144266802080a3063cb5c879a804319743f38d210a561992008c011022207e42fd808114b234b43f2805103921e14098813d1ae616640d5846b00423594bd680ca827b07e40088081022234b465181f9010200442eb813114b204446968cb311b222ec95c8d05261231ec43988db1152235c28d811f0fca296c0c7813d0b36323209ecd6d1ab614ac4f883ad212904c60fc80110102233a01dc865083e4bca010c5e70bae330428880cf11b2229424b83df0756156a008c011026205fc2f3967d027a1b1c3c28021023e063c0fc8081194640840ba91a9007606520bfc021027a146c651817e804304c4008859b027a1edc0fc85d70102008402892ed0bce59f4363823109060cf40ba81f724422bac393834d0076511a19ec02118f908c6363802103ee2c1c919979a826304c43db81f90102014452490c111ae477c1184131826204f2118c13d0f6e07e4040805114aa4d7cb364011827a328c00841cf82da27ba0cac13d02fe04c60fc80811fcd004600881f9023e0204098817f1fce04f20bfc5d70c06235c09e87b703f202040288a432f3603d465f4011827a328c09e818f01d205fc3c28011027a05fc3c281c90f6e07e42fd85d7010206540d581f708d62c1458491e511ae22bcb73979a82ff1edc0fc808102fe00860fb8952802300440109020827b0cf40fc8111010204f46938a1b0f6e073c2f3967d25da33a42eb823129f2236c45488d90b26063c28d83e32af210f469180cf078a1c9c3af94470ece19f41a4918a87c7146ca7c88dd11fa235c50e8a1b0f6e34942b293e3197e23c41c680f518c254e448a413d822207e404083e31a4a175c11894f911b222ec95c8ce9067a166c47188172372063c21e8d23255e0594b5c813d13c6318221ed42106790f8e08881f90102175ca7c88d911764ae4674833d11b622a446b859307c5102e1ef96f687c7286c50e93e3253a0e345038c60878b16645e493bb02ca0f7c9cd433d846204440fc80811a42175ca7c88dd11fa235c8ef88af14361edc0e78517023e1edc3f286e912ee1c9c69287ad176a) (q (ReplayFast.packedGroup 6 0x398c20294df03124a749b5889901ea101c0b59773052650fcb0e82ed1d5a0b4c16685c50d7e1b8433a96d50e1a1d6c868867d07d6377c533416b9652280c5618cdb0f0a0e8c70e8e6302d2086443e40f980161cdc07c890b0bae162c30087270022047c028800911ba23f446d88a90f0a146c0b5929d06be070ca1f8d17037254aca118ccf17a5070e46c91b9002223ac0e9416b8f0a0e8c70e8e63165217a44ed87b317e226ac35f929d15860d840b8887d043208dc0458be9050a1bacb4d416986be05c207cc05100121e141d18e1d1cc603e439b816b02ca175c008858b0016180446c88db113e22a4452835f253a05a414983cf1f6a3d4c5e989a1133e268c11380cf038621f448e8bd082d30d7c00487850746387473187370b16175c005860111b6227c45488d9114a00444758be7135626944d48ac303862f940b8891d10f903e60288009074603e456786d313c103e602880090f0a0e8c70e8e630e6e05942c585d70c02236c45488d723be22bc594801106be2fc44d5929d158605c443e891d04322f944bb8be880a31cdc2c585d70c0223648dc805101f24c4a088c2b7056608a48d140f980123b840e8873702d2002c2c585d70c0223648dc8051037608bc17e8111146e28cc498823f03124dac07c80f70fd220dc65c8213043a0764a838f8a8223044402841d187de01462eb87370b16002c30080090022074402882310a92242c39387ad0da6302477083d2846301440e887370b16175c005860111b622a446c88a511ae477c1af8009023e0044118851b1dc2304c1e7838d26121eec5e6876902e2524c70b8c090d7e0b5a118c16503a21cdc2c585d70c02235c8ef835f00120044770924926122f74adb821d0e4e5444374818d185501460e885d70e6e162c1af800b0c02236445d8131001200443ee80511216151c39383df07a608c48818c0884631f7460989b306be345c30088d723be08c44ed88ef02e61da407080250f724e7c370971f18150f4e2eb88d91176162c2a3864307be0f4c39391b911ae477c29880110bde06f40ea9423018e03244778c3313761cac3bb8819112e1b8c3dc4051801207442eb87370b160d7c005860111b222ec09888db1152047c008816500a208c49848413179908c64d9835f0bd21b4c7c29309179a56dcad487270f3e45b437496b9180d01460b280090fba074439b858b0bae002c30088db11520d7c08f8011046201449848bdd082756dc0b887a51c2d08c63ee858b06be180446c88bb026217a43698f85132627349848bdd2b6e56a4393879f22da1ba461541c38d06070a0e8c0091dc21cdc0088be10b16175c30088d723be00449248bf0830f2fcc92d8c0282ff269c30040098e6e004400482fd02da4da4969890a8133537c65440098132002400587370b1600442eb860111ae44d40bf8c0103760e8c0c3818926d64f4407a8d130dea43d42ae4187813205fc0088c010e6e162c2eb94df1a3d05fe004809902fe07443c587370b16175c005860103760e8c46d88a9030e08c437a84690eae104c149909e8827327c8c296af193908c62c5860111ba23f428d878b0746236c45488d7226a0f14149909f0eae11a49e586e111e23f843988537230a316c0b283df0ebe341c1b18230878b3a5465041d18e6e162c2eb80090c020e8c46d88a90fbe560ca19417f80120e8c39b858b0bae002c04c860111ba23f446d889f1152235c45780110a362f7c149838102fe300c3c5943f25a6072c7f0853728fa05941ef84690dc21bd44788bfb17960f941b183c517ed05fe39b858b0bae180446d88a911b2474446b91df0132004496993dc813305fc004809903a21cdc2c5818926d603d41eb855c87c708648b9417f801202646e4878b074a0744439835f0e6e162c00885d71396180498488d917b646e40bf917522e6064411b808b225209f48848165273a3aaa0bfc0c702fd07460e8800b0e6e06ec2c585d70c0223648dc822f11b622a446b91350a6217bc0c3818926d64f4407c87310a6e46143af88c30cfe1a0420a941687af0e94b3683391b921e2c2fc887306be58fc1e7943f05260ddc2e282cd05a605e40d181a706321f1c8b993e900d90dde6e483a52cda58fc1e782930879074604c80091b920e94b36835f0e6e07441bb963f079e0a4c1768fe102ca3d4c714843483a3002c39b858b0bae180446d88a9074a59b43c5801103a250fc0dc8187253a46145e889b91a32308a1bbc58b0bae180446d88a9253e3f84398853702ca0f7c1e241d1a30a2f920c3c51b0b16175c30088d9114a033c36190930b16175c30088d923a2033c3618a1f1b5e508a04cc35f027a002639b858b0022175c30088d7226a002404c8cf527aa300204cc0090e6e162c2eb860111b622a404c8fe10e6214dc94e81650ebe1d8c37483df18aa19f41a496f719d502661f780090e6e162c2eb860111b2474400883e325a64cfa004c009030e28c404c81bb0bae1cdc2c5800b0c02236445d835f0262236c45488d7226a047c29885ef222e35440c483a926d64f4407a8d43253a1bd444c8c6b080e45d410c950909e613c4169802508ee239c0b98e290a59061e1f78098801302641af80110e6e002c2c585d70c02236c45488d9237200240c391d1253a074402d41878b163f843988537253a05941ef91850ebe016c1188cac8013) (ReplayFast.packedGroup 6 0xeea0bfc5d50b260b5c0bf466587822a9a330d0f71541197642b811701b5079e1a0834505c2093496187610b1e1c9c0f3873686eb178c1ba431da7e60c72321cb47168a17545498b450d0a146c67145eb8f1645dc1c345d9874a1e2c00645cb8e621b949ae45ad92461f6a1f3c3e71cb115c6607931b1a9d15be08b81368acb175c2c988df0c01152657a946f1581151e67b8d4f0a6f164c64d8cc48a5f004409b4517a3e604da288d49f0eca164c09b44fd9a9e175c49844d995fe2c0ca208ab2899f135c362447d971e2e2ca208b3888eb163cbe6417f8d0a05fa1e6c53b16e5000e1e681af000511ce5a28bc3171647545bd446995fe2cb457891d515790dfe34f837e881b04340748d9e853f1e144ed85e723062f24875829f009a1032213c31f2d21105621384152eca172a1d5c3ab16b110f62c784d8886b402c781812d1e5d109e20a8edb04823b8a20aceed2eca3e3a209c4ad1b29101654983a115550fee62693a887df1dac398954b28650f4e64a8bd916b24c6c64943ab907a2d7218ec5930c0253ec2d0859f0c162f1a18cc3190e6d003600f8015001a006c0e943198632002c5a6853b16b50c6662e80bf16b10b5e282851b154508c62e8886a84273e6c182902283b316646f3829329960e040ec831d0e3a543cab5898f0ab6072c15684b91f610766a658599230648848ac804d277a0ab40ec82ae818b37240fe878b074a0d7c0be956110e6166406281d1111a15c42c2819108d21bd407494bf186a4f648b985b90e2e0fea0e8c78b012a022c05091730c3a0f6c31783dd01d23e544919354818b37241af817d2ac216640e881690e861d2c8258585036e38cc6fa80c482d30cbc0b4832883a31a5c6e7861703a1070e1af817d2ac2166429c83a32ee60f3cb0e81fd05da4a6472388350fbe27848cb91531b9207345eb948b0385076625c952a83a759b458b41d19b9e45e441341c3855a0adc14d86d4832b1d0ca03416b81d2043419c416986325ee208bc169037a04bc08b801102d630c4b0f88d082d7159c0b4c12f02d233d42c98011182206ec2eb88e511ae236446d886d237222a41a6818926123314998876518d64aec69a867d06c60d0c050940e82d3002c0be812f0b26004460881bb022e34f42eb88e511ae44d488b818926124cdc6a8974f18d60e3407a81fd160213f46a195690dea16142c096b90a5a13c2097c16b02d21dc40978117002251c42ec86c317f105ae0b4812f022e0dc400894fb11b622a446c91d12372164c2eb8be7253a1cb45e94169825e05a4008816a82d300440978117181253ec46c88db114a47444548be10b26002c00885d70a1e1b0c94e8bcd02fa58440fe872715660b5c3ca412fa3e205a40dd81170016175c2cc94fb11b246e48e881c303fa143c3618195019e04bc94341c38a7633b20cad54f15d105a68f8800b0b32045c0b494fb11b207f40ca91b90376175c56c95150a224a1c361812e832b07f41af800b02fa06ec2eb961f032904be8e888a52126446c097419594420874b0895110e4e0634b5c886282d30654005817d022e175c2c994fb03124c2446d936b18c622a407a81fd15f632bc07d81692c2234dc70b874b0dea559c23e86d4832b0d7c3ef8195071a0f3a0cad4fb11ae44d4b51412f82ca04bc2af40f38a1e03ca08bc1d103b2070c0e981170376065447288d711b644d467a8189069a4f44a698d432d5e34d20ecc1d303a2045c0e181950a76066c0dd8cb311ae44d40c493372e9e4f441c680f519de11dc37a84f30b021f6a0e9c1d303a207620e9c1d103a64a4451a41d99aa2045c0ca85d7222e30e487185910a0e1b8469a8cbb1a85074e0e8811703864c6c67b41d1822e135c0ca41178386004408b8c1102d714ec5f94117838600440b58c010016175c2cc859311ca236446d91b91152045c90541c383a2002c2f2929902fa1c9c8d481d3038634d20e9c5d70022074400585e525321c9c0be91a90ace0eaa0e8c195001617942eb8599253205f47ca87272352055c0e881d30426239446d88a911ae44d42c9800b07f205f42f292990e8646a40dd835f2ac21c9c00885d72062062498493370ebe4dac9e8805b071a19f407a8d2f1246476c23b81d884271ba465641d985a613cc2c0835c83a706ec1af87df11ca235c89a94d9079d07460088c0703872394341966711b506560ca81c303fa2c020e1c5932e46236c4548195001607f40e1965915d1070e433817d235240c457c41958b2648c400580110bae05ac55f89c901be30a42cc81950d06236ca6988a922aa05f41a68c0082d7002c2cc81578b2655c486e88bc80a31e14a1f400b80161cdc2c585d70c0223640ab81bb11764ae40048ee100a205ac0e1961f1a19070e39b858b0bae1804a06815682d71cdc2c585d70c0223640ab88bb25720024770805102d602640c2c3a31d6905ae0ab87370b16175c005860111b222ec95c88d700123b8402890bf065633da0abc7370b16175c005860111b222ec95c800900a200440b5878502ae2fe45ef85ad287d055e0b583a3001217a40ab80510e6e162c2eb860111b222ec95c801117bd05ae02887370b16175c30088d911764ae400880091dc2061a0abc2930bd503e60c2815680a31cdc2c5800b0bae180407c8011023e01440048b2911ba23f446d88a90f0a14c42f7851b0746)))) (q (q (ReplayFast.packedGroup 6 0xd3426c93310f0a01441498b1b0396427cb3e829903a504d611f87dd1eca0cf207cc5930a362ce492494a5125e174c2e888a9167e1cdc97682a329a61d8ca758b3c81ef14742d540c999be1c9c0e1405d83764cdc4188815105e21c4454882d117646e40c485f515162a1c6a78e01026e5824298858f0bba03e41178899253a325410e8d0f05c20d1c119805d0cce078c422807301421fac6c580c901ee146409a428d83ba11f426b881e84a34b047a941d183764a4c99b9675165d070e69d8d332c1e351a0bfc3a30526521c1708c2c823b583c3c489ee81b73d1c3cb8127025a3c4a004cfbf20a609447794007851a036c0bf821d000e047400180092a0207e41c681d1022e35340e18c4083a3079c004c00903f2047414681171a9a036c0bf821d000e000c620839b038706249ea882d105e22ec43881c30a7216640be9611064a54443a582e1031a0d1cb5c823306dd070e10e80030e6e17742c78d0f05c20d1c11991db03c6068c1e8400982fe21cc14680db043a047400187df079617640e1966d22ea002454281d0851b04741468aa91786164c5c6832b10fd0a3608e81f902fe21cc4cc899701b608740018dc50bb2070c8ba81d1878200920bfc1d102fe04742b7828c83a307440f3428d83f237120e8c7df02ff0a340bf811d03f207441dd8589188107465be9625168d05fe0cd80db00060e94b368dc90526521ca1f94cb213e0bc431e8e470c360f340e8817f02f60c74ae1428d823a1cdc1ba80bf17860a348db437596fa002468d42e58e0a3fe2135c303241e2caa10dc73d043504f62c785ca823b07e408e826b022e036c09e821d00060ddc70a857107860dd441682e486ef04f408e85e301b60ddc0b2817d03461cdca1d873111650dde09e826b01b6087400380032ac2584419295110e3a5aec00d8023031a5ae4ad581b106ee1d2cae491db047218d414b82af055a2f5ca454377827a036c10e80032c2209aca88818d2d7256ac0d8832502c2003cb5d872714be047408b873707a238fc7a9958f0a62476cad48e17057a031c3f98aff181e34cc8c285f50312146434189071bca230c25184b1080e22d21b7d5c923b509ae1d1826a8677310c6cc8a4b1b4509ae09e826b144a036a135c13d01b6000c1d2878b2cda070c8ba9657199e50fc1bb952b03463464259943b13be572a09ec11d04d615bc09e826b875204741dd83d30336178c06d800303f211a41eb8599080a09ac5ff8cf3115606ec4ec93d51a161c9c416836f244909ae399834d1fc6411cb9f825706761f6c13582c91e923bc2202c40517fe33cc9ea839b105a46e443b8ea4880b1ccc202834d208e5cfcad581a32ba5101605082870cfa1ccc1a683310ec23bc47f18c0f120e049c0dd8eae87af1cdc9bb8bff19e651ac4ec43d3874a59b40cd80db00060a4ca1f8dc9213e072c30d862f079a087c0bf808b032208dc894831d030244221e6c62f055e0ab4ac895930783022c9f443bb833617e406d8003022e002c1d285390b320a4ca43943f2996427c31e81cb1c8e186c3ab817b032e074cb838587063a13a4339431dacda17e42dc81cb1c8e074cada8757189a0a6c84f4319863a2a4a0ecc32f02ba0c9a08ec1f901b6047400181d9043a0c645a28b8b27aa20b441788bb11520eeca88816502fa21821ddc18d02e65844b5c872726222e9218cc21d00061754a7d88d7226a0c64a88816502fa0f0218cc18d02e65844b5c87270dd21e420ecc11d08e6204428d81d92b36235c89a93d5079904760f38293023a3e0c3ef411d83ce04743ef42998c52188c10c82370dee55da08ec31900060e8c6f394870526398c06d85d90f1650fc2e281cb0776265414c8b450f162deca3e9795069a1cccb8386f5176e03ec28486cd1e962e942cd811c87771e2ca1f81cb0632000c1d194870776070c1bb89ed0e6d0eee2ea878b28fa5c1c37a853b166e4f2c5bb431995262a9c2ea8319155610143b58c39123247b428782d701ea198454f4319954e24fc0018e6301b6176429d8a990533333c0e18d19216a0dda0bfd66d0442087c14c40db82fe036c5ad86431925036e06d81f902fe0c643218bd8863307740bf83190c860f4a18cc17f03ba19741d281e71b922e241dd87c70dea0f5c18c40db82fe2a545ac81f90a36175459980db2b3630e40c488d716ba44d41498dc907461e2c1c38b8903721bd49e88b5483cf000ca0041d9968a2d1c59b9471167105fe0fc817f0c86076433f81370006079c6218c41181e0e741ba41e786a604dc0c495b1115a4dfc41788a910e2079a33fc1d9027b000c09e4643822e002c1d183ba83b3000c32181d88ccb1cdc99488a28c870d4c16d8fe287af1e2ca1f85c50bb217e400183d683b305fc0ec811715fe2af41cd8353043507660018a5f075217e42ec878b1b9250fc5c485c50f8e1bd40ec81c307af0ddc1eb81a702390766149800303b25e542238353208d0f067f08736863b5104555417f83f205fc001831c8777070c0ec431d8fbe0f3c1d1847d0c860c7440f417f83f205fc1dd8aa9171a2d1c5e193d5073607049a7913523ea2ee446b8737206633042cc8ba71762105c8d483ed0a3a068c23043bb83f205fc001866507822d145c5835305b60e6c1d48fe482ff05fc5548dc7178505fe1d286651b922e2437086f505b605fc5a28bb70d0a) (q (ReplayFast.packedGroup 6 0x32c3c980c50102032c0fc8344825f1e4c04080cb025e32d2195c1c30102032c3c980c506550d165f6931b19c90cae3c980812f3e032a0c2c1c30bc61e4c04080cb06be14c42a0858f0e62002c4fc8cb503f221cc5f681bb263633941d2878b03fa2b8c0c28ac322ea0cac48388b9230a1d7c93a8545199619f40b2840a865706242fa91351186077c20380f5092d06163c9823f06a61a1416d818483870cac0fe81c286570cac5b643418b42167c1b9432b81960cacb0c8b34865707dc0e1c1c3063a2a5c5b68341166a51045b881ff0b263b842ae832b0a762d840628b5e83872db41a08b3528822dc40ff85930386430446b88d911b644d445d88a927aa27f45b08b5f16525c342ae8585230a49d494e8b6502ca5ae4561434196da008418e85d106822dc44818b611946070a1a0c4cd03850796471888b2dd1070e5b48a9716da141c0e180cb06822cd40f2934f2e6e0e6c30888d711b2236c5b08ee12d664744454855d0b2614ec2ea8b5f24d61cc4062831c86832b940e1cb69152e2db428381c316e22b84b9b41c396da070c5918a9683872a5c5b48b6d03862cd41db8507071e2d84410834105863e0a1a0c78b07662db44bd8979244e5cdc01088db063a22a42e889fd16be387450297e283870e549a7402186762db40e181f925da1574a7d88e31116236c45488d723be063c0be85990196164c4bc897b23ba578cbf3964d16e21c9c33e8b6107623e0c3c5882105f2387415d80bd00422b0c0b4913b035e234a0e1c33b16da2a5c0e18b671982236c454818f16be164c4bd853b198a15743938411179205d40d2817b21f209aa0e1c33b16be2a5c5b685e503f2032c1ab856303862d841c78728838707242cc8593152e17ec29c853b0aba1e148508865242e11ac5b485070c0a235c46d88af115233143938bc90386487c0d281a3093e2d949778ef902425e9a19dc08115c90c7639b80cb01022daa18ccd6101022eba151c08117550a7e2f395da8533293c146c01113090a2e505808112f909464e8808112e908be106943884375d0480d90ad0e16429a10bc59314c1079e78a8fa109223e720e8c9ad135e00920e1c5e52305061e0868e3c830b19947f441838a4239ca0bfc63302d5000e0fe8002823310b45088853163103e6b9f924b05e903260c4933706a6490a02ec5e72bad01462e185bd28b64bfa022caa100222c7a004d2ff299d001e2cc915929c656148c14003800e000c0fc80f902fe01147708c430012079c6078e15026e49243bb92ed125a24bc61d91b910ee22ec454858f00a24a745ec40518b1e17740de821d02e2343c1708379051256bc15780c70da60754075816500365442004c00701f201140fc8ee1188605fc0018009181e385409b81bd24921ddc976892d125e30ec8dc8877117622a42ee858f253a2f6410e8d0f05c20de414482512b5d0026022800701f20f2c0fc89c5138e2af40bf80030f0a014414994870516061400685b903963ab461d8c2f0d9e1b243d280bf0a262ffc1768d170c6a21f40758e372b5e0b34abb8bd9042e0464a9a948d06a60022022c17f01f201140dd81f9000e3b840f38e15266e20bc43881890006060c02e92ed1c1a061c17a834d1c02086c7f88341068a14440d182330cfa0934142871480bb079c0dd9337105a22ec770800300ba29c494980c91a81060e0e88afe808b0f2c0038ee102fe06ec07c81f90006070c0228e15266e0174538882d2526438c6a088bb01924bb40c3834d1fca1c0428840c98376182c3b485a50b3e438c3709293145a28a4a4f8ee100061cdc05f858f030e309494e840718d2542410e81710432343c01296bb031a05cc0b081d92d720322022cee10006014414994871cc60a2c0c285b903960b8475687370d7e1b3c36487a5017e060c1498a8d1a3a0cec02282ed10fa55d431a823b0599070e0c48b2f27de4a4c1d090e315fe1b84a438c672aed061e67985171a3905fe07c81f9000e2a9c5a28ee1178a311c94990bf11522e2c453805107460a4ca43828b02fe16e47568737030a1afc2c789fd175e4a74289909316f633545ac40f9845e001c0e180f90016079c77081f9030d08be0e180f900060f3c1c681d38376275a07cc1c3000e000c1e7838d03ce3b840fc831903a603e45a441d383f2070c0f380071dc211f400183cf071a26fc39b92ed099d070e0fc80070fba0f2c0e181d300160a2c0c3c5d7045e32cc46d88a911b246e428d92ed0bce175c2c98187069a331499887271792460c0b283df24164f04603921f181108be56089031565074e0e183cb000e1f740fc800306322d242c996dd11ae236c8ef88a924924a7459c83ab00a20a4ca43828b0b721cdc0c28ead13fa1e9459b8d172a56333a0e1c1c30796001c3ee851b03a6002c65988d711b2236c89a886d237222a4117428ba5da1e141e3422f8bae06ec0c48c3927aa03f407a822f09fa4bb467b85d70b26151c39392bb069a2f243b283430cfa08cc8e9422fa5da1e141499487213e5e5416986230c521c8414f8bc90dee065cabc41d383860f2c00387dd03f2000c14680512cda0a4ca4382e1031206e428d85932e6e510446b88db133a44d443688a927a2077c94e8bbb01ea0eac10c82cd22ee08cc0b8828b0685070e0fc80070fba0f2ca2080071bd2002c97685e70bae2bd4509854912de) (ReplayFast.packedGroup 6 0x4c86b4217802643420fec0130c690096009802483f742240fcc7012101078600985ea83a3193400c41858526002a0b8cc1701022cfa001c6d70ede000c04086fe82d75aa46ab85011ad104d6a9181350a0a142458f4135aa462c7428d8d8e81974d244f440838386020c085828d0106070c4da80cb14aa042c2c98a0b130a441c4728a4911b2236c8dc88a92d42596c5e440cb8386020c505853b0215020e0658081132e04d4041808102e104d60658083021659b41c68081041a083c4cb813513360e2c3c5897102d6208a09ad66d071a083410495650baa3d1435f80e88197032c0c280810216266ca20897081970204106820f019604d44c041c19cde5b720c2c1850197042c0e180cb051506160858081041a083c4c0838b2c3225c20c1d63f001505fe040897082e31eac4c0416b841a083c0dc81c1071226020b4c9dd001504d60e48e388217070c25440f7ab66002a074c2af0015020e0e1828a80473ea47d587a51f59007e567800a803316dca51401780260834373401381d217dc04180170bce03dc419801300321db44b94019802603dc00b89950106179c41989ce8027020c00b85e701ee20cc1ec810b0b264bb48c1872700265c8c09a88db1e122862009c083002e179c1ec91830e4e4bb408585d70022004c011801f003207441a686e9288e26e427a89de826b5a64085c083002e4bb404180170bce03dc419813681ef04d407b8081136e00444b540f7826a020c00b85e701d20f6c4c38973131a260c07b810b0306262c4b589892a8a235c8ef942902e2267207bc083002e179c4c383d901ee4bb48c1897f0e4e0d5c10b896a826b077400b80e907b204d404081ff030628fc0b48d15148217842868183147e1a0c00b808325da25ac9dc9444826b04d44c3816b01ee0f7400b808301d217dc3bf81ab037207820b5c17f026b04d4a20896a826b296c040899c802f05ac0e1862b0c4a187436a813503061a3c00b8a3f14ae290434186c30fce42aa00bc0810c3a04d40c1816b0c561b540e1899913161b0c3f380168307020c0c180e8802f189430e868f002e42aa09ac1c312d604d40408999081e01fa09ac1c30fce04d4009801f02d603ac30e862b0daa295c5208f3d130d05ae7ca808382d6070c0418a57149a1cc40c28a410c5e18743a6862b0daa1f9c9204083838605ac3f3861d030a18ac36a81f90c5e1d3407483dd0106407485982dd0e0e1b0c857895b2702572a041c081010507e6040816b1331061624181f9010606140e1816b0102059c3988a56810705ac0098023003e00644cc8731010507e60e1816b0fce05ac317861d0e9a42420c2c1c312d505ae0fc8081030a05ac0e18ebc83f306140b5899d12e651044ca4185830a070e001800a830b25ac0b580130046007c00c8011133a020c2e88011130e03a44948ca3130505ae0b581718c5e18cc30e89230026008c31989e9220105ae0b8899500460064009801f01063b844c3863312e64304471888b02d603dcb7441719dc20204526858f0c6625ac00889b703124dac07a833882d3053c0a0845c826b24fc0408956825f0c8c0db41178566002a07bc98705ba24fa06fc2b5001502661c782e301320efa065c593018b0e3cb2682e301332204444887524220d04300407f8b2615d4a7d4021871e5902005c1c300fe002c09b807f038602642ae80210016329406284750639031600580210132070c03f819b0a721574652873313ee27e42f18081019606241a691d5196a372408b80c515865994b0a8cd1120e242485e85e523a216fc3cc86bf0b4a16a406f8ccb0b2a313c66b86f52e3e5c8206fc9f7037603dc06f8cd715c614247d341178b3215742f181bb0cfa1d8448491b923a216fc36b85e50d4e27ca062c363018a332c3419042818b0d8c05082872676158ca5090cb2dde118c0fe95790aaa58e204cc1c30102032c77081c3001601fc09b4021838601fc0058ca5017e0c740108bec801701fc0e180810196004400585d701322f7c1a68a270bce03145f892f517c21e1429b87270f5e1ecc2378be50b2e156490f8dfd244218a4358955d213e0f2418140c581023b8406540998386164cb9188db115223648dc88d710da06ec2eb80810196002c03f8189288202647708ca9069a0c343b292bb082219f41a1823326122b0c1b1827e8133070c03f85d70b265c8c46d88a90aba596404080cb0132045c0c4974f01ea235c89a81bb03fa2b5cb0f83c51eb6327a010c1c30102032c0fd802080ff01fc19d81c280ff03140e1808101960d9c09a8bed1c26070c04080cb00fe3b842ae407f818a070c04080cb06ce04d40978169063a163c2ee835f0ee2220c398807f14f6249433e88c10a8a0f7cb7b8683199505a60e1808101960d9c09a81bd25da15740fe8ae303f212545f64135822e4bb4005412f95860d4c04080cb06be04bc18e859925da05f42ae81690e4e1f0a097cac306a60204065835f0b1e50c42ae8135253a50d467240c58386020406580c50aba4bb418e800b0b1e32d45948ce5025e2b0c04080cb03f220ac5f6412f8386020406580c50aba4bb40058cb5165233943c280810196002c0fc8bed074221cc4fc831d0b1e0d7c1d181fd15c6311c53888a919ae05c41f140c58386061418e812f03860204065817d0b320d7c1958ac302d21c9c2b281c30102))) (q (ReplayFast.packedGroup 6 0x35fc15582e908b6380c73a8def1d0239e401c863f004e122c9e4885085d30aac17443578802050a078c14301e20cfa044c143011215b42bb84650062377410e82ab047b50ac11e40899c9a0d5c1d38447029e082429f85770ada022423044478a721f5c0a185390386087422340f1897e03c2044c0890689111e16d82dd18e90d5e19f81438a7a14e4a298ea7088e010429c81432b4a09d41ab83a701250d5e1db83571cc9050e0a184470082082429f8117011a0a54012444783863a9c2bd91090ada15dc232827706c9050e0e1944d008e08242e185c10a7a15dc2b6814308ca5d44327831d054a1af429c853d0ea6170c2d987b31d1e14f449187e08287513429e85390aee15b4863845f029a050c11087530b8614e42d987b31cfa3934339954905ba111a0a1c5770ada431c22f814d1c9a5134aea8e7d0b8616cc3d986730a72050a339c7071d6d050e0a19548847b3a0411e8e4c897f17042d984bf098a0fec0e1867e897f070c25f85230412170c29f85770af616cc2b6804705560f6c04684650ce644244b387b30cff1f9c7474673838607fc29c853f29fe08740e18e4d0286221c2f0801105b62d4225fc5c10b6612f415584be8ccf14e4b6746658a1e1b6a330c17d12b909961328a648cbb028420142d78cba0b5c2848bb6826b14fc0ad9162823313d409a90ef0231197616b8aa68c870edc5ba4641857a03a2319c6bb297203a21dbc081076e2cdcb0c8b7a876f18cc04081f715322dec1db856f0c6b0e3c591463381025e6c0fb8ca301ea2a645bb8b7b0f0e2dfc0cd84a88b4b06242d2426b83b209aa317c5911b3918ae17e826a837f14640df422b84560ab22edc107296104c6098808287df176c1f7432b81060caa281c3610a05182eab080828be7083c38e81fc833318b40cc413f8b1e04fa1c2c1c307090f3e20583ce8b4f070c71743c987760f222d2c5f30b4e169430545f38be62264623462581020d6c5ad41299aa602045d040ad81ce02b2092c05f002d02b610f82b6814b029477c8125015a3b22052c129014918761fd84c08c2300445a845f586720e22056cdeb015917ae040888516b1178658680111539137626e86b48bb302048b745cb829e03aa2e2c6f5159916fe2df87030e1242c22dfd0a50dfa429a180c5bf0b8a3fac7ee83011ebd17162e285cb06023d8437c8f5c8b973fa437c8fec8b8b3f7c37c8fda8b7f16fc37e87071eee40dc180905a8b7f41642df83011eea1c047bd45bfa06a1c0481d4565855e1f6a099c2531dd5049609581251d8104a60948564814b3c4409980a48b57207485b425d84b216ac12e8f8882cf059c6b744e18bee13822d8c26313fd16ae13182588b53143c2898b0c8b3f0accb8342a38a1e1414151859e8a0314046b485091619140628d8505161105ae0b580810a01167e28785051ab90fa6207840b0f7e0fa22c4c593038115d60ba80248ae31af40fe456f96e6020467445659bd63c440908f1c8ac734a40408b8a8a03158c5db85011749158e28a850517410b0616083cc8abb19ec0fe4559810200446ba4555863e0c549a4429fa38a5af2005c29f0015017602e800a845f08bc0054549a90e002a1edc3db0015151e531800a8827104c005400d801a002a158c2b100150f3e1e7800a8a8b190400543cb8796002a0c5c18b00150ef61de800a8a6f476c0054385870a002a28bc5b100151446b08800a87930f2400544fd9712002a274cccf00150f161e2800a87870f0c00544d9ab5e002a26bcd8300150efe1df800a899f345c00544a9999a002a1ddc3bb00151036206800a80f701ec005449d9382002a24bc98f00150ea61d4800a874b0e9400543a38746002a24ad49300150e861d0800a8923235400541e383c6002a23ed2eb001511d6bd6800a88e755dc0054471a992002a237d43d001511aeb0e800a88d35924005445dacae002a1a2c345001510de6dd800a886743cc0054217842e002a216c6cb00151046364800a85570aac005421f843e002a113c22700150a96152800a85530aa400540e781ce002a153c2a700150a5e14b800a85370a6c0054295852a002a14ec29d00150386070800a843b087400542b7856e002a207c6d10015102e367800a8443088400542298452002a156c2ad0015037606e800a81c7038c005440593b6002a1fdc6d300150026004800a81cb039400541118222002a1fad77b00150f8e09d86831745014656880111529004e009805080bb004c02e400980260022117c013045d0446009811087bb004caba403b802600ea1edc0132b250f6600994f087af004c1fd42b180260ac21e9c013140d0d76009835c87a3004c50243cf802610ca058c01301610f3600984708797004c21b418b8026062a1dec01307790f2600983f4878f004c8984199802606621c1c01307050f1600990f08787004c8ab43c180265ef21dfc01317ad0eee0098eb280f7004c03d43a9802623e21d2c0131cf50e8e00987d88743004c68c438b802627aa08ac01302290dde00996028327004c0c94375802645b21b9c01315210dbe009917286c7004caef435f802612721a2c0132a850d0600986b28677004c9334339802645da195c013298d0c7600993ea8607004c97f4177802605da15ac013251d0ace0098c4c855f004c916429380264442146c01312290a2e009911284ff) (q (ReplayFast.packedGroup 6 0x18540128459020509ce212879c80fb01f48448ffb04e60adc381814f20f109ce1f48ffb00fa42241398fc505a20b7c11f824b049a3bf484087032b7241e216fc3e91ea23fec03e90891c0a21243ff870320f20a940a88efd07d212147a8427380fa10840fd407d80fa3f14139842121023fec03e8fc5057a197c08b427380fa19047e2407d80fa053c79581511dfa00a47fd824b07d23d4402c811f00f21fec3ff880510be0b7c2f8407d86d20fa403e8153056e09e424d407da0f20da41f48f511ff6047c0a58efd04960394139807d1f420a947e888e10ff2000203ec24b00b200b403e87f90ff6456c41c88b686d342041b48efd1ff6054431243699ff60fa47a8836910921ffc126865f090b1214795465f829e1896385907887d305241f44579a0f21c0c7fd43e98282045c83c8ffb05860fa21abc1c306ad0dce1d7966d06e515762bc855c8adb1664a5a837484bb09742b64611a2c65a320a1c03d0166050a2f7c7190ea516ae2f790ad21561bf480b4033806616aa26ec4a309b90f5e35b83d68c0f063c0fa82bb13cd17bebae8a81203117161a6835318ad16fe311861b0b670c0c20245b19fee291c7fe45a1827613245de9619172d167e04083332c322e921cec2150faa02040088d77073a158a2c4cd6b1ac635d44fd8d588aef192c1a042eb85d600922bac73f0e8a07f2172c5750e120b922bad0770e0e3fda0fdc1fb1ff50cb6196808289c717dc271448d9956123472590508abb15dc29e855c8adb3bd47728ed482db05b409d453383862e040e0c59306a207021c1cc390b42181a160c2c3058102661a5853301324cc4185409986961f9c3f28533091e166c1c18593013246dc21787d7076207242f393bb23222572299c34b0b110e0e1a5859305fa066c041818f013246dc21787d70762072429c85e7255a0fb404380450fb636c43ab87590e4e0e0c85c8bc8858f14cc0de82c68a671b6459d450182f615d2263c09b291512fe4048b808917056ca7f4471926a143c0b8446fafaa1f6a223c02900f110861369774881b35d428d8b9b0022183c206863901f64972206cd751736175c2068d5911d2235c89a80110c1e06ec97c933727aa23dc1c685c51a5510366ba851b1736004430785d7081a30e447b440dad5e358c6ba8c0d2d5e358c5cd8d7500225ea4307440185ae020428043e98e0642221eac4c70fa50306060912687970b448a382cc87870afc16187c4877f16fc80c901b0df6404a1d3cc7701022d621d2c49507f6147a1b6c209041a03a2017c3af2cda1e2c70e8dc908d206142a4838705da17241e5836d124608a41d383a5081a11bc23880c70296053c37787bf2f0e061437a81c306ce47042b987c72cba0fa4809865f21463d5c77c8fd5086200bc2d843a78f1612a41cfc1c303fd0db61d7878b0952070cb3683c303fd0d5e2f081fe81e32c3458885e101e108b61d983cc81ab0354715822c867f1ed454a42a1841a0a842cf432985661f4a191c4212a790c7e2da97d6861307fc182c61118ed0a0e050828285d34204727907085233fd47738ff91c9e3eca11ec6b70d5603a20c3c997010229520b3ce611c320c14701414380be0092078d441073d02a6078896d12ca164c0549117127903c605489650bde14cc1ea893d010225542c986dd0312230c46b894f29f62ca44b440a992ca250c008893c80a7022c01240398e6e349a018c7d705ba059c5cb40278386009c3c9867e804f14e4013865b0a7a00c401c874d004e14e4958865b0a7a0fec3a9821d047900e60138539256208242e0853f0aee15b401c846700a60fec466808d07b5014e01880270a72196c29e874c807300c401c8323004e14e495884af067d00e629c80270cb65b3a018ce4d0a72009c01c8031009e3b4c18f833f229e11340298669004e09dc32d86908113061c0a94031804e00e429c92b10b861014054844f04ea45640d480891cae3a7c01887091bc6453c75440898a72009c13a844f22b206a404480f10e0e1c2c75040f19caa1c1472d40a9804e070c29c92b10aee15b423384ad0fce3ac475d87071cb902268a7833e807300e4b7d8539004e4ac42e181c3080a0874732862506a631e201cc5770ada009c29c92b1007212b40448467014245640d1832881130a9c7208539004e4ac4104853d077e453c8f48e1b0cde022201cc539004e4ac42e18405038617042d980390a72009c95884af0612393201cc4c3089e075a013ce4d0286009c18f8e650072098412f82491cfa38c46fb8dc2807300e40a1821d0386009c191853905d203c425f8143043a00e405480810d862d4a078c143004e0c7c10e80391cca070c0788c7901022d6a078c25f0346370a01cc5c30286009c19185b30f660a9c155820901e2390401c8e1b0346022201cc5770ada00e2078c5c30286009c19185b30f66082429e82170aee15b43378038815303c472080a905563a02078c2a71d0102a60a18027063e399410484bf0286009c18f8323043a03c41448117084a15dc2b68e4d01521194ad08df48153082470d8e2d1bee39d46ee8dc31d0a37bc01a80a904be36d47228dca81e3070c0788e6506a23934148853905d3351474440f18512045c70d808908b6393474287031cf102267268ddd1c62370c74280a904960db201cc1a308c9009e7268425041202240788e4106ae) (ReplayFast.packedGroup 6 0x2b2483f8151000907360e18b51060a0e9c47288db115223648dc88d710da44d41248bcf0376175c128825318c20ebc12a8c750a724bb42f38c570b8a07340c4830d23b2077c39392bb03fe31bc07a8bc9068602742808197046654da12ac1c316a20e9c47288d911764ae462b81c30492094c0178c6084a7070c5a88305074e239446b913527aa2f3a124c1c3060a2f3c90083a6848f0f84836424183861f92109c1c30ab22e6a054c1c30151081e0e18509172908160e18e6683f70ae430341f99ede0c4484841f1a27a5d8a0f7c1c31726004418c41b1831a05cc0db416b838605aa0d3c0812c322f141a89554833b070c3f34155922e00920a1c209041a0162095ca7d07620f5c7c14103a09e41542498caa81ff2804191850081db069c8e98197234d035677f9083086241ca069cfff23c23cb2068c30304fe4a8a055c6830153355c0088b9080fb02040088d68806b248c01a4079855a12cc074405987f603a202bc77f080a1d043a382b10b59014e107832c80a3084c7b34045a5da0d92020cc6101022d3a01ec6850b264a9a01ac2b30f8900b632183b700223402014c87300a500060e1807d03fe0004016807d031e01142f08081154e174c287802d00fa0204553908d0052422474090790c0614b429488d70b36477c99287c7137a2aaa000c03d006a00b403e81ff0bc202040008ffb04c609840818efc800300b403e8aa7084a120c02880a11dfa29e400090710ff60fb441c87d7124e43047d088d9043a22ec54c87392d7900f601a908d0052422403e8e811d0642040ff818f0b361f943e3932528ba100483c4035805a00a403e8035061607fc2f08081154e145435689f4806b00b403e8683061500b6014908900fa3a041b68ffb038600b484680351ea2049c0918efd1e5600f402080ed210206bc0ff9045033a06c413082dd06120284045852b051a1f2427040419ff600d47a881231e5603a405b8fa1024e3bf403e948b1ff600d47a881231e56049c77e803d0052422401681c306da01f47408483095e12c483881af03fe068c822819d03623dac4ae82530062256416e8543084a0c24845852b011613843e8828c806b00a484482c3005a01f40149089291a045c25782c91f8a3fec272852b0906070c01a908105d2093477e82dd01420c2201ac02d00fa00a4844908d291a128c25884e50a56070c7408e830cd2111422b81ff03d607bc45a9114805b3fec83c812b1ea2070c03e81ff02361002014c579005a00a401a8fc504da016201ac0351dfa3fec02081271ea2015c02fc1c303e1015e7fd80351dfa08cc370802d008204b479582a5059d00a60148ffb05ba0102014c1c3005201f41844041838600a403e833f00fa0d5c0209045038600d477e8ffb005200b437083b920ca07ec1368fc52ce2015c42487ff088e3cac15281f105a1010601686e1008209dc0fd4041805201f40e1833e806b070c01686e10152010402f8035022e1b845e081fa808300d40168ffb00fa5a9c7e280d303f100d60208fc5035e00d2020c02d0dc201f406981fa806b00b41528f2b1ff61b8403c8845100a01047a88123014e00d4054c27903f5010601680410dc201f402f81fb04f237e203cd04500520cd47029065057e3d4202cd0810e023fea01ac029005a01f4564808101a2035c01a84832a4a41c2014c0591ea208fc016807d1ff600a403c904501aa3bf402a812704c602a484082a5093a193c4348fd1062a3dac10280ab2336409c015814281ab00b4014807d0c8a01e482281b5047e06847fd8e811d063f4406a9081049a1fb47e240d580f241140d48f6b036a08fc0168029008e0684b88908b00b23d447408e830c9e184c8cd97670d2a21448388425087501e67fd826104be092484080d51df900a67fd80291dfa01e482282610492420406acdf71f8901e601481af1df900a602c8f511ff63cac0918117005a015412f8263049600a482290811f8a193c33782b910d23dac11f80591ea23cac053802d04121b840e18185052e07f403c831507cd01e6832807d0152409c10381550fd6203407f81dd01aa317c915405980b201e477e41438976214203ccffb047e098c12590811c4e3f1202cc23f005a082403e805f0082028c02c81431ff60904840845b005a08fc02c8ffb0412050c1209081054a01e2120c07d047e01040c6805f0146166c7408e83049a573c7e24079805a01f402082090286063402f80a30b361b847408e830c9e394c224845528b605cc2c3976b0b5e0064a9f97130e4207f202cc02d047e3a047418ffb022e0aec7e2824d0492420482286131b9900b67d0802d0af2016403c8efd00be0adc11f8e811d062f04840824704b609047e2407984aa3fea02cc02d01d201e47e282bf20ca016477e8335020706bc822405980f201647e24079805a0aec0744059856e3fec2bc8fa12ce2463416f402d9ff6040c7a88ffb00b23bf40938fa104aa00b402a82b700f21fec41c82df924e0804840919320e109061b5904480b33fec02c81038e0641e202cc2b7007a03a405b836d00b2018c01281c300fa0ae486f81fe80b3040c11f82b71ea23e847e280591912211441c807d040241c4257844f0a59040e15b80e9016e3fec7a88fa100fa040c7e2805904823224422883904023f2c8384103856e00f407480b706da01f47408e8300c6))))) (q (q (q (ReplayFast.packedGroup 6 0xe7c2a1808100622a9c16b842f076208c43eb812b076e026469c412b8a86020401892ed02fa04ac8d48aa08463150c1a88081127646dc11883b707730f4c02042d78a86020455380310772133416b43b98a86020449d85932e6e031446d83b711524a7402083b307a504ae0408aa71552094c49d8593033a53cc46c91d1289e553c21783b7025605f441d420189a60f4428d83b88067048c1008647107200cc42d85d883870eac0408b40820712340814045838601121cec1c3073900d60e18034805b070c016440d83861032238c1c308e116260e18db8897f070c25f42c783860b1a2bcc1c30b1102660e180988adf070c34d4563838617122acc1c32cc50f2e0e183ca8787070c1e1454383861782078c1c301e1061e0e181868a5b070c3214527838623da282c1c30ac505c60e1817089fb070c49a44f983862b32269c1c30b510a8e0e182a28977070c2b7431983860c6224ec1c31d15126e0e1894c8927070c43d448f838618e2242c1c30c1d08560e18214885f070c217413f838604fa237c1c30ef9118e0e187c488b3070c8a34457838635f2224c1c3238110ee0e193fe8857070c247436583860d92204c1c314a110060e1898487d3070c4da43e78386293a1ebc1c31ac90f460e18d608773070c58343b583862e521d5c1c318310e9e0e18d688733070c6b74393838635d21b5c1c317010da60e18d2286af070c50d434383862e6219fc1c317250cde0e18b9a866b070c5ce43338386340a196c1c31a010c8e0e18b3a861b070c60e430b83863012184c1c318410c160e18bf485d3070c1da42e78386341216fc1c31aed0b260e18d2c8533070c695427f91a60a04020426d86da12e407b40278a72009c8a2426383860a6212fc1c3173a00446bb4251813a01fa111c42b08c601fa029c61f041218c43a680528407070c5c380811a4907862da85c70f61077e050807e83af0ddc3d6416b852e15d2098cdc9075e13f2055c1850f160ebc2a485db070e05840f0834504bd01f610e82868063070c018807d0fce1fc4101407d838604c4266807d02d60ecc018807f015616540e187e7039a3a34835904900e60cdc9c74131838601fc266807d081205ac018834924aa243c45082e700e6075a018c1c304a601fc2ca8683099a01f4204803100824b0c48788a103ee016c2f040318386094c266807d00fe07dc2f081df0dc200c4016834d24aa241c48788af114223f41f2403184a601fc266807d04a2077c370818f0f8e07dc204816b07661654341877f04060d9c976836100620b9c039862706c6140c09888c9078227a41114131924608947c940318386133403e84090766226c44e889f115e22ec47d84d317c61c442ce81ef006204c402b41df83860ecc03f85950d061dfc10183670fb61d5c13188a1121e49543af8349069a1c9c0ef802c84c71dfc1d987db0eae15cc26681f70a56094c03f807d081205ac10182e700e609b413183610361098e0e18367005a11bc131426d838601cc1b382fb04c600b41e883610c4d098e171902484bf087c15642558e4e077a129c07f0b2a080c129977f2fcd094e341807e84a30944929807e84a31dfca0c91be8407080c1fa825284070954128808104062f0a12ac25100fe0d4499842538386094404081f7085e14cc2b14251840609441fa821280fb070c03e8b9484a3070c5c080110ac5080e0e1820303fe158a101c1c300fe00442c885d504062e042fe868304931a4c46d420383861e4c10141e5822e0ab432a86d483bf08747c940a9871e0ecc830407f838601fc05480811752079419981df071e2e0c0ffc78b0951077e0e180a903fe0c2c59181de83cb070c0ff830b03be146c05482dd03ca5cda0ffc1c3015207dc2cf407f80fe02a207dc21d01d102a60e181df172202a419988e511b622a446b91350b2606ec2eb818928824c249ea93372e9e356c6378d21071a03d407d81ff19f2441c6628d550e4e16642f397e9244107fe0e181df172202a419994411ab6175c9848c6f11ca235c89a93d51a4206ec99b838d03125d3c07a80fb1b9228f45df83a281f7070c3c581df1ab2470429d85730b0a160467c8b15122e21cc1b7407f838602040ef807f174e09245c180fb03ee07fa124c08107263e04afe85d1076e4bb45d140fb83860c2c0ef85932dba235c0ff8ca301f65e6a03fc1c30102077c2ea91ef12520e341cc8b83066601fc0fb811b2f6903ee07a8cbf01f507fea20833283bf070c6ab8081174907360e181d680ff070c199808100fe2ea47388ba480ff02045d281cd174616640c7859301f653ec03f853b11b6238c39383b71152222c0be82f92fce593491291490cfa2e0c5cf832f1f060ec40fb938709f20d8429381af05763c1402041cd81025eec5d2412983861f8207dc1c30251016e34385192d5901060e181cd0082070c02d8081074e03ec5ae924912664844afe90c1076e2d5c97681de839b016c04081cd03bf2d6c0e1805b010203ec5ae839723de0e9a0e6c05b010203ec1fa83aa81f7070c02d8081074e164c07d81f7152a5b74471888b039a008402041cd80b6020407d81cd07ea2d6a0e6c79301f6070c3f381cd00821fc402d41cd83861f9c69c80fb8bd6016e0e18305039a31e402d81c3060a0e9c0e68249179e2d4447288d7226a06ec0c481df0fce1fd463980fb0a0a) (q (ReplayFast.packedGroup 6 0x3f4096c5e907f6105a091d309008104860b2851081db4bb409d877f01021414008830b058e430446b913501da0484a6c87da82434bb409d85050102004486088db1152235c185858f0dc2048494e80410dea0f241018aef00610486040835706c503b6976813b0a0a020486088db11520d5c2c787590eae4a740208361043a0ef47c940eb81020e3499c93450eb21d5c07580ed06ae085c1b187ac81db59b40c594cb042e0a6c0eb40eb8eae1d643bf84950102020c10b87b10f5a179c39387530ec61d7ca0c83490ac6462c09f83e2818304840608127025a3c3a060cec502463b32052c303042e1eca044c2e5000100ae052801b82a600c2003c023009e009c95891490cb60074016802b2d221cfc97680070b2e082400d81b7123a15fc0c680250112045c1a285888113030414e879f06560c7414286750b55006e011804f004e4ac48a4865b003a00b4015801b0b7a10ac3d8401b80460824027865b004e4ac48a4801d25da001c01696910056259c134801b0112045c39f80ed0d6e5bcc07540ed80460824027865b004e4ac48a4801d25da001c01696910056259c134801b011209042d54089822e55ec04485f90d6e1f1c075c4870ae90226044816a8037006c05cc0b3028203aa044c4190eb219ea00dc2a5033e4bb400382692d22259c01582092a6e022400d80b90796017205cc5970b964622044d2ed0b2e00941a2952b017212740d5879f06561064a5386710b5500aeb4887a51ffe5a4439f8209042e165c976800708220c748c484190f461e9415382ab011209a40cf818701da00aa0c3c5f90eb2161a076c5fb03ee161c01885290ce2036c0f982ce8057165c976873f0f4a085c208831d231208fc21280ed005654ec1cf402b86ce1e8c3d283390bea543c00d839f084a14840a494b9035637547058dfb1c9200ac4ff40ed85d2085421a8f03212e3cbc4768fc8811306dc48e8285031e4ccc2fa951b0cea0ba410a90970e024262016d2b125da013c32d801d000e45240138209221a022401687b28113065c2de878308ca03b2016c197221a4ac4976804f0cb6007400391490b2e009c104802d089a474c12d805d0f5e16f48d3402da56208241558279034a05d4976804f004600b40448030805b047c1cf8187005a0d3411a8ef884f3065c958910d009e196c00e91490b2e009c104827900261ecc3d7841108564464159824084f34ac4886804f0cb600748a4802704f103b6076830284f30594976800704f2090412d841684f35d0c7b1425b88220824215824101da0accada83cf07525e22129c42b0355008e02180230cb64ac48a4801d25da0284003409da4463da2011cedd0086094c39386570eaa457c04e80a1089e010413c86bf0f4a01140c3825b00450a660c2973e84a7094c74c81a31791096e82b825b214509e604e854684a7010c24685468427542c17441ed857609fa0f4c1e903d908069589145095a450a0f6c1eb03da0a320ffc4630481061e01882010a260204332831881fb07fc040839301fa149c0ff80110b26445c24240fd830e07fc04080fd0666084c24283af28de0a620c3c1ff010203f41998213090a066ca37829908921d5c0c2909e81fb07fc04080fd081a00c207ec1ff01020e4cb3a80fd013a07fc0408213090a06ec1c985d7030e4f5499b8299071a11243ab84f926121bbc4918041063a089464240fd80fe094c0ff8081072614542eb85910c02235c4579135042612140dd818927aa4cdc07e8299071a03d47ad84f9091e1b8427385a3189d094e0ff8081072601fc2eb85910c02235c89a8213090a06ec9ea933705320e3427c86e10dea15e20ffc1ff0a4e0cdc1cb8253090a07dc0188b231785094e31b81ff866e2f0c4488bc3030e0cdc0fb84cd076600c4129848f0a0e5cdc471888b04f207fc5c642798b260e3c062961b077214b2127c3b32f363e0c16184f8849b41a47cd8307204502c614b80b0828f09e415b845b028e14ac08d8204848b093412782451ff109962318241043507e60fc8fa4847b166c03f4119855a039406e870f000902c605882ad0296001407486210c5a18a410b819c816303a421680e9055a18b431486210162067407486af047a0994663811920fd099615680e9000a10b4a76425d852e03a212cc287008204ce12e826504b204cc76c44d38cda19a4278448d856e03943ba80e8812b164c2c78bbc8053025401442d785ae00021aec2b906b9119618e871f223110c634f82410c3200d2217c1290009109e15984628763119403f42a385460c6427d833b874e02045db42918d0a01020d9c2410009011e0a7827f008e0a94155800103663fe47d98fcd0cc61a8c8b88f41016629ac14880ea8367053c13f82ab00020b5c1d8820900621c1c73f8efb024e3d3c05984e5291a137429584af00820e7c1428221036607ac0ce975f06750a462418290882f1dfc3d942d785ae3ff4383908286233b9c1888ff887a70c8421341219dd23c6c0908f42876f0adc328823084c30edc3848260876f3fdc37e907a84c31bec7fe4245848a3f0a127c261049e3eca126d0431fc609347de43b19cfa1c1c726431188623fd216bc6fd0df23fe2141c0e90c661e842e64231856e568c156408f811e01fa095c41700fd03c6188907c813319f4341828300fd00c601880f101022aac6de8aa68063) (ReplayFast.packedGroup 6 0x236445288d723be00442d387ad176a0e1474e802d0d7e1044205838d05da07f40e983090f761ef437596f10756033c08680a082af00a401c828902ae143c0ea4289807217a41fd8029000609043d681e10e4e0a7c1ef84bd09ea075600190c111ae44d400881d527aa126a0eac0030bba288a0d6c5b50b8e1eca014c08105be00a401c8777026e0e749249293125a24bc27e91b910ee229445d88a9031e06f4001858f0bba020494e804106c2087468782e106f20a2426c805901d2031c1e886bf03aa12640b28195847a05ee0ef81b68053000c2c7808105be0f9c09b83f510e613f485f90e30b4a241c37084070dd64a741d38041043254241b0821d0052009428b80b106be133a09bc1370006163c2ee80810022430446c88bb25720c14a6f82e680f7000c2c585dd010205aca6f83d6801b117401c400b8ace00e2001c081001a0f9c1cc830d032a0cb40cd80030bce002c0bd873f124601ec0d683af0542427a0d6c03905ea0b8c2688fd882f7002c2f385f90b3214e45e4812d0f664eec0bd82f70822001c15983550752483c31583cf03de06b21aac19107f9000e0ca80030bca020419680fd033a07343999091069a41240d48a5d0c7a5d8a001c081065a03f40018001033a53440cfc73321210656186808125da065401c819f07a203f4a27891b226a06f4040819d1d1a21641d384cd27aa13f20cfd2ed032a00e407e85e302fa0c3404083e707f249b4393819d23f20f1c0cf891a832b4bb40be830d0b3202041f383af032a13e4491846910690c3604082df061a13f409b92ed263603f2186c52f03ee063c04082df07ce4bb407e830d194621cc1d3811512be42f41e8430da5da03f40408039109e0f442f2866107e60d14b0b930c82770fd401c400d801a166409d415782d647cc22b400d802202042c988e511ae44d40ab80fd061a00e4b60813b001a4f54237415782ae0c3401c41578276239446b91350bce4bb49ea88e511b622a446c91b90b26175c0088081060a482c8858cc4801b00340ab80388627101c1d8430fa7aa0c12186c00d0275091e0f7807e8457146483f420380920dba0f3c4ad05ed073e07484b9055902de05b8036833f4fe4186405b85b61a1c02d83c5262a1c420ccc373004601fa0cbc477023d05b6072861c820742ec01b40f18162087430c409d8566046201cc505013a0ccc01c40a380c2161c051830a81db04ac19584f081d70c3c81f403983ee066401c850507ee06241b5859328822394661819711ae236446d9135117622a49bf81cd02ca164c2eb80eb01da12ec189816c813b00441fb836a807305441fb8038812303941dd40398072026c020825100e60dac0a281af0a0a080c2c8966b2e4500e6282819f048e12ec04d804104a2142c01c83550296024404d81af034608ac04e82a722b2040a01cc2510b22067c2e9850b0bfe23648dc836b00220b1c90a819f048e12ec128836b039e00e42cc8011033216442e9850b0bfe236c454809b0082024407881e70e4e068c2af41e7ac6e12ea078c50b0b220bdc8ac86570ca6079c0788cc2848f026c0208251012201cc1fb836b028a05440a581af0a0a1644b9188db1152227c101819f048e0e4c17b86170c36194c088439385f21c9c36042478a1600e41c9824684071644201820308ee4c8c276440389fe28ac98043ff8cae0e821fec1f30b0d0fde1fb85052c3206621fbc50503ee020429943f1825613c21f6c193004a07cc1fb43e9844a0d142ad43e38286015a1e5c07f2a5a0da208fc12b09d9028e08f80a28793047c31d43c5823e397a1cfc11f0a510cce08f839e80630ccc018432b865600c204fc09f00610946128803081cb03940184149829200c20a7c14f006105060a0803082a30544018414d829a00c2086c10d006104260848030820f041c01840dd81ba00c2071c0e30061052e0a58030810b021401841f783ee00c2048c091006104160828030828b051401842c1841a0b02068c14301a10036008800c877b1c6c2bb43bb87f62332051c42501450ee621283fc874310942014393884a0ffa1c4c4250d2d01fe233807e86e7117c03f436988c201fa1b3c51d00fd0d76226807e86af113c03f434587da01fa19bc3f100fd0cce291807e8657148403f431d88a201fa185c44300fd0c1e220807e85cb10fc03f409f813e01fa164c68b00fd0a76346807e8537111403f427988aa01fa12dc44b00fd08d6229807e811b023403f4097812e01fa112c59700fd07ce20d807e83df106403f41d7810607f20cfc36901022e120ccc4890615065e49b82c882ff05fc1f4418b8c520662088c36d02210466105835c81431074b84407b80f655ea016c185071100362eb80810b26239446d88a903160fa49848041001a0c1429d834d198a03f48ec856b0e4e16645e485e70f0a01fc33e801f0f5e4eec0bd802d01420904ace83a8801b175c0c593090082239446d88a911b2474446b91df0b26003424d8241282603f49ae93dd071a11aca6e400d81020fa43c58dc9032a0f140ce84490ae60dcc112878b075e59b40c283a108d600342748119240d062e0c585d7261201041dd839e8317239446d88a90b26175c04080ab0482537c173853b198a03f439385e7247102ae2eb93090082020c055839e82d702040f781708137026c018415383b2009209fc7270e62))) (q (ReplayFast.packedGroup 6 0x234ac2812301c212bc2ad8501011601ac3cf819102321c9c142807101fe0d2420f857503161b8434194d30ec222c447d890f197a228416e83e5076901a62f4805901060fec046958502460384257855b0a0201a48e9406b83220fec041849501a216f400991a701fe16ac338806a82470fec08b411987f6039408b404b80b217a40258225068a0fa49dd95bf0cb21cfc08c80d10243077c0674119848210ac112834527761e7c02c85e907d256fc29c83fb0106077c0ba80cf0aea062c23c87c7098a0d541ed40cf83de0b241d8404b847a01641fd80cf0096045432c9469023217e4333818102b6270c08b411980b2045432c94690482125208ac3fb01f704b412087ac819f033c07d810b825a090207dc3fb01f6039c08b40fb80b2033c3cf9585047e033c02c85e907f6020c08b80fb04d23b4c13a804681f70dd40bd40cf80b20fec24a94550f59007e2f4801f019d03e624a85bd0a8a0fec0b485e90ea6280432591150b55007e07d801f0216089489680f88217042c07c801e8217007c08c810b0229046600f85e9093e25248964115803e1e7c129912c822317a41fd85c1004e131207dc01f01f6042e0b0950e81f7007c07d87852e7d03eeb7d801f07f6337c1e280e50532045a00fc0830b7e007c17a40f985320162067c47501f1025e0838338811b538ca5a80de80fb0d8403e4035812e00d2037d5cf00de023403f407d83be01f2064d0171cba5064b4f40bf945e01fa055c261000102661d78038810f00bc01c408180720fd407e406387b2065a01ec19321be0a3404783ec806b02340124029830a00e2008c11b032d002e06c80ef021e00da001c00b01fa000c2a08011021627b40294011807a002c07e80030e62163c2a080112182236c454963500690046008803d001603f40018731010213f40dd89d9247e00e401782de802300f400580fd00061cc42c78029047a0204131818f00221024031803910e60eb46518115074e05e404b8b15036e01040c2802f09521524113834925920b7c094876905c20c5c7d78a15087a0fbc48385351fae191c376891e80c7002c01e808104c603f400187310b1e150499f892111524b2401ac75f008219f401a403d80061504005875101fa1cc4016c19d212100a600580fd00061cc42ee86e90006163400580fd248e17742a0808107ce0cb40168041006a19f4014403586c208748ba853704b2018c0d1809b1c7e0ccc07481e903f500a63988029059600e2016c0810006163400580fd248e0cb439885dd0d1200a401c8353066100a61f3873110e600bc16f813d2a9a15bc35f818f09ae0452005c081001600a419680bf000500a6040800b0052000c2ee858f005e00e401686bf07f60f4401e803509fa4f541cd8189105a20bc45288bb115221c494e804106c2087426c8d0f018e0b8424c834703be08cc0f140358102002c1f3802d082200a420582b307f60f4435f877f0bf2000c0c783b3099a0f1c01a8463074e0a8c3d287a90a7a48ac17786e1010e11b427b81c7047a0d542c38025080e140c14887f6807b020400583e7005a1044014840b05660fec001802f0072163c3bf8531052a23d415383d507861e9401e84fd099a07dc1cf834e807b4f5436e882f080e22a494e804106c204646d0891702a500b600180290102002c1f3802f007206f42c78531005a0a5401e861b0e821d5c91582ef25fa0f0c170807b09fa0e6c36e80c9080e010408c8da102a901ee0c79374807b00b414b80030052020400583e7005e00e42c78531007a0ddc0fe812d25fa08a41e88f9306c2010494e8907121e44d440a93d509fa063c1d984cd03ea0e9c07a810905b64ada01ec2970072185c3788759006a0ecc15c84fd27aa1b744178407115219ec94e867d00821d7c1b08254805b000c014808100160f9c01780390b1e00b430b86210c4600d41d984fd27aa20bc454929d01f60102016c0290102002c1f3802f007206f4016861b0e8248ac17785b325fa0b8401e80e9022e087418a8dcd00820d4c0a78c7e807b02041e883e7007a0ccc0c7838b044e03a201ec38d076613f40c480c9278a0484020402d800600a42c7808100160f9c3bf8541005a00f4393836306ee5c4c4c886bd063e0f441d382a30b924cb4304823d00f6033c1cf88bf07be0ccc0c783b30716118c04b858106d101ee11e8251022203a4071837528ea04ba01ec0290102002c1f3877f035a03a411489230ae100b600180290102002c1f3802f0072163c17d8c53031a0584016812d0a220f44020929d120e243c89a881527aa13f41d984cd03ea0a8c0fb80f5019e04e2016c377063602c2005c0290efe002c0c183af1b92061410784330b9200b45df821725fa0d8c35e8376805b002c01480110155002e00190c111b246e401c8afd11ae44d40088081061e000c86088d7226a236445d8039005a020400882c711b622a42c580290bba00f4005929d008208740588d0f013201ec0b54099843a02c4096813f06ee1ba41648dd280f7047411e81df03c60a1c0d8829d2a220acc08c816502f2375c26c942301b900f600185dd06c2048a016c01127aa05fa014c13702ae000c01490c111b622a42c5824108ea01ec287802d0e4e1d044858db10ebe00f40b283490082182c10e83a304720262016c029026e055c120847500f602043c280032182) (q (ReplayFast.packedGroup 6 0x14085819c80eb196c0278069043a082404b80e5095e02f40d8807507b5025e04280630cb6013c034821d004e02f404b8191036e56fc05d40bdae2202ee20281cc812f10ec10481b1004a11ec2e680bb038e0ccc018801a810b196c02783a125da0732031c5e90cb6013c2f283a1096a12dc2558063010a094408b80bd005502160ce907f0a36142419d8113032d019e035835b2091018e2f4865b009e17941d0806304a20732031c65b009e17941d085e9095616e4104808500ce0ccc0b98063033a0442042c209062a18240ce8035806a0012033c65b009e179425a84ab0b7201a4199818f036e47a403382c12189019e25a84b7022d005e033801709520cca03ac1910cb6013c034843b004e01d40f980be80ef1a1c808407580820b6c03b8ee6802f005c033843b009e196c013820900ea00c4255849f02a20e842e68339009e196c0348191253205f419081b680eb039403a801a802f013c104809700ce21cc02780e50876009c8b18117020e005a03ac14500ea0394033843b009e196c013820904a221cc04283a106de009407c85e501860df207cc5f52dca0baa03ac04f0412021419c406780ea03e401880e50cb60824149821d0876013c01380ff0cd609e400d8067020a21cc01240ff81f201d401880e50a4a196c104829303de0d14128820081f303fc3c2878b025203e432d8209052601d40f7878d0b8e0d042758111a0fe146c284833a81ff1e143c58129043a258c02040f980ea1e143c58357085d01d632d804f074203e403a80ad843a0e2203ac21d0f0a1e2c020868701fe04a410e804109060bf4783903900ee01d40728f3b011a201c40d80ad02fa3de207fc5b706364a6207cc21d0cb6013c1d080410f0a1e2c2db9299071204a452e833c81df145485140958e3e1a62001c0030129035e00184be81a3000c2ac40cf800614b2066c0030925031e001880e815b000c0b7409180061002046c00301ad022e00183b480d7000c1a1406580060cfa02dc003066901660018bc4808f000c19140458b6241dc380907a807f0674009839e8033083c106966d0f8200e2009c3fb01f6000c296801307f6006402083590112192c1bf8847008a00fa00cc0030a5a0d3400183fb0e4e007c29680130bd2020c0238019097a11dc23c80590cfa1d8448892110156192c24a8669257e15d42f981830f9600e48fb8003040e2e5c647834280b30fec0444047808e0fec0098088808f0fec056801f0026011c13b827b00b202ac16180d8808f195c333801f002617a41fd8083007e0ef4334849513ca1a9c215831d04f20c1c3a987190b0e0dd4077401f800614b400983fb01ca02440b681ad022e0adc00f804f00560b0c8628967069a00fe130905e803f0adc04d860c8027000c0098041008e0454393852d007e0d64afb95bf003e13d40328003008214b416d83651c0d00fe1fd82b70006045400980410116023429683590e4e033cafb890f1142205447e805b08561e7c00f85e90106038407384a3007e1734245815b0ada153c1ed8083078a090401a81f3030e0d948bc825880b70b6c27a836700ee01ac2ca80c7019a016a067c01300820b6c7ff408d87f6039415b408b8026007c001852d06ca20a201fc0030a5a5d140b34013800600fc2968115003e0fec041808b092a1e04bb1808d04e61a0c28f80e501ce0f14067854f0025033e3a9864b210d004e0f0874500ba028437983dd0b560564009408d8006022c00f803f0a5a5d8c24a87810b860454041836701f20d143a2854f02420172045c003085604543cf803f0a5a007c2f483fb056e02b407084a3011602340b385cd007e0fec15b80e101ca02b400f8083066606bc0f481eb26920fb410c83c4811b17a400f8115007e0fec15b80ad01c2128c0d2808b800610ac3cf852d010620a4ba285cd091614040d193e880d717a41fd83c504e64fea01fc003022a1c9c296803f00621a0c035834d0ec101ae0018047007e045427a87270a5a01960188003122248442ca81f70c0a0d0c27e9601005100fe08a808d07f6011c15285e900d6131423b85c90b763cd410f8659003e020c04580252a7e05d4500875300ca1c6401f408d87f6011c15285e900d6131423c85c9074a3cd410f81150cb2020c046823d019e075c1208719078608b4199408d8d06011c08a84f5000614b43938595069a1d84046802880d7000c02382a50222045432c852d09ea127c03582a502221c9c2ca834d0666428401c8763011b000c48889132422222c302964d068501ae12d834505ca0ccc2fd818f0bde161a034c23d0b320e82025c4230b0d011e1fd80fb07f6125c02c804b0cb201a410f83a1008e04642f483fb0119011e02c865900d228043a987190cce011c0018059043e020c2f4830306ea14b424a811900d2012c00f83fb085609044f283c51386161c27084e30916107c3ed83010bea0f6c13481c50425011e02c804b00d201ac32c808314020c0c023408d898a11dc1e240478006012c24a823f00b20fec08b852d0d060d3482181b504d2011a035c65914022792034c59907f601a49dd84af022d01a61fd85e9011a14e402580590106196439f958502460384257855b0a02022c0c8806b01a201a44f2842b28b50346041850107f617a40468059046e5612034c00300d214e402c86590e7e020c02583fb0bd2) (ReplayFast.packedGroup 6 0x12941fd8193004a0714013403b8016002405d804b008200ec021865c8077005406882bf001209fc030803b2b2d01860048015056e0144156404b8016002400a8041009601840e782bf007600aa030c0150096002403080510155018615682d1009202e2028c2a9057e00aa025c009017600540258051004608c2028c01500960ab40c2829501ee0adc00480bb0162011413d804d00a25d6c17485390bf20acc030916302ee066a028c27b009a1794021853924420ba42fc82b300c2009402783250139013e0af945b0be5012e00480bb002a02c401781cf0972129c0c282bf218a13bc13d804b009b152c2a680bc80970d14136853905d217e4159806107b60634a2d804a805f010c00480bb05ee53b404f80b705a1002e00480bb002a02c401e802f057203a40e7800b00461b52005c015001200f4017800b017e01041628009002a00f415c80b1047208dc0048015055a013419980dc809b02ec10581fd039e0bdc1f880d1055a03a40128481009a25442c185810afa014403a82f1009d01d60fe82e9055e0ca403a85b902c21584b23808480eb0abc01c81fd0a72058c2e681ab05de173c07e80cf252a035a028c15d02b6155c145922b05d1013610581fd01a2073c17b822501d209c403a86d51c1a15d421580b5017a072cbad403d8092010c15682bb005500be00580bf0416002405d80150162010411c823703fa14f4061804d00a20a540c282a9004a4314138803d02b6025c26584b7005d025e8af82ff02ee033a028c1cf01720b4a026c0150162082c11c81fd0a7a08dc00482b7055a0a540c282bb005609bc01e975b1bae013417f80ce809b10ec15a8610807b02f42f98051064a033a007c09f0035002e05f8009017600540588041001e0ae407482ad039e00f406e804d058a0ae415680490176073c17b83f101a2082c11c81fd0a7a17ec04b800b00e90136105823906061b52005c26f001500f6024803703ed003e00480bb002a02c4105823903fa036c007871d007a012402180c0807b08dc1058015004a01349a482730079003e06d8239001202ec00a80b1041607f406184a90196003c021826f1bae02f2007c015001202ec058820b047207f406180cb01b608dc007803d009a0124060c2ad0576030400d404d841607a402640db821e0a54169404d84160f3408482bb006e0ab201ec20b002a073c19b8295057600f2007c4a9001202ec00a800f04e202f40268dd705ee0a540e7400f8952002405d80150162082c11c81fd0a7a17ec86280db05e6003c0e2916305ed036e00a8c84819708dc2fd820b0176093439280cf0ae616142c0976d064e2aec026826f218a0f0403f813505ed030e00a87230e360934067832704e23fcc833870120c502fe105800901760054058838d0186010411c80bf073a0a4c25440c3818608e402040c3871a082c00480bb002a02c40fe80bf008208dc10a818507020a4c1788203055902fe15985648177194c32690c4816b14e41418fb0813b20a40674097809200dc05a84de810b1e94a6840758aa2154c05e400980120d741ab8015017607b400a80bb052e01d4004835d06ae025c14080bf013a194c042409d841a027205fc0bb00120d5c1ae8015012e0a0415c818500ea02141ce82a9018102ee03a800906ba0d5c00a80bb01860e7c2fb86f3012e539c07482ad01a2194c05f80490a7200740654097812e0102068c0e9229e0ab2061c015017601d400482e5055a0124061803721fa0e7a061c0150185032e1818102818729ac15640bf8ca64e8a05dc4ad095e037a04bc01500120d5c1ae81da80eb00540a782b7001200c403a80970ca60ab420880f706ba0d5c12082b304fe0af415c81fe812f00241ab80048013005405f814f08260ab40c2814f056e025c026800f0ca60ee407b814900ea322c2f380c31c1a002405085c7248a02ea061c7a5179102fe00a8413079102f6595832f019d02ee06781f103f1021600a84130109025e32981e6812b195c1ff82f70e92004a042c2b701d2012405b4075829e0adc329823080e70b24123404f86720a2a022c0450b621c2c3819082804f161c2e6837d0f9a025200bc10d0055005600a801701fa033c399819d2122005400b8751002a005c32d8b6304ae4ad40ce8027000900ee06c80e4805f17ec2dd833301ca130a013c01522b2026c01385fb0665009e017801522b2013c013820901360fac2f6803b066501bea2d89e480c714ec035402f802a456432d804f05ee077c0e680178026001a00ac02f0412005c32d804f05ee4ac40be81f7000e0874020818f044a10ec0138063036e0c541e980cb0b7201ec09480db006e3c047ff80150496049cae78f3e80c70104958865b009e0bdc11280271dba54940d7806f048900be00b8007043a010434280fd043a0104031835b00e613f46248039005e069a039c593049253ea031c06b0b264bc4a7d401780ea005c1288345043a0104039821100060b6c342808504ce212c3b2401780c6196c02783a125321c9c10e92ed00ea01cc00b803907be010407e8689012e16543af81f7120e243c48891351142484421c94fb0ad201ac8e784fc812f0104344859507be1d7c48788a1037d02161ad80d080eb01d42e38085068a196c0278069043a082404b83212b7e1c6c0d881b70322063c1ed8333006214941dd9580812f)))) (q (q (ReplayFast.packedGroup 6 0x1d84361851325b1013600f8038808b1e9405040278e72033a00fc1c1003d00860d687272dc1007e01082dd06a2009c00184cd09fa0624aa9801e804f0ccc013813b00dd009e040851301520cca010c01f05ba136c02c401f85ba007c07e802124e20162010c029004d007e16e8351003e04ec27e8189072a47ac8d7805903720264022401f86a20b7400f838f004246b44408059226a4f5427e84cd0766000c830402f810200bc0268025072a2c8a026c635027500be0ce8b23071e0e5c1ca8065009a00ba001c003073d029e00181988147000c1e540078006001a011c0030045028600183b6813b000c0f2409780060a8a047c00308e1023600184c6810b000c387408180060c6203dc0032f0d01e600195a680eb000ca68407180065662032c0031b3500e60018064805f000c618402b8006115a012c00302e1007e00185130a360c6200cc7770ed60202009c0032e0a115a008c05b008e0e0c035400b810e033a001c0030016004c115800b0026000c00c80110221004e009819c80330ccc005401387f6000c044814300260064334801f01e20dda00fc3fb0bd2050c00187b303a216ca00cc00307f602aa001c003004a0102001c0030056068c0e64003803200ac258800909ea002c199895d01fa067400f818f01fa0d84001806b0126175430188db115246140ca40038a221c9c16e8003236900ae00c84b30026087412e8143005600bc00c84b30026087412e814300560d846e9402f8592006425984a3001600bc0a380a10789009e013803880df093c01c406d826200e2034c1830071019e254803880c35c3401c405f845e00e202bc78f00710156274803880a7328c01c4051ae0e00e2027c36f0071013669c80388097501c01c4049a99600e2022c4330071010e3c28038807f1e2c01c4035839200e2019c387007100c61d68038805f073400c8025008212cc1b68013043a02c4015866f03c500ae009801909660ddc07d4025806200cc012823f071200c40198025002610ec00c823f09660db407384b101c208f414d80fb0c3200d48bc976f0cde00ac4b38079082a00bc3cf83750b0d00ae0188033004a0064259836d047e03ec8bc866f006a0a6c005823d05b619f4009843b03620f6c0c880710192017c015402580261a1400582db05fa0064259836d01ce038400484832d62403480a823d076218fc0f98f91004a3e340d88555066500ce0e68031803200c407e84b306da002c1028033047e0b6cadc824125b900ce00983b300ad00c63c9800b05b606747ff40198032090401980310339006600c840f007e088415b403f8032103c02082b70c9e258a01ac747002500ce0048019081e23fc005833300f60904069403180260fec0a182b10786045a00cc0310032017c069800a803300240058333006200cc1d280fd09ea006401f83c5006a03d4437806b04be033404585d514d900d635290df038e00d201fc00b0666046c0694033878e0ecc00c403180160ccc12084cd007e002c199824107660f8c0ce401f819e1d440cf400b801600c43418033001600240a7814902a2007c01884f509060c4477d8f291e9e41bc214808d014e015440388030ffa21344058043022e3f3c35f919b02020a3c35487f68087015415382d7057a3f0c12584468067002c004814902a2053c00f803104fe01e415e80430622076c7948f4f1f3e00cc837404386221c0406a401f803e010c07e401f80160394018801f07f602b415b404380161e4c0ce8151000900de02180408017002c01b83fb028a0732005c00b01ca00dc00d83fb033a06bc04d825100821a0c077806680871a1401dc19d210d002e01b8649007645f41c488470cda002c01ec23d04a20da201dc03707f6026c0e6403781ca00dc2604033814e00ca01bc015056d00aeae28430804f3e0c199400b8012005400580270056010c01e88d280570024013800b047e02ec00a802b0c46011433c8677009200dc01d8aaf026500ee00a800b004e00dc00480bb00d2002401390c5007602ec005823f0056188c00a80b1008a012433b86790b0e012c0e786d48097063421b4049802a14fc29c843701a1011600a88d3035e090a01dc3fb004500ae0048027218a002c11f80bb002a02c40158de111a6090c01d80690352068402285390aba124402940458b0e028c185934d05ee0434b63403b81760d940d4976d03fa03dc926826d29d900ae0048027218a002c11f803b0b02597c6fa8951005500ee00a80090016009c01b80bb0162082c0fe823f0a7a431405d826504360ae40ce80d1055a1cfc00e85610a9a01b201bc23f08760d94736402f847e15ec29f853d004a07f411d8071082a0afc2184027801608fc00480bb0712390c005801504f202ba005c00901760054058802706f6109c0058041002a02c400480bb004e0b3c16a8473008a06cc0218edd04f247a413d8125009a00bc0ec826b019d00be29c8557012a1a9c95a843b009e0c92013c03b0016002400a8041004e018401781cf01ca0afc06c402f804e01840248009005e0b4408480b3006d00be1d9805104820efa013c00901760054013804b004600bc118404b8a72010c2fd8009017600540e7826d068a0a540c9804504f60134037404580120112013c0430bf6002405d8015016203448f483a122be083414a90c50aba08d4185808f096a) (q (ReplayFast.packedGroup 5 0x26c11140198002000c28682d900ed005e006864f002e051404d84d31ef9005e00680168023211c076400b80160002006c01f00070004001800b01f9000e000802d00d6143c2e985930c06236c454929d0082000c393875f0dd200ba001c001002201ac01680310b26143c2e9860311b622a494e8041001a016c3bf80190f66179c04989fd019e140c288816513de08f40ef80a3000607da018c011001a016c1d9800100d6164c28785d30c06236c454929d00821afc00c808b11ba23f4048800d00b6104420582b30efe00b43ed86e113f61c34017c67d004900b600084070b02160c035850f0022003402d8a0f11ae22bc00c808b08da135425080f50dc20eccbb487da80330044006802c802301ac00c8581008e003402d802f01160044030402f80d6101c2c080470002003402d8a0f0022235c4578037094100ae01f8029013200ca00cc001003201ac2e9800d00b602449848041005600bc012c23d03be0092017c0010a1e174c30188db1152002c07e85930cfa0a7416494450ebe0d3439380cf009602940fe805f042e0c7c02484590f5900ae000806b0a1e174c30188db1152236445d800b01fa4c24020925506920d3406792ed043a0474049401980d6011c008d62700010036000800d00d6143c2e98a22801b00040358a0f11ae004400c8053001900460088000804b01fc00483b080231edc035850f0021003666c808a800300e4000802f0019004e11e80a2801b07dc04096190049000601c8001006200941c88080800300e400f8031004a1e4c0008395006a00ac00990bf019e2204952804100aa003410e814b016201ec14340358f2600040438099019e0d2c81e40318072007c0fb400b8f2600ec005819d2091002e1a8806b06e200c4079805b00c6002a018d6190a1e177c361860311b24744026837100621e543b48066806301341b880350a1e1e4c0ce8051003e00c4014805720fe053c04e40518e66033c393803b018e0be40be8015017901362ef850f0c0623648e8944f008e177c287860311b2474446b91df2a9e033c04391dd093500ee3c98000806f1b840284001800219f407e8349033a3ffc01b803900d6177c2879444806f000416c804d008100b6266805a800300040ce8bb280030004016803a80030004067868506c20102000c0fd0e660002016c07b005a01c4058402d80f61ac403c8277055900060168001006e013613d81cc806f0004325872706920e24348804100b24ad4337832104a2067420a40018002013401b8075011205340e6403786c200da026c0a114ba0732000c03701fa0134361836100ea000202cc04105b603f4020804d0d0a) (ReplayFast.packedGroup 4 0xa012c4a10001008e5348000803f5224000401d93de000200dc3e1000100662368000802f174c000401585b2000a009c395000500461a88002800b000c00f800b00020014286810d01fa1a0c0088241214650640174011899a0014008800109fa551446d800f099227bc53481650e4e00642888026801f002c07e92ed2d4a033a002c10d023e004c23f800f010a0012007c00b000603f400d800f0046010416c802c8027043407686f5048100460058013003204ac07e8017001a08f401e80a70c9a050400840138016005c00680150256007407e809f01c608f401e8013004a01cc32692ed0106017200ec12b033a007411e80a6803b003404f819d01c609043bf812b0bee0a7411e803d0026050400e853925da03b404187c70ada161a00ac00b0002003400b80e301fa077400a8361019e486c2d08033034a179c04a895c802b003400b80dd011a05040188035044200540178222806b096413e80350c9600ba01ac00b01fa06b432084ee8063002c04680fd0556102c0178258802f003400b810d006100ce005800101fa06941b08bc90b42486c067403180020adc00d8251035e068c04d850d017a01040229730805f134c4f2402d9002000200bc00b002e001c07e401980820e2400c4017801a005c095803c802f003400b80190082))) (q (ReplayFast.packedGroup 3 0x8c01781650e4e070c0028009029200040208511006600ea000c00b13ea236c44f88a9002e00543448a3926ae000437086bf080e000c27940118016003401c8097006a4bb401384fd0992162c64788db1152005c0089445253a19f403e8040806b00340fb80cf09fa164c01a403986560012013c00d03ed004e01c80110026009c01e80408027004c0c4802b00d206e41709472807b003404d8011002606249ea946f105e033c438949703c500ee07580ce804300a404c82d280070084001400b801603f201cc1a7000500de3b98002800318bc0004035818a000a018d7e7000500be43c8000805b11f40004027a246) (q (ReplayFast.packedGroup 2 0x5c30188d711b222bc45280050936002c00c8017008600a4015809900d200b40b0800701ea041c00f804f0dc2087c03640078016001c04c802900420b34370842106260092002c0170c06235c8ef8036800300340fb8000800727d446d88a90b221a0c0184001802213f44fa88db001a003c264801b003a) (ReplayFast.packedGroup 0 0x13004e13f40018001004e13f4047800d047a094400680390386)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39312 : (runProg 6 (evenMask 217) (s39312,get4 s39312 0) p39312).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1957 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4221 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [40, 46] 0 1 (by decide))
  have Z5899 := (m.poolC false [18] [40, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6613 := (m.poolC false [30, 53] [40] 0 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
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
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h27 h30 h56 h60 h64 h76 h78 h80 h87 h88 h91 h94 h112 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u59 := (R u60 (R u43 (R u27 Z3009 27) 43) 60)
  have good : Claims4 f s39312 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3359,(R Z7660 u88 88),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4367 u22 22),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1780,Z5245,Z1780,Z1780⟩,⟨(R (R Z2458 u16 16) u64 64),Z6194,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R Z166 u12 12),Z3614,(R (R Z7787 u30 30) u94 94),(R Z166 u12 12)⟩,⟨(R Z1038 u88 88),Z4688,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1939,(R Z5392 u112 112),Z1939,Z1939⟩,⟨(R u60 (R u56 Z2639 56) 60),(R (R Z6586 u30 30) u94 94),(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨(R Z323 u23 23),Z3831,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1310,Z4857,Z1310,Z1310⟩,⟨(R u56 Z2055 56),(R Z5612 u112 112),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u56 Z2847 56),(R (R (R Z6855 u30 30) u64 64) u94 94),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4146 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1513 u94 94),(R Z5138 u78 78),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2238 107),(R Z5797 u112 112),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u109 Z3137 109),(R (R Z7402 u30 30) u94 94),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3452,Z7695,(R u65 Z31 65)⟩,⟨Z922,Z4524,Z922,Z922⟩,⟨(R u107 Z1830 107),Z5276,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2511 113),Z6330,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u76 Z187 76),Z3656,Z7834,(R u76 Z187 76)⟩,⟨(R u87 Z1083 87),(R Z4760 u78 78),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1972,(R Z5436 u22 22),Z1972,Z1972⟩,⟨(R u49 Z2687 49),Z6658,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z354,Z3876,Z354,Z354⟩,⟨Z1348,Z4882,Z1348,Z1348⟩,⟨Z2082,Z5708,Z2082,Z2082⟩,⟨(R u113 Z2934 113),Z6994,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u76 Z599 76),Z4191,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u27 Z1591 27),(R Z5158 u78 78),(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u45 Z2301 45),Z5842,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3186,(R (R Z7457 u30 30) u94 94),Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3496,(R (R Z7735 u30 30) u94 94),(R u65 Z64 65)⟩,⟨Z990,Z4560,Z990,Z990⟩,⟨Z1866,(R Z5305 u112 112),Z1866,Z1866⟩,⟨(R u49 Z2529 49),(R (R Z6414 u30 30) u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3713,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1189 87),Z4783,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1992,(R Z5467 u22 22),Z1992,Z1992⟩,⟨(R u56 Z2737 56),(R Z6719 u88 88),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨(R u80 Z381 80),Z3982,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R (R u27 Z1383 27) u59 59),(R Z5066 u78 78),(R (R u27 Z1383 27) u59 59),(R (R u27 Z1383 27) u59 59)⟩,⟨Z2155,(R Z5733 u112 112),Z2155,Z2155⟩,⟨Z2979,(R (R (R Z7109 u30 30) u88 88) u94 94),Z2979,Z2979⟩⟩,⟨⟨(R u45 Z634 45),Z4230,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z5182 u78 78),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2322 109),Z5992,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3238,Z7526,Z3238,Z3238⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3553,(R (R Z7770 u30 30) u94 94),(R u65 Z116 65)⟩,⟨Z1007,Z4600,Z1007,Z1007⟩,⟨Z1885,Z5363,Z1885,Z1885⟩,⟨(R u49 Z2578 49),(R (R Z6498 u30 30) u94 94),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z283,Z3763,Z283,Z283⟩,⟨Z1254,(R Z4807 u22 22),Z1254,Z1254⟩,⟨Z2028,(R Z5498 u22 22),Z2028,Z2028⟩,⟨Z2787,Z6801,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z449 65),Z4028,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u76 Z1453 76),(R (R Z5091 u22 22) u78 78),(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨Z2206,(R Z5763 u112 112),Z2206,Z2206⟩,⟨(R (R u60 (R Z3074 u59 59) 60) u64 64),(R Z7235 u88 88),(R (R u60 (R Z3074 u59 59) 60) u64 64),(R (R u60 (R Z3074 u59 59) 60) u64 64)⟩⟩,⟨⟨(R Z747 u16 16),Z4312,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1742,(R Z5211 u22 22),Z1742,Z1742⟩,⟨(R u45 Z2338 45),Z6076,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R (R Z3312 u120 120) u124 124),(R Z7641 u88 88),(R (R Z3312 u120 120) u124 124),(R (R Z3312 u120 120) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3378,(R Z7664 u88 88),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4429,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u43 Z1789 43),Z5260,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2491 49),Z6216,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z174,Z3618,(R (R Z7791 u30 30) u94 94),Z174⟩,⟨Z1042,(R Z4706 u112 112),Z1042,Z1042⟩,⟨Z1950,Z5401,Z1950,Z1950⟩,⟨(R u60 Z2648 60),(R (R Z6594 u30 30) u94 94),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u87 Z334 87),Z3859,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1317,Z4861,Z1317,Z1317⟩,⟨(R u56 Z2059 56),(R Z5620 u112 112),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u56 Z2856 56),(R Z6880 u64 64),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R Z4156 u78 78),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R Z1517 u94 94),(R Z5142 u78 78),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨Z2242,(R Z5809 u112 112),Z2242,Z2242⟩,⟨(R u109 Z3145 109),(R Z7424 u88 88),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3458,(R (R Z7702 u30 30) u94 94),(R u1 Z36 1)⟩,⟨Z927,(R Z4534 u112 112),Z927,Z927⟩,⟨Z1841,Z5283,Z1841,Z1841⟩,⟨(R u113 Z2515 113),(R Z6348 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3672,(R Z7842 u64 64),(R u1 Z200 1)⟩,⟨Z1131,(R Z4766 u78 78),Z1131,Z1131⟩,⟨Z1979,(R Z5442 u22 22),Z1979,Z1979⟩,⟨(R u49 Z2700 49),Z6674,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z360,Z3880,Z360,Z360⟩,⟨(R Z1356 u94 94),Z4892,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R (R Z2099 u112 112) u120 120),(R Z5712 u112 112),(R (R Z2099 u112 112) u120 120),(R (R Z2099 u112 112) u120 120)⟩,⟨(R u60 Z2947 60),(R (R Z7004 u30 30) u94 94),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u76 Z605 76),(R Z4195 u22 22),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u87 Z1607 87),(R Z5164 u78 78),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 Z2309 45),Z5862,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3198,Z7475,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3505,(R (R (R Z7740 u30 30) u64 64) u94 94),(R u65 Z68 65)⟩,⟨Z994,Z4566,Z994,Z994⟩,⟨Z1873,(R Z5317 u22 22),Z1873,Z1873⟩,⟨(R u113 Z2549 113),(R Z6448 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z249,Z3721,Z249,Z249⟩,⟨(R u87 Z1193 87),Z4789,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1996,(R Z5474 u22 22),Z1996,Z1996⟩,⟨Z2769,(R Z6736 u88 88),Z2769,Z2769⟩⟩,⟨⟨(R u80 Z388 80),(R Z3992 u22 22),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1413,(R Z5072 u78 78),Z1413,Z1413⟩,⟨Z2178,Z5741,Z2178,Z2178⟩,⟨Z2991,(R (R Z7128 u30 30) u94 94),Z2991,Z2991⟩⟩,⟨⟨(R u109 Z660 109),Z4246,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1658,(R Z5193 u22 22),Z1658,Z1658⟩,⟨(R u109 Z2326 109),Z6008,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3244,(R Z7545 u64 64),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3564,(R (R Z7774 u30 30) u94 94),(R u65 Z126 65)⟩,⟨Z1017,Z4624,Z1017,Z1017⟩,⟨Z1889,(R Z5368 u112 112),Z1889,Z1889⟩,⟨(R u113 Z2602 113),Z6538,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3771,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1279,Z4827,Z1279,Z1279⟩,⟨Z2041,Z5598,Z2041,Z2041⟩,⟨(R u56 Z2793 56),(R Z6821 u88 88),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨Z466,Z4043,Z466,Z466⟩,⟨Z1477,(R (R Z5095 u22 22) u78 78),Z1477,Z1477⟩,⟨(R u43 Z2223 43),(R Z5769 u112 112),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3105,(R (R Z7259 u30 30) u94 94),Z3105,Z3105⟩⟩,⟨⟨(R u80 Z751 80),(R Z4329 u22 22),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1755,(R Z5215 u22 22),Z1755,Z1755⟩,⟨(R u109 Z2363 109),Z6096,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3317,(R Z7647 u88 88),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3388,(R Z7673 u88 88),(R u65 Z22 65)⟩,⟨Z883,Z4444,Z883,Z883⟩,⟨(R u43 Z1802 43),Z5266,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2499 49),(R Z6304 u88 88),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u76 Z178 76),Z3633,(R (R (R Z7796 u30 30) u64 64) u94 94),(R u76 Z178 76)⟩,⟨(R Z1067 u22 22),Z4732,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1959,Z5407,Z1959,Z1959⟩,⟨(R (R Z2676 u120 120) u124 124),(R (R (R Z6599 u30 30) u64 64) u94 94),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z341,Z3863,Z341,Z341⟩,⟨Z1327,Z4867,Z1327,Z1327⟩,⟨Z2064,(R Z5633 u112 112),Z2064,Z2064⟩,⟨(R (R u56 Z2865 56) u64 64),Z6895,(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(R Z4168 u78 78),(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨Z1575,(R Z5148 u78 78),Z1575,Z1575⟩,⟨(R u43 Z2247 43),(R Z5823 u112 112),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3153,(R (R Z7435 u30 30) u94 94),Z3153,Z3153⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3464,Z7718,(R u1 Z40 1)⟩,⟨Z934,Z4548,Z934,Z934⟩,⟨Z1853,Z5290,Z1853,Z1853⟩,⟨(R u113 Z2519 113),(R (R Z6366 u30 30) u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3683,(R Z7850 u64 64),(R u1 Z213 1)⟩,⟨(R Z1144 u88 88),Z4771,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1984,(R Z5457 u22 22),Z1984,Z1984⟩,⟨(R u113 Z2714 113),(R Z6686 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z369,Z3884,Z369,Z369⟩,⟨(R u27 Z1361 27),Z4903,(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5719,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u60 Z2958 60),Z7016,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u80 (R u76 Z609 76) 80),Z4210,(R u80 (R u76 Z609 76) 80),(R u80 (R u76 Z609 76) 80)⟩,⟨Z1614,(R Z5170 u78 78),Z1614,Z1614⟩,⟨(R u109 Z2313 109),Z5956,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3208 u94 94),(R Z7502 u88 88),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩⟩,⟨⟨⟨Z87,Z3521,Z7750,Z87⟩,⟨Z999,(R Z4571 u112 112),Z999,Z999⟩,⟨Z1877,(R Z5325 u22 22),Z1877,Z1877⟩,⟨(R u113 Z2553 113),(R Z6462 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z268 u22 22),Z3739,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R (R u87 Z1197 87) u88 88),(R Z4794 u112 112),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2015,(R (R Z5483 u22 22) u112 112),Z2015,Z2015⟩,⟨Z2779,Z6779,Z2779,Z2779⟩⟩,⟨⟨(R u80 Z397 80),Z4008,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R u60 (R u27 Z1420 27) 60),(R Z5078 u78 78),(R u60 (R u27 Z1420 27) 60),(R u60 (R u27 Z1420 27) 60)⟩,⟨Z2198,Z5752,Z2198,Z2198⟩,⟨(R Z2995 u124 124),(R (R Z7141 u30 30) u94 94),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z689,Z4274,Z689,Z689⟩,⟨Z1678,Z5199,Z1678,Z1678⟩,⟨(R u45 Z2330 45),Z6020,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3255,(R (R Z7601 u30 30) u94 94),Z3255,Z3255⟩⟩⟩,⟨⟨⟨Z139,Z3575,(R (R Z7778 u30 30) u94 94),Z139⟩,⟨Z1024,Z4644,Z1024,Z1024⟩,⟨(R u45 Z1899 45),Z5374,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2612 113),(R (R Z6570 u30 30) u94 94),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3813,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1299,(R Z4833 u112 112),Z1299,Z1299⟩,⟨Z2047,Z5602,Z2047,Z2047⟩,⟨(R u87 Z2831 87),(R (R Z6839 u30 30) u94 94),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4122 u78 78),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1484,(R (R Z5101 u22 22) u78 78),Z1484,Z1484⟩,⟨(R u107 Z2228 107),Z5777,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u45 Z3115 45),Z7266,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u80 Z758 80),(R Z4340 u22 22),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1770,(R Z5221 u22 22),Z1770,Z1770⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z6136 u30 30) u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3324,(R (R Z7651 u64 64) u88 88),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3405,(R (R Z7684 u64 64) u88 88),(R u65 Z27 65)⟩,⟨Z907,Z4468,Z907,Z907⟩,⟨(R u107 Z1818 107),Z5270,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2507 113),(R (R Z6314 u30 30) u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z183,Z3642,(R Z7816 u64 64),Z183⟩,⟨Z1076,(R Z4755 u78 78),Z1076,Z1076⟩,⟨Z1966,(R Z5432 u22 22),Z1966,Z1966⟩,⟨(R (R Z2680 u120 120) u124 124),Z6613,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R u87 Z345 87),Z3869,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1341,(R Z4871 u112 112),Z1341,Z1341⟩,⟨(R u56 Z2068 56),Z5642,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u113 Z2921 113),(R (R (R Z6973 u30 30) u88 88) u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4184 u78 78),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1582,(R (R Z5152 u78 78) u112 112),Z1582,Z1582⟩,⟨(R u107 (R u76 Z2272 76) 107),(R Z5831 u112 112),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨(R (R Z3181 u30 30) u64 64),Z7448,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3489,(R Z7726 u64 64),(R u1 Z44 1)⟩,⟨(R u87 Z969 87),Z4552,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1861,Z5297,Z1861,Z1861⟩,⟨(R u49 Z2525 49),Z6382,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3707,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1185 87),Z4777,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1988,(R Z5463 u22 22),Z1988,Z1988⟩,⟨(R u113 Z2725 113),(R Z6697 u64 64),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3970,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u27 Z1368 27),(R Z5062 u78 78),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5726,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u60 Z2962 60),(R Z7026 u64 64),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z618,Z4220,Z618,Z618⟩,⟨Z1630,(R Z5176 u78 78),Z1630,Z1630⟩,⟨(R u109 Z2317 109),Z5974,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R Z3232 u59 59) u64 64),(R (R Z7513 u30 30) u94 94),(R (R Z3232 u59 59) u64 64),(R (R Z3232 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3545,Z7759,(R u1 Z100 1)⟩,⟨Z1003,Z4586,Z1003,Z1003⟩,⟨Z1881,Z5343,Z1881,Z1881⟩,⟨(R u113 Z2557 113),(R Z6476 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z272 u22 22),Z3759,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u56 Z1219 56),(R Z4802 u22 22),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2021,(R Z5492 u22 22),Z2021,Z2021⟩,⟨(R Z2783 u120 120),Z6788,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u65 Z434 65),Z4016,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u60 Z1428 60),(R (R Z5083 u78 78) u112 112),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2202,Z5759,Z2202,Z2202⟩,⟨(R u107 Z3042 107),(R (R Z7193 u30 30) u94 94),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4288,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5203 u112 112),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u45 Z2334 45),Z6036,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3262,(R (R (R Z7634 u30 30) u88 88) u94 94),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3593,(R (R Z7783 u30 30) u94 94),(R Z162 u12 12)⟩,⟨Z1031,Z4668,Z1031,Z1031⟩,⟨(R u109 Z1924 109),Z5380,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2617 113),(R (R Z6578 u30 30) u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z305,Z3826,Z305,Z305⟩,⟨Z1305,Z4850,Z1305,Z1305⟩,⟨Z2051,Z5608,Z2051,Z2051⟩,⟨(R u56 Z2841 56),(R (R Z6850 u30 30) u94 94),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u76 Z499 76),(R (R Z4130 u22 22) u78 78),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1492,(R Z5121 u78 78),Z1492,Z1492⟩,⟨(R u107 Z2233 107),Z5788,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u45 Z3124 45),(R Z7286 u64 64),(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R Z4352 u22 22) u112 112),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1774,Z5239,Z1774,Z1774⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6156,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3351,(R (R (R Z7655 u30 30) u88 88) u94 94),Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3372,(R Z7661 u88 88),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4368 u22 22),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1781,Z5246,Z1781,Z1781⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6198 u30 30) u94 94),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R Z167 u12 12),Z3615,(R (R Z7788 u30 30) u94 94),(R Z167 u12 12)⟩,⟨Z1039,Z4692,Z1039,Z1039⟩,⟨Z1943,Z5396,Z1943,Z1943⟩,⟨(R u60 (R u56 Z2645 56) 60),(R (R Z6588 u30 30) u94 94),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨(R Z325 u23 23),Z3833,(R Z325 u23 23),(R Z325 u23 23)⟩,⟨Z1311,Z4858,Z1311,Z1311⟩,⟨Z2056,Z5615,Z2056,Z2056⟩,⟨(R u56 Z2850 56),(R Z6862 u64 64),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z512,(R Z4148 u78 78),Z512,Z512⟩,⟨(R Z1514 u94 94),(R Z5139 u78 78),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u107 Z2239 107),(R Z5802 u112 112),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u109 Z3139 109),Z7405,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3454,(R (R Z7697 u30 30) u94 94),(R u65 Z32 65)⟩,⟨Z923,Z4528,Z923,Z923⟩,⟨Z1833,Z5277,Z1833,Z1833⟩,⟨(R u113 Z2512 113),Z6332,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z190,Z3665,(R Z7836 u64 64),Z190⟩,⟨Z1093,(R Z4761 u78 78),Z1093,Z1093⟩,⟨Z1973,(R Z5437 u22 22),Z1973,Z1973⟩,⟨(R u49 Z2688 49),Z6660,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z356,Z3877,Z356,Z356⟩,⟨Z1353,Z4883,Z1353,Z1353⟩,⟨Z2088,Z5709,Z2088,Z2088⟩,⟨(R u113 Z2937 113),Z6995,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4192,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u87 Z1600 87),(R Z5159 u78 78),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u45 Z2306 45),(R Z5846 u112 112),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3189,(R (R Z7459 u30 30) u94 94),Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3498,(R (R Z7736 u30 30) u94 94),(R u65 Z65 65)⟩,⟨Z991,Z4562,Z991,Z991⟩,⟨Z1867,(R Z5306 u112 112),Z1867,Z1867⟩,⟨(R u49 Z2530 49),(R (R Z6416 u30 30) u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3716,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1190 87),(R Z4784 u22 22),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1993,(R (R Z5468 u22 22) u112 112),Z1993,Z1993⟩,⟨(R u56 Z2748 56),(R (R Z6722 u30 30) u94 94),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z383,Z3983,Z383,Z383⟩,⟨(R (R u27 Z1384 27) u59 59),(R Z5067 u78 78),(R (R u27 Z1384 27) u59 59),(R (R u27 Z1384 27) u59 59)⟩,⟨Z2175,Z5736,Z2175,Z2175⟩,⟨Z2982,(R Z7110 u88 88),Z2982,Z2982⟩⟩,⟨⟨(R u45 Z637 45),Z4232,(R u45 Z637 45),(R u45 Z637 45)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5185 u78 78) u112 112),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 Z2323 109),(R (R Z5994 u30 30) u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3239,(R (R Z7534 u30 30) u94 94),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3555,(R (R Z7771 u30 30) u94 94),(R u65 Z117 65)⟩,⟨Z1008,(R Z4604 u112 112),Z1008,Z1008⟩,⟨Z1886,Z5365,Z1886,Z1886⟩,⟨(R u49 Z2579 49),Z6522,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z285,Z3764,Z285,Z285⟩,⟨(R u27 Z1255 27),(R (R Z4808 u22 22) u112 112),(R u27 Z1255 27),(R u27 Z1255 27)⟩,⟨Z2029,(R (R Z5501 u22 22) u112 112),Z2029,Z2029⟩,⟨(R u56 Z2789 56),(R Z6805 u64 64),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z455,(R Z4030 u112 112),Z455,Z455⟩,⟨(R u76 Z1456 76),(R (R Z5092 u22 22) u78 78),(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u43 Z2212 43),Z5766,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R (R u60 (R Z3075 u59 59) 60) u64 64),(R (R Z7237 u64 64) u88 88),(R (R u60 (R Z3075 u59 59) 60) u64 64),(R (R u60 (R Z3075 u59 59) 60) u64 64)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4318 u22 22),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1745,(R Z5212 u22 22),Z1745,Z1745⟩,⟨(R u45 Z2339 45),Z6082,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R (R Z3313 u112 112) u124 124),(R (R (R Z7643 u30 30) u88 88) u94 94),(R (R Z3313 u112 112) u124 124),(R (R Z3313 u112 112) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3382,(R (R Z7666 u64 64) u88 88),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4430,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u43 Z1792 43),Z5261,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2492 49),(R Z6232 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u76 Z175 76),Z3619,(R (R Z7792 u30 30) u94 94),(R u76 Z175 76)⟩,⟨(R (R Z1063 u22 22) u23 23),(R Z4707 u112 112),(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z1955,Z5402,Z1955,Z1955⟩,⟨Z2664,(R (R Z6596 u30 30) u94 94),Z2664,Z2664⟩⟩,⟨⟨Z335,Z3860,Z335,Z335⟩,⟨Z1321,Z4862,Z1321,Z1321⟩,⟨Z2060,(R Z5627 u112 112),Z2060,Z2060⟩,⟨(R u56 Z2859 56),(R Z6889 u88 88),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u43 (R u27 Z532 27) 43),(R Z4160 u78 78),(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨Z1518,(R (R Z5143 u78 78) u112 112),Z1518,Z1518⟩,⟨(R u43 Z2243 43),(R Z5810 u112 112),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u109 Z3147 109),(R (R (R Z7425 u30 30) u88 88) u94 94),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3460,(R (R Z7703 u30 30) u94 94),(R u1 Z37 1)⟩,⟨Z930,(R Z4535 u112 112),Z930,Z930⟩,⟨Z1849,Z5284,Z1849,Z1849⟩,⟨(R u113 Z2516 113),(R Z6356 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3675,(R Z7845 u64 64),(R u1 Z206 1)⟩,⟨Z1140,(R Z4767 u78 78),Z1140,Z1140⟩,⟨Z1980,(R Z5454 u22 22),Z1980,Z1980⟩,⟨(R u113 Z2708 113),Z6676,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z363,Z3881,Z363,Z363⟩,⟨Z1357,Z4893,Z1357,Z1357⟩,⟨(R (R Z2100 u112 112) u120 120),Z5715,(R (R Z2100 u112 112) u120 120),(R (R Z2100 u112 112) u120 120)⟩,⟨(R u60 Z2949 60),(R (R Z7005 u30 30) u94 94),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u76 Z606 76),(R Z4196 u22 22),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1608,(R Z5165 u78 78),Z1608,Z1608⟩,⟨(R u45 Z2310 45),(R Z5868 u112 112),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3205,Z7477,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3515,Z7742,(R u65 Z69 65)⟩,⟨Z995,Z4567,Z995,Z995⟩,⟨Z1874,(R Z5319 u22 22),Z1874,Z1874⟩,⟨(R u113 Z2550 113),(R Z6456 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z256,Z3733,Z256,Z256⟩,⟨(R u87 Z1194 87),Z4790,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2006,(R (R Z5476 u22 22) u112 112),Z2006,Z2006⟩,⟨Z2770,(R (R Z6739 u30 30) u94 94),Z2770,Z2770⟩⟩,⟨⟨(R u80 Z390 80),Z4000,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u27 Z1414 27),(R (R Z5073 u22 22) u78 78),(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨Z2195,Z5742,Z2195,Z2195⟩,⟨Z2992,Z7135,Z2992,Z2992⟩⟩,⟨⟨(R u109 Z663 109),Z4248,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u80 Z1661 80),Z5195,(R u80 Z1661 80),(R u80 Z1661 80)⟩,⟨(R u109 Z2327 109),Z6012,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3246,Z7552,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3569,(R (R (R Z7775 u30 30) u64 64) u94 94),(R u65 Z127 65)⟩,⟨Z1018,Z4626,Z1018,Z1018⟩,⟨Z1890,Z5371,Z1890,Z1890⟩,⟨(R u113 Z2603 113),Z6540,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3773,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1286,Z4828,Z1286,Z1286⟩,⟨Z2043,Z5599,Z2043,Z2043⟩,⟨(R u56 Z2795 56),(R Z6824 u88 88),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z477,Z4044,Z477,Z477⟩,⟨Z1480,(R (R Z5096 u22 22) u78 78),Z1480,Z1480⟩,⟨(R (R u43 Z2225 43) u59 59),Z5772,(R (R u43 Z2225 43) u59 59),(R (R u43 Z2225 43) u59 59)⟩,⟨(R u45 Z3108 45),(R (R Z7261 u30 30) u94 94),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u80 Z752 80),(R Z4330 u22 22),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1756,(R Z5216 u22 22),Z1756,Z1756⟩,⟨(R (R Z2381 u78 78) u112 112),Z6110,(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨Z3319,(R Z7648 u88 88),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3392,(R (R Z7677 u64 64) u88 88),(R u65 Z23 65)⟩,⟨(R Z904 u22 22),(R Z4450 u112 112),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u43 Z1804 43),Z5267,(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u49 Z2502 49),Z6306,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z180,Z3635,Z7804,Z180⟩,⟨(R u87 Z1070 87),(R Z4751 u78 78),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1962,(R Z5410 u112 112),Z1962,Z1962⟩,⟨(R Z2677 u120 120),(R (R (R Z6600 u30 30) u64 64) u94 94),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u87 Z342 87),Z3864,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R Z1330 u30 30),Z4868,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u56 Z2065 56),Z5636,(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R (R u56 Z2866 56) u64 64),(R Z6900 u64 64),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4170 u78 78) u112 112),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1576,(R Z5149 u78 78),Z1576,Z1576⟩,⟨(R u60 (R u43 Z2248 43) 60),Z5826,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨Z3158,Z7438,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3465,(R Z7722 u64 64),(R u1 Z41 1)⟩,⟨Z936,Z4549,Z936,Z936⟩,⟨Z1856,Z5291,Z1856,Z1856⟩,⟨(R u113 Z2520 113),(R (R Z6368 u30 30) u94 94),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3684,(R Z7851 u64 64),(R u65 Z221 65)⟩,⟨(R (R Z1145 u88 88) u94 94),Z4773,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z1985,(R Z5458 u22 22),Z1985,Z1985⟩,⟨(R u113 Z2718 113),(R Z6688 u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z372,Z3885,Z372,Z372⟩,⟨(R u27 Z1362 27),(R Z5057 u78 78),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u45 (R u43 Z2113 43) 45),(R Z5720 u112 112),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R u60 Z2959 60),Z7017,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u80 (R u76 Z610 76) 80),Z4212,(R u80 (R u76 Z610 76) 80),(R u80 (R u76 Z610 76) 80)⟩,⟨(R u87 Z1618 87),(R Z5171 u78 78),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 Z2314 109),Z5962,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3209 u94 94),(R (R (R Z7503 u30 30) u88 88) u94 94),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨Z88,Z3522,Z7754,Z88⟩,⟨Z1000,(R Z4572 u112 112),Z1000,Z1000⟩,⟨Z1878,(R Z5326 u22 22),Z1878,Z1878⟩,⟨(R u113 Z2554 113),(R Z6464 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z269,Z3741,Z269,Z269⟩,⟨(R (R u87 Z1198 87) u88 88),Z4797,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2017,(R Z5486 u22 22),Z2017,Z2017⟩,⟨Z2780,(R Z6781 u88 88),Z2780,Z2780⟩⟩,⟨⟨(R Z402 u88 88),Z4010,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u60 (R u27 Z1422 27) 60),(R Z5080 u78 78),(R u60 (R u27 Z1422 27) 60),(R u60 (R u27 Z1422 27) 60)⟩,⟨Z2199,Z5754,Z2199,Z2199⟩,⟨(R Z2996 u124 124),(R (R Z7143 u30 30) u94 94),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4276,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5200,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u45 Z2331 45),Z6024,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3258,(R (R (R Z7604 u30 30) u64 64) u94 94),Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z141,Z3578,(R (R Z7779 u30 30) u94 94),Z141⟩,⟨Z1025,Z4648,Z1025,Z1025⟩,⟨(R u45 Z1904 45),Z5375,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2613 113),(R (R Z6572 u30 30) u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3816,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R Z1301 u91 91),Z4836,(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨Z2048,(R Z5603 u112 112),Z2048,Z2048⟩,⟨(R u87 Z2832 87),Z6842,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u76 Z488 76),(R Z4124 u78 78),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R Z1489 u30 30),(R Z5116 u78 78),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u107 Z2229 107),Z5778,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u45 Z3117 45),(R Z7282 u64 64),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z764,(R Z4344 u22 22),Z764,Z764⟩,⟨Z1771,Z5236,Z1771,Z1771⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6144,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3325,(R (R (R Z7652 u30 30) u88 88) u94 94),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3415,(R (R Z7686 u64 64) u88 88),(R u65 Z28 65)⟩,⟨(R Z908 u22 22),Z4514,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u107 Z1819 107),Z5271,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2508 113),(R (R Z6316 u30 30) u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u76 Z184 76),Z3652,Z7818,(R u76 Z184 76)⟩,⟨Z1077,(R Z4757 u78 78),Z1077,Z1077⟩,⟨Z1967,(R Z5433 u22 22),Z1967,Z1967⟩,⟨Z2681,Z6624,Z2681,Z2681⟩⟩,⟨⟨(R u87 Z346 87),Z3873,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1342,Z4875,Z1342,Z1342⟩,⟨(R u56 Z2069 56),(R Z5645 u112 112),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u113 Z2924 113),(R Z6974 u88 88),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4186 u78 78),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u27 Z1584 27),(R Z5155 u78 78),(R u27 Z1584 27),(R u27 Z1584 27)⟩,⟨(R u107 (R u76 Z2277 76) 107),Z5837,(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R Z7453 u30 30) u94 94),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3491,Z7727,(R u1 Z45 1)⟩,⟨(R u87 Z981 87),Z4553,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1862,(R Z5298 u112 112),Z1862,Z1862⟩,⟨(R u49 Z2526 49),Z6384,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3708,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1186 87),Z4778,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1989,(R Z5464 u22 22),Z1989,Z1989⟩,⟨(R u113 Z2726 113),(R Z6698 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z378 u16 16),(R Z3978 u78 78),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u27 Z1371 27),(R Z5063 u78 78),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5727 u112 112),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2963,(R Z7030 u64 64),Z2963,Z2963⟩⟩,⟨⟨(R u45 Z622 45),Z4221,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R (R Z1646 u16 16) u30 30),(R Z5177 u78 78),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u109 Z2319 109),Z5980,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R Z3234 u59 59) u64 64),Z7520,(R (R Z3234 u59 59) u64 64),(R (R Z3234 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3546,Z7760,(R u1 Z101 1)⟩,⟨Z1004,Z4588,Z1004,Z1004⟩,⟨Z1882,Z5345,Z1882,Z1882⟩,⟨(R u113 Z2558 113),(R Z6478 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z273 u22 22),Z3760,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R u56 Z1220 56),(R Z4803 u22 22),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2022,(R Z5493 u22 22),Z2022,Z2022⟩,⟨(R Z2784 u120 120),(R Z6792 u64 64),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u65 Z437 65),Z4020,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u60 Z1431 60),(R Z5086 u78 78),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2203,Z5760,Z2203,Z2203⟩,⟨(R (R Z3047 u91 91) u124 124),(R (R (R Z7229 u30 30) u88 88) u94 94),(R (R Z3047 u91 91) u124 124),(R (R Z3047 u91 91) u124 124)⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z4293 u112 112),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5206,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u45 Z2335 45),Z6048,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3263,(R Z7638 u88 88),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3595,(R (R Z7784 u30 30) u94 94),(R Z163 u12 12)⟩,⟨Z1035,Z4672,Z1035,Z1035⟩,⟨(R u109 Z1925 109),Z5381,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2626,(R (R Z6580 u30 30) u94 94),Z2626,Z2626⟩⟩,⟨⟨Z309,Z3828,Z309,Z309⟩,⟨(R Z1306 u91 91),Z4851,(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u56 Z2052 56),Z5609,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u56 Z2843 56),(R (R Z6851 u30 30) u94 94),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u76 Z500 76),(R (R Z4132 u22 22) u78 78),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1503,(R (R Z5122 u78 78) u112 112),Z1503,Z1503⟩,⟨(R u107 Z2234 107),Z5789,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u45 Z3125 45),Z7287,(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨(R u80 Z811 80),(R Z4362 u22 22),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨Z1775,Z5240,Z1775,Z1775⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6168 u64 64),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3352,(R (R (R Z7656 u30 30) u88 88) u94 94),Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3373,(R Z7662 u88 88),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4426,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1782,Z5258,Z1782,Z1782⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6200 u30 30) u94 94),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u76 Z172 76),Z3616,(R (R Z7789 u30 30) u94 94),(R u76 Z172 76)⟩,⟨(R Z1040 u88 88),(R Z4704 u112 112),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1946,Z5397,Z1946,Z1946⟩,⟨(R u60 (R u56 Z2646 56) 60),(R (R Z6590 u30 30) u94 94),(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨(R u87 Z329 87),Z3854,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1315,Z4859,Z1315,Z1315⟩,⟨(R u56 Z2057 56),Z5616,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u56 Z2852 56),Z6869,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u43 (R u27 Z528 27) 43),(R Z4150 u78 78),(R u43 (R u27 Z528 27) 43),(R u43 (R u27 Z528 27) 43)⟩,⟨(R Z1515 u94 94),(R Z5140 u78 78),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 Z2240 107),Z5805,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u109 Z3141 109),Z7406,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3455,(R (R Z7699 u30 30) u94 94),(R u65 Z34 65)⟩,⟨Z924,Z4532,Z924,Z924⟩,⟨Z1837,Z5279,Z1837,Z1837⟩,⟨(R u113 Z2513 113),Z6334,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z194,Z3668,(R Z7839 u64 64),Z194⟩,⟨Z1127,(R Z4762 u78 78),Z1127,Z1127⟩,⟨Z1975,(R (R Z5438 u22 22) u112 112),Z1975,Z1975⟩,⟨(R u49 Z2694 49),Z6662,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z357,Z3878,Z357,Z357⟩,⟨(R Z1354 u94 94),(R Z4884 u112 112),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R (R Z2096 u112 112) u120 120),Z5710,(R (R Z2096 u112 112) u120 120),(R (R Z2096 u112 112) u120 120)⟩,⟨Z2942,Z6997,Z2942,Z2942⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R Z4193 u22 22),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨Z1602,(R (R Z5160 u78 78) u112 112),Z1602,Z1602⟩,⟨(R u45 Z2307 45),(R Z5855 u112 112),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3195,(R (R (R Z7460 u30 30) u64 64) u94 94),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3500,(R (R Z7737 u30 30) u94 94),(R u65 Z66 65)⟩,⟨Z992,Z4564,Z992,Z992⟩,⟨Z1869,Z5312,Z1869,Z1869⟩,⟨(R u49 Z2531 49),Z6428,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z244,Z3718,Z244,Z244⟩,⟨(R u87 Z1191 87),Z4786,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1994,(R Z5471 u22 22),Z1994,Z1994⟩,⟨(R Z2759 u22 22),Z6723,(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R u80 Z384 80),Z3984,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R (R u27 Z1385 27) u59 59),(R (R Z5068 u78 78) u112 112),(R (R u27 Z1385 27) u59 59),(R (R u27 Z1385 27) u59 59)⟩,⟨Z2176,Z5737,Z2176,Z2176⟩,⟨Z2989,(R Z7112 u88 88),Z2989,Z2989⟩⟩,⟨⟨(R u109 Z657 109),(R Z4234 u112 112),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z5186 u78 78) u112 112),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2324 109),(R (R Z5996 u30 30) u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3241,(R (R Z7535 u30 30) u94 94),Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3557,(R (R Z7772 u30 30) u94 94),(R u65 Z118 65)⟩,⟨Z1009,Z4616,Z1009,Z1009⟩,⟨Z1887,Z5366,Z1887,Z1887⟩,⟨(R u49 Z2588 49),(R (R Z6534 u30 30) u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z289,Z3765,Z289,Z289⟩,⟨(R u27 Z1266 27),(R Z4811 u22 22),(R u27 Z1266 27),(R u27 Z1266 27)⟩,⟨Z2032,(R (R Z5502 u22 22) u112 112),Z2032,Z2032⟩,⟨(R u56 Z2790 56),(R Z6819 u88 88),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨Z459,(R Z4031 u112 112),Z459,Z459⟩,⟨(R (R Z1461 u91 91) u124 124),(R (R Z5093 u22 22) u78 78),(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨(R u43 Z2214 43),Z5767,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R (R u60 (R Z3077 u59 59) 60) u64 64),(R (R Z7248 u30 30) u94 94),(R (R u60 (R Z3077 u59 59) 60) u64 64),(R (R u60 (R Z3077 u59 59) 60) u64 64)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4326 u22 22),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1746,(R Z5213 u22 22),Z1746,Z1746⟩,⟨(R u109 Z2360 109),Z6084,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R (R (R Z3315 u112 112) u120 120) u124 124),(R Z7644 u88 88),(R (R (R Z3315 u112 112) u120 120) u124 124),(R (R (R Z3315 u112 112) u120 120) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3384,(R Z7668 u88 88),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4431,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u43 Z1793 43),Z5262,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2493 49),Z6294,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u76 Z176 76),Z3620,(R (R (R Z7793 u30 30) u64 64) u94 94),(R u76 Z176 76)⟩,⟨(R (R Z1064 u22 22) u23 23),(R Z4708 u112 112),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨Z1956,(R Z5403 u112 112),Z1956,Z1956⟩,⟨Z2670,(R (R (R Z6597 u30 30) u64 64) u94 94),Z2670,Z2670⟩⟩,⟨⟨(R u87 Z336 87),Z3861,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1322,(R Z4863 u112 112),Z1322,Z1322⟩,⟨(R u56 Z2061 56),Z5631,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R (R u56 Z2861 56) u64 64),(R (R Z6892 u30 30) u94 94),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R Z4164 u78 78),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨Z1572,(R Z5146 u78 78),Z1572,Z1572⟩,⟨(R u43 Z2244 43),Z5817,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u109 Z3150 109),(R Z7429 u88 88),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3462,(R (R (R Z7704 u30 30) u64 64) u94 94),(R u1 Z38 1)⟩,⟨Z932,(R Z4536 u112 112),Z932,Z932⟩,⟨Z1850,Z5286,Z1850,Z1850⟩,⟨(R u113 Z2517 113),Z6358,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3677,(R Z7847 u64 64),(R u1 Z207 1)⟩,⟨(R (R Z1142 u88 88) u94 94),Z4768,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z1981,(R Z5455 u22 22),Z1981,Z1981⟩,⟨(R u113 Z2712 113),Z6682,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z365,Z3882,Z365,Z365⟩,⟨(R Z1358 u94 94),(R Z4896 u112 112),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R (R Z2101 u112 112) u120 120),Z5716,(R (R Z2101 u112 112) u120 120),(R (R Z2101 u112 112) u120 120)⟩,⟨(R u60 Z2950 60),(R (R (R Z7008 u30 30) u64 64) u94 94),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u76 Z607 76),Z4202,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u87 Z1612 87),(R Z5166 u78 78),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u45 Z2311 45),Z5882,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3206 u94 94),(R Z7478 u64 64),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3517,(R Z7747 u64 64),(R u65 Z70 65)⟩,⟨Z996,Z4568,Z996,Z996⟩,⟨Z1875,(R Z5320 u22 22),Z1875,Z1875⟩,⟨(R u113 Z2551 113),(R (R (R Z6458 u30 30) u88 88) u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z258,Z3735,Z258,Z258⟩,⟨(R (R u87 Z1195 87) u88 88),Z4792,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2008,(R Z5479 u22 22),Z2008,Z2008⟩,⟨Z2777,Z6740,Z2777,Z2777⟩⟩,⟨⟨Z392,Z4006,Z392,Z392⟩,⟨(R u60 (R u27 Z1417 27) 60),(R Z5075 u78 78),(R u60 (R u27 Z1417 27) 60),(R u60 (R u27 Z1417 27) 60)⟩,⟨Z2196,(R Z5745 u112 112),Z2196,Z2196⟩,⟨(R Z2993 u124 124),(R (R Z7139 u30 30) u94 94),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u109 Z664 109),Z4252,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u80 Z1670 80),Z5197,(R u80 Z1670 80),(R u80 Z1670 80)⟩,⟨(R u109 Z2328 109),Z6014,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3250,(R (R (R Z7569 u30 30) u88 88) u94 94),Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3572,(R (R Z7776 u30 30) u94 94),(R u65 Z128 65)⟩,⟨Z1019,Z4628,Z1019,Z1019⟩,⟨(R u45 Z1892 45),Z5372,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2604 113),Z6552,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z296,Z3774,Z296,Z296⟩,⟨Z1287,Z4829,Z1287,Z1287⟩,⟨Z2044,Z5600,Z2044,Z2044⟩,⟨Z2804,(R (R Z6828 u64 64) u88 88),Z2804,Z2804⟩⟩,⟨⟨Z478,Z4047,Z478,Z478⟩,⟨Z1481,(R (R (R Z5097 u22 22) u78 78) u112 112),Z1481,Z1481⟩,⟨(R u107 Z2226 107),Z5773,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u45 Z3111 45),(R (R Z7263 u30 30) u94 94),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R u80 Z753 80),(R Z4331 u22 22),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1768,(R (R Z5217 u22 22) u112 112),Z1768,Z1768⟩,⟨Z2382,Z6130,Z2382,Z2382⟩,⟨Z3321,(R Z7649 u88 88),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3395,(R Z7678 u88 88),(R u65 Z24 65)⟩,⟨(R Z905 u22 22),(R Z4452 u112 112),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1807,Z5268,Z1807,Z1807⟩,⟨(R u49 Z2505 49),Z6310,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u76 Z181 76),Z3639,(R Z7807 u64 64),(R u76 Z181 76)⟩,⟨(R u87 Z1071 87),(R Z4752 u78 78),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1964,(R Z5411 u112 112),Z1964,Z1964⟩,⟨(R Z2678 u124 124),Z6608,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u87 Z343 87),Z3866,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1335,Z4869,Z1335,Z1335⟩,⟨(R u56 Z2066 56),(R Z5638 u112 112),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u49 Z2902 49),(R (R Z6937 u30 30) u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4172 u78 78) u112 112),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u27 Z1578 27),(R Z5150 u78 78),(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u60 (R u43 Z2250 43) 60),Z5827,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨(R Z3179 u64 64),Z7442,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3467,Z7723,(R u1 Z42 1)⟩,⟨(R Z959 u23 23),Z4550,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1858,Z5292,Z1858,Z1858⟩,⟨(R u113 Z2521 113),Z6372,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3686,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1146 u94 94),Z4774,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1986,(R (R Z5459 u22 22) u112 112),Z1986,Z1986⟩,⟨(R u113 Z2719 113),Z6690,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z375 u16 16),Z3886,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u27 Z1365 27),(R (R Z5058 u22 22) u78 78),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5723,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u60 Z2960 60),Z7022,(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨(R u76 Z611 76),Z4214,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R Z1621 u91 91),(R Z5172 u78 78),(R Z1621 u91 91),(R Z1621 u91 91)⟩,⟨(R u109 Z2315 109),Z5964,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3210 u94 94),(R Z7507 u88 88),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3524,Z7755,(R u1 Z89 1)⟩,⟨Z1001,Z4582,Z1001,Z1001⟩,⟨Z1879,Z5341,Z1879,Z1879⟩,⟨(R u113 Z2555 113),(R Z6470 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z270 u22 22),Z3756,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R (R u87 Z1199 87) u88 88),Z4798,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2018,(R Z5488 u22 22),Z2018,Z2018⟩,⟨(R Z2781 u120 120),Z6783,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u1 Z414 1),Z4011,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1424,(R Z5081 u78 78),Z1424,Z1424⟩,⟨Z2200,Z5755,Z2200,Z2200⟩,⟨(R Z2998 u124 124),(R (R (R Z7144 u30 30) u64 64) u94 94),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R Z693 u16 16),Z4280,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5201,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u45 Z2332 45),(R Z6028 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3260,(R Z7622 u64 64),Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z157,Z3589,(R (R (R Z7781 u30 30) u64 64) u94 94),Z157⟩,⟨Z1029,Z4652,Z1029,Z1029⟩,⟨Z1913,Z5376,Z1913,Z1913⟩,⟨(R u113 Z2614 113),(R (R Z6574 u30 30) u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z300,Z3817,Z300,Z300⟩,⟨(R Z1302 u91 91),Z4837,(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨Z2049,Z5606,Z2049,Z2049⟩,⟨(R u87 Z2833 87),Z6843,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u76 Z489 76),(R Z4126 u78 78),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R Z1490 u30 30),(R Z5117 u78 78),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u107 Z2230 107),(R Z5781 u112 112),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u45 Z3119 45),Z7283,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z776,(R Z4348 u22 22),Z776,Z776⟩,⟨Z1772,Z5237,Z1772,Z1772⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6148,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3328,(R (R (R Z7653 u30 30) u88 88) u94 94),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3417,(R (R Z7687 u64 64) u88 88),(R u65 Z29 65)⟩,⟨Z920,Z4516,Z920,Z920⟩,⟨(R u107 Z1827 107),(R Z5272 u112 112),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2509 113),Z6318,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u76 Z185 76),Z3653,(R Z7822 u64 64),(R u76 Z185 76)⟩,⟨Z1078,(R Z4758 u78 78),Z1078,Z1078⟩,⟨Z1969,(R Z5434 u22 22),Z1969,Z1969⟩,⟨(R u49 Z2682 49),(R Z6628 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z348,Z3874,Z348,Z348⟩,⟨Z1343,Z4876,Z1343,Z1343⟩,⟨Z2076,(R Z5646 u112 112),Z2076,Z2076⟩,⟨(R u113 Z2928 113),(R Z6976 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z4188 u78 78),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u27 Z1585 27),(R Z5156 u78 78),(R u27 Z1585 27),(R u27 Z1585 27)⟩,⟨(R u45 Z2299 45),(R Z5838 u112 112),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z3184 u30 30) u64 64),(R (R Z7455 u30 30) u94 94),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3493,(R (R Z7733 u30 30) u94 94),(R u65 Z62 65)⟩,⟨(R Z986 u91 91),Z4554,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1863,Z5301,Z1863,Z1863⟩,⟨(R u49 Z2527 49),Z6388,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3710,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1187 87),(R Z4779 u112 112),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1990,(R Z5465 u22 22),Z1990,Z1990⟩,⟨Z2731,(R Z6708 u64 64),Z2731,Z2731⟩⟩,⟨⟨(R Z379 u16 16),(R Z3979 u78 78),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u27 Z1372 27),(R Z5064 u78 78),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5730,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2965,(R Z7033 u64 64),Z2965,Z2965⟩⟩,⟨⟨(R u45 Z628 45),Z4224,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R (R Z1647 u30 30) u64 64),(R (R Z5178 u78 78) u112 112),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u109 Z2320 109),(R Z5984 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R Z3236 u59 59) u64 64),(R (R Z7522 u30 30) u94 94),(R (R Z3236 u59 59) u64 64),(R (R Z3236 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3547,(R Z7762 u64 64),(R u1 Z104 1)⟩,⟨Z1005,Z4592,Z1005,Z1005⟩,⟨Z1883,(R Z5347 u112 112),Z1883,Z1883⟩,⟨Z2575,(R (R Z6490 u64 64) u88 88),Z2575,Z2575⟩⟩,⟨⟨Z276,Z3761,Z276,Z276⟩,⟨(R u56 Z1221 56),(R Z4804 u22 22),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2025,(R (R Z5494 u22 22) u112 112),Z2025,Z2025⟩,⟨Z2785,(R Z6794 u88 88),Z2785,Z2785⟩⟩,⟨⟨(R u65 Z440 65),Z4024,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1450,(R Z5087 u78 78),Z1450,Z1450⟩,⟨Z2204,Z5761,Z2204,Z2204⟩,⟨(R u60 Z3067 60),(R Z7233 u88 88),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z724,(R Z4295 u112 112),Z724,Z724⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5207,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u45 Z2336 45),(R (R Z6066 u30 30) u94 94),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3294,(R Z7639 u88 88),Z3294,Z3294⟩⟩⟩,⟨⟨⟨Z164,Z3596,(R (R Z7785 u30 30) u94 94),Z164⟩,⟨(R Z1036 u88 88),(R Z4674 u112 112),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u109 Z1930 109),Z5382,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2628,(R (R Z6582 u30 30) u94 94),Z2628,Z2628⟩⟩,⟨⟨Z315,Z3829,Z315,Z315⟩,⟨Z1307,Z4853,Z1307,Z1307⟩,⟨Z2053,Z5610,Z2053,Z2053⟩,⟨(R u56 Z2844 56),(R (R Z6852 u30 30) u94 94),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u76 Z501 76),(R Z4138 u78 78),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1506,(R Z5125 u78 78),Z1506,Z1506⟩,⟨(R u107 Z2235 107),(R Z5791 u112 112),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3127,(R Z7399 u88 88),Z3127,Z3127⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R Z4364 u22 22),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨Z1778,Z5241,Z1778,Z1778⟩,⟨(R Z2456 u64 64),Z6174,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3353,(R (R (R Z7657 u30 30) u88 88) u94 94),Z3353,Z3353⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3375,(R Z7663 u88 88),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4428,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1784,Z5259,Z1784,Z1784⟩,⟨(R u49 Z2490 49),Z6202,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z173,Z3617,(R (R (R Z7790 u30 30) u64 64) u94 94),Z173⟩,⟨(R Z1041 u88 88),(R Z4705 u112 112),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1949,(R Z5398 u112 112),Z1949,Z1949⟩,⟨(R u56 Z2647 56),(R (R Z6592 u30 30) u94 94),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u87 Z332 87),Z3858,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1316,Z4860,Z1316,Z1316⟩,⟨Z2058,Z5618,Z2058,Z2058⟩,⟨(R u56 Z2853 56),(R Z6877 u64 64),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u43 Z530 43),(R Z4152 u78 78),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R Z1516 u94 94),(R Z5141 u78 78),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u107 Z2241 107),Z5806,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u109 Z3143 109),(R Z7410 u64 64),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨Z35,Z3456,(R (R Z7701 u30 30) u94 94),Z35⟩,⟨Z926,(R Z4533 u112 112),Z926,Z926⟩,⟨Z1840,(R Z5280 u112 112),Z1840,Z1840⟩,⟨(R u113 Z2514 113),Z6338,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3671,(R Z7841 u64 64),(R u1 Z195 1)⟩,⟨Z1128,(R (R Z4763 u78 78) u112 112),Z1128,Z1128⟩,⟨Z1976,(R Z5441 u22 22),Z1976,Z1976⟩,⟨(R u49 Z2699 49),(R Z6669 u64 64),(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨Z359,Z3879,Z359,Z359⟩,⟨(R Z1355 u94 94),(R Z4889 u112 112),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R Z2097 u112 112),Z5711,(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨Z2946,(R (R Z7003 u30 30) u94 94),Z2946,Z2946⟩⟩,⟨⟨(R u80 (R u76 Z604 76) 80),(R Z4194 u22 22),(R u80 (R u76 Z604 76) 80),(R u80 (R u76 Z604 76) 80)⟩,⟨(R u87 Z1606 87),(R Z5163 u78 78),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 Z2308 45),(R Z5856 u112 112),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3196,Z7474,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3501,(R (R Z7739 u30 30) u94 94),(R u65 Z67 65)⟩,⟨Z993,Z4565,Z993,Z993⟩,⟨Z1870,(R Z5316 u22 22),Z1870,Z1870⟩,⟨(R u49 Z2532 49),Z6432,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z247,Z3719,Z247,Z247⟩,⟨(R u87 Z1192 87),Z4788,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z1995,(R Z5472 u22 22),Z1995,Z1995⟩,⟨Z2768,(R Z6730 u64 64),Z2768,Z2768⟩⟩,⟨⟨Z386,Z3988,Z386,Z386⟩,⟨(R (R u27 Z1386 27) u59 59),(R Z5071 u78 78),(R (R u27 Z1386 27) u59 59),(R (R u27 Z1386 27) u59 59)⟩,⟨Z2177,(R Z5738 u112 112),Z2177,Z2177⟩,⟨Z2990,(R (R Z7117 u64 64) u88 88),Z2990,Z2990⟩⟩,⟨⟨(R u109 Z659 109),(R Z4236 u112 112),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u80 Z1657 80),(R Z5192 u78 78),(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R u109 Z2325 109),Z6000,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3242,(R (R (R Z7538 u30 30) u64 64) u94 94),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3559,(R (R Z7773 u30 30) u94 94),(R u65 Z125 65)⟩,⟨Z1015,Z4620,Z1015,Z1015⟩,⟨Z1888,Z5367,Z1888,Z1888⟩,⟨(R u49 Z2591 49),(R (R Z6536 u30 30) u94 94),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z292,Z3769,Z292,Z292⟩,⟨(R u27 Z1267 27),(R Z4812 u22 22),(R u27 Z1267 27),(R u27 Z1267 27)⟩,⟨Z2038,(R Z5508 u22 22),Z2038,Z2038⟩,⟨(R u56 Z2792 56),(R (R (R Z6820 u30 30) u88 88) u94 94),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z465,(R Z4032 u112 112),Z465,Z465⟩,⟨Z1466,(R (R Z5094 u22 22) u78 78),Z1466,Z1466⟩,⟨(R u43 Z2216 43),Z5768,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7257 u30 30) u94 94),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z750,(R Z4328 u22 22),Z750,Z750⟩,⟨Z1754,(R Z5214 u22 22),Z1754,Z1754⟩,⟨(R u109 Z2361 109),Z6092,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R (R (R Z3316 u112 112) u120 120) u124 124),(R Z7646 u88 88),(R (R (R Z3316 u112 112) u120 120) u124 124),(R (R (R Z3316 u112 112) u120 120) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3385,(R (R Z7672 u64 64) u88 88),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4432,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u43 Z1801 43),(R Z5263 u112 112),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2495 49),Z6296,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z177,Z3632,(R (R (R Z7795 u30 30) u64 64) u94 94),Z177⟩,⟨(R (R Z1065 u22 22) u23 23),Z4730,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1957,Z5406,Z1957,Z1957⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R (R Z6598 u30 30) u64 64) u94 94),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u87 Z340 87),Z3862,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1323,Z4866,Z1323,Z1323⟩,⟨(R u56 Z2063 56),Z5632,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R (R u56 Z2864 56) u64 64),Z6893,(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R u107 (R u76 Z545 76) 107),(R Z4166 u78 78),(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨(R u27 Z1573 27),(R Z5147 u78 78),(R u27 Z1573 27),(R u27 Z1573 27)⟩,⟨(R u60 (R u43 Z2245 43) 60),(R Z5818 u112 112),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨(R u109 Z3151 109),(R (R Z7433 u64 64) u88 88),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3463,(R Z7711 u64 64),(R u1 Z39 1)⟩,⟨Z933,Z4546,Z933,Z933⟩,⟨Z1852,(R Z5287 u112 112),Z1852,Z1852⟩,⟨(R u113 Z2518 113),Z6364,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3680,(R Z7848 u64 64),(R u1 Z211 1)⟩,⟨(R (R Z1143 u88 88) u94 94),(R Z4769 u22 22),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z1982,(R Z5456 u22 22),Z1982,Z1982⟩,⟨(R u113 Z2713 113),Z6684,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z366,Z3883,Z366,Z366⟩,⟨(R Z1359 u94 94),(R Z4897 u112 112),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2102,Z5718,Z2102,Z2102⟩,⟨Z2952,(R Z7015 u64 64),Z2952,Z2952⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z4204,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u87 Z1613 87),(R (R Z5167 u78 78) u112 112),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u45 Z2312 45),Z5899,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3207 u94 94),(R Z7488 u64 64),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3519,Z7748,(R u65 Z71 65)⟩,⟨Z998,(R Z4570 u112 112),Z998,Z998⟩,⟨Z1876,(R (R Z5322 u22 22) u112 112),Z1876,Z1876⟩,⟨(R u113 Z2552 113),(R (R (R Z6460 u30 30) u88 88) u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z262,Z3737,Z262,Z262⟩,⟨(R (R u87 Z1196 87) u88 88),Z4793,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2009,(R Z5482 u22 22),Z2009,Z2009⟩,⟨Z2778,(R Z6747 u64 64),Z2778,Z2778⟩⟩,⟨⟨(R u80 Z394 80),Z4007,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R u27 Z1418 27),(R Z5077 u78 78),(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨Z2197,(R Z5746 u112 112),Z2197,Z2197⟩,⟨(R Z2994 u124 124),(R (R Z7140 u30 30) u94 94),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z665 u78 78),Z4272,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R (R Z1673 u88 88) u94 94),Z5198,(R (R Z1673 u88 88) u94 94),(R (R Z1673 u88 88) u94 94)⟩,⟨Z2329,Z6016,Z2329,Z2329⟩,⟨Z3252,(R (R Z7600 u30 30) u94 94),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3574,(R (R Z7777 u30 30) u94 94),(R u65 Z130 65)⟩,⟨Z1023,(R Z4632 u112 112),Z1023,Z1023⟩,⟨(R u45 Z1898 45),Z5373,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2605 113),Z6554,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3810,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1290,Z4832,Z1290,Z1290⟩,⟨Z2046,Z5601,Z2046,Z2046⟩,⟨(R u87 Z2828 87),(R (R Z6830 u30 30) u94 94),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R Z480 u12 12),Z4048,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1483,(R (R Z5100 u22 22) u78 78),Z1483,Z1483⟩,⟨(R u107 Z2227 107),(R Z5774 u112 112),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u45 Z3113 45),(R (R (R Z7264 u30 30) u64 64) u94 94),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u80 Z755 80),(R Z4332 u22 22),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1769,(R Z5220 u22 22),Z1769,Z1769⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z6134 u30 30) u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3322,(R Z7650 u88 88),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3399,(R (R Z7681 u64 64) u88 88),(R u65 Z25 65)⟩,⟨(R Z906 u22 22),Z4466,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u107 Z1815 107),Z5269,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2506 113),Z6312,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u76 Z182 76),Z3641,(R Z7811 u64 64),(R u76 Z182 76)⟩,⟨(R u87 Z1072 87),(R (R Z4753 u22 22) u78 78),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1965,Z5417,Z1965,Z1965⟩,⟨(R (R Z2679 u120 120) u124 124),Z6612,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z344,Z3868,Z344,Z344⟩,⟨Z1337,Z4870,Z1337,Z1337⟩,⟨Z2067,Z5641,Z2067,Z2067⟩,⟨(R Z2916 u59 59),Z6940,(R Z2916 u59 59),(R Z2916 u59 59)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z4182 u78 78),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u27 Z1579 27),(R Z5151 u78 78),(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u107 Z2270 107),(R Z5830 u112 112),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z7444 u30 30) u94 94),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3488,Z7724,(R u1 Z43 1)⟩,⟨(R u87 Z968 87),Z4551,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1859,(R Z5293 u112 112),Z1859,Z1859⟩,⟨Z2522,Z6380,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z226 65),Z3688,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1147 u88 88) u94 94),Z4775,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z1987,(R Z5462 u22 22),Z1987,Z1987⟩,⟨(R u113 Z2720 113),Z6694,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z376,Z3934,Z376,Z376⟩,⟨(R u27 Z1366 27),(R Z5060 u78 78),(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5725,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u60 Z2961 60),Z7023,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u76 Z615 76),Z4216,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1625,(R (R Z5173 u78 78) u112 112),Z1625,Z1625⟩,⟨(R u109 Z2316 109),Z5972,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3211,(R (R Z7511 u64 64) u88 88),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3525,(R Z7758 u64 64),(R u1 Z91 1)⟩,⟨Z1002,Z4584,Z1002,Z1002⟩,⟨Z1880,Z5342,Z1880,Z1880⟩,⟨(R u113 Z2556 113),(R Z6474 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z271 u22 22),Z3758,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1218,(R Z4800 u22 22),Z1218,Z1218⟩,⟨Z2020,(R (R Z5489 u22 22) u112 112),Z2020,Z2020⟩,⟨(R Z2782 u120 120),(R (R Z6784 u30 30) u94 94),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z429,Z4012,Z429,Z429⟩,⟨(R u60 Z1426 60),(R Z5082 u78 78),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2201,(R Z5756 u112 112),Z2201,Z2201⟩,⟨(R u107 Z3037 107),(R Z7162 u64 64),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4284,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5202,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u45 Z2333 45),Z6032,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3261,(R Z7632 u64 64),Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z160,Z3591,(R (R Z7782 u30 30) u94 94),Z160⟩,⟨Z1030,(R Z4656 u112 112),Z1030,Z1030⟩,⟨(R u109 Z1918 109),(R Z5377 u112 112),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2616 113),(R (R Z6576 u30 30) u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z302,Z3823,Z302,Z302⟩,⟨(R Z1304 u91 91),Z4849,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2050,Z5607,Z2050,Z2050⟩,⟨(R Z2834 u120 120),(R (R Z6849 u30 30) u94 94),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z495,(R Z4128 u78 78),Z495,Z495⟩,⟨(R Z1491 u30 30),(R Z5120 u78 78),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u107 Z2232 107),(R Z5782 u112 112),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u45 Z3121 45),Z7284,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R (R Z4350 u22 22) u112 112),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨Z1773,Z5238,Z1773,Z1773⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6152,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3337,(R (R (R Z7654 u30 30) u88 88) u94 94),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3451,(R (R Z7688 u30 30) u94 94),(R u65 Z30 65)⟩,⟨Z921,Z4520,Z921,Z921⟩,⟨(R u107 Z1828 107),Z5275,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2510 113),Z6320,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z186,Z3654,Z7833,Z186⟩,⟨(R u87 Z1082 87),(R Z4759 u78 78),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1970,(R Z5435 u22 22),Z1970,Z1970⟩,⟨(R u49 Z2686 49),Z6654,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z353,Z3875,Z353,Z353⟩,⟨Z1347,(R Z4878 u112 112),Z1347,Z1347⟩,⟨Z2079,Z5652,Z2079,Z2079⟩,⟨(R u113 Z2930 113),(R (R Z6981 u64 64) u88 88),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z4189,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨Z1588,(R Z5157 u78 78),Z1588,Z1588⟩,⟨(R u45 Z2300 45),Z5841,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3185,(R (R Z7456 u30 30) u94 94),Z3185,Z3185⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3495,(R (R Z7734 u30 30) u94 94),(R u65 Z63 65)⟩,⟨Z989,Z4556,Z989,Z989⟩,⟨Z1864,Z5302,Z1864,Z1864⟩,⟨(R u49 Z2528 49),(R Z6400 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3712,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u87 Z1188 87),Z4782,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1991,(R Z5466 u22 22),Z1991,Z1991⟩,⟨Z2734,Z6713,Z2734,Z2734⟩⟩,⟨⟨Z380,(R Z3980 u78 78),Z380,Z380⟩,⟨(R u27 Z1377 27),(R Z5065 u78 78),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5732,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2978,(R Z7094 u64 64),Z2978,Z2978⟩⟩,⟨⟨(R u45 Z631 45),Z4228,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z5181 u78 78),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2321 109),Z5986,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3237 u59 59),Z7525,(R Z3237 u59 59),(R Z3237 u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3550,Z7763,(R u65 Z115 65)⟩,⟨Z1006,Z4596,Z1006,Z1006⟩,⟨Z1884,Z5350,Z1884,Z1884⟩,⟨(R u49 Z2576 49),(R (R Z6492 u64 64) u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z277,Z3762,Z277,Z277⟩,⟨(R (R Z1222 u22 22) u23 23),(R Z4806 u22 22),(R (R Z1222 u22 22) u23 23),(R (R Z1222 u22 22) u23 23)⟩,⟨Z2026,(R Z5497 u22 22),Z2026,Z2026⟩,⟨(R Z2786 u120 120),(R (R Z6797 u30 30) u94 94),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u65 Z446 65),Z4026,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u76 Z1451 76),(R (R Z5089 u22 22) u78 78),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨Z2205,Z5762,Z2205,Z2205⟩,⟨(R (R u60 (R Z3073 u59 59) 60) u64 64),(R Z7234 u88 88),(R (R u60 (R Z3073 u59 59) 60) u64 64),(R (R u60 (R Z3073 u59 59) 60) u64 64)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4296 u112 112),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1731,(R Z5209 u22 22),Z1731,Z1731⟩,⟨(R u45 Z2337 45),(R (R Z6068 u30 30) u94 94),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R (R Z3311 u112 112) u120 120) u124 124),(R Z7640 u88 88),(R (R (R Z3311 u112 112) u120 120) u124 124),(R (R (R Z3311 u112 112) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3613,(R (R (R Z7786 u30 30) u64 64) u94 94),(R Z165 u12 12)⟩,⟨(R Z1037 u88 88),(R Z4676 u112 112),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u109 Z1931 109),Z5384,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u60 (R u56 Z2633 56) 60),(R (R Z6584 u30 30) u94 94),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨(R Z321 u23 23),Z3830,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1309,(R Z4854 u112 112),Z1309,Z1309⟩,⟨Z2054,Z5611,Z2054,Z2054⟩,⟨(R u56 Z2846 56),(R (R Z6853 u30 30) u94 94),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z505,(R Z4140 u78 78),Z505,Z505⟩,⟨Z1507,(R Z5126 u78 78),Z1507,Z1507⟩,⟨(R u107 Z2237 107),Z5796,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u109 Z3134 109),Z7401,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R (R u80 (R Z827 u78 78) 80) u112 112),(R Z4366 u22 22),(R (R u80 (R Z827 u78 78) 80) u112 112),(R (R u80 (R Z827 u78 78) 80) u112 112)⟩,⟨Z1779,(R Z5242 u112 112),Z1779,Z1779⟩,⟨(R Z2457 u16 16),Z6178,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3357,(R (R (R (R Z7659 u30 30) u64 64) u88 88) u94 94),Z3357,Z3357⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39312 ok39312)
