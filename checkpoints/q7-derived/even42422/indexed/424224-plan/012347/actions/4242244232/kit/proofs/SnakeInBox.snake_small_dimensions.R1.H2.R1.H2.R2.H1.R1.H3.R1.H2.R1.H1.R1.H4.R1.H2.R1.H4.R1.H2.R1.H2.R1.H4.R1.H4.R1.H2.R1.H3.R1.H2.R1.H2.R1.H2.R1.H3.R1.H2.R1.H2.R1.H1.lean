import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s32969 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 213303) (lf 6626088460504078) (lf 3589)) (node (lf 22051) (lf 15416286009360) (lf 22051) (lf 22051)) (node (lf 8202770973) (lf 15416292300840) (lf 8202770973) (lf 8202770973)) (node (lf 15491736379552) (lf 28371402820) (lf 15491736379552) (lf 15491736379552))) (node (node (lf 20573393543) (lf 209257) (lf 22322110502) (lf 20573393543)) (node (lf 61166245) (lf 7259545943953432) (lf 61166245) (lf 61166245)) (node (lf 5912387943877872708) (lf 17482172635180) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 119401) (lf 32807643184) (lf 119401) (lf 119401))) (node (node (lf 6581132813) (lf 24470383644) (lf 8175715625236516) (lf 6581132813)) (node (lf 6589009423) (lf 14589757504540) (lf 6589009423) (lf 6589009423)) (node (lf 8389164117101710) (lf 15420592003130) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 125557) (lf 6624850704607240) (lf 125557) (lf 125557))) (node (node (lf 78361) (lf 30117299784) (lf 8597929972496434) (lf 78361)) (node (lf 10844766129644580) (lf 30120388636) (lf 10844766129644580) (lf 10844766129644580)) (node (lf 126687) (lf 58482700) (lf 126687) (lf 126687)) (node (lf 204045) (lf 22053668876) (lf 204045) (lf 204045)))) (node (node (node (lf 75403) (lf 198981) (lf 16786641681422) (lf 75403)) (node (lf 30781297317) (lf 15417628191760) (lf 30781297317) (lf 30781297317)) (node (lf 8470158879) (lf 7049403930012712) (lf 8470158879) (lf 8470158879)) (node (lf 117443) (lf 14526159292452) (lf 117443) (lf 117443))) (node (node (lf 7048439728771718) (lf 214393) (lf 27959271472) (lf 7048439728771718)) (node (lf 31587130027) (lf 7471064494922776) (lf 31587130027) (lf 31587130027)) (node (lf 8177644761352328) (lf 15418172929070) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 65920747) (lf 15971287879740) (lf 65920747) (lf 65920747))) (node (node (lf 21512920200) (lf 13770109259806) (lf 8597241167111206) (lf 21512920200)) (node (lf 23533014671) (lf 12530044393500) (lf 23533014671) (lf 23533014671)) (node (lf 28105347729) (lf 34150125640) (lf 28105347729) (lf 28105347729)) (node (lf 66973415) (lf 6907425195051016) (lf 66973415) (lf 66973415))) (node (node (lf 29167530633) (lf 5921439209238544) (lf 8317830725410876) (lf 29167530633)) (node (lf 32932981413) (lf 7470927861274654) (lf 32932981413) (lf 32932981413)) (node (lf 59093705) (lf 14525079779342) (lf 59093705) (lf 59093705)) (node (lf 218393) (lf 22027978764) (lf 218393) (lf 218393)))) (node (node (node (lf 39129733) (lf 210255) (lf 8314939138657300) (lf 39129733)) (node (lf 5299825684777029154) (lf 34150096912) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 30789702341) (lf 15420855721000) (lf 30789702341) (lf 30789702341)) (node (lf 27576869) (lf 29974101030) (lf 27576869) (lf 27576869))) (node (node (lf 10346576397) (lf 26210220048) (lf 31180509246) (lf 10346576397)) (node (lf 8199099941) (lf 15417630288920) (lf 8199099941) (lf 8199099941)) (node (lf 5984586550283113540) (lf 7260786652640308) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 25166254492718) (lf 14527778299972) (lf 25166254492718) (lf 25166254492718))) (node (node (lf 11416121877) (lf 30115975208) (lf 16240641859626) (lf 11416121877)) (node (lf 20897309677584) (lf 12531118139420) (lf 20897309677584) (lf 20897309677584)) (node (lf 6128983214411523140) (lf 29972566024) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 60013) (lf 15961199501320) (lf 60013) (lf 60013))) (node (node (lf 9996488740972556) (lf 12526286288912) (lf 9996488740972556) (lf 9996488740972556)) (node (lf 93877) (lf 6556821374921758) (lf 93877) (lf 93877)) (node (lf 113307) (lf 15346762271764) (lf 113307) (lf 113307)) (node (lf 202021) (lf 16790399767564) (lf 202021) (lf 202021)))) (node (node (node (lf 39657095) (lf 218455) (lf 16237689076756) (lf 39657095)) (node (lf 5513169417) (lf 6132958833949720) (lf 5513169417) (lf 5513169417)) (node (lf 54366919) (lf 17478951397420) (lf 54366919) (lf 54366919)) (node (lf 60132005) (lf 29975149610) (lf 60132005) (lf 60132005))) (node (node (lf 23529857679) (lf 11222520970264) (lf 11704339026980) (lf 23529857679)) (node (lf 5408123594653062156) (lf 17482167392280) (lf 5408123594653062156) (lf 5408123594653062156)) (node (lf 106063) (lf 17483248478260) (lf 106063) (lf 106063)) (node (lf 62771921) (lf 16799551514734) (lf 62771921) (lf 62771921))) (node (node (lf 7471476828873860) (lf 30111991348) (lf 16791473513520) (lf 7471476828873860)) (node (lf 6556824359486610) (lf 14043757704220) (lf 6556824359486610) (lf 6556824359486610)) (node (lf 45591) (lf 14526151952392) (lf 45591) (lf 45591)) (node (lf 203659) (lf 8177086256685064) (lf 203659) (lf 203659))) (node (node (lf 15277240431766) (lf 6063276210278416) (lf 15277240431766) (lf 15277240431766)) (node (lf 5660817894048293930) (lf 7473126884546590) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 24418845) (lf 16787447004692) (lf 24418845) (lf 24418845)) (node (lf 216367) (lf 16792815695884) (lf 216367) (lf 216367))))) (node (node (node (node (lf 9739) (lf 212283) (lf 19075194894) (lf 9739)) (node (lf 87715) (lf 7471063421180944) (lf 87715) (lf 87715)) (node (lf 16017965) (lf 7189591663598632) (lf 16017965) (lf 16017965)) (node (lf 58981) (lf 31733923948) (lf 58981) (lf 58981))) (node (node (lf 20573393541) (lf 207213) (lf 16789874468902) (lf 20573393541)) (node (lf 87595) (lf 6133920906631192) (lf 87595) (lf 87595)) (node (lf 31325523653) (lf 15421662079020) (lf 31325523653) (lf 31325523653)) (node (lf 61197993) (lf 14526162962482) (lf 61197993) (lf 61197993))) (node (node (lf 10884489743) (lf 26894700572) (lf 16789594471460) (lf 10884489743)) (node (lf 14911036943) (lf 11979749609500) (lf 14911036943) (lf 14911036943)) (node (lf 10892382737) (lf 17482444741690) (lf 10892382737) (lf 10892382737)) (node (lf 30714421) (lf 8595175556261896) (lf 30714421) (lf 30714421))) (node (node (lf 9857674860046344) (lf 30118348364) (lf 8319478650687538) (lf 9857674860046344)) (node (lf 47539877) (lf 6344753068134430) (lf 47539877) (lf 47539877)) (node (lf 126615) (lf 31197024268) (lf 126615) (lf 126615)) (node (lf 211217) (lf 25274906636) (lf 211217) (lf 211217)))) (node (node (node (lf 99987) (lf 206149) (lf 21513658388) (lf 99987)) (node (lf 30783396517) (lf 15418165064720) (lf 30783396517) (lf 30783396517)) (node (lf 35395) (lf 15417634483240) (lf 35395) (lf 35395)) (node (lf 118467) (lf 16246159497252) (lf 118467) (lf 118467))) (node (node (lf 11278859) (lf 221561) (lf 32791128112) (lf 11278859)) (node (lf 31590276779) (lf 6556683130660888) (lf 31590276779) (lf 31590276779)) (node (lf 5948486421909898250) (lf 15420588857390) (lf 5948486421909898250) (lf 5948486421909898250)) (node (lf 61707947) (lf 16383604743228) (lf 61707947) (lf 61707947))) (node (node (lf 27959304840) (lf 30107581470) (lf 8175715893671974) (lf 27959304840)) (node (lf 23532752014) (lf 14179318126620) (lf 23532752014) (lf 23532752014)) (node (lf 59089609) (lf 15421670467660) (lf 59089609) (lf 59089609)) (node (lf 60009) (lf 11425699351560) (lf 60009) (lf 60009))) (node (node (lf 79387) (lf 6554757911556112) (lf 8600954971672636) (lf 79387)) (node (lf 93751) (lf 7189590321421342) (lf 93751) (lf 93751)) (node (lf 48733) (lf 15971275821070) (lf 48733) (lf 48733)) (node (lf 215325) (lf 16377276024844) (lf 215325) (lf 215325)))) (node (node (node (lf 51718789) (lf 218447) (lf 12939141603348) (lf 51718789)) (node (lf 24607806119) (lf 11977602119704) (lf 24607806119) (lf 24607806119)) (node (lf 28642216581) (lf 34150109224) (lf 28642216581) (lf 28642216581)) (node (lf 30722629) (lf 15972892725286) (lf 30722629) (lf 30722629))) (node (node (lf 4830535840238408708) (lf 13424763366416) (lf 16793901000772) (lf 4830535840238408708)) (node (lf 14645746219) (lf 7260782894543896) (lf 14645746219) (lf 14645746219)) (node (lf 5984586550283110412) (lf 7191379980619828) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 66969319) (lf 16383606840388) (lf 66969319) (lf 66969319))) (node (node (lf 11422415381) (lf 30109943340) (lf 12942094923818) (lf 11422415381)) (node (lf 7933291059) (lf 14180391872540) (lf 7933291059) (lf 7933291059)) (node (lf 29719112389) (lf 15346759126024) (lf 29719112389) (lf 29719112389)) (node (lf 13378460767533116) (lf 8315762161771528) (lf 13378460767533116) (lf 13378460767533116))) (node (node (lf 5119330265992800268) (lf 14175560022032) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 93849) (lf 15417631861790) (lf 93849) (lf 93849)) (node (lf 108235) (lf 14523739169812) (lf 108235) (lf 108235)) (node (lf 197927) (lf 26324525068) (lf 197927) (lf 197927)))) (node (node (node (lf 52252295) (lf 215387) (lf 8599300335509524) (lf 52252295)) (node (lf 14103629321) (lf 7047752515075096) (lf 14103629321) (lf 14103629321)) (node (lf 54365831) (lf 15417635531820) (lf 54365831) (lf 54365831)) (node (lf 27577895) (lf 15972893773866) (lf 27577895) (lf 27577895))) (node (node (lf 27824823947) (lf 13770107686936) (lf 22027984932) (lf 27824823947)) (node (lf 31859235493) (lf 15421656836120) (lf 31859235493) (lf 31859235493)) (node (lf 6020685853485732878) (lf 15420054081590) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 32005804240) (lf 11425696716808) (lf 32005804240) (lf 32005804240))) (node (node (lf 8139287) (lf 30112564790) (lf 15968178829360) (lf 8139287)) (node (lf 8527424342803602) (lf 34140091420) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 36375) (lf 15972884860936) (lf 36375) (lf 36375)) (node (lf 208131) (lf 8601222870259720) (lf 208131) (lf 208131))) (node (node (lf 21650813585) (lf 7189176125509648) (lf 21650813585) (lf 21650813585)) (node (lf 25416259227) (lf 17482437401630) (lf 25416259227) (lf 25416259227)) (node (lf 58043085) (lf 28363538470) (lf 58043085) (lf 58043085)) (node (lf 207153) (lf 16799258171404) (lf 207153) (lf 207153))))) (node (node (node (node (lf 71301) (lf 198973) (lf 6909075267811342) (lf 71301)) (node (lf 13569905189) (lf 7049263269832720) (lf 13569905189) (lf 13569905189)) (node (lf 49641141) (lf 6556685278144552) (lf 49641141) (lf 49641141)) (node (lf 52803) (lf 14522669618212) (lf 52803) (lf 52803))) (node (node (lf 22722978441) (lf 203119) (lf 13491876431914) (lf 22722978441)) (node (lf 14376787499) (lf 7189452077160472) (lf 14376787499) (lf 14376787499)) (node (lf 28104297097) (lf 7190004785768494) (lf 28104297097) (lf 28104297097)) (node (lf 16042568028328) (lf 16383602121778) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 10884489737) (lf 28505319452) (lf 6626366559638566) (lf 10884489737)) (node (lf 8468059663) (lf 13766462820380) (lf 8468059663) (lf 8468059663)) (node (lf 54894285) (lf 7473132521691208) (lf 54894285) (lf 54894285)) (node (lf 32946890932) (lf 21510519816) (lf 32946890932) (lf 32946890932))) (node (node (lf 21649239689) (lf 34145404494) (lf 16243057785916) (lf 21649239689)) (node (lf 32930883237) (lf 15415752806430) (lf 32930883237) (lf 32930883237)) (node (lf 45653) (lf 14521858541582) (lf 45653) (lf 45653)) (node (lf 198933) (lf 31180509196) (lf 198933) (lf 198933)))) (node (node (node (lf 9703941) (lf 213321) (lf 16789066016788) (lf 9703941)) (node (lf 8034429471640226) (lf 17481628422160) (lf 8034429471640226) (lf 8034429471640226)) (node (lf 104131) (lf 17479755658280) (lf 104131) (lf 104131)) (node (lf 124611) (lf 14522670142502) (lf 124611) (lf 124611))) (node (node (lf 44906123) (lf 212349) (lf 16791485081650) (lf 44906123)) (node (lf 8245123388097674) (lf 7471476811786264) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 8247326714725514) (lf 17483246905390) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 12814616116631596) (lf 31193878590) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 40708755) (lf 13424501221416) (lf 15965226040358) (lf 40708755)) (node (lf 31989779598) (lf 12392873352220) (lf 31989779598) (lf 31989779598)) (node (lf 7895689420968080) (lf 17483255294030) (lf 7895689420968080) (lf 7895689420968080)) (node (lf 63035) (lf 8174200038640648) (lf 63035) (lf 63035))) (node (node (lf 41760403) (lf 7469551592681488) (lf 16799258171454) (lf 41760403)) (node (lf 10915272581735446) (lf 6415946446563358) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 42523) (lf 16385203297294) (lf 42523) (lf 42523)) (node (lf 210207) (lf 22296415244) (lf 210207) (lf 210207)))) (node (node (node (lf 10228231) (lf 212309) (lf 6626913899537428) (lf 10228231)) (node (lf 31050256007) (lf 13764315330584) (lf 31050256007) (lf 31050256007)) (node (lf 8036082504795268) (lf 7259960945171500) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 64344805) (lf 16795915839526) (lf 64344805) (lf 64344805))) (node (node (lf 10611335695) (lf 14182422453264) (lf 11429457447972) (lf 10611335695)) (node (lf 14642600485) (lf 7191376222523416) (lf 14642600485) (lf 14642600485)) (node (lf 31867642573) (lf 7262023603230772) (lf 31867642573) (lf 31867642573)) (node (lf 66969263) (lf 16246171031632) (lf 66969263) (lf 66969263))) (node (node (lf 28628560531) (lf 34142510126) (lf 8316453919946794) (lf 28628560531)) (node (lf 5516420955310679586) (lf 12806265531420) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 32941386389) (lf 29966229512) (lf 32941386389) (lf 32941386389)) (node (lf 34291178718) (lf 8175711867140104) (lf 34291178718) (lf 34291178718))) (node (node (lf 10069198377858070) (lf 5921851526102032) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 86681) (lf 7260783699850270) (lf 86681) (lf 86681)) (node (lf 104091) (lf 29969382420) (lf 104091) (lf 104091)) (node (lf 208167) (lf 12943168136204) (lf 208167) (lf 208167)))) (node (node (node (lf 5509489161) (lf 197987) (lf 22053675044) (lf 5509489161)) (node (lf 14105727497) (lf 15414409051160) (lf 14105727497) (lf 14105727497)) (node (lf 9816541705) (lf 15418172404780) (lf 9816541705) (lf 9816541705)) (node (lf 61198023) (lf 29977240624) (lf 61198023) (lf 61198023))) (node (node (lf 6132957785691270) (lf 30107578392) (lf 16789594464292) (lf 6132957785691270)) (node (lf 31724755626) (lf 11840967949340) (lf 31724755626) (lf 31724755626)) (node (lf 28105873039) (lf 7473267544726582) (lf 28105873039) (lf 28105873039)) (node (lf 124531) (lf 13487288883208) (lf 124531) (lf 124531))) (node (node (lf 41759383) (lf 14182433463354) (lf 31972686896) (lf 41759383)) (node (lf 15719492147) (lf 34143768604) (lf 15719492147) (lf 15719492147)) (node (lf 114393) (lf 16795907975176) (lf 114393) (lf 114393)) (node (lf 222127) (lf 16786641656844) (lf 222127) (lf 222127))) (node (node (lf 59064991) (lf 6133919832889360) (lf 59064991) (lf 59064991)) (node (lf 17205151229098) (lf 6133923054114856) (lf 17205151229098) (lf 17205151229098)) (node (lf 115423) (lf 28366684210) (lf 115423) (lf 115423)) (node (lf 202035) (lf 12940773718030) (lf 202035) (lf 202035))))) (node (node (node (node (lf 71303) (lf 197951) (lf 8386818906552334) (lf 71303)) (node (lf 5263726380768838660) (lf 15417359755280) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 25416001708) (lf 7471478959269928) (lf 25416001708) (lf 25416001708)) (node (lf 6381115388755739682) (lf 14525085546532) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 5921439234722948) (lf 218023) (lf 23932724272) (lf 5921439234722948)) (node (lf 5372024290913567754) (lf 17477872408600) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 31327621769) (lf 17478951921710) (lf 31327621769) (lf 31327621769)) (node (lf 29152811) (lf 29979868220) (lf 29152811) (lf 29152811))) (node (node (lf 21647138441) (lf 11566791020574) (lf 15965226033190) (lf 21647138441)) (node (lf 14914706983) (lf 30108831772) (lf 14914706983) (lf 14914706983)) (node (lf 30253883025) (lf 15420864109640) (lf 30253883025) (lf 30253883025)) (node (lf 126583) (lf 16789062871048) (lf 126583) (lf 126583))) (node (node (lf 42283669) (lf 66699427) (lf 8176268602279996) (lf 42283669)) (node (lf 47532693) (lf 6556134180149278) (lf 47532693) (lf 47532693)) (node (lf 45593) (lf 14522663851022) (lf 45593) (lf 45593)) (node (lf 211225) (lf 11704333781004) (lf 211225) (lf 211225)))) (node (node (node (lf 18094597) (lf 211277) (lf 8174064210298900) (lf 18094597)) (node (lf 85543) (lf 7473262444452880) (lf 85543) (lf 85543)) (node (lf 5840188786643076100) (lf 7473128226723880) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 117349) (lf 15348377609254) (lf 117349) (lf 117349))) (node (node (lf 3896777221) (lf 221565) (lf 16243071440956) (lf 3896777221)) (node (lf 6588487205) (lf 7049401782529048) (lf 6588487205) (lf 6588487205)) (node (lf 14651005509) (lf 7260511774731316) (lf 14651005509) (lf 14651005509)) (node (lf 62245549) (lf 31999188030) (lf 62245549) (lf 62245549))) (node (node (lf 7400970914441363) (lf 13425306530856) (lf 12254897004586) (lf 7400970914441363)) (node (lf 6588486161) (lf 14179586563100) (lf 6588486161) (lf 6588486161)) (node (lf 124627) (lf 14518904167432) (lf 124627) (lf 124627)) (node (lf 65922747) (lf 7330049980126216) (lf 65922747) (lf 65922747))) (node (node (lf 49100427) (lf 11564209944592) (lf 49100427) (lf 49100427)) (node (lf 64843443) (lf 7260371382986782) (lf 64843443) (lf 64843443)) (node (lf 114397) (lf 29972572180) (lf 114397) (lf 114397)) (node (lf 218399) (lf 12942094390284) (lf 218399) (lf 218399)))) (node (node (node (lf 37556871) (lf 221525) (lf 8175713477752852) (lf 37556871)) (node (lf 8104935117636742) (lf 30104631320) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 20746823) (lf 7049267027929132) (lf 20746823) (lf 20746823)) (node (lf 62245573) (lf 14523744937002) (lf 62245573) (lf 62245573))) (node (node (lf 21378702987) (lf 30115962896) (lf 8314941286140964) (lf 21378702987)) (node (lf 8199096845) (lf 17481630519320) (lf 8199096845) (lf 8199096845)) (node (lf 16245767640260) (lf 7473267276291124) (lf 16245767640260) (lf 16245767640260)) (node (lf 34288279215) (lf 16798746208360) (lf 34288279215) (lf 34288279215))) (node (node (lf 28635900549) (lf 14592731031604) (lf 8601227433662506) (lf 28635900549)) (node (lf 25146780339) (lf 14592978742300) (lf 25146780339) (lf 25146780339)) (node (lf 8600134121530516) (lf 15349711927304) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 199555) (lf 14311925775368) (lf 199555) (lf 199555))) (node (node (lf 21650814615) (lf 6555170228419600) (lf 21650814615) (lf 21650814615)) (node (lf 8471737899) (lf 7472852006637598) (lf 8471737899) (lf 8471737899)) (node (lf 24422989) (lf 16246155302932) (lf 24422989) (lf 24422989)) (node (lf 204075) (lf 14318905096204) (lf 204075) (lf 204075)))) (node (node (node (lf 4757210232804084740) (lf 199017) (lf 14315704852516) (lf 4757210232804084740)) (node (lf 44387977) (lf 6344752262828056) (lf 44387977) (lf 44387977)) (node (lf 14114132549) (lf 15420051460140) (lf 14114132549) (lf 14114132549)) (node (lf 62770855) (lf 28371355696) (lf 62770855) (lf 62770855))) (node (node (lf 7259959083474566) (lf 22591328284) (lf 8597240898675748) (lf 7259959083474566)) (node (lf 8468586027) (lf 12803044293660) (lf 8468586027) (lf 8468586027)) (node (lf 8389164252632262) (lf 17483249002550) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 64349875) (lf 9776431897608) (lf 64349875) (lf 64349875))) (node (node (lf 41758343) (lf 34142516282) (lf 12943168665650) (lf 41758343)) (node (lf 8201194005) (lf 34144819228) (lf 8201194005) (lf 8201194005)) (node (lf 108231) (lf 58540044) (lf 108231) (lf 108231)) (node (lf 208137) (lf 19876816908) (lf 208137) (lf 208137))) (node (node (lf 59064977) (lf 7048713514014736) (lf 59064977) (lf 59064977)) (node (lf 17205014647962) (lf 7048716735240232) (lf 17205014647962) (lf 17205014647962)) (node (lf 30255981217) (lf 25274924604) (lf 30255981217) (lf 30255981217)) (node (lf 214325) (lf 11289065703438) (lf 214325) (lf 214325)))))) (node (node (node (node (node (lf 9733) (lf 214327) (lf 11426508327950) (lf 9733)) (node (lf 26147) (lf 17477870311440) (lf 26147) (lf 26147)) (node (lf 16021037) (lf 17477876602920) (lf 16021037) (lf 16021037)) (node (lf 15491735330976) (lf 27959273040) (lf 15491735330976) (lf 15491735330976))) (node (node (lf 22720877191) (lf 199021) (lf 12941583743014) (lf 22720877191)) (node (lf 31317117577) (lf 7470652178059288) (lf 31317117577) (lf 31317117577)) (node (lf 5911824443228325896) (lf 7473266202549292) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 27562537) (lf 14525089216562) (lf 27562537) (lf 27562537))) (node (node (lf 10876100109) (lf 26220194844) (lf 8316453114640420) (lf 10876100109)) (node (lf 14911036967) (lf 30106205212) (lf 14911036967) (lf 14911036967)) (node (lf 107089) (lf 17482176305210) (lf 107089) (lf 107089)) (node (lf 59989) (lf 10188752431112) (lf 59989) (lf 59989))) (node (node (lf 19244814706696) (lf 14183643782220) (lf 13492926053426) (lf 19244814706696)) (node (lf 10844766129644564) (lf 34146920476) (lf 10844766129644564) (lf 10844766129644564)) (node (lf 114327) (lf 28369254412) (lf 114327) (lf 114327)) (node (lf 206093) (lf 22858978316) (lf 206093) (lf 206093)))) (node (node (node (lf 83595) (lf 200005) (lf 8599299530203150) (lf 83595)) (node (lf 24337795717) (lf 17479212493840) (lf 24337795717) (lf 24337795717)) (node (lf 21861264550958) (lf 7190141419416616) (lf 21861264550958) (lf 21861264550958)) (node (lf 117411) (lf 14527769911332) (lf 117411) (lf 117411))) (node (node (lf 7048439728771716) (lf 215971) (lf 31180509232) (lf 7048439728771716)) (node (lf 25144153739) (lf 15416556543000) (lf 25144153739) (lf 25144153739)) (node (lf 8177645701663880) (lf 17479757231150) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 62772939) (lf 15972898492476) (lf 62772939) (lf 62772939))) (node (node (lf 27955371144) (lf 14044987168798) (lf 12941558052902) (lf 27955371144)) (node (lf 32123999911) (lf 12804923349020) (lf 32123999911) (lf 32123999911)) (node (lf 59089613) (lf 7473270497516620) (lf 59089613) (lf 59089613)) (node (lf 66973367) (lf 7329637663262728) (lf 66973367) (lf 66973367))) (node (node (lf 56967833) (lf 6062176698642448) (lf 8388199470112828) (lf 56967833)) (node (lf 32932981397) (lf 15416289679390) (lf 32932981397) (lf 32932981397)) (node (lf 59093657) (lf 15349713500174) (lf 59093657) (lf 59093657)) (node (lf 220441) (lf 13491046991884) (lf 220441) (lf 220441)))) (node (node (node (lf 43324037) (lf 213327) (lf 11702187873300) (lf 43324037)) (node (lf 5299825134215644166) (lf 10878086297624) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 30791799493) (lf 17482440023080) (lf 30791799493) (lf 30791799493)) (node (lf 30726757) (lf 14526159816742) (lf 30726757) (lf 30726757))) (node (node (lf 4829408839209325572) (lf 13421542128656) (lf 31717382206) (lf 4829408839209325572)) (node (lf 6051088909) (lf 17479214591000) (lf 6051088909) (lf 6051088909)) (node (lf 5984022775292528652) (lf 7471892886746164) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 12885122300288046) (lf 15971289976900) (lf 12885122300288046) (lf 12885122300288046))) (node (node (lf 11415071237) (lf 14041878648867) (lf 16790399770666) (lf 11415071237)) (node (lf 20897309675536) (lf 12805997094940) (lf 20897309675536) (lf 20897309675536)) (node (lf 6128138514200037396) (lf 14521856968712) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 59965) (lf 16785836367880) (lf 59965) (lf 59965))) (node (node (lf 9998687764228108) (lf 12801165244432) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 48065193) (lf 7190140077239326) (lf 48065193) (lf 48065193)) (node (lf 114379) (lf 14522665423892) (lf 114379) (lf 114379)) (node (lf 204069) (lf 23903887372) (lf 204069) (lf 204069)))) (node (node (node (lf 43851399) (lf 221527) (lf 16787446987796) (lf 43851399)) (node (lf 14103629349) (lf 6344065068055576) (lf 14103629349) (lf 14103629349)) (node (lf 60658375) (lf 7190141956287532) (lf 60658375) (lf 60658375)) (node (lf 8601235784829092) (lf 14526160865322) (lf 8601235784829092) (lf 8601235784829092))) (node (node (lf 27824824975) (lf 13421544225816) (lf 8315216164049956) (lf 27824824975)) (node (lf 25412589221) (lf 7473263518194712) (lf 25412589221) (lf 25412589221)) (node (lf 14919441935) (lf 34150115380) (lf 14919441935) (lf 14919441935)) (node (lf 62247633) (lf 16799554660462) (lf 62247633) (lf 62247633))) (node (node (lf 14592727393412) (lf 30115981364) (lf 25249216560) (lf 14592727393412)) (node (lf 8527424343074466) (lf 14181197181980) (lf 8527424343074466) (lf 8527424343074466)) (node (lf 42567) (lf 14527762571272) (lf 42567) (lf 42567)) (node (lf 205711) (lf 8317823746088968) (lf 205711) (lf 205711))) (node (node (lf 15277240431758) (lf 6344751189086224) (lf 15277240431758) (lf 15277240431758)) (node (lf 5660817894048293914) (lf 15420584663070) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 47645) (lf 16797521733652) (lf 47645) (lf 47645)) (node (lf 198961) (lf 27938290700) (lf 198961) (lf 198961))))) (node (node (node (node (lf 34315) (lf 215355) (lf 15962004807694) (lf 34315)) (node (lf 91811) (lf 15416554445840) (lf 91811) (lf 91811)) (node (lf 16017949) (lf 15416560737320) (lf 16017949) (lf 16017949)) (node (lf 51779) (lf 32791128147) (lf 51779) (lf 51779))) (node (node (lf 22720877189) (lf 209261) (lf 22858981418) (lf 22720877189)) (node (lf 7931189803) (lf 6415395885439000) (lf 7931189803) (lf 7931189803)) (node (lf 28104298121) (lf 17483246381100) (lf 28104298121) (lf 28104298121)) (node (lf 61197001) (lf 14527773581362) (lf 61197001) (lf 61197001))) (node (node (lf 6581131785) (lf 27431573532) (lf 8601226628356132) (lf 6581131785)) (node (lf 8468059687) (lf 12392068042780) (lf 8468059687) (lf 8468059687)) (node (lf 10891858449) (lf 15421665749050) (lf 10891858449) (lf 10891858449)) (node (lf 32943483573) (lf 11703821554696) (lf 32943483573) (lf 32943483573))) (node (node (lf 19253271211016) (lf 34144880204) (lf 13494268230716) (lf 19253271211016)) (node (lf 47539861) (lf 6415121812836382) (lf 47539861) (lf 47539861)) (node (lf 8670640303869078) (lf 31733897228) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 213265) (lf 41974796) (lf 213265) (lf 213265)))) (node (node (node (lf 6836920372497540) (lf 209221) (lf 12253580518420) (lf 6836920372497540)) (node (lf 30781295237) (lf 17479749366800) (lf 30781295237) (lf 30781295237)) (node (lf 38467) (lf 17479218785320) (lf 38467) (lf 38467)) (node (lf 124651) (lf 16383598451748) (lf 124651) (lf 124651))) (node (node (lf 11279883) (lf 199555) (lf 23932730418) (lf 11279883)) (node (lf 31590274699) (lf 7049264343574552) (lf 31590274699) (lf 31590274699)) (node (lf 54368971) (lf 7473266470984750) (lf 54368971) (lf 54368971)) (node (lf 121453) (lf 16385215355964) (lf 121453) (lf 121453))) (node (node (lf 75283) (lf 30115970078) (lf 8316453383075878) (lf 75283)) (node (lf 31989781670) (lf 14591636559900) (lf 31989781670) (lf 31989781670)) (node (lf 30253879953) (lf 17483254769740) (lf 30253879953) (lf 30253879953)) (node (lf 53849) (lf 6626087655197704) (lf 53849) (lf 53849))) (node (node (lf 8141339) (lf 7047339124469776) (lf 8601229849581628) (lf 8141339)) (node (lf 8470160935) (lf 7471065300229150) (lf 8470160935) (lf 8470160935)) (node (lf 47643) (lf 15972886433806) (lf 47643) (lf 47643)) (node (lf 217373) (lf 16789594458124) (lf 217373) (lf 217373)))) (node (node (node (lf 51726981) (lf 221519) (lf 19880501268) (lf 51726981)) (node (lf 23532490375) (lf 12389920552984) (lf 23532490375) (lf 23532490375)) (node (lf 30791797381) (lf 6556273498151980) (lf 30791797381) (lf 30791797381)) (node (lf 30722597) (lf 16246160021542) (lf 30722597) (lf 30722597))) (node (node (lf 4830535840239196676) (lf 13425300239376) (lf 16795511613520) (lf 4830535840239196676)) (node (lf 14641550861) (lf 7471889128649752) (lf 14641550861) (lf 14641550861)) (node (lf 31864494795) (lf 7261748725321780) (lf 31864494795) (lf 31864494795)) (node (lf 62770895) (lf 16795923703876) (lf 62770895) (lf 62770895))) (node (node (lf 4973805503337735172) (lf 30115977260) (lf 6909079025907754) (lf 4973805503337735172)) (node (lf 15450532403) (lf 14592710305820) (lf 15450532403) (lf 15450532403)) (node (lf 29719112341) (lf 14522662278152) (lf 29719112341) (lf 29719112341)) (node (lf 34291445487) (lf 12937531521032) (lf 34291445487) (lf 34291445487))) (node (node (lf 9998691925764108) (lf 14587878455312) (lf 9998691925764108) (lf 9998691925764108)) (node (lf 48059033) (lf 17479216163870) (lf 48059033) (lf 48059033)) (node (lf 128723) (lf 14525081352212) (lf 128723) (lf 128723)) (node (lf 200999) (lf 31165800460) (lf 200999) (lf 200999)))) (node (node (node (lf 70153) (lf 218459) (lf 8319474624155668) (lf 70153)) (node (lf 6587435529) (lf 7188490004479000) (lf 6587435529) (lf 6587435529)) (node (lf 8106588688450694) (lf 17479219833900) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 29150759) (lf 16246161070122) (lf 29150759) (lf 29150759))) (node (node (lf 23529856647) (lf 14044985595928) (lf 15964957597732) (lf 23529856647)) (node (lf 25278370980) (lf 17483241138200) (lf 25278370980) (lf 25278370980)) (node (lf 6020685853485730830) (lf 7473130105772086) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 62511312) (lf 18266200072) (lf 62511312) (lf 62511312))) (node (node (lf 14430743) (lf 30115982390) (lf 16243057784880) (lf 14430743)) (node (lf 92725) (lf 14045636759580) (lf 92725) (lf 92725)) (node (lf 60951) (lf 16246152157192) (lf 60951) (lf 60951)) (node (lf 209815) (lf 21512068108) (lf 209815) (lf 209815))) (node (node (lf 42286745) (lf 7470651104317456) (lf 42286745) (lf 42286745)) (node (lf 33738290859) (lf 15421658408990) (lf 33738290859) (lf 33738290859)) (node (lf 30122813644) (lf 29974151206) (lf 30122813644) (lf 30122813644)) (node (lf 208177) (lf 6624851509913614) (lf 208177) (lf 208177))))) (node (node (node (node (lf 75397) (lf 203069) (lf 7331287736023054) (lf 75397)) (node (lf 5262036981152760836) (lf 7190000759236624) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 49641133) (lf 7049266491058216) (lf 49641133) (lf 49641133)) (node (lf 58987) (lf 29973569572) (lf 58987) (lf 58987))) (node (node (lf 27017945737) (lf 204143) (lf 14316510158890) (lf 27017945737)) (node (lf 5370334616419582986) (lf 7259820821862424) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 31329718981) (lf 7260373530470446) (lf 31329718981) (lf 31329718981)) (node (lf 120427) (lf 16795918985266) (lf 120427) (lf 120427))) (node (node (lf 9575649051678728) (lf 58738204) (lf 12254360133670) (lf 9575649051678728)) (node (lf 14914706987) (lf 14041341775900) (lf 14914706987) (lf 14914706987)) (node (lf 30253883081) (lf 15420595673160) (lf 30253883081) (lf 30253883081)) (node (lf 16868812368052) (lf 13490527963144) (lf 16868812368052) (lf 16868812368052))) (node (node (lf 42283671) (lf 30120429140) (lf 16380497263676) (lf 42283671)) (node (lf 49638053) (lf 17477337108510) (lf 49638053) (lf 49638053)) (node (lf 23374361) (lf 15346492262414) (lf 23374361) (lf 23374361)) (node (lf 202005) (lf 31717382156) (lf 202005) (lf 202005)))) (node (node (node (lf 18092549) (lf 214345) (lf 11289871009812) (lf 18092549)) (node (lf 8033879178167428) (lf 7473125005498384) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 100933) (lf 7472853348814888) (lf 100933) (lf 100933)) (node (lf 124579) (lf 15347303863334) (lf 124579) (lf 124579))) (node (node (lf 53302923) (lf 213919) (lf 13494292351036) (lf 53302923)) (node (lf 8245948021818506) (lf 15417361852440) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 105037) (lf 34150112302) (lf 105037) (lf 105037)) (node (lf 62248653) (lf 31197024318) (lf 62248653) (lf 62248653))) (node (node (lf 47000211) (lf 12529536101416) (lf 16240104995878) (lf 47000211)) (node (lf 6589012521) (lf 12530312829980) (lf 6589012521) (lf 6589012521)) (node (lf 43603) (lf 34150128718) (lf 43603) (lf 43603)) (node (lf 66975475) (lf 11700577260552) (lf 66975475) (lf 66975475))) (node (node (lf 41760395) (lf 15413601644560) (lf 8599306777960516) (lf 41760395)) (node (lf 10915272581729302) (lf 6556683935967262) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 38427) (lf 16786641692174) (lf 38427) (lf 38427)) (node (lf 213279) (lf 15965226028044) (lf 213279) (lf 213279)))) (node (node (node (lf 10231303) (lf 214357) (lf 8597238751192084) (lf 10231303)) (node (lf 6415535501558918) (lf 14039194286104) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 8036632260609156) (lf 7471067179277356) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 61196997) (lf 16797526452262) (lf 61196997) (lf 61196997))) (node (node (lf 10615529999) (lf 14590444349456) (lf 6626091413294116) (lf 10615529999)) (node (lf 8200149517) (lf 7261744967225368) (lf 8200149517) (lf 8200149517)) (node (lf 31867640517) (lf 7473129837336628) (lf 31867640517) (lf 31867640517)) (node (lf 62758575) (lf 16795500062288) (lf 62758575) (lf 62758575))) (node (node (lf 28635900563) (lf 13770115026996) (lf 8386822664648746) (lf 28635900563)) (node (lf 5516420680164066322) (lf 13768341875740) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 32939281045) (lf 14523736024072) (lf 32939281045) (lf 32939281045)) (node (lf 34290130142) (lf 8316449356544008) (lf 34290130142) (lf 34290130142))) (node (node (lf 10069198377858062) (lf 6062589015505936) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 24474898584) (lf 7471889933956126) (lf 24474898584) (lf 24474898584)) (node (lf 128667) (lf 14526155098132) (lf 128667) (lf 128667)) (node (lf 197931) (lf 16241715602444) (lf 197931) (lf 197931)))) (node (node (node (lf 9804456457) (lf 200035) (lf 12254120535076) (lf 9804456457)) (node (lf 44388005) (lf 17475993353240) (lf 44388005) (lf 44388005)) (node (lf 14114132551) (lf 17479756706860) (lf 14114132551) (lf 14114132551)) (node (lf 61197991) (lf 28369254448) (lf 61197991) (lf 61197991))) (node (node (lf 7258857692533894) (lf 30115967000) (lf 6626916047021092) (lf 7258857692533894)) (node (lf 31724755620) (lf 11978407427100) (lf 31724755620) (lf 31724755620)) (node (lf 28105870991) (lf 15420859391030) (lf 28105870991) (lf 28105870991)) (node (lf 30729779) (lf 14311925749768) (lf 30729779) (lf 30729779))) (node (node (lf 40185479) (lf 14594750326842) (lf 32779566128) (lf 40185479)) (node (lf 7126927893) (lf 14183613110300) (lf 7126927893) (lf 7126927893)) (node (lf 111303) (lf 16797518587912) (lf 111303) (lf 111303)) (node (lf 198921) (lf 21513644044) (lf 198921) (lf 198921))) (node (node (lf 42283665) (lf 6345026066995216) (lf 42283665) (lf 42283665)) (node (lf 17205151229082) (lf 6345029288220712) (lf 17205151229082) (lf 17205151229082)) (node (lf 114383) (lf 29977296946) (lf 114383) (lf 114383)) (node (lf 205107) (lf 21512092686) (lf 205107) (lf 205107))))) (node (node (node (node (lf 75399) (lf 205119) (lf 8597925140658190) (lf 75399)) (node (lf 5263726381305709572) (lf 17478944057360) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 8471211567) (lf 15417366046760) (lf 8471211567) (lf 8471211567)) (node (lf 118501) (lf 15349719267364) (lf 118501) (lf 118501))) (node (node (lf 7047339141565572) (lf 203659) (lf 25274906672) (lf 7047339141565572)) (node (lf 5372024291182003210) (lf 6345164579691544) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 31329718921) (lf 6556823522405422) (lf 31329718921) (lf 31329718921)) (node (lf 62773995) (lf 14526165583932) (lf 62773995) (lf 62773995))) (node (node (lf 28089589385) (lf 13422887981086) (lf 16789862899750) (lf 28089589385)) (node (lf 14910508559) (lf 34135363612) (lf 14910508559) (lf 14910508559)) (node (lf 54894225) (lf 17482448411720) (lf 54894225) (lf 54894225)) (node (lf 60983) (lf 5851894024521736) (lf 60983) (lf 60983))) (node (node (lf 40184457) (lf 66699459) (lf 8317006091683900) (lf 40184457)) (node (lf 64318117) (lf 7048715393062942) (lf 64318117) (lf 64318117)) (node (lf 59093717) (lf 29967802382) (lf 59093717) (lf 59093717)) (node (lf 213273) (lf 22024308748) (lf 213273) (lf 213273)))) (node (node (node (lf 9710085) (lf 212301) (lf 8314801699702804) (lf 9710085)) (node (lf 7394316839) (lf 17482433731600) (lf 7394316839) (lf 7394316839)) (node (lf 5840189336398889988) (lf 15420587284520) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 28627557) (lf 14525086070822) (lf 28627557) (lf 28627557))) (node (node (lf 6047408653) (lf 211867) (lf 16792827258940) (lf 6047408653)) (node (lf 8200149547) (lf 7190139271932952) (lf 8200149547) (lf 8200149547)) (node (lf 10891856397) (lf 7471618008837172) (lf 10891856397) (lf 10891856397)) (node (lf 62233261) (lf 32002333758) (lf 62233261) (lf 62233261))) (node (node (lf 76309) (lf 14182428744744) (lf 12942094393386) (lf 76309)) (node (lf 10699422554935312) (lf 14591904996380) (lf 10699422554935312) (lf 10699422554935312)) (node (lf 108179) (lf 15343537888264) (lf 108179) (lf 108179)) (node (lf 65918651) (lf 12937530990600) (lf 65918651) (lf 65918651))) (node (node (lf 12803069781130) (lf 11839088900112) (lf 12803069781130) (lf 12803069781130)) (node (lf 48058007) (lf 7471477617092638) (lf 48058007) (lf 48058007)) (node (lf 113363) (lf 14521860114452) (lf 113363) (lf 113363)) (node (lf 220447) (lf 22833288204) (lf 220447) (lf 220447)))) (node (node (node (lf 39654023) (lf 210263) (lf 8316450967156756) (lf 39654023)) (node (lf 8104935922943110) (lf 34131163160) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 27038279) (lf 7190004517333036) (lf 27038279) (lf 27038279)) (node (lf 62245541) (lf 14525087119402) (lf 62245541) (lf 62245541))) (node (node (lf 23526186635) (lf 34142494736) (lf 11704335356964) (lf 23526186635)) (node (lf 14645746213) (lf 7262019845134360) (lf 14645746213) (lf 14645746213)) (node (lf 16247379040970) (lf 15420858866740) (lf 16247379040970) (lf 16247379040970)) (node (lf 8953285932850350) (lf 16798749354088) (lf 8953285932850350) (lf 8953285932850350))) (node (node (lf 12389946041476) (lf 14594748753972) (lf 12943168136240) (lf 12389946041476)) (node (lf 32664021683) (lf 30112508956) (lf 32664021683) (lf 32664021683)) (node (lf 8599858840176788) (lf 18275400712) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 199939) (lf 16373517941768) (lf 199939) (lf 199939))) (node (node (lf 21650814607) (lf 7188488930737168) (lf 21650814607) (lf 21650814607)) (node (lf 8202774059) (lf 15420047790110) (lf 8202774059) (lf 8202774059)) (node (lf 47701) (lf 16247765915668) (lf 47701) (lf 47701)) (node (lf 207147) (lf 15968178829324) (lf 207147) (lf 207147)))) (node (node (node (lf 4758337232222555140) (lf 201065) (lf 15964972306468) (lf 4758337232222555140)) (node (lf 61166247) (lf 6415121007530008) (lf 61166247) (lf 61166247)) (node (lf 10890807817) (lf 17481635762220) (lf 10890807817) (lf 10890807817)) (node (lf 64868007) (lf 31197024304) (lf 64868007) (lf 64868007))) (node (node (lf 7259959083209862) (lf 26216517660) (lf 12941289617444) (lf 7259959083209862)) (node (lf 6589011471) (lf 13765120637980) (lf 6589011471) (lf 6589011471)) (node (lf 7825252091006094) (lf 34150116406) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 64874163) (lf 6624438387743752) (lf 64874163) (lf 64874163))) (node (node (lf 48053911) (lf 14045667956808) (lf 6909080099649586) (lf 48053911)) (node (lf 15719492133) (lf 14596199980060) (lf 15719492133) (lf 15719492133)) (node (lf 126675) (lf 29973563404) (lf 126675) (lf 126675)) (node (lf 198925) (lf 12939141589004) (lf 198925) (lf 198925))) (node (node (lf 15414813339792) (lf 7189451003418640) (lf 15414813339792) (lf 15414813339792)) (node (lf 96829) (lf 7189454224644136) (lf 96829) (lf 96829)) (node (lf 15491736383696) (lf 41985598) (lf 15491736383696) (lf 15491736383696)) (node (lf 219445) (lf 6625951021549582) (lf 219445) (lf 219445)))))) (node (node (node (node (node (lf 5639) (lf 219447) (lf 6626363338413070) (lf 5639)) (node (lf 84643) (lf 6345163505949712) (lf 84643) (lf 84643)) (node (lf 16021021) (lf 6345166727175208) (lf 16021021) (lf 16021021)) (node (lf 52837) (lf 31193907304) (lf 52837) (lf 52837))) (node (node (lf 27017941639) (lf 200045) (lf 22322117670) (lf 27017941639)) (node (lf 61166217) (lf 15415751233560) (lf 61166217) (lf 61166217)) (node (lf 5912387943877872648) (lf 15420856769580) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 12673603213496360) (lf 28366634034) (lf 12673603213496360) (lf 12673603213496360))) (node (node (lf 6581132809) (lf 25007256604) (lf 8386821859342372) (lf 6581132809)) (node (lf 8468585999) (lf 34132737052) (lf 8468585999) (lf 8468585999)) (node (lf 10892384841) (lf 7473268081597498) (lf 10892384841) (lf 10892384841)) (node (lf 59957) (lf 7328538151626760) (lf 59957) (lf 59957))) (node (node (lf 9857674860046344) (lf 14595960645708) (lf 16241715608626) (lf 9857674860046344)) (node (lf 10844766129637396) (lf 66699292) (lf 10844766129637396) (lf 10844766129637396)) (node (lf 126663) (lf 29979867148) (lf 126663) (lf 126663)) (node (lf 208141) (lf 41967628) (lf 208141) (lf 208141)))) (node (node (node (lf 99979) (lf 202053) (lf 11291507836948) (lf 99979)) (node (lf 30780246661) (lf 7190413076100112) (lf 30780246661) (lf 30780246661)) (node (lf 96929) (lf 7260510164118568) (lf 96929) (lf 96929)) (node (lf 120551) (lf 15971281588260) (lf 120551) (lf 120551))) (node (node (lf 71179) (lf 217465) (lf 31717382192) (lf 71179)) (node (lf 31590275755) (lf 17478140845080) (lf 31590275755) (lf 31590275755)) (node (lf 104011) (lf 15420051984430) (lf 104011) (lf 104011)) (node (lf 62772907) (lf 16246165788732) (lf 62772907) (lf 62772907))) (node (node (lf 27959304846) (lf 14182426123294) (lf 6909078489036838) (lf 27959304846)) (node (lf 32123999887) (lf 13766999693340) (lf 32123999887) (lf 32123999887)) (node (lf 30253882001) (lf 15420865158220) (lf 30253882001) (lf 30253882001)) (node (lf 64868023) (lf 8174062599686152) (lf 64868023) (lf 64868023))) (node (node (lf 56963721) (lf 6343651677450256) (lf 8319479992864828) (lf 56963721)) (node (lf 32930876053) (lf 17477873981470) (lf 32930876053) (lf 32930876053)) (node (lf 56988313) (lf 28357196814) (lf 56988313) (lf 56988313)) (node (lf 211229) (lf 15964957591564) (lf 211229) (lf 211229)))) (node (node (node (lf 51712645) (lf 215375) (lf 6626364143719444) (lf 51712645)) (node (lf 5299825683971458054) (lf 11565283686424) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 28641168005) (lf 15421661030440) (lf 28641168005) (lf 28641168005)) (node (lf 28625477) (lf 14527770435622) (lf 28625477) (lf 28625477))) (node (node (lf 4830534739116168196) (lf 13422884311056) (lf 31985818686) (lf 4830534739116168196)) (node (lf 14641550885) (lf 7049676660438040) (lf 14641550885) (lf 14641550885)) (node (lf 5984586550283113484) (lf 15418174501940) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 66969323) (lf 16246167885892) (lf 66969323) (lf 66969323))) (node (node (lf 11422413333) (lf 14041901471788) (lf 12254900151338) (lf 11422413333)) (node (lf 20897309151248) (lf 13768073439260) (lf 20897309151248) (lf 20897309151248)) (node (lf 6128983214411523092) (lf 15346490689544) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 55869) (lf 6626912288924680) (lf 55869) (lf 55869))) (node (node (lf 9998691925767188) (lf 13763241588752) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 48065177) (lf 7260508821941278) (lf 48065177) (lf 48065177)) (node (lf 128735) (lf 28358762516) (lf 128735) (lf 128735)) (node (lf 207141) (lf 25248686092) (lf 207141) (lf 207141)))) (node (node (node (lf 52240007) (lf 210267) (lf 8317000722974740) (lf 52240007)) (node (lf 6587436553) (lf 6414433812757528) (lf 6587436553) (lf 6587436553)) (node (lf 52792967) (lf 7260510700989484) (lf 52792967) (lf 52792967)) (node (lf 29151847) (lf 14527771484202) (lf 29151847) (lf 29151847))) (node (node (lf 27829019279) (lf 12391423174680) (lf 12254091698212) (lf 27829019279)) (node (lf 31855040165) (lf 15420851526680) (lf 31855040165) (lf 31855040165)) (node (lf 6020685853485732934) (lf 15418175026230) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 32005804240) (lf 9776422983688) (lf 32005804240) (lf 32005804240))) (node (node (lf 14592728181380) (lf 14044993460278) (lf 13494268229680) (lf 14592728181380)) (node (lf 8527149196461202) (lf 14593515615260) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 42519) (lf 15352396292104) (lf 42519) (lf 42519)) (node (lf 206083) (lf 8388192490790920) (lf 206083) (lf 206083))) (node (node (lf 15277240429710) (lf 6415119933788176) (lf 15277240429710) (lf 15277240429710)) (node (lf 5660817894048289818) (lf 17482168965150) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 59095765) (lf 28363014180) (lf 59095765) (lf 59095765)) (node (lf 201009) (lf 31972686860) (lf 201009) (lf 201009))))) (node (node (node (node (lf 4650039322884967428) (lf 219451) (lf 6626913094231054) (lf 4650039322884967428)) (node (lf 84517) (lf 6415944567515152) (lf 84517) (lf 84517)) (node (lf 16013853) (lf 17478145039400) (lf 16013853) (lf 16013853)) (node (lf 54887) (lf 14522132745252) (lf 54887) (lf 54887))) (node (node (lf 27015844485) (lf 197999) (lf 12942120613930) (lf 27015844485)) (node (lf 7930664459) (lf 6556133374842904) (lf 7930664459) (lf 7930664459)) (node (lf 31325523593) (lf 34150111276) (lf 31325523593) (lf 31325523593)) (node (lf 61196969) (lf 15971285258290) (lf 61196969) (lf 61196969))) (node (node (lf 10876099081) (lf 27700010012) (lf 11704603792422) (lf 10876099081)) (node (lf 6319525391) (lf 12529507520540) (lf 6319525391) (lf 6319525391)) (node (lf 11827525788405776) (lf 17483250051130) (lf 11827525788405776) (lf 11827525788405776)) (node (lf 32946899156) (lf 21510512648) (lf 32946899156) (lf 32946899156))) (node (node (lf 19253271209992) (lf 14596229081166) (lf 14318905097276) (lf 19253271209992)) (node (lf 64318131) (lf 6555859302240286) (lf 64318131) (lf 64318131)) (node (lf 111193) (lf 32807643148) (lf 111193) (lf 111193)) (node (lf 215313) (lf 26348652556) (lf 215313) (lf 215313)))) (node (node (node (lf 68101) (lf 197959) (lf 12940775290900) (lf 68101)) (node (lf 30783392389) (lf 7191375148781584) (lf 30783392389) (lf 30783392389)) (node (lf 101059) (lf 7471891276133416) (lf 101059) (lf 101059)) (node (lf 120515) (lf 16795915315236) (lf 120515) (lf 120515))) (node (node (lf 44899979) (lf 201607) (lf 14317583900722) (lf 44899979)) (node (lf 6556273527833738) (lf 7190001832978456) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 61710027) (lf 15420857293870) (lf 61710027) (lf 61710027)) (node (lf 14657821229) (lf 16795921606716) (lf 14657821229) (lf 14657821229))) (node (node (lf 13380115) (lf 11842341328936) (lf 8386822127777830) (lf 13380115)) (node (lf 16378768215182) (lf 30109882396) (lf 16378768215182) (lf 16378768215182)) (node (lf 54891153) (lf 34150127692) (lf 54891153) (lf 54891153)) (node (lf 25854391406680) (lf 11425703021576) (lf 25854391406680) (lf 25854391406680))) (node (node (lf 15481371) (lf 7188076613873680) (lf 16795500060734) (lf 15481371)) (node (lf 10911423350197270) (lf 15416558115870) (lf 10911423350197270) (lf 10911423350197270)) (node (lf 48667) (lf 16246153730062) (lf 48667) (lf 48667)) (node (lf 218397) (lf 22292745228) (lf 218397) (lf 218397)))) (node (node (node (lf 69127) (lf 201041) (lf 16237689069588) (lf 69127)) (node (lf 31050257063) (lf 12527360030744) (lf 31050257063) (lf 31050257063)) (node (lf 8036632798268098) (lf 7048854711065644) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 26511909) (lf 16247770634278) (lf 26511909) (lf 26511909))) (node (node (lf 73231) (lf 13770105589776) (lf 16798732839016) (lf 73231)) (node (lf 8200149541) (lf 15418167161880) (lf 8200149541) (lf 8200149541)) (node (lf 31863445189) (lf 7472854959427636) (lf 31863445189) (lf 31863445189)) (node (lf 62770863) (lf 16793889455684) (lf 62770863) (lf 62770863))) (node (node (lf 4974933053048890372) (lf 30110467630) (lf 7331291494119466) (lf 4974933053048890372)) (node (lf 15450533427) (lf 30111983644) (lf 15450533427) (lf 15450533427)) (node (lf 32940337861) (lf 15347295998984) (lf 32940337861) (lf 32940337861)) (node (lf 17557085609182) (lf 6909074462504968) (lf 17557085609182) (lf 17557085609182))) (node (node (lf 81439) (lf 30102534160) (lf 81439) (lf 81439)) (node (lf 92841) (lf 7049677465744414) (lf 92841) (lf 92841)) (node (lf 108187) (lf 15349715073044) (lf 108187) (lf 108187)) (node (lf 202023) (lf 31703719948) (lf 202023) (lf 202023)))) (node (node (node (lf 3359904263) (lf 207763) (lf 8600949602963476) (lf 3359904263)) (node (lf 14105727525) (lf 7258858749180952) (lf 14105727525) (lf 14105727525)) (node (lf 102985) (lf 7260785578898476) (lf 102985) (lf 102985)) (node (lf 62771943) (lf 16383600024618) (lf 62771943) (lf 62771943))) (node (node (lf 27824823943) (lf 14182424550424) (lf 16239836553252) (lf 27824823943)) (node (lf 16243074880676) (lf 34150101016) (lf 16243074880676) (lf 16243074880676)) (node (lf 6020685853350202382) (lf 15420590954550) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 62509264) (lf 12937530972168) (lf 62509264) (lf 62509264))) (node (node (lf 14433815) (lf 13770116599866) (lf 16380497262640) (lf 14433815)) (node (lf 8201201189) (lf 14595394670620) (lf 8201201189) (lf 8201201189)) (node (lf 6165082517612825622) (lf 16247762769928) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 218023) (lf 12938336279564) (lf 218023) (lf 218023))) (node (node (lf 42286737) (lf 15415749136400) (lf 42286737) (lf 42286737)) (node (lf 33737762475) (lf 17483242711070) (lf 33737762475) (lf 33737762475)) (node (lf 48719) (lf 28364587050) (lf 48719) (lf 48719)) (node (lf 197939) (lf 10189557737486) (lf 197939) (lf 197939))))) (node (node (node (node (lf 83589) (lf 205117) (lf 8175712672446478) (lf 83589)) (node (lf 5263726381306497570) (lf 7260369503938576) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 25416264365) (lf 7190003980462120) (lf 25416264365) (lf 25416264365)) (node (lf 54851) (lf 14523743364132) (lf 54851) (lf 54851))) (node (node (lf 27022140041) (lf 205711) (lf 16240655521834) (lf 27022140041)) (node (lf 5372024291182269986) (lf 7470927055968280) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 31325522569) (lf 7471479764576302) (lf 31325522569) (lf 31325522569)) (node (lf 29153899) (lf 25254722620) (lf 29153899) (lf 29153899))) (node (node (lf 9575653213215752) (lf 58803740) (lf 12941557522470) (lf 9575653213215752)) (node (lf 14910510607) (lf 14178781253660) (lf 14910510607) (lf 14910510607)) (node (lf 54894281) (lf 17482179975240) (lf 54894281) (lf 54894281)) (node (lf 16868812368052) (lf 14315161690120) (lf 16868812368052) (lf 16868812368052))) (node (node (lf 40185481) (lf 30120445524) (lf 16792815696956) (lf 40185481)) (node (lf 49638037) (lf 6133921711937566) (lf 49638037) (lf 49638037)) (node (lf 45641) (lf 14522126978062) (lf 45641) (lf 45641)) (node (lf 205077) (lf 32791128076) (lf 205077) (lf 205077)))) (node (node (node (lf 5511685) (lf 216393) (lf 6274108103346196) (lf 5511685)) (node (lf 8034428933981316) (lf 15420580993040) (lf 8034428933981316) (lf 8034428933981316)) (node (lf 11428729413) (lf 15420050411560) (lf 11428729413) (lf 11428729413)) (node (lf 100003) (lf 29974093862) (lf 100003) (lf 100003))) (node (node (lf 13904191757451) (lf 215421) (lf 14318926078012) (lf 13904191757451)) (node (lf 8245948290253962) (lf 17478946154520) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 10891859469) (lf 7049405540625460) (lf 10891859469) (lf 10891859469)) (node (lf 62248621) (lf 31730751550) (lf 62248621) (lf 62248621))) (node (node (lf 47001235) (lf 13424769657896) (lf 16789862906918) (lf 47001235)) (node (lf 6589012497) (lf 12805191785500) (lf 6589012497) (lf 6589012497)) (node (lf 109267) (lf 34150131796) (lf 109267) (lf 109267)) (node (lf 66975467) (lf 6626362533106696) (lf 66975467) (lf 66975467))) (node (node (lf 49102491) (lf 17475185946640) (lf 8601230923323460) (lf 49102491)) (node (lf 48064167) (lf 7049265148880926) (lf 48064167) (lf 48064167)) (node (lf 63003) (lf 16795909548046) (lf 63003) (lf 63003)) (node (lf 215327) (lf 22829618188) (lf 215327) (lf 215327)))) (node (node (node (lf 18619911) (lf 217429) (lf 12939142133780) (lf 18619911)) (node (lf 8104935923207842) (lf 14176633763864) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 8036632797480068) (lf 15416561785900) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 61196965) (lf 28364529706) (lf 61196965) (lf 61196965))) (node (node (lf 10615537167) (lf 14594739316752) (lf 11429461117988) (lf 10615537167)) (node (lf 14645748269) (lf 7472851201331224) (lf 14645748269) (lf 14645748269)) (node (lf 8318658068976836) (lf 15420590430260) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 34288293551) (lf 16248990390376) (lf 34288293551) (lf 34288293551))) (node (node (lf 28628560517) (lf 14044992935988) (lf 8597928898754602) (lf 28628560517)) (node (lf 5516420955041973266) (lf 14043220831260) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 8600134121530564) (lf 15348369744904) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 17557085609182) (lf 8386818101245960) (lf 17557085609182) (lf 17557085609182))) (node (node (lf 10069198377856014) (lf 6344063994313744) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 95803) (lf 15418168734750) (lf 95803) (lf 95803)) (node (lf 8811378329097370) (lf 15971277393940) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 199979) (lf 25249216524) (lf 199979) (lf 199979)))) (node (node (node (lf 9808650761) (lf 202083) (lf 12941315307556) (lf 9808650761)) (node (lf 22726658697) (lf 6063277284020248) (lf 22726658697) (lf 22726658697)) (node (lf 10890808841) (lf 7191378906877996) (lf 10890808841) (lf 10890808841)) (node (lf 64872167) (lf 29979867184) (lf 64872167) (lf 64872167))) (node (node (lf 7259957204161670) (lf 34142498840) (lf 12254094844964) (lf 7259957204161670)) (node (lf 89647) (lf 12390725860380) (lf 89647) (lf 89647)) (node (lf 32132931215) (lf 17482443693110) (lf 32132931215) (lf 32132931215)) (node (lf 64875251) (lf 15961199482888) (lf 64875251) (lf 64875251))) (node (node (lf 41758355) (lf 30113613370) (lf 16244131530800) (lf 41758355)) (node (lf 15717393957) (lf 14595931543580) (lf 15717393957) (lf 15717393957)) (node (lf 126681) (lf 41985548) (lf 126681) (lf 126681)) (node (lf 201993) (lf 11289867855884) (lf 201993) (lf 201993))) (node (node (lf 30241272465) (lf 6415394811697168) (lf 30241272465) (lf 30241272465)) (node (lf 17205151224986) (lf 6415398032922664) (lf 17205151224986) (lf 17205151224986)) (node (lf 130783) (lf 25274918460) (lf 130783) (lf 130783)) (node (lf 211253) (lf 14315163262990) (lf 211253) (lf 211253))))) (node (node (node (node (lf 83591) (lf 209815) (lf 14312731081742) (lf 83591)) (node (lf 24338846373) (lf 7190138198191120) (lf 24338846373) (lf 24338846373)) (node (lf 8471211551) (lf 17478950348840) (lf 8471211551) (lf 8471211551)) (node (lf 120549) (lf 28362964004) (lf 120549) (lf 120549))) (node (node (lf 7048438653193348) (lf 211321) (lf 41974832) (lf 7048438653193348)) (node (lf 25144679083) (lf 7048852026711064) (lf 25144679083) (lf 25144679083)) (node (lf 8177645701663940) (lf 15417636056110) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 65919723) (lf 15350799304764) (lf 65919723) (lf 65919723))) (node (node (lf 28093784719) (lf 12391424747550) (lf 12254363280422) (lf 28093784719)) (node (lf 14914706959) (lf 11980286482460) (lf 14914706959) (lf 14914706959)) (node (lf 30253882057) (lf 15421669419080) (lf 30253882057) (lf 30253882057)) (node (lf 66973427) (lf 11288260397064) (lf 66973427) (lf 66973427))) (node (node (lf 56963733) (lf 10464695169040) (lf 8387374836385852) (lf 56963733)) (node (lf 64318101) (lf 7189452882466846) (lf 64318101) (lf 64318101)) (node (lf 56994505) (lf 14523737596942) (lf 56994505) (lf 56994505)) (node (lf 214297) (lf 12254091692044) (lf 214297) (lf 214297)))) (node (node (node (lf 18098693) (lf 216397) (lf 8596276678510612) (lf 18098693)) (node (lf 13838868007) (lf 15421654738960) (lf 13838868007) (lf 13838868007)) (node (lf 5840189336935760900) (lf 17482171586600) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 30724709) (lf 15349719791654) (lf 30724709) (lf 30724709))) (node (node (lf 10342375949) (lf 13420736819216) (lf 26348652606) (lf 10342375949)) (node (lf 6588487181) (lf 7260508016634904) (lf 6588487181) (lf 6588487181)) (node (lf 14651005453) (lf 15417637628980) (lf 14651005453) (lf 14651005453)) (node (lf 16317982808236) (lf 32804497470) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 3898878483) (lf 14594745608232) (lf 22833291306) (lf 3898878483)) (node (lf 20897309677608) (lf 30110407708) (lf 20897309677608) (lf 20897309677608)) (node (lf 109141) (lf 14519709476872) (lf 109141) (lf 109141)) (node (lf 17488499299514) (lf 18269888520) (lf 17488499299514) (lf 17488499299514))) (node (node (lf 8194897421) (lf 11976528377872) (lf 8194897421) (lf 8194897421)) (node (lf 64843431) (lf 15417363425310) (lf 64843431) (lf 64843431)) (node (lf 113355) (lf 15346493835284) (lf 113355) (lf 113355)) (node (lf 198949) (lf 13491852301324) (lf 198949) (lf 198949)))) (node (node (node (lf 43848327) (lf 214359) (lf 8597925945964564) (lf 43848327)) (node (lf 86569) (lf 5921852599843864) (lf 86569) (lf 86569)) (node (lf 27041351) (lf 7471479496140844) (lf 27041351) (lf 27041351)) (node (lf 64342725) (lf 15349720840234) (lf 64342725) (lf 64342725))) (node (node (lf 21378702983) (lf 21917349912) (lf 6274522567693348) (lf 21378702983)) (node (lf 14641547789) (lf 7473126079240216) (lf 14641547789) (lf 14641547789)) (node (lf 16247378252996) (lf 17482443168820) (lf 16247378252996) (lf 16247378252996)) (node (lf 62773993) (lf 16799283079276) (lf 62773993) (lf 62773993))) (node (node (lf 14588969297028) (lf 30111983651) (lf 23907034160) (lf 14588969297028)) (node (lf 32664022707) (lf 34139040796) (lf 32664022707) (lf 32664022707)) (node (lf 8600133718083732) (lf 28355623944) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 201607) (lf 16785836375048) (lf 201607) (lf 201607))) (node (node (lf 21650812559) (lf 7469963909544976) (lf 21650812559) (lf 21650812559)) (node (lf 8471209515) (lf 17481632092190) (lf 8471209515) (lf 8471209515)) (node (lf 24422941) (lf 16383594257428) (lf 24422941) (lf 24422941)) (node (lf 208171) (lf 16243057784844) (lf 208171) (lf 208171)))) (node (node (node (lf 4758337233298133510) (lf 202089) (lf 16239850215460) (lf 4758337233298133510)) (node (lf 31317118601) (lf 6555858496933912) (lf 31317118601) (lf 31317118601)) (node (lf 14112033289) (lf 7473128763594796) (lf 14112033289) (lf 14112033289)) (node (lf 60657319) (lf 32002333744) (lf 60657319) (lf 60657319))) (node (node (lf 74257) (lf 23396637724) (lf 6909078220601380) (lf 74257)) (node (lf 14911036971) (lf 14039999593500) (lf 14911036971) (lf 14911036971)) (node (lf 8389164252632206) (lf 15420055130170) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 65922739) (lf 9776435567624) (lf 65922739) (lf 65922739))) (node (node (lf 48049799) (lf 14595423774792) (lf 8316454993688626) (lf 48049799)) (node (lf 15719492117) (lf 30118812700) (lf 15719492117) (lf 15719492117)) (node (lf 108183) (lf 29974088716) (lf 108183) (lf 108183)) (node (lf 199949) (lf 16237689055244) (lf 199949) (lf 199949))) (node (node (lf 18979) (lf 7259819748120592) (lf 18979) (lf 18979)) (node (lf 8202775069) (lf 7259822969346088) (lf 8202775069) (lf 8202775069)) (node (lf 7931769028452512) (lf 55394366) (lf 7931769028452512) (lf 7931769028452512)) (node (lf 220469) (lf 11289069373454) (lf 220469) (lf 220469)))))) (node (node (node (node (node (lf 9735) (lf 210235) (lf 12938336296974) (lf 9735)) (node (lf 85667) (lf 7189588442373136) (lf 85667) (lf 85667)) (node (lf 8201198109) (lf 7048854174194728) (lf 8201198109) (lf 8201198109)) (node (lf 54885) (lf 31197053032) (lf 54885) (lf 54885))) (node (node (lf 27022135943) (lf 203117) (lf 16240118650918) (lf 27022135943)) (node (lf 15965644998792) (lf 17477335535640) (lf 15965644998792) (lf 15965644998792)) (node (lf 5912387943877871624) (lf 17482441071660) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 61198025) (lf 29977246770) (lf 61198025) (lf 61198025))) (node (node (lf 10876100105) (lf 26221245468) (lf 8597928093448228) (lf 10876100105)) (node (lf 14914708015) (lf 11842310131740) (lf 14914708015) (lf 14914708015)) (node (lf 10892384785) (lf 15420860439610) (lf 10892384785) (lf 10892384785)) (node (lf 30714421) (lf 8313700577454088) (lf 30714421) (lf 30714421))) (node (node (lf 19253271211028) (lf 30118331980) (lf 8317004749506610) (lf 19253271211028)) (node (lf 49638067) (lf 6063278089326622) (lf 49638067) (lf 49638067)) (node (lf 102039) (lf 21789708) (lf 102039) (lf 102039)) (node (lf 206095) (lf 23932724236) (lf 206095) (lf 206095)))) (node (node (node (lf 83603) (lf 204101) (lf 11703824700436) (lf 83603)) (node (lf 24338844293) (lf 7471888054907920) (lf 24338844293) (lf 24338844293)) (node (lf 96416) (lf 7471616398224424) (lf 96416) (lf 96416)) (node (lf 124647) (lf 15972892200996) (lf 124647) (lf 124647))) (node (node (lf 3938827) (lf 219513) (lf 31985818672) (lf 3938827)) (node (lf 25144678027) (lf 6415945641256984) (lf 25144678027) (lf 25144678027)) (node (lf 20748875) (lf 7473129032030254) (lf 20748875) (lf 20748875)) (node (lf 65918635) (lf 16247776401468) (lf 65918635) (lf 65918635))) (node (node (lf 14315164081288) (lf 14594742986782) (lf 7331290957248550) (lf 14315164081288)) (node (lf 32123997839) (lf 14041878648860) (lf 32123997839) (lf 32123997839)) (node (lf 54893201) (lf 17482449460300) (lf 54893201) (lf 54893201)) (node (lf 17487962426550) (lf 5992768952880136) (lf 17487962426550) (lf 17487962426550))) (node (node (lf 7610840062175368) (lf 6414020422152208) (lf 8389848737566780) (lf 7610840062175368)) (node (lf 8597930391455892) (lf 6345165384997918) (lf 8597930391455892) (lf 8597930391455892)) (node (lf 15422343712920) (lf 29967809550) (lf 15422343712920) (lf 15422343712920)) (node (lf 212253) (lf 16239836547084) (lf 212253) (lf 212253)))) (node (node (node (lf 43330181) (lf 216399) (lf 8596688995374100) (lf 43330181)) (node (lf 5299825684776764422) (lf 11840162641944) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 30791801541) (lf 17483245332520) (lf 30791801541) (lf 30791801541)) (node (lf 28625445) (lf 15971282112550) (lf 28625445) (lf 28625445))) (node (node (lf 4830535838627795972) (lf 13423689620496) (lf 32791128126) (lf 4830535838627795972)) (node (lf 8199099917) (lf 7190414149841944) (lf 8199099917) (lf 8199099917)) (node (lf 5984586549879670796) (lf 17479758804020) (lf 5984586549879670796) (lf 5984586549879670796)) (node (lf 62772911) (lf 16247778498628) (lf 62772911) (lf 62772911))) (node (node (lf 7121152517) (lf 14041878660652) (lf 8315766725174314) (lf 7121152517)) (node (lf 91699) (lf 14042952394780) (lf 91699) (lf 91699)) (node (lf 6128982939130169364) (lf 14522125405192) (lf 6128982939130169364) (lf 6128982939130169364)) (node (lf 30726717) (lf 7330599735944200) (lf 30726717) (lf 30726717))) (node (node (lf 9998691925767180) (lf 14038120544272) (lf 9998691925767180) (lf 9998691925767180)) (node (lf 93865) (lf 7471615056047134) (lf 93865) (lf 93865)) (node (lf 114331) (lf 29969375252) (lf 114331) (lf 114331)) (node (lf 208165) (lf 16277516) (lf 208165) (lf 208165)))) (node (node (node (lf 43855495) (lf 212315) (lf 8598475701782548) (lf 43855495)) (node (lf 14105727527) (lf 6555171302161432) (lf 14105727527) (lf 14105727527)) (node (lf 60661447) (lf 7471616935095340) (lf 60661447) (lf 60661447)) (node (lf 27577927) (lf 15971283161130) (lf 27577927) (lf 27577927))) (node (node (lf 23529856651) (lf 13424765463576) (lf 12941289087012) (lf 23529856651)) (node (lf 31859235499) (lf 17482435828760) (lf 31859235499) (lf 31859235499)) (node (lf 6020121941324106766) (lf 17479759328310) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 62511336) (lf 21510494216) (lf 62511336) (lf 62511336))) (node (node (lf 77335) (lf 14182432414774) (lf 14318905096240) (lf 77335)) (node (lf 8527424074368146) (lf 30113559580) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 48711) (lf 15971274248200) (lf 48711) (lf 48711)) (node (lf 207763) (lf 8599298724896776) (lf 207763) (lf 207763))) (node (node (lf 15277104901262) (lf 6555857423192080) (lf 15277104901262) (lf 15277104901262)) (node (lf 25416263339) (lf 7473264323501086) (lf 25416263339) (lf 25416263339)) (node (lf 59095757) (lf 29973626916) (lf 59095757) (lf 59095757)) (node (lf 203057) (lf 16244131530764) (lf 203057) (lf 203057))))) (node (node (node (node (lf 69253) (lf 220475) (lf 12938336827406) (lf 69253)) (node (lf 7125357093) (lf 6556682056919056) (lf 7125357093) (lf 7125357093)) (node (lf 11122461266434076) (lf 6415947788740648) (lf 11122461266434076) (lf 11122461266434076)) (node (lf 58983) (lf 15346766466084) (lf 58983) (lf 58983))) (node (node (lf 27022135941) (lf 201071) (lf 22858988586) (lf 27022135941)) (node (lf 14376786475) (lf 7048714587756568) (lf 14376786475) (lf 14376786475)) (node (lf 31327621829) (lf 7049267296364590) (lf 31327621829) (lf 31327621829)) (node (lf 61182633) (lf 16246163167282) (lf 61182633) (lf 61182633))) (node (node (lf 10884489741) (lf 28496930844) (lf 6274522836128806) (lf 10884489741)) (node (lf 14910510631) (lf 12804386476060) (lf 14910510631) (lf 14910510631)) (node (lf 30253883085) (lf 34150118458) (lf 30253883085) (lf 30253883085)) (node (lf 32946899124) (lf 12940772145160) (lf 32946899124) (lf 32946899124))) (node (node (lf 40185493) (lf 30118872654) (lf 15968178830396) (lf 40185493)) (node (lf 25414690469) (lf 7470652983365662) (lf 25414690469) (lf 25414690469)) (node (lf 23374409) (lf 14519711049742) (lf 23374409) (lf 23374409)) (node (lf 216337) (lf 27959271436) (lf 216337) (lf 216337)))) (node (node (node (lf 3412485) (lf 209223) (lf 13490531108884) (lf 3412485)) (node (lf 6345029317903492) (lf 7472850127589392) (lf 6345029317903492) (lf 6345029317903492)) (node (lf 102083) (lf 15418171356200) (lf 102083) (lf 102083)) (node (lf 120483) (lf 16797525927972) (lf 120483) (lf 120483))) (node (node (lf 53288587) (lf 211325) (lf 16241729263666) (lf 53288587)) (node (lf 8245948290520738) (lf 7260370577680408) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 54367883) (lf 15421662603310) (lf 54367883) (lf 54367883)) (node (lf 28613165) (lf 16797532219452) (lf 28613165) (lf 28613165))) (node (node (lf 39660179) (lf 13423427475496) (lf 8597928361883686) (lf 39660179)) (node (lf 31989781646) (lf 34136414236) (lf 31989781646) (lf 31989781646)) (node (lf 59089553) (lf 15421670991950) (lf 59089553) (lf 59089553)) (node (lf 128635) (lf 7329775102217224) (lf 128635) (lf 128635))) (node (node (lf 15482395) (lf 7258445358575632) (lf 16798721298494) (lf 15482395)) (node (lf 10915272581735462) (lf 17478142417950) (lf 10915272581735462) (lf 10915272581735462)) (node (lf 42571) (lf 16383592684558) (lf 42571) (lf 42571)) (node (lf 220445) (lf 12941557517324) (lf 220445) (lf 220445)))) (node (node (node (lf 3936775) (lf 211285) (lf 16787446980628) (lf 3936775)) (node (lf 31052357287) (lf 12802238986264) (lf 31052357287) (lf 31052357287)) (node (lf 7473132551373956) (lf 7189592200469548) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 62247653) (lf 16383598976038) (lf 62247653) (lf 62247653))) (node (node (lf 6316368399) (lf 14044983498768) (lf 5992772710976548) (lf 6316368399)) (node (lf 6588484109) (lf 17479751463960) (lf 6588484109) (lf 6588484109)) (node (lf 31864494789) (lf 15420053557300) (lf 31864494789) (lf 31864494789)) (node (lf 66969295) (lf 16797534316612) (lf 66969295) (lf 66969295))) (node (node (lf 4974933053049678340) (lf 30115978286) (lf 8175716430542890) (lf 4974933053049678340)) (node (lf 5514450355327091730) (lf 34138515484) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 32940337813) (lf 28355616776) (lf 32940337813) (lf 32940337813)) (node (lf 34291182814) (lf 7331286930716680) (lf 34291182814) (lf 34291182814))) (node (node (lf 10069194215795726) (lf 34129066000) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 92825) (lf 7190414955148318) (lf 92825) (lf 92825)) (node (lf 128715) (lf 28358769684) (lf 128715) (lf 128715)) (node (lf 207143) (lf 32779558924) (lf 207143) (lf 207143)))) (node (node (node (lf 3359904261) (lf 220075) (lf 11704364717092) (lf 3359904261)) (node (lf 14103628297) (lf 7469964983286808) (lf 14103628297) (lf 14103628297)) (node (lf 14112034373) (lf 7471891813004332) (lf 14112034373) (lf 14112034373)) (node (lf 64869095) (lf 16795916888106) (lf 64869095) (lf 64869095))) (node (node (lf 27829026447) (lf 14594741413912) (lf 16377276031012) (lf 27829026447)) (node (lf 31720821924) (lf 11566088993820) (lf 31720821924) (lf 31720821924)) (node (lf 32132931275) (lf 17482175256630) (lf 32132931275) (lf 32132931275)) (node (lf 61984976) (lf 18269870088) (lf 61984976) (lf 61984976))) (node (node (lf 40185491) (lf 14044994508858) (lf 16792815695920) (lf 40185491)) (node (lf 8201201173) (lf 30117236764) (lf 8201201173) (lf 8201201173)) (node (lf 111315) (lf 16383591111688) (lf 111315) (lf 111315)) (node (lf 220075) (lf 19075177484) (lf 220075) (lf 220075))) (node (node (lf 30241275537) (lf 17477333438480) (lf 30241275537) (lf 30241275537)) (node (lf 12944407090330) (lf 34150104094) (lf 12944407090330) (lf 12944407090330)) (node (lf 48671) (lf 58540080) (lf 48671) (lf 48671)) (node (lf 199987) (lf 21512085518) (lf 199987) (lf 199987))))) (node (node (node (node (lf 99973) (lf 207165) (lf 8316450161850382) (lf 99973)) (node (lf 5263725831013024772) (lf 7471475738044432) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 49638061) (lf 7260372725164072) (lf 49638061) (lf 49638061)) (node (lf 58947) (lf 15348377084964) (lf 58947) (lf 58947))) (node (node (lf 27022144137) (lf 209263) (lf 16790411339818) (lf 27022144137)) (node (lf 5372023466279846922) (lf 15416288106520) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 29180138121) (lf 15417367619630) (lf 29180138121) (lf 29180138121)) (node (lf 28628523) (lf 28369255484) (lf 28628523) (lf 28628523))) (node (node (lf 9575653213214728) (lf 58820124) (lf 22296420390) (lf 9575653213214728)) (node (lf 8468057615) (lf 14591099686940) (lf 8468057615) (lf 8468057615)) (node (lf 59089615) (lf 7473269960645704) (lf 59089615) (lf 59089615)) (node (lf 32943220916) (lf 16239307053064) (lf 32943220916) (lf 32943220916))) (node (node (lf 21649238665) (lf 34146977364) (lf 7331843665856572) (lf 21649238665)) (node (lf 64322229) (lf 6415396690745374) (lf 64322229) (lf 64322229)) (node (lf 23368217) (lf 15346760698894) (lf 23368217) (lf 23368217)) (node (lf 206101) (lf 11429454825484) (lf 206101) (lf 206101)))) (node (node (node (lf 9705989) (lf 203083) (lf 6625951826855956) (lf 9705989)) (node (lf 8034429470852228) (lf 17482165295120) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 5839625836689654788) (lf 17481634713640) (lf 5839625836689654788) (lf 5839625836689654788)) (node (lf 8530729332999330) (lf 14523743888422) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 3896777227) (lf 219517) (lf 15968193531964) (lf 3896777227)) (node (lf 88621) (lf 6556820569615384) (lf 88621) (lf 88621)) (node (lf 14649955853) (lf 7190143030029364) (lf 14649955853) (lf 14649955853)) (node (lf 62245581) (lf 31733897278) (lf 62245581) (lf 62245581))) (node (node (lf 47003283) (lf 12804414010408) (lf 8601226896791590) (lf 47003283)) (node (lf 6589010449) (lf 14042147085340) (lf 6589010449) (lf 6589010449)) (node (lf 108227) (lf 29966211080) (lf 108227) (lf 108227)) (node (lf 66975419) (lf 11700580930568) (lf 66975419) (lf 66975419))) (node (node (lf 49100435) (lf 10877012555792) (lf 8601235755161704) (lf 49100435)) (node (lf 48064151) (lf 7190002638284830) (lf 48064151) (lf 48064151)) (node (lf 6237280849675981850) (lf 28361959444) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 217375) (lf 12254897001484) (lf 217375) (lf 217375)))) (node (node (node (lf 18632199) (lf 218453) (lf 6909076073117716) (lf 18632199)) (node (lf 8104385361822854) (lf 14588952197144) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 101959) (lf 17478146087980) (lf 101959) (lf 101959)) (node (lf 64346853) (lf 29975142442) (lf 64346853) (lf 64346853))) (node (node (lf 4866635141830415366) (lf 30107574288) (lf 8174203796737060) (lf 4866635141830415366)) (node (lf 14642600461) (lf 15420046217240) (lf 14642600461) (lf 14642600461)) (node (lf 15146256012484) (lf 17482174732340) (lf 15146256012484) (lf 15146256012484)) (node (lf 34288291503) (lf 16248993536104) (lf 34288291503) (lf 34288291503))) (node (node (lf 28635902613) (lf 14182431890484) (lf 16240641866794) (lf 28635902613)) (node (lf 5516420955310408722) (lf 14180660309020) (lf 5516420955310408722) (lf 5516420955310408722)) (node (lf 7755433910044820) (lf 14525078206472) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 197891) (lf 8597924335351816) (lf 197891) (lf 197891))) (node (node (lf 5155429569463331854) (lf 6414432739015696) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 8471737907) (lf 17479753036830) (lf 8471737907) (lf 8471737907)) (node (lf 113245) (lf 15972888006676) (lf 113245) (lf 113245)) (node (lf 203051) (lf 13494268229644) (lf 203051) (lf 203051)))) (node (node (node (lf 9808654857) (lf 207203) (lf 22053682212) (lf 9808654857)) (node (lf 31317118629) (lf 6133646028722200) (lf 31317118629) (lf 31317118629)) (node (lf 14112034313) (lf 7472853885685804) (lf 14112034313) (lf 14112034313)) (node (lf 62770887) (lf 58489904) (lf 62770887) (lf 62770887))) (node (node (lf 7259959083474570) (lf 26213891100) (lf 8315765919867940) (lf 7259959083474570)) (node (lf 6589011495) (lf 12528165338140) (lf 6589011495) (lf 6589011495)) (node (lf 32132404879) (lf 15421664700470) (lf 32132404879) (lf 32132404879)) (node (lf 65923827) (lf 11014210853896) (lf 65923827) (lf 65923827))) (node (node (lf 48049811) (lf 30115984442) (lf 16799258171440) (lf 48049811)) (node (lf 15717393941) (lf 30118287388) (lf 15717393941) (lf 15717393941)) (node (lf 111255) (lf 41991692) (lf 111255) (lf 111255)) (node (lf 206089) (lf 11702186289164) (lf 206089) (lf 206089))) (node (node (lf 59064985) (lf 6556132301101072) (lf 59064985) (lf 59064985)) (node (lf 8809037429298330) (lf 6556135522326568) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 114335) (lf 28369305660) (lf 114335) (lf 114335)) (node (lf 212277) (lf 16789064443918) (lf 212277) (lf 212277))))) (node (node (node (node (lf 99975) (lf 222127) (lf 16236883770382) (lf 99975)) (node (lf 23264053893) (lf 7471613176998928) (lf 23264053893) (lf 23264053893)) (node (lf 8471207455) (lf 6556822717099048) (lf 8471207455) (lf 8471207455)) (node (lf 124645) (lf 29973576740) (lf 124645) (lf 124645))) (node (node (lf 7048439726935172) (lf 213369) (lf 26348652592) (lf 7048439726935172)) (node (lf 23533541003) (lf 7189589516114968) (lf 23533541003) (lf 23533541003)) (node (lf 7614145052117128) (lf 17479220358190) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 62248619) (lf 15352409923644) (lf 62248619) (lf 62248619))) (node (node (lf 28093784713) (lf 13424498599966) (lf 8315766188303398) (lf 28093784713)) (node (lf 5444222897855679502) (lf 12392604915740) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 54893257) (lf 17483253721160) (lf 54893257) (lf 54893257)) (node (lf 64874167) (lf 6625950216243208) (lf 64874167) (lf 64874167))) (node (node (lf 42283657) (lf 5569595485728784) (lf 8598481070491708) (lf 42283657)) (node (lf 25414683285) (lf 7259821627168798) (lf 25414683285) (lf 25414683285)) (node (lf 56994457) (lf 12938342332430) (lf 56994457) (lf 56994457)) (node (lf 217369) (lf 12941289080844) (lf 217369) (lf 217369)))) (node (node (node (lf 18106885) (lf 218445) (lf 6626089265810452) (lf 18106885)) (node (lf 5298136284355380230) (lf 17483239041040) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 28642218693) (lf 7473265665678376) (lf 28642218693) (lf 28642218693)) (node (lf 27576901) (lf 28363488294) (lf 27576901) (lf 27576901))) (node (node (lf 10346570253) (lf 21915252752) (lf 27959271486) (lf 10346570253)) (node (lf 14642600491) (lf 7471614250740760) (lf 14642600491) (lf 14642600491)) (node (lf 14649952781) (lf 7190417907938356) (lf 14649952781) (lf 14649952781)) (node (lf 122479) (lf 32807643198) (lf 122479) (lf 122479))) (node (node (lf 7121154581) (lf 30108894760) (lf 13491852304426) (lf 7121154581)) (node (lf 10699422554935312) (lf 34136939548) (lf 10699422554935312) (lf 10699422554935312)) (node (lf 15725791765) (lf 15344343197704) (lf 15725791765) (lf 15725791765)) (node (lf 32299581) (lf 14311925768200) (lf 32299581) (lf 32299581))) (node (node (lf 8194894349) (lf 12388846811152) (lf 8194894349) (lf 8194894349)) (node (lf 16929599868054) (lf 17478947727390) (lf 16929599868054) (lf 16929599868054)) (node (lf 128733) (lf 14522128550932) (lf 128733) (lf 128733)) (node (lf 199973) (lf 16240641856524) (lf 199973) (lf 199973)))) (node (node (node (lf 52236935) (lf 217431) (lf 14313536388116) (lf 52236935)) (node (lf 6587436581) (lf 6062590089247768) (lf 6587436581) (lf 6587436581)) (node (lf 5876288089845695494) (lf 15417367095340) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 64342693) (lf 28364536874) (lf 64342693) (lf 64342693))) (node (node (lf 23526186631) (lf 26212317208) (lf 6626366291203108) (lf 23526186631)) (node (lf 14645746189) (lf 15420583090200) (lf 14645746189) (lf 14645746189)) (node (lf 16247379040964) (lf 15421664176180) (lf 16247379040964) (lf 16247379040964)) (node (lf 62773969) (lf 16799286225004) (lf 62773969) (lf 62773969))) (node (node (lf 14592728181394) (lf 30112040500) (lf 16241715602480) (lf 14592728181394)) (node (lf 32664020627) (lf 13768878748700) (lf 32664020627) (lf 32664020627)) (node (lf 48729) (lf 29966236680) (lf 48729) (lf 48729)) (node (lf 201987) (lf 7331836686534664) (lf 201987) (lf 201987))) (node (node (lf 7821947101064334) (lf 17475991256080) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 5658706694147429402) (lf 7262020650440734) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 47693) (lf 16795911120916) (lf 47693) (lf 47693)) (node (lf 216365) (lf 16380497262604) (lf 216365) (lf 216365)))) (node (node (node (lf 4758337233298133508) (lf 207209) (lf 16789606033444) (lf 4758337233298133508)) (node (lf 44386953) (lf 7189177199251480) (lf 44386953) (lf 44386953)) (node (lf 14114132489) (lf 15420588333100) (lf 14114132489) (lf 14114132489)) (node (lf 8671741968485542) (lf 32804497456) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 2285640201) (lf 26219669532) (lf 7331290688813092) (lf 2285640201)) (node (lf 8468586023) (lf 14177439071260) (lf 8468586023) (lf 8468586023)) (node (lf 8389164252630158) (lf 17481639432250) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 8813030826419378) (lf 7328125834763272) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 6414433838244998) (lf 30117283400) (lf 8386823738390578) (lf 6414433838244998)) (node (lf 15717386773) (lf 34145344540) (lf 15717386773) (lf 15717386773)) (node (lf 114375) (lf 28364526604) (lf 114375) (lf 114375)) (node (lf 203021) (lf 16787446966284) (lf 203021) (lf 203021))) (node (node (lf 20003) (lf 7470925982226448) (lf 20003) (lf 20003)) (node (lf 16021045) (lf 7470929203451944) (lf 16021045) (lf 16021045)) (node (lf 15491736383648) (lf 41991742) (lf 15491736383648) (lf 15491736383648)) (node (lf 210231) (lf 8314800894396430) (lf 210231) (lf 210231)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x604856e91484618f9c5ae77958131b586ae102981232d846211a85d20239e9e78286fa1b79ece9189e8d604c6ae0649ece3c1879679c8ece7b18c861b592867af981277960b33a39e9d604c15225fa3ee14c5287102809633084693c1c1927b39ec61b59e7e102a40a118845e7af8c3632a801e0239ec277989b2782897e8f986ee4a18dd27a3876a8e04ecf0649ece7b186d679f840a3498d2a34b9eca79c8796902845e7af80221589de626c864a25fa3e51e5dec61b59e7e10285c67a79de61b886fa7a39e0a023826611a8c3e32a8cc27d186ce7b09ebe26c876a14e897e79787967ac41937b186d679f840a32f846211a802600b805a025808e7799ebe26c9e0a25f81923498d2a34b9eca79c85c67a786de7a38df290486ca31b853a1da8cda7ac9e5e7b0879713385fe60441937b18c8a25f885232f8d6244391123b08ece4128f0621e8a7a0a481920549e721719e9e1b7a0b27a346af8fc87967a386ae79f85027b084e67978cd212ea3fe91a84818ffc4e679787567ac528f9169e7d4a2caa638b4fdf7af9de67b189b225f92893aecec23e64eb7102846e3309ebe32d9ec679f9de626c897e4a3a3e51abde7e1aba3fe79c4d5b7ac8eba1d58f9612046af1ab850237646af1b5a45e15b84e6797a3f21e59e8e12e840a35285621929dfe7ac80a61d5847e3e48f963ac8eba4108eb63f790e61ab846e01680960239de67af9e0a053885209680191abc5027b084e67978cd21e59e8e31c8cb63308cbe7b19ebe7b388523798c321ab8e0e356800621e645f15b9e7e102802211ba4537798cb616b9ec58fcdeb279f85fe1399e5d1e5c6d6102a3f2782808e914846e30f87967d163f78fd9e711e5c2661b58795915cd2e14a645312e9e7e15ba45679c84e68f5a45e9149e7d91ede7279f85f27ac64578fc9e0a099808e1b5840a91587961b0645715b826602384ba79f840a1519eb29158c62015809a13985027979ec217f8cd291dc48691ac67a919cf924558fc5915c26602386d61029f461e5c7960ad63f31b5a3f279ca45617184427a786fa91964571b5840a9158c3a30f8cbe7b386fa7a787ce1b3804215964571b5840a11b8022009a4561b38c5615964571b587ce7a786fa7b3878e91b6433779802279f840a16985ae7a79ec61f3a4318fcde7e8fca3ff15e9de58fce4561d4a46a1409ec214484e68f59e5e12ea3fe32d8cc28fc9ec67af897e77964733f1867d8ffc6d691b9ece31e8cd2102846e009805a02586ca7799ebe31588528ff896625f8d7a7b1646f1028cbe37c846e00986c991ac6d61108e0a919dece918cdf2387645f3e98eb2916cfc619e645714484ba79f84e61409e5e8f59ec233484823e58eba3eaa453779a44f054857a149644b3e5a4474568fa9910c25a1a74ec73b18fe590fc37e054858e207852690b902190ec85a0258cc22286437216809633088a590ccd3e1594f2f3b38f2d90bd1563e9642b3e5a4274568fdd26fc03215849b326f8b7a26c64234368f05907cefe906d13641264173a39ecd904cdf21b3640f3a39ec5902c40a0258cc2119640744d8f81900cc8e01d84354a2d8b64a286e6791846e1189e7e14084e64a19ec18fecd5205985658fdc7ce7a7528f0568d024a2846e30e8cb6158864a37452878fd9e5e34084ce8fe98b633485ea4a1928a4a3802601680960239de68f99ebe7828c7e8ff9e721928dd98ffc1523bd8eb23e48fa612085261d486921ea86c27a34ef73bd9042064829221e63fb133879a5fd50eb3b090ea30c63f7797928a627a3d6180860677f9eca0568d4a15863f331c8cb67b18d2e14aa3ef3588fa645591058fac6c21b1802630f846d8f9dde677f824608093f58f8d1763d863df32e889907ccada3da914642e41ef07b803207c60b337c872238960737919e9e1bc9e09799de6681c86fa8805e6f1bd86fe7805e671bd86fe82c5e5b0288cd21215e4f7969e4e79985fe79b5e5b8f79e5a17c9e518f7c61617b9e79453c15a34f8569452ccf234d8db53b7cbe22fc8e9a2e789f13b6d14a4538eda3b7906a3d0890a2b483118f6d13241a63d77979e7e17b9e718f4cbe229a8b362c55e4b13384be7924e772f88a1e25589f5249cbe68eb491324989122c54e7339d8e7231b63cf8e183ce8f2c36601563c723188ca12d54c317a819e5304d433518d422ea54c353081a653663c345990a18efcbba2a1a3bb0e1a3b742991463d463b32538985424cede42463ab2d08be2289a3aa2de8bf58ebc8c227f63ab2308be228989f58e9ce6e3a84a3b2f88a3a2f38bf58e8c95626a639f79d9e5617f9e958e6ce6e37e86cd8e5cd4a15a63930c5a38f3d891763cc638b0d687fa1f1509b1f4816215947e3411915a42647df1f88ba61f763870ba83620f3638319384b58dfc36a0f04b531a4876104bc12e2504abf2998abe2d48a898dec2da0e863773178c3a023846d8dcc40218987b214a5f4709986c9790c3fa10b5de3790806e0189de1790df460179e41) (ReplayFast.packedGroup 6 0x4a3871a0049e460fe9ac66b28cae903842610ba0723268c827d19ebe7b0877221680922a98912229640f0049e468fac06e77963d70fe8c961bd842909ade5e79fa3d609a870e1c6a3ea7a763f7053820206163d73e4801279183fa1d4a3d611f8c0a000a452921842d82cc59e779426b7979e7e1058012791826a1b086ca37c9ece8fd801279187aa0fea0b279c87ce3a19e9d82ccfa63e4852a1498c1a002848522ac7aa0049e460fea45679c87ce82c426b3e99e7e105801279183fa0108026014825609b8266782807609aa48e1b18c3e3158dfa37c9ece32586fe10c8f8644a8f2a924a49a15988aa7a785ce92548ab903801279186fe01d9ac66b29de60df829a29e8a7e7af86ae22a649b0049e460fe8fa679c852e0549de5925ce827b164930049e4615b85721599e71923c012791a48e8fdc59a15ca3f5923c7aa0049e4678280760fe852a79c87ce81ca48b921842509ac012791826678280763e98f927979e7e0fe8c0e3068482121800a09a87aa9169e721f39e9e81c859a10ca4873df915a3f28679916c3fa15c852509ac266782826a09b804279f84161b18dfa37d8df29169ecd91dc56a79c645b0049e461bf801279180760fe8c0e10c8f7e4568fca3499aca9169e7215c85267ac87b220e9e9e2128e9e0f0977d916c56615b86798f5c01279183fa1d4876a79784be120528f1c6876e09a86c943ecb3a2c54fdf2a982c51a5c0d212c40131a584e6004401714b801630c4eb344d90f9064c3720db8055004c69612ea45a91d9e72797a3d61409ec233480129218eb24a34013004871206486961409ec21e3a46e3949ecd356c4021eca43d064e47679c8d2e7b185d27799e9e1a5843e004871291da3d679c84020649eb21eca43e78287a209982b5004de5e1a585027b08cd291da3d679c840212e9e8e0048d5a3ea401379786961409ec2334a4768f59e7291684ba0648fde100852a1498c260028012121a42a1aa64871008f923e98486002852d3bed15a3be648345d91393abceae006647f080867591ec60e19e64771a5850237686961409ec21399e5e33483fe91684ba79fa47a77f80a6180a47591ecd4a1a58502102815a19285621728ddd917c37e207645b79fa4538fb9e9e1699de590cd136443499b1028999904e4661a163ff2148c9229f88798fbc84a78a49a7102808e1cf846d266c72611b46af269899a2ea469779f840a1a5856e1ab846277985a61c99e9d1abc6969149e7d1a5c6967a786ae8face867b34f474558fd93b8cee23d163e73f891363eb637730c910645590e11e5c7963f658130328b15445c85a22a4ec30348b151e5d15640846971c986ae7b381924a19ebe3248ec232d9ec677989b225f98b61719e721a58d2e100815225f87953b0c6ae7b392867af8c92214840a118846a17185d2016808e79c86967799ec678284020548d2e25f8a7e14b887a3e9915641046af1028cbe1ab8ec27a787421718461439c0c612b4f071a08efa3bdd15a3f24ecf12984aa00c8c4a15a4ec31ab8eb632f85ca1028ec27799ec60648096113808e7af89b2782897e0df968d3adccbe1028eb51abccbe10286ae3adc73611846af1ab8eb61784ec31cd84693adde721ab9ec634b869610087424a19de67af815225f8c8a1e5e3ee14b46af79c8cbe10285d27a786ae1ea87b67a38722904802611a46af1cd86ad1a5de7279fa3d617d86960319dfd1abdde61749e9e79c840232f8192102846a007808e782a43e1a5de7279f840a17aa3d617e84ae33c9ec9064c40a1b598121ab87aa1a58eb615b879611a80263b09ece064a41217285d27a39e721ed9e9d3b0c6d61a5840a1e5846a0239e0a779805a3ad856e4a19ebe214981232486fa7a785c6174a47a79c9ec63b3815225f852e90b8ef51e5dde63ad856e1a58cb61e59e727b18cbe7b38ece1158c7230d86d64a19ebe21498121028072054897e35891064438eb23b08fa6412852e21e85ea8f58a7a29f84ae78280360b14eb71a586d679f840a1188cb67b1a3e63c1469744598121ab87aa1b5840a1a58cbe11b80269049e8e3ad9e723f7c7ba7ac4eb710298121ab87aa1b58cbe11b80269049e8e0239e0a77980960089e7e1598d3e7b185ae3f746977b386968fa9e8d1a5c5027b08c7a1399e5e334911612e98121ab86d610286961a486ee782808e11b8cb63309ec67af88523ad9e728f58d2e1208c323e5915a4394eb71b5a37602398121ab87aa10285669178eb58fad11660486ae1ea86d61e3840a8fa511760486ae1ea86d6102856e4459e7290c9e8e9129e9e1749de67b1815234ba3fe1d486c637c8e0a7b3644b1ec9eb190cd11679c856e60486ae1a487b67a785d27799ec60548d2e8ffde7212e84e61409e5e8f59ec23348482912852d445d8121ab85c61ff9e9d3b5ced644563f34558f91604c3fe79784e61009e721b5840a604879632d85ca11858131019e8e1009e72102856e90c845d1e5c1923c187967b346af1b59e7e10286ae)) (q (ReplayFast.packedGroup 6 0x1f190124598f660e851634599161797c6921c15e4705e80e67735e0b42890634599061429d1464295dff2a2830e4a3d0a24598f35449cbea3a750532a290a64518f520e24f734378f713d3d1663d34fe70e28fdb3d891763d24f9b0d983c110bc07e10b4f932f4887e2ab4ee703d8f924558ee53e0ccfa33d8b1522ace6e1a5ce463a7452b22a8df20148c6d108c40e33e869509bcc56317826e1b340070049e4679fa0b23e69e7e0049e460019ec2136a3723df915a3f2801717a8679001cf9a0049e460fe8f820018c72329843601f9ebd001cf9a3e0a4523f69e0a10880167a3801279183fa14a86aa00184363268c967af9ece1ce928914ac0167a38de23799ece11fc73a38744233e68f820049e460fe8fe644a8fb21088c0e8fa8435108cf9a11f9e5e108a45279f85ea0049e460fe852a79c86424a39dfd3f6cf9a3e0a45217a80167a3801279183fa01d825a90084367b18c0a3038c121aa8fe644a912636e8d827b24f833e6a3ee7a7a4523e09136409881e3f69e0a0df9de53f6e3ee7a78f9a3f68f8a436905211f9e5e13d8ce60049e463a19ece903873a4a28e2e3489ebe29e88da2148c9a21d4fdb3278ca29059ec53d0d0de3d0447f79f801279184be0059e8e7ac875691485ea0fea3723de91563e48fda11f800e1a74fab2c3893d3e9cf463de44239149e7e7ac85ea0059e8e0049e460fe8fa677f8422797864e1909eca79c8d3214a86773ea915a3f28681108c75612f86763f39136108a4494a2ccba4a24fa779f85ea0049e460fe8f9a8fb9e9e9158fce3f191364558f823e9911a8dc84be797a07279c86467b2a40e10da45b3028c0e3604f9b0059e8e0049e461b68f99915de7e17a8681914deb20059e8e1eb8f9b8fb9e9d108cc1230283fa3e68fe212084221a851233e691364488d81912c3fa3e08f9a10b800211f63730049e460fea3ea1094ef73bd8f7d6b2ccae35e5ac70588ba940dd03644a8fb126fccf235289be12d50e332e8e1d40acd3218a815614b4edf2b98aea3b74fdf44a9029374cbca2ac4aa7214897e21e491390b8f7922ac4161c68df21b247734369051154e3f23de442b30f8c5635e433b3378c6d052c8ca0154017105801279183fa6b19aca79f801612e84be1369e5e7b0876a33984b200c8036033814a1b086d21b587161c68c3e3158df67829ece924807632584363e28d2243688da24490527af826b2148a7e21d414b79f8012791801612f9e5e12e876a10584da7b08ce612c80c677f80ce034803e00d84aa17a83fa6b19aca1ea814a1b286d61c5870e1c69e0a7a79ece01d8c9609a859a79c84361548f7a31b91563278fa622a9ec509ac3fa15c81561498fae44d8f8210d414b30f8df61ad8b161e98b4a348401779f84160049e460fe826a1da814a1ea8dd217aa44a79c85720ce87728dc84b27a784f61c38aa67b0842a3788fde3de91563e990e291680160559eca1939dfd3f7c01279183fa3f7442b0049e4615c85ea10583fa7d1842a7829eca01d864e10b9dfe3de81564558fa614947730049e463138cf23399eca7b08c8210a433b1ea9ac66b2801e00d80d203380c61dc9dfe37d8df21ad8b160ce9ecd912de7e09a814a37485ea0049e461f3a451374c7aa1da84160049e46374877212984b613d8cf27b09eca320842a79c87ce7a79eb2166860e912442b105801279183fa15c85fa34c852a3eb91363e0842a10b86d601d9f4678247731da841600d80c61b29dfe1c39e9e1dc8f7e4568fca0049e461669eb218286764a3c2027794dd31ea876a1059ac66b28c4e31586be37d8df21ad84b67b3801e00c80d203380c62c59dfe0ce9e7215887ce15b9e9e7ac860a912433b0049e4632583fa17d857205585263eb91363e0842a1bf9e0a0ce82b5052c26a1da84160528dd231384b612a80361e686c1374c4161da86c61b480361e684a5052de7e09a814a1da928e105a45637480361b086d21c38c567a7a492912645779f826a052876a4a384163128c4e92486c61c3a44a7a76073055a071374de7e09a876a4a384160049e460fe84b213d8dd279c85728dc9e9e1c386c61b08df20999ece78280761bfa489005cd3233280158dcc01279185721da84161dc8f7a4558fa681c815677fa3827b29eb234ca371374de7e09a814a1da928e0049e461918dd2914de9e166a449374c4161c386c631585661738dd1912e4861dc414b1da928e10580127918032010814a1b086d21c5870e3139e0a7a784b601d859a1dc8f7a3e0915644d8fa63bfa07279c864277f9de68f5c37e8fd60730049e46912a4594a3c41617a928e00c804212d8c4e1b4528f17a84164a384b600d80c61b49dfe31585f691d528f17a8c4a33c856a7b285fa79c426b79f9e5e09a85fe7ac426b79f801279183fa09a91563de87727a7a4522a98fdf8fa842d2a9c70e0049e463259ece37c8c7238747730049e460fe87f6166a3d67b3871a1dc9ec6323842a10ba072016807e0998fde7af47731058df2) (ReplayFast.packedGroup 6 0x22fd15622f4eaf4558ead431d1564465033455903130cd0ee30c4b6f4348b6d430d0d62db50bf4328b6d42ed0ce2db4adb42f8ad941bd0c62b6505f42e8ad9416d0c22b6495341b895122fd05a22f4ed341788bd006ced20064ebf3af8019122ccd20ff8489958c2da0e8cbde0e84aab2ce8bd22aa63af28aa3ad3e6cbee3e664db0fca4d98ffc07a8ff502b1009029439c40e439514f104914d91bc72291b63c7103a3c58e9cbea8e9639b105a3998e5c4128e5446f102846d11ac40a11a489b2168899229c85a2294dff29c8dfd426c412426427329d8271118c40a11844671028465117c40a11744b310384b112dc40e12d455b1048559300cbe23004bff2f88bfd2fecbe22fe4bf72f88bf512bc40e12b44ab10384a9129c40e1294abb29a8ab92abca6a2ab4ab729a8ab5258c862258489f216889d228c85a22849f72f989f5301cbe230148d721788d515ac41215a455f104855d159c4121594563104856127ecbe627e49f32f989f1280cbe62804e9b2fa8e993a8cbea3a846cf10586cd1b4c4161b446cb10586c91b0c4161b046c710586c57d1c4167d143cb2fb83c90efcbee0ef43c32fb83c10f1cbee0f14ea72fa8ea5914ce3a91463fb104a3f928ecb4228e63872fba385957c2de0d364fb285a4f90f3cbee0f3655b2318b15955c39e2d989cd954c23e050654f0b58765952ccde34865472f988c22c565437769f5e1349fb594fd0123d95ebf2fb9ebd90cc91a2c55cff29f9cfd412cd6290c904994ecbc60d6880a0e2506b41a91323cf8305428d0a24598f360c16527384a52541fd0de41f64a72f8a4a5418c8b28ec8906418907594dde0a24065332cc8e06939a52f9358e5994ac1b206e8055939cb322f1a4e5949cbc62059051948e3ee0c1651f2f782d20e8649f102a49d245c916050651b09d8305419d1464194f5f40f8f5d945c0ee4fc63af369a3ad944c4ca1d94fe344d8fe1943cf523ce8305942c17a7c764bb2f883de92e637b03aa379941c66e11da10193fcd0239664fb34180ea21a890d1a5cbee1a563af2fb81de8eb4a872998a85931c17a0e3648b0a09dfd8ded3c208a90664518f197acc8b224258072f0a4fd414c29241458033da90061d94ecb00690da3b257ff3278c6d5fec2d20c357f703883155fbc2760e248ab2fa88a95f9cbde210a3795f8c8c2922570f05e9f593c5cf4e3c5560f8f68f3d42bd0de42b508345d90812b0c0e203a951d0c6c4127ac43070c68ac20c1525f2fa925d53aca662c882923838bba2a24aab29a8aa93e4ca6a3e453c33418b2a03a88b22848909497cda23a8525b79ea22e130a1d13f0cb269314f6311d8765249ca2a2494e9f44c8fc1374d8022f897f65f8925a497980639183ee0fc83e293d960e53a93c25c38e9e3a997ee0d682d22e58e662028bc693ea4e25fe97fe3d891763d2a4a20e297e63748e167b265032f1827e928a3ea0c364e7299828293964ff05e838593ecb362d197fe93894e993bc2922ee8e0e41457f7583a4ee5fb97e21e097e61fe879253a835a60097f69388b365ff64f72f888a993ccbba0a082d277f64ef5f898022f888aa60164eb2df8b821f964e73818a8979fcbee79f64e32f18b32381a071920cbe292064df27a81ed7b0cb822dc9ec1936cbe292e64d78f0913d040c1120408055933c35e92c64cb398a4b31d890031f19002404d1664044fff45d8ffd920cb462ff4dab36a97f18f7e4823ff50b745d90b62b657f338e8e4231b57eb2f88a522d08bf5423d13242357e35fa960e8f797e292c970e0b6a4c95f8e4b25c38bde0d582da93393c26008be20fb94ea60197f23cc91763d8a37a210883a5f897ee368a3a55fccb322f883160c380e60a097f25ff8a522f28bf5934c0e60c564cf0fc980192cc3e260063df58397ea92c970e0b6a3de932d8022d18b3653aa4c25ff64c70a0830d8f7d8025fdcbe2583925e2ff8c062f28bce2978a525ff97f64f097f2381817a21a9f2a8f79f192d4ce362d464b358397ea92c98022d18b3653a97fe0b5a4c32ee828292fce0677f64bb2978c0192ccbee92c980592dcbee39ba49a3a764b36008bfe2df8b823a78b120f064af8a285ee8ae638b1a4a38992aca722ea49ff28d89fd929cbce2918bf5374c2760a08dd25ff64a309f88160e2649f32a84618dfcbee8df649b2c08b128df649729a8dd13ddd03e3dd500745190053ced1463ce64933849dfd923cada3cc917642d648b36789f1921cbea0f08ba63a7647739a8e6631b645720ca2f1914ca723998dfd912c62a8b64eab2fa8e6e3aa4ab329a8bd22ac641729a8ab12aac87e2aa640f29a8aa98fbc38a8facf4e3cd63730d582d23f983a182ce38e0c341472fa8da23a94143050801e0514daf36a8dae31b57fb0d78bde0e8839e20f81a25f88db25fe60730a0905329990517b3cca238a5ecb3628d9231b5ec72fb9ec30bd83c17afc36606c83bd77fcb262999dfd7accd3e1585e8f07f838579fc2f68df5e732f782da1a4883a))) (q (q (ReplayFast.packedGroup 6 0x2bb83c1637ca2e8d958bb9118fc9625c35a2f1880a0e3552b7b59dee0859fdd546d89654699120f8952a62e98ce2cc952a8ee974162ed52a2cc83e25d082d20d583f294098ba64597424ff82d299a8f328f8a68297e98dd8eec3560b4a4f9637d8a69a698dd546d8969b283f20f8a3ba52f83564d1a4be545953293d8e4654691263a98b7e35f8da236797ea5449526547819e20f88b2284a63992fcbba381953238d8b220b68bde299a4be3d98f6a8f090be4178a8222b8866963951e2d08a5293f8939963c8ae22c886a549952228b8d9e38b64bf0b6a68297e95129a695198eee6ca0f883f28ee98950c2e3ee0c263bb92fa6de0d5a3ba96366df0a0974a939a4f642ca6d65cc64bf0a08bba9b6a4be5cb66db0b4a4c10b2cf5a40642bf0b280260af6517038a5159b4c35a94864930b5a4919b2d52e625a6d20a0991a93988aa9b290b19b5cf5e94e66d362582822ee98d292fc2d692f66cf29382458e3e38e97e6593008813593ec78294098b97a3c2d20d58b260a08bba93e8a8a42790b28f88f5e7a3839d963d406938a4f620293ed955cb1e96363bb0b483568eea4e695581fe964668b9a28f4943ac17a05b88724158019254d0ea25466cb3d7a53a63866c7352864615866bf202883a451589759683f20f8948e62596559aeca2e3698dd9625d5e24dda6ba590a6be591965e39191263a98b7e35f8da236797ea58e9652592883e0678a1222c98969b0e5c227566bf93d965d9aece062ed8b2657882d24dd9dfe0a2963e9ae96469af965d9aec2d29aea5f99afd5e20b4937639b8ea2368963a9a0a6bb3da8f3a99a66b72de8bf599ac79a99a83159accda69abca2227e66ab0a298b5625c2d262566a72188ba99a8ccbe386669f06a839d9a6cda28e948df2378e599a5cd9e27c66933678ea5625e51e0ea835e06798959a3cdb23a9668b8f8a5f99a1cb120f36683210819e0ea667f91d8e9999ec35e99dc83e0e9667332ba66f34d8c6d99ac0e2374666730c877221c666339b87e5997c1a2089665b068839d995e47644966534158f8d993ccb2228664b38d8e5998ee63a27543a30d583a1991c8d62c5658b068a59d264ca829628991990cbb28eca58a2a0663f398903998ed0963dd83a598dce2298cce120a4a62f205a0b998acf4a8f890822b4cad20e766273138e1d988cd1e2948945987cb22949661b37b8e1d985c8c227c66132539039983caea2c4834d982cba226d660722ca43d075c8a632c89b5073c1ce075805540fc0c640f63a3288a3a1980ccc24454ad32b489cd97fc1aa0eb4447111805597ec83a0d7a561796cb3679665f72d08a5230165f33d3838597bcb0a28065eb3ce9159979cb120f0490b22c81a2242915993ee4fa2a2490b4198909978cb422ff65df2ed828a3848a8996acb2e3808aba219a5aa24165db0358941975c98a41e8f55974c136973c0360ad65cb39b9125971c9d2970d08e3db65bf02289b196ec11e222893d96dc36a0f365b3020813596bc0420ad490f2439e0b7828a81456cf6a422915996acad20c565a735089ee25865a30b58315967c8b2273659b022889d459c2fa4596593964909d8eecbc60a0a3ba93965970b483560e765938f8839d963c86a2a18982962d07a42a658711c850d94dcbb221aa5362a1658305a805595fccba228657b3558e9138bc95627c4e2338b8c3e38865777908ef61a265739019e4195bcfa61a9656b3919125959cca622865572cc8282939a4fb4a38309928cbca2cd8bf5913cd4a15964430258cc211b643f25389c9900c09222863cf81c818d8efc9962ea4fc30b58fc18e0cf3a3f0637b3558dcd8dccca622660733af8efd796cbca2ff5e4b020808a2ab57e30be80bf02f8b1545dc08e2ad51670bb8055456cbda9555157284a379414cbba41451472f7a371450cbba81c4edb2cb8ed944dc40290f51332fba3cd44bca668ef512b2c7a4f9446cbc6928452b1058529356c5f2356510b28a97e127fcbe627f442f326842d3b3c4123b34aa73228aa526fc41226f51031329e4943bc40691050df1349e59436c40291350d70fea4010e9cbde0e9503f103a3811a9c4061a946a310186a11aac4061aa469f101869d121c3fe121448f0ff848d120c3fe120452f100852d149c4021494533100853114dc40214d4873214887121dc85221d486f214886d21ec85221e4a8f2998a8d10dc3fa10d49cf2f689cd2a2ca662a24a832998a810ebcbde0eb439f2f7839d0eacbde0ea49db2f689d9275cbda27549cb2f689c9274cbda27444330fe8431109c3fa109501f40f901d3fed03e3fe50c343790c1416d0de4164f5b4378f593afd1363af4f2744d8f253bad1363ba504745690453dfd15a3df50d3456910941ed13241e4fbf44c8fbd3c7d1323c7505f451905d42fd1464504ff34518ff142ed16642e507745990753fbd1663fb503b45d90bd403d1764034ed340e8ed1433d03a44b50cb40e9101415d03a4154f0f4368f0d3bbd0da3bb4f2b44a8f29) (ReplayFast.packedGroup 6 0x637d6962998bde5a78ea68e98ea22ba8b0a5a18e5e929999a97e835e5a396923d98bb69d755631e3879a1e8896e0fc83e2637956255394c64d28a662c88e3666c95696f0c2da97ea6820e7955254d81a28e98db255759b30b699b297ea682554a69a54d59b32f78f6a3db905e3c788ae666955e06888b25558a3a2d0a62255680d605e8a0e089599b28b8d9e27c99772e78ea1637c78e1e6896e0f8956e93099c21e6896e1e383e255ba4c265d97760fc942e6378f663d383563da8f3a9d2999a28e99a62f0a4c62cc831603599b2202998566ccb4239b91262c2a621637c35697ea6820e799c2661992a068a3a636c99b155bc2d60b49761532c82621354a707083c5292cbce292496f52998de1e3879a1e89da6532a0d253a90a645a90b23d7909e3838bba0a48a669cd8e226f0a76a55b88160d68e620e4903a3a4a3ba25b95759dad8de1e3879a1e89da652994ca8348e0e0a48e2253a90b23fe8b22797a76a2f3a7999dad4a6637878e1e89da6532a0d253aa3c244f8e0e2c8a64a340a7360a4a79e42c8ffa797958e97da76a562886a833679f53a90b23fe82923839586797959d9e6cc02281a5e2562a3ba936a4fe5639352564a6df21aa62f05ea641834d59655f87fa0d68e6279ca62d532dda61e8a0d2532a62f537a78257554cb83494a676998de1e8879a1e38b22383829253a90b28f08ffa44fa62e9e08e6e8e994ca47191c2449a64a2ba8e3a3408bfe3018e222f388161c2a5f69da8dbe7b2841a331662f76998de52982922ee8e0e1e894ea42c8f5e3fea7361e68e2298b87f6209870a82795329b7859e2da8391834d4a60d59da6637a7361e8879a1e3a5f69bca0d239ba3a64498d7e3678da22ba8c06281a52655f95aa57195429e5c2da22c88429cf66f32c88b2a56a60d39bca5f62f7958657595b20b68a662c88e0e2ee829253aa52e42790b622c88e65738a2e388a0d1529dda663787a21e394ae5268a662c88e0e38da5f68ee94a25298bb221a8a82427a3c244f8e5a340a7965218bde0b690b622c94aa28b8dda36794b59e5e78252d67930b582d257b678f38d96b99e2ce0a98b678707083c99e0e76e2ffa77f2ba8aee921677b0d5a7772cc82d294067730b48356940676f2e08b7e9d8e5e6449649b382a061769d8de769827e9cd879a7668e0a6375da7637879a1e3a49a5aca7622de8b7e2e08e22382a5f65b69da622b88b25bd8a2e9dc5da70b58e3697d96da8ee96ea2cca76e4e58a5e3018ae62baa7725bd8bda282894e769905e42297062728d7e3a6676f97da3ba5baa76e5bd8a2e3018ae69dcc9f236797059dbd6da0398a16253a76e42289ce06681a20f196019dbcb329db676397d96da8ee96ea2cc8c022ffa4da93f8a062bb93965bd80e622c894e9d889ce422a76f3cea5a19d8c19a06883ca580649b637828a383a7361e69d9b388a061637c7a21e6878e9268a662c8a5f68eea7625a39682525968a2ec886a38d82d63888e062a0909e8f0913e3968d025a7a76a76690b622c88e663796919d8e49a9cd879a9db8282388a7619dbe49a2eea3ba97d8b221e8879a1e3954e5558e36556886a3888e062a0a3c244f8e5a340956a864a76b227a43a226801e022850e30d8cb212da7673688dcd8eecbce8ee653338da5319d8ce068184a572d08a56301675f25390b994bcb2294b8a899d5cbba0b5a489926e49a3ce879a1e399761e8a756558674f0358251926cf6a1e6a74e661878e65d87a255896966708e6e8e99126368a49a64a9776210a75b0d5a51d9d3c79a1e895621e399769d68f529d3675b3cea75797d999a9d2942e9368a5e2dfa7559d4caea449674f1e696969d3a7522eb8bc28ee99a59d4c35a9d48b7e2f399a6931942e297a7573018aea44999c19d4e4da8ee942e93199a59d3c79a2029695292ca4a300674b2cc80e696867330b6a731407d01e41b64930a2a4919d1c9622ea67433dc90099cfc1aa9b0e6c20eb673b384a0c5264cbb221a89919cdc7a21e682bd9ccc83a2d4672f2ed9dfd82cc2da82ca561911e4461c1672b9018efd9c9cb7e44967239119e5d9c7ce0a38199bd9c4e7129c8a71e89d85b27da672315c859e1669f719c7c5821619f899c4e7128739f36163a1b59c4e7127cc85a686f671b15c85a2166a2a19c5c582162a2d59c4c57a15d9f3d8a1c5721679f81454e2de7e7858e8a14abf0238a8f32f846d237ca66237909e42ca3c242d8ee244f831223b8e59238c2d282ca51d237ca662af8a8e23883123cc8ee242d915223748e323888fa42d913a396670f2c88b32574670b2ec8a899c1cce23378b159c0cb322ca95ad9bfc69251066fb0b5830d9bdce3667c66f338d95859bbce3667d66eb85482027ca66e706895299b8c02215866df2048e0a2c88bb62a290b24298ffa45a870a1688e919b2d0a645a8e9199ac19e7fb64932eda49198ec86a990658f05585f614964ff28b8c0193ec53a1fa64bf1528c6d911d0ae3fd63bb2918c01797c7fe7975def)) (q (ReplayFast.packedGroup 6 0x1e8896e02a88ae21281d2559997a50c969a23b999e2ce895e2308a2a96e495f008801e50c85ea66d81ea069a01123bc2d638d80e69d28f323cf8ffe3c7876623b9e7a020a7d282548ef19a860262f843e1af99aa234cd7617946bf05e8a1608941d35a69432559997a0b58e360748a061af8a2a66780e69d28f323cf8ffe3c7876628899aa05e822e18082251afca065a6943217a956666d81a61af88d207a803603180ca02c82b623b999e2ce8a3e347894266a88662f0817a7d8a3b27e3860641c908282c48ef2f682d638d8b3222c80e69d29ab692348d35a6943205688d205d817a62f99aa23acd7617848d37e39f7619a85fa62f9fca36f85e11afd432069969a8e1a01e0ad9fda0df9edd0edc80a66241d350c92c64af81d28e182b60ed99b6069a58680e43b78e183b60f391322e888d227d43b72c382f227d895e01541db2e883cd074d43217a956665e82d638d8b324b192be0ee83b66c381d207688ea01586be09c82760c38f323ff87669e7999e04d80e679e86067ad46bf65e82d638d8b3229a868e1d8900a3d083169d288ee035999e8e986be2ce88c29518e4e33789456c3d69a50c99b66c380420ada5868c69fc682f5b0f66d969a50c81ea00d80b20ad9b0e961a31a7f1c37e7f160b327589d222c894e82c65872838a1282cd9aa6679e072ce8f916c3e0be825822278148ef65e82d62cc8a6a0c3a74a09d999e09c8b3a9518df61b148eb36799c522bc79a02a85ea1e3997a21088365de99c6662836a39b88ae21287e61faa3a64498b1238e83ce1b2815a00d8d9e07a48af1e6878e65e88429ee977902ac78e1e6997a4b192be96180aa210977a10cc3da94a40ab22ba5861e687a2559878e65e82d638d8b324b092c64af84ba23aa52a84e9bf66ff977a6c38766842900a13984f613c8f72416a0ee8609e220ea80aa0188c8210c8cce23b81aa3b48f8d6c3c606180a18a7f983aa27a8f6e66d908e9f0894e9ef48eb0b5884a0f6823a5a6977a0d5a0b2958a7d23da90061d986029f348af22ba5861e3879a65e92c64afa52a5de88421e687a2559878e65e8b3222b969a0b583569588f6a3cea74e0c548af1e687a2559878e65e82d638d8b3225b884a0f6969a5de8bde210835682ca5623da8f3a0c588ae0df88e922bc0d674a88ae8c648eb0359b0e7f188af41788ae23a999e3478b3a25165871e687a2559878e65e8b329f1884a0f6969a5de88420d5a0b2961a7d38b1837e7e365871e687a2559878e65e82d638da7c60f6977a210969a0d5a5623da90061d98b3282c884a180a58608ea7cf7b7837e80765879f1884a1e6969a1e3997a0f6977a21087a25598b320d5a0b20b58e369588f6a401876617b85ea9f3876242f827a045802207e84ba091a7d215b843e96185e6340914e39687aa37986aa3d18fc61a267d317aa7c99f3df760dfa2919f2c5623528d3e37567c7045879a1e895661e3997a008801e17a8242094a7c628d81f59f1c242066825207199b69f0894e9ef908a2968bda0b58e362cc999e22c905e9ee9bf59f0ca4e66a67bf28189ce22c8a5a667652b0baa52a8f2c2ea0f283c60bca3c99eec836671a4b666267b75fc8ea59e9c1b606f8055922c116041805546ec842810496f46e896e1e6a7a666f878e65e8bb638182d692296999eccd925fca65536ad12636a8ea19ebca2a3678dd99eac43234290ca3e367a71e691ba25b87a255967a30f6884d9e7cd1e376678b0da83c59ddcaee2c38941961c2d63ce90060c58766035a5850bac3620ba83c19d0ca5a094673320e82da9cc835e4028f720eb67370baa37d46ed1ba25b87a252c91ba25b878e5c08e0e63782d65ad50eb14e85e105cc17243a672f320a57595cce0e53a82921fe86929115d9b34280f6558ceee43f51bb46e879a1e8a73625b884a55882923839d99926c68a323a5723f3556338895d209fa49946ec96e1e891ba574879a9cd8816558663325389d1558c27e3888e0a82e51bb9cd879a98d496f9cd87a21e6878e25b884a0f8956246ea72e388a74298c94dd9d0c27e9e2672f0d5a742388a7760b6a72e9888e0a9e69596205a3a68ca884236895419e6c35698767770d5a77a987957d9d0c3569d0a77656167439d08e0a2058e22575a75f0a4a0b99d0c2da0d5a72f2cca50146ed5621e387a225b83e246e960a382a72e0b694b66379705988e7329d0a5f946ed5621e3879a1e8a73625b884a0f88e22382a72e46e9486988960146ece0a9d7a79a46ea0c59e6c83a210949e9a6949146ed1ba46fa32a1bc87fe3a28812884949e8d8a79a523675f0b68e0a6379222487a75e831a32a1bc87fe3a2881288496ca8d896569e6c44239ba3a634da76b5fc91259d7c83a21096ca9a696759cbd6b2526a6239e498dd834c4425fc58df0a2a72d558c78e1e687a225b83f20f895625a0949657aa7924df969629999b26375da714e87dd66ccb3238d969e2f78d9e3689692598a6823da8f3a417831622b88b2035968a2d0a621) (ReplayFast.packedGroup 6 0x2f898919efcef691f5cfb36e86616d8db6273e860e9f05cfb9ef9ced6d8db6275d860a73e67d39ca81859f3c03e31b652f190a52d9f1c0a297c67c317a863a18c9b3694b9c699efc5ea18486066d3a52e72067bb2f98bee02c81f59eccd3214b67ab02c81e99e7ccca342674f029863697c673b02e8055651c83a651665f1e184b597cccd612165bb2f98bea3528cf236d65872f98bea3528cda36d5bc7056a3956eddbc63a39bb5958ccf2439654701b842594bcbe62fb815a03181f51d7c2929ce475b1d78ad61d6648f0568642158418b01c887290781898ecc062790628b01b9e4162ec67e62e852d889c0a688962731928561889ccd2180867e9198485302cc0a3068d613bcd0563bc621f05485ee14b6217398883a2f183569588f663d39012458838e1f285963a454a70f694a5365cdf21b248cf36588ce27c61bb2f489562888d6e862c88e26a617f24a8ca602288a585eca0e99749932c7899122fc0c622f611f0bd83da0f260bf38d8d0639660b32cf81120aa834d825df8a87385ba8b55fdb179855d7f2c08a329892a2285fc708f89ad7e1c5ca3e45e3b1b4874d78dd2d6479922e9d593294aec41210384164aea28a88785fe89c540b50284da13384e278d540b50284de1319e51502d40a78e5f6f87885b27e75f4b7d2a2027ed859e8b45f4b7db9f961669f497dbc5b2169a1d57d8cd9e2988ddd7c5c23e2135edf13184ce8735eb70cb8131788c08632d84656ffc3d60f05bf719184a96f0ca1e2fd5b0f32f846150ec18205d94396adc96e1e959b300687a5414cb224144ffb42c8ffa1c259977d5a21616ba1e165acd4a157540b134a1a14f9c83611da1094b0c0420b152bb4ae85f2185a2254aee2ba17ba23944ce40e0b150634189f3a15c9f8541dcb2293b5063161857a872505b7dba272167a1b940fce0e94b4f9332d84612d5cbc206083910e5ccf240f4383638817651440df0e08b560e5401b03780193d0dfc23949fb5337ccde3c8cea23a98ed3390a475337cd8a9ec4b5f2d7905d333cdde27a8dcd257c08e2ae48ef02380962ab4897225a40d239cc4600a8c660ad8e1e90548bf12d8e4233c8e9922bc81a0e3430f1f9837215840df25b80de92883f20f88bca2cd87a21e6830e09d8aae21988ae4ea95ea5318b3228197ea9298a2e5da976e22f977122bc96e2f28b3610f87a21e6878e23983520d783565a188ae5a748e71e3879a1e8896e03783f22f28b360c382762ab886623ba4a2281843e2398f6641d895e4df97ea9298a2e509a43a50a8bc22538986260818235585e64f9495f3da8f3a3d990760b68e3628197ea2578b2a0e1a4d228b955d0e1cf6e4238f6a2f78385257ca065a2a4a628b9992665817a2f0a3b123be4a22818b362f2954e5a0941a2cc97ea9298a2e65a996e65c88bf039817a2f090610c3c96e03783f20f887a21e6878e0c348af39b80da1f9438706888b24178b5e273430f9288b362f288ae0e1830e55a934a525a4a60d5955a22f9bc10c3c2da2cc830e3cca3e297e88e62d883565a7937e5a199b28e948e797e82da5f9839e23981a250d941e9a69409239ca2e66e99829a699250e1ce364ea95ea53197ea9298a2e0b58b325da976e5dc830e05e8bc22f688b23cc8f3642d8f4e2d8838522fcf6605e8bc297c48af281954e5d8941a2cc956e5fa8a2e0c3996a65c8f3a22c81a245640df796896d036cb362f280da37c9f46037476337c847b32b8e1d024e40e024a41510fc84a2ff41d31b18dfa37d912505bc7e6047c36a0fd40df3878cba2ab40db905a40e099809302482b502bcb7e2e087e9006c0ae3cd8f4e1e6801a64b896e67192c64af8da202aa3a609d998a94e969902bc79a25b92be4b1801a64b87a2559878e65e82d62cc830e09d99c602acda23a98ea22ba8e422df8aae9058cba91d401b1e680aa50c87a2559878e65e82d638d8b3222b81d26fd9bfe006999e039a5a27888f3213c850a42da13a842a18222c860618088e666da18a7f989ea85f401b07488ae1e680aa50c87a2559878e65e8e362cc92c64af896e00680ae8f29fe60479e22082a13902bc1d21e6896e1e895661e3997a2cc8e3602a88ae00682ea4b192be02b9e2213c811e043a13a842805617b815a84740af23688ae0749bfe6fd879a02a94321e895661e3997a0b58e362cc84ba03780ae1d9a10a40284e613d905a83ba1823338c829ea40af1e687a255980aa50c80da03781d225b878e65e8b3238d88ae00682ea2ce88da6ff9bf617a82d64b08a7a11e80ae2598f9221f82760ada17a0c3801e008886e3cc81ea41090b627088bd02bd69a50c99aa05e9f15006c8da6ff9bf650c85ea0b592c24ae8a7a5de819e9a09fe63da81ee3ce900641789c20c383161d9876202b825a037847a22f8ed23c8801a0a6816e7c541d302a87a20fd884a22b879a02a943217a878e65e87a2559896e29a8bee5a681d200788ee6678b3a222811e257866a62f843e347850e9dd8f8212d495f1e3879a)))) (q (q (q (ReplayFast.packedGroup 6 0x1aa5aa302e813169dda767245a9b31285616a0c4121598c5a0155a6f6f39c121689bdd244c912951594733984a963acde61aa4de33789b026c2859a6bd4de33789c261699c355d7c4da1678dd1378c59e16c9ce92e3c35e9474b0732a85062c0c08611944fb13e9abd2bfceee3e244a325f98e9095cc9665141b79f884ba2f88bee1e0879e09581b61cd84a25d79a763398ca212c8d220319cae0fd8a5a09144a306d873a2c18b8e1c682721cd82561e0882e2bfa7e212e86d66a89c267249ce26e384c23289c6a33984b2031801e103825a73a856e73b87ae1289a7e37886aa3d19022207837e6c044a31768dba19741b720b9d02095879e20ba7e22f88bee06d85d6179975e69da52e2138dc609183f506dc2561e0882e2bfa7e212e8b8e2e28b022c1840a11384521c4873237f827206d9ab213284e271e9d4669f8ce66a685e106dcb8e20b87322c1871209c8b022e28dfe114844e102841a095879e1e08afe17aa7e212e86d62f88bee69b9a7e1789a9a3399b2612881b66c483f66a05a9b12e84b200f80c631b8d361975a7f150853e1289ad969bda6e1729ad21329c9969bdae61329a6e6a69aaa9fc9a7d6b9dc666be9c729fc9b816b6e7ce12c5ad36b98e8e6b65a7769d9ad21359c4d69dc4da69d5a831389a81095db56095882e74042576d5878220b8afe9f884ba6f582566af9d4e6c69c1d6c9c40e2bf8b8e2e18b06113871209c816a12842576f59b561e787822bfa7e212e8b8e2c19b121339b7a0959c3e6c99c816dec79e1e0882e2bfa7e212e8b8e2c19c3671e9b27102844e1c4873202e827212c9bae14f84a12dcccf212c42579f89b566f59b12133878220b8afe17a84ba15b9c0e104853e2dca7e66bd80ba94b84b26c98c5208086823f38fca3f88efa09587166de9b1701aa3d5095dc5e1b5874e70b808237987ae01582561aa4b732bf853e1049b562e38b062dc8ae211387121cc85ca90582727269b169ce5c0f1e7878220b8afe9f884ba1b58b8e2c185d6102844e1c4873209c9bae6e09afa3569c656ebc0ba12c813233c84a206d865d6c4c82e1b59c4e7519d661cc9dae6eb85ca6c45bd76d5882e9f884da96ea7e220b878210684da6f584be6d584ba6af8e867295bd712e9db66af9d456d5c78220ba7e212e87366f59cea76d9c366af9b556f5c7361e7878220b8afe9f89cc26f584ba2f88bee0fd823e08c85d61799c0e9f986463765c0f6af9cf96f5c4ba6f384be1369bd66af9c0d6dec4ba6de84be1369b826af9bad730c73a2e3871a1cd87822e2882e2bfa4fa9f886d67389b8e73b84ba2fa87ae7309abe71a87566735cc3709807615b9cf632084366c08f860df9bb73f7881d6c4dcd23569b116c6c5ca36e86556c5dbb62dc8b8621689ba6c59dbe6c69d9e25f837e4855b172168e8e6c59d8e0df8a7e4885cbb9f4843572bda821359bcd128cc521288055724dc266a884de73d5c1f70d8e867175ba333984b16d5c4da7515b4f0d6a4e16cbc91210d5abf33980ba12c5a9334b852d2bfc82e2bf5a8b379825a95b843569dc4e26a2594701b8435452ccf212a502b908902d2bfcafe73a902a6d18782452593f03184a5452e7e22e38b8a74c993e45287e61fa85461c4a52e9ee975d64fc5fe17c9c7a94b9cb92bfd02a9f88b8e2e2994669d8afe6cb84be6c987821c49b4e1f985fe4524aff69da7e240a99462e38b8a6afa7e62bf87821c487e664f914a17f9a921389c912bfe7e29f984521138bee2f981ee12ea7ba02c823605685e235d8afe2dc8ae21e787361cc813e905911624e5abf2fb8be607b9abe6cdc2322135abf9f8902a6519a765d786d61cd87329fb9d4e36e9dc66af9c667209b823569af96afc606a005a779f8902a6519c6a6af9aa21309a767095abf40a9b369ee815a1759a771cd9d01651c4ba69d99466cd5a7712e9abe69d9b563399b631e084a969dc4ba1389a761e0a7f56afc4ba651c0c61e084a564fdabe1389d655d7d75e12f84ca6a2575f6a484d6707502b2e38b8a6d887ea72b902a5d79ced40adb6272b8b8e2e287ea40a975f1e0914b2fa8bee5d7994664f502b9f89d3240a9c8212f9c3e1cd9d0d40adb627309d329f8856e4529d7640a8fae3f89ba2743ce8675f5ba312e86d61cd9c3e1ce871a13684d66e89d0e9fe825a1ed87521a7514b74ca7e22f98bea961914a75b8e8e1cd9d7d72bdcae18285f67305caf73b862272b5b63066a7e29fba5866d8a8032fa8be26595db770d9cea12f9c79726dc9a3a39ca576bddae3a39db59ffc0ba12b67fb12a84a633980ba6b467f702e84a5771dd563a19dc59fcc7b644d67ef172a7ed9facce612b5d4f9fa9d5e3a09d4d9fbe7ee7538e821cd9d5d9fbc7369face8a3a19dbd740dd0273a65bb7518e8676d65879fa85da961a5ba9f967eb2f98bea36e914a9f9e7e69fa9c1e1369c919fac4ce12f9c4d9f9dc2673d84c671a5d033a19d019f8c79a9f067df08086899f6c1fe02780f19f5d72621098559f0cbea) (ReplayFast.packedGroup 6 0x9a9ca6e9a9693b3918ab22238aeea3ca4759abcd9e9ab69378d5a2aa15fa2dd389cc423188e25a4ccd1e24e66af255a6ad2f9cbe62558a22233a3a235b8d6692a66b3255a6b199dc35e99d692f11485e592acc6e39ca4a9a4ae8da70469272538ad30688ad19a4ce469a469233409c919a5c956288a695a47cd1624e6677067a675a46ca369a569179149ec92a2c2822a2691300a804e0ad690f200a8ada42e4162ae8b3a90e69077049125445ccb2445690302382c5a3fc5ba85268fb4338fa195fcaae95fa415447c08e11750d3434911da3dc1921f968f3105840e1df47871e18395a3bc4ca9f168eb53b81aa54068e75a7828a5c168e310584121f7490722c8a0a24168df03184b175ddd760154f630b688423d868db32c8cae90358030b688425f98476600560f0c4960e7ac68d71ca872e90568d394ea3ea5fe68cf10e853a20a85d9a0ccb0a2ba8d1ea0c5c077018b6da32de061ce8aa9a31c12209468c334f9099a2fc2d28e4839d290ca4221f89ad1d9e53e1f244730d782da8f88ffe40383ae1d987ca06684721448659a2eca4e09468b714e85d5075c1d626b68b302082b9a2bcbc2060838da2aca4e26c424f0c5819a09368a72238ab9a28ca4e092689f32084352fecbce2918bf9a26c6aa3048435a25c97a85a689305d838da23c0c6078688b1e184ad769c82a769655b21aa55a98168873b78d9e28b8b7a2df89f2a20cb0a3a66607282a605a1fc0a23aea5f1a1ec1aa81068773888b9e2dfa61a2238cae26a68730b498dd438caae438a415a1bca5a377662b068894e98a838da1ac27e81868672978c05a0bc17a9759cad956e82e956686321aa55b2c88bb22a042e70b988c9656cd9e3689959392ce4a956685f32c8899a16ca2e92868573ae8efda14cd52258632f8cb897e7ec658b285894e962684f2bd8e99925cb36925414b2178149a05ce0aa05684b32c8c9e24e684739181453b7cd9e28ba4fe3b78bf5273cbde25381a228389ce0e78ac6a10d0ba3d9683f2539d0d3b9d0de0288ee5a0ece423a6683714485d5a0cc12a251682f42390a9a0ac94e420903a2b1a43d27ecd9e27e682730e8d7215a85dda08cd7232f85dd989cc36989681f3108c62387681b3e084b175fcc523188e4e75f681738199c1a04e62267b674302c81e1049c1269d0550754180ea4d8680f07b9fdd980c096980680b36f8e99a01c66e77c4b6f4178b6da00c7329fec08e11a67f3023a3d5099c2661b367ef90e9b8d9f8cdea3878c3639367d312984aa0338f819f3cb36925a57e6c067bb2489e4a22867832cc82d20c450fb0598569232c8ca43e67178fe8ba99c2cd3e15966f310284121755e637988bfd9a0c43a1796567247a565992c2661c586c998fc2661f965df32d8469043c8ca043894196ecc3a3158e1d969c0b204c65a330e8c5638647971e5881d961c2d2996656f3918ea5957cae22ea653737c9dc5947ccae32c8ab973ecbde73e64fb2c88b2a68e64c7988985d093c0d609363d732d846d8e3d0a62db633f32f846927eca3627e62af32b8e198a3e38e7296273285a23322c89cd887c53a195515719b819e45561d7056866186bcd028de60ab3458d797a0c83e2e344931249e81815c28a383a7097d8cd6a31b5ef33299eb77d88dcd7a0cda61985e73357817e2625d0328a9d01798caea9725e0b02e8139771ccbe3875dbf1f7876a1955db714587c976bde4a0d35d9f007802207849cf25381a20e7a5c22735d8f3448d1a91d47b31eca2ae8c287b68c847b31eca2a21eba28d1ecc7ba1eca2f975fc85e29b8b1575dcb3e0a8a55d75bca0a5be4ffb3fea709759df9e29f9ef10b7cc3a3128d2109cc2de09c5d5f8b2a2de29fa091753e0aa8c58a7e8ca5d33251893e3299115743ca662ec90b9487d21e4888055240cb2a2ef886a38180ff782890103ec0fa00080fd740cda69855cfb0d7a63d73dce4638e86c973bc2f60f25ce328c8bfa2b98aee27d8ba20ef5cd3133a225637ce126375cc30d79e7172bcbc29315ca72cc97f5726cb1e94d5c932cca649720c57a8875c730209eb571ac5729c55c670b6a681717cb329685bf733c9bf56f0cbce6f05bff0b89bfd713cb329bc5c3f0f6a785442cb26977442f2fa91090fec3fa10b4aa701c8aa526fc64626f5c1f0b89c1d6c0cb366c05c2f0f8a7812afc74a2af5c270fb9e59707c3d68df5c133908e3a91d9eca3a850fb29a90f9057cbaa057a5a5703ce0a38192b56f5ca4e26b5baf8cfa35625f9fc16e3cb362f2a40d6c9c85a3188c422cf8aae90382ae38751035029b26440a1ae1359e610e4cf5e0e45b837f685d904bcb4a216885e347812d6deca366d5c862217a6956c9d40a7a0a1d6130a2316c6e7125465b1381586ea8125b032f28aad1f0c17605e97391efc7c22da87bd450cb264505afb06993a56bddaf6628819e4fe5af706a81a24f85ae70568d4a89c5adb3668d8e31b5ad36e69d5e29f9d396afd45620e94456aac78267d50df0ff90dd3e9cfa6)) (q (ReplayFast.packedGroup 6 0x62c97e062563b58ea0e1626c5ba3239cb95cac59686d563b84585867c2551338191b9196c40e104865951fc7ba185875664d49df35089de2584bfb62a947a54483ee2fe547b62a93e30c08bfa5468bca4f897ea62653e30c08bfa546a4a20fc93e2039963a0f8972a0d58b32a2f8a2e6bd4bfb8ee9e5a629989e97d989a21a8bfa5448b2662b8e06a18909e42a90828f6947e2df947a3018aea3a68d7e367a606628547b28b947951fde5a629989e97d989a21a8bfa5448b26300a4fe51eca5e62893e203989052fecb462ff8b462f298a63818b2258e8bfa627a89a97d8a0628b8a5e62698a29b793e151cc8aaa64996a3a6543f50fa71a71aa27550fe1ce881857e86f542f071a11d504c0e22c9a3922e353d72fa8e462c58b9644953bb13d9ba14e5c3460c98b15361c606361506f22c8b3241b8ee205251bb4e5942e469947e3828e229728b0a22a943e39b947a497999a70b941251c81ee4ee81aa46e5397469882221391a651e83e24e593ba0d5947e22aa5ca50f8e3225b93d6600a69a504673f02082c5944c81aa2b51a7469947d513c35a202a8361f25363452a83a12a51a7a1e91a620b947a4d88b7e51393962029c2e4eea56a50f883a49794121e68ea24f5914a11da2454d8d47a70b93baa1e91a620b944ea8793620b4879a4f5878250f939620e8e3697e880a3daa2c63ce90069449c5d519ce3660053ff1f2851217851ab22ca73d469d39651e947e70b93ba5138e624ff91aa469aa4e2d193625198a46a599412a94c83e7a0a53e76d6a4f51ea4a6519d3fe519944e51e947e70b93ba0d78806a1ea8ae3d2a3e297e878250f687ba93942e513aa524ee8e22382947e95ba846367941251c81ee20fa879a95e56a2dfaa1da93ea4e4eeaa5351e9c2e51f6a4f50f944e988942d76dc35a2009db5a92ce622019db5a60ce62202835a1f1508b2f7908a425905e3dda981a53cd6e31b66672f29e4a9f355ab214a6653e9cc0e3098fa610d55071908ce6439545f541a94e03b80e2517550754195a9a91cca6229489b2478899a26cb4630164d31b986ee83f64333eba4063f8a899879c93690c607b35d89b181ac42212c80ce2c54e4f30e8c3e1598e4e368865d1bec6fe43546f70d598011bcc92a93446e31728b051b6c6e21bcaa461bd86da82946e31b886fa88386ee87946fb1b786fa87c46e381aa06e1b8a079a91c6f282886ea82e46f31bf86f21b9a301a90c2067c26a3f00c802204c6a3b8b2a1fa12fa24937dcdea37d874da8dc77a13e6a330d289360506a2f37986a52bfc0662bf80f5a8ac03200884ae14f8465a89c486002852da88cba60f343ab06a82da0ea64d33298d21052cb2e934410b2d2814a015810a24f6a1f0fba481a49d0828f88356a4943df28c83dd0a5c25a0a566ff514a6fe50c6a1b2318941a85cca23876a1300d804207a6a0f008aa0d0e4c39242c426309883759d7ce129d76a0f056a9554aed2ea4a686924ae6a0b4bb92d64b1a6224954aff2bf83f9a81c3e62136a039f484aa3399a75a7fc3e604969fb4a1846a32a8941a7dc15a15a69f3650a62264b4ef30daa5ca8e98b126b983cd03ecc7e23e80fa3bc8871a7adc2e06e69df021a9d732a8469899c08ea0941bb1e4a9dea7c98be65e9c1e66292be4b183d60b883c22e98b823e6801a60d99c6a41925e35c992ea7a883688ba26619b8e8250ca26a06ea9d638869f315b83d6707a9ef20c884da7ad97a64b847660d69e70069835a78c15a15669df1e4801a03183960f59c1e0b88bee12c84a63399c3e0778dda37383c22138b9a3e08b4a2988d7620c69db0b883d60f25daf2cf82aa76b69d72cf83d670782e282c879201583620a882729058df21b169d30d782da20e83ad9fec74a9fe69cf31f90de411c8724118f95a72c33e04c69c70859e1da70d4ea0a4a9bf42c8f5e03769bb02c8136a54c02207a45b716da9519a1c15e9a161d7157a1d61594d4f3538565a6dc47618f69b301a837e06169af1cda33da6ac5c61c9845da69c4da8a269a325fa99f053818da66c0a61808485825c37e59345b716da096166859e7ee609716d9f9a16ca09516dc5b616e85a27e26953a66a9527cd85be825695316aa951a66e1da7d385a688169973e0a645a64cd4e157698f09f9145a62c2620ad4e2b29a8a7238a5ce338d8f610f7c1c673883de2de8b8227d8b0e0ef69873278d21a60cb620eb697f328a626348697b009801e1b28c4e12c69770178c7625f88fa21c6973172a3d5354cd5215848e30a088e1a0cc2824515ce30f79ce182fcb2a82f5a7f296a83143ecd5243e48e71039a7d237cb2e237404f01388e5885c81a88543872848385a5bc2d6940490f2c7890d995ce46995696b0fc884da59d25e368814639a8dd635b97f197be5ee3a96963376899e373695f0e5850da56cd6e3776957178a5de175695316b9f3da53d3d60399865a52c08e11b68a72a3a8a611b6947218885a26e694329d8a721b259730689971a4fcd163438c6d) (ReplayFast.packedGroup 6 0xfca4a22f2830e18f8dd22cc8a0670b97ea28ba51640fa79257893765929652341890940fe5162cc9c2e40f93ea5cb9de2632503f38d8b3270b9c5e3cc8f3e8f8a3da40f93a65cd93c25cf503f0d5980297e93e29a693ee77898d9243c3020c3863e37498d6597991a38d8b320f883f25d294060d598020389de262b910a6434903038a5211f1cbba40f463f1e4863e1f18bfa240890d442cda628ba6ba3758a2692882de327951a8ee8d79240c782a1198c25d289022cc9ffa9288a5228ba455243e84654c47c718f87920c38dd217a87c654c9c2e95aa56e52f8b7e367a4da5fa81ee6bd93460508ac2a0147c71f1890e17a863e0c38dd22cc928e442963e93d8e463a98d9e4fe98da6bda6d158fcb320c38dd250180e2067a8be0d5965d4a3dc2e64383e27b0a4fd442d73e9a49749243c63e1e083f29aa89025cf8a325d29afa30049030fc8a5679687820c38dd286a8e0693c964a03b963e0a2910a4a3a7811f1c7c61e0863e9aa83f22958a4a796830e374890224366ab51e8832a5a49030fc9e5a1e0830e374890286ad9169369afb2dfa569240c2d22958a4a381a4f259280ee3418902282964d240c8b22cc960e240a6a9243d742627973a5cd8bb6282886a03b8d0624347c718f878263087c606a9af9630c3e251ea9ed1f1c9c217a87920c38dd207b98c286aa56a2df87c64e980e219b97ea0509df11f1cdd21f193ee5fa883e05093f277ec0ee77e47c72cc80e277887c659166d303887c586acb320c38dd250180e25d287c663958c31e088aa5d2830e374940619b98c27969ffb0b4aa4d630c84a80398c2205965d51ec3e279f463f1e487820c38dd264688aa18f98be54b98e250087fe038965a2f1827e9b447c70d7a8bd18fce464498ba63978b7e95b8d7e22a87921e0830e374aa6662f952e63897462cca84636787fe0b4835e51e990a20f81aa0eb8f663da8f6e404a3c23ce8e9e1f287c6442991218f9ffa6c3895e1175ffb7fea1d295885ee86a463f1b9831213084d618f6a670f69ec50c3c78e0c36833291a4a1933cbbaa0c430f1e8830d5cccbc298a43ab1a4a4cd0c3c30e0ea953225b8b32796a4a20f883f22948a2e91597490c3c3aa006879a25b9c2e796884a0fc80da928830e52394be2f188162918a2e548952698a93450c3cb320c396429dc972d0c3cb325cc95e298896468e98e6e1f7a69a362830d5cce96e0d483560d6a6625cc692b2baa4a5915d8f6597940664380e67785c130d596590ead91a4a59292006879a1e3896e63483aaa9881d26389c1220d8bfa4978da20518b7e7638dce2baa929704c7fe1a4a4550eac78e63487a254b896e00692924a5991aa9697468e9a69a9728d7e3678bfa2ba8b0a704990a34688420b58e362cc83aa3da89da3ce98f271788869766a6339ba4b60da8ef221287e941bcbda41b67230a2a7224426a5f294a4a1a96d8d25d1a6226386a4f64598de6306a2710081560278ead09acb3e903407b01e8269851c08e1cc845d840cbd22575e1b355a1490cac8fa34240b702d832a04c58eb09698e9785c08a993504f25f8a7e56e4d2715ba14a3499e1a7c1904e021a10215e9e16085a14684b872685381823829425853ce0a4df614732da145840cd267c19e1a8528cb615ba1027caa1471d0a13f96e8d79840cd267c19e1a413856e85287263e48cb62699ee60098d7a315a1027c3878e1b261031bb80197c1e1027c185727c06103167857a8375e1b78685a615ea119786df1215d9f05413c56ea89a149349e14a15ba1167c2858e161a1368388d26025aa25349c56e163a136161a0e232d89a6814806a35eaa4e8548d368538d2684f8a7e78691ba05d817e8ff904e3caa10238299a5840c6d61c7829a096a131786e15284f8586838858e84d856e32d89a6814806a0548ab62bbaa261c980867868c9232d89a68148f9220c84ba1eaa37ea9685363eb8eba906a7c609aa10223e84ee8516a5b008801e17a862a0789fdda93c74296e6a271c9a3d59adc742387614b852a6b5a6dc7422a3614b85285ae165a115852e12a15ea1499addf0a7c9857e7c14a272d08a269ada615a1ecc9a21da65399483f9257c096257683b7b18ba61a55cef0709ced048c12209049d722c8a122755e732539e719b7c66a9b74a870a08a85981d08298168370fc9e5997bc1c294a9e4a090650f0da8ba9428c27e94380dd2a2d0a22a2617b36c997765da5ed3c4c17aa498f1285e65ab0f89e59946e51a96a663b2ca8e0698e662b0d5817a283a6299fee9263d2678b99d8fda62548af05d88ad9c6c5ae7a966df05d822d8e4c1c29e254130b494118e0e53ea9262078e08f5186fccbe9fe61b73358d32187aa25778c356068a8bd2d7c06677849ab2f4887e26a49db3db908e3da8bde22c81aa2d789d9847c66ea6d5cbb03186421295ac78fe8d3e6b18565627ce0a6275c6b10584121fc599b5da886a5dd593729c86cd629c83a2ca81a20d783860eb58a37c281fe786589f3819775))) (q (q (ReplayFast.packedGroup 6 0x704c3d20b8a7856bec2e275f5af72f0a82d644c94e2828bc2a2b8182975590f293a079642cbd26c9590704c893d26aca3e35d89a963fcb329b44abf6c08abe6e358f7216885e2d08a52a4c58e300b88622f3a4a628e8a462cd81d5274c1a627458db1a582f6a88532342089d54c7c35e961531b0f69ced4c1d8da874a1c215e9f41196c1a219652cf881a53946dc35e2ec89ce46d52af2ed9277202a629492ca0a41c49cf0b489cd486c3f246750732ef8a6621a8b1e73e907242789823a08a81476cbda2538bc272b817a3d29aea40e51a30d5a3ee5fe42c34c7921a0b0885a00b805246891da63892764aba81e0ad8e0a205a77a6e3a0ba4929ab62129e7d49dc2c249d92ce93d932149dc85a49d92e36c0873a6e3527746891da0b5a4c24c64e0f2f29b250b0d2e20b092ce4868bc62028e0e492883a4c7930649d91d94c1d8e24515277486931e468cc623109c26a8783ee2d1931a3868bcea198e064c191a205e9f29383ce0e4c74e2720ba6810abcb3e0ab4e0f70b93210b0c2c21e092ad0b0c2c24c686d6a07885a6e3931d0b0c05231886d61b392e200b8c52310803e29e8e0e38982c24b3869225b927612c846a890a1f212fa2c10b0d2e20148c621b586ce29e8e26383802e316804a1e491da0b0828a829a0c64c887baa11856a82358f3141a9dd63bcb1e93b58e321682760a09b024c64b8b2e58b8a2c5411b0468251636d8da167858689e58db7e385727dd58d734fa48d634ce0645058cf200a891632c7ba84a58c720b830d630ca2207b58bf03ba52114dc7ba14d58b7060817651b503735c9f6114dc84640d853562cccae31b58af31e88fa01e4d2f13fa9ad254cd2e72048b722c88b6254580f0809dcd54ec2c6007a95144bc35a2cb886a05e828244b54ef54e94ee039980d54ec0e203a953962ade2e3a09e31601cd7637557f778f84ca86957e30f68bee070a3925299c3e5f88b9a0d98aee2c4a06a3128cf2159865d5f8c3da070a39252986521988366913574b0e1a5f95d0d7e279281310abc2ae2ad4f132838f115cfd072262506b28b8c052a2c2822ee8b2a41a9eb23948a89417c3864178b6299657370d5a7fa601564342d909ea18563f0688a1222c82d2578e5ea05255232ef894e283a92605ea62a41c952154cc17a98e552f0d7a842a7455270b6a6c12a3cbcea87465b05e9ed5011c8ee2a3403b00e804607986593b0cec2a6540ff2c7886a28288b203f55233a28989450c356450551f014802e0ada7cd523e53ea6054031d09b0d4fecdde99c8dd94fdc08297453eb53a87fa0a4a4454dde56e364a6554d1cd16a565293384a7212feca4e35e4ac311d934527fc4764dd48e30d58b26238490f0b597f5242c2ea1b0a23918fcbc6205a98d0c3c90e646890e2b0830e394929618f98d24a4890a9a693f640097464fe991293c93ea1e7952d0c3c90e0c38dd218f98d22fe94025d182da73888424028f7252389fe70483ad500c30e374890e18f8ac234198f24a59292340890a54794022968dda452991a92da52a213811a20c8726440551f0c38dd2243863e6348bfa11d9292242866e523a4b663893ee20da22d523c90e646500349781462e9a5e51d6d0021d6540712a914a33d8ea527fc19a06781aa500990a36789fa27f8b9ea204ac32b093fb24396594fad8e298898bd2b0c90e2428ac264699124a592924fa93f702aa69a213872a20c53eb243863e634830e24293ea62a8dd211d9746210a10a651a1814fac90e2b09912646890a9dba77e4faa8d621353f30f283c62c48ba644953ef12a993e1298c52007a3c94fac90e646890a92da9ed4f8cb3e2fb82e2a769dae75f81cd4ddc6924d1c83688e528f01280520dda6a53b7ca2a9854ac3243863e634a53254b879e2b04e570d5a5252b0ce361f198bd1bdce361bd490f2428ac2395a3ba97d9e5a18f830e374890e63398ee63e991638d9c2e5d083560b68ede2818a5e28b91ba88c99053b7de5a70b97420d58c022df925e6008bf9243e3ba97d9e5a381890e2978ede4a3910a86582527caa59a25da1914a3e19a377a5a26b2490f374890e3b7817a7c89f2a442cca2386903f3138d213b7d8c638da7561f195221e798b5243d3ea4fd890e4fc4e5797d9e5a0c38dd23958d0639498ee63d9c2e5cd835693c951e1e7a52662c47c70a487c52b0c90a18f830e37496427969656381a5f68ee964a593890f82fa4d6a18490b242890e2b083ee5234ac3243890a40f952d243c90e242830e374910a546952e70b83f22f2a4a252f93463b797ea2818a465498ac23c49521442c90e18f830e37483ee1e783d66348e3662f9746a968356600a69a62a503f0fb9659243c90a54c83ee646490b0c3863e0c0890e5468dd2242965a4a498d24a58bc62cc8e3640f83da5d1835660098aa9a680aa63882769af503f0b5965a2f192964a483025468dd20fd9402a9880e25fd98e23cd835a2028f4e9489cae09d98fe02a9e062fe814220d866e79e490b0c0951a) (ReplayFast.packedGroup 6 0xd5a5261e792a5196c85a6e3802e01482ba19691d246992fa0a09e8e81883f2466465b2169b8e1968a4a63891d9292ca4a638802e2169b8e01482ba47582827a3921a8184a4b2169b8e6389309196c85a6e39c4e282865a29291de78b83f2297a195292ca0a00b885a6e380520ae886a990a192833817a0fc828245e465b70388223818a0a4779e2e0fc8a5e3a1a1690abc85a48b82ae3808e066e392210abca4a484865a48b9216216802e31880520128c4200f82ae0fc8ee26e3a19221a921d3b8ce1a3878e0f1ce9b010abc65a48582c2292921228288b20b3922e0ab91be0b4918206895e1292c93e48b42af485802e014804a00f8e0e0ab921e1e4920638d82da237893e48448df2c88a662f688b259042af2168e023828e0647f82ae488465b638922d04bc12e4c0431319692ee19682c23188c4224f92da0c483f2a0d8a4a29792e64b78e1a44b43130b3865a0b0919648398e254892dd0b3c2ce19691864bb9c2e4bc42cf491922e49091e646182c22f6802e318805231091ce4ca8e1a0ae8e060a0a4e642c8ee20b38fc24b587824b18816212a0b90b3c282381a4e642c8ee22cc885a2179e7e8df92d62bb82ce38da5322378312340a5da4c051cf4909246216802e01491cea0791c60ad8aba2baa7264cd51cf4619246473836a2168c5a3148c42208933639b91261f98aea14a91ed473d18679f83da491922e49091e600b805200f91b21e092c6a0782b6473827e382930204d80e67845247461947a491526339b8695493ca0654c524746192420f89e5a21388226ad52434619c1e461865a4bb923f6ff8b82a8750b738d82d642d51ef1c58ab51d2e40e1d28aad47ae81e0ad8ab9476ce064c251cf2ce91c7216802e01482b6a078ab5469ce064be51874959186493847f2169b8e6c08c62310847d461d8e247b82c24919186469893e49051b73819fd1469ce06956493f2d0885a00b885e00f893d461c85a00b885e00f91864908b4224fe5f663d8a5224f83f20fb8131461ca0a22c8d7e2538bba46982820a4918647151a7955a1ae726519f0fc8a550e9c3560e950eb20990e90fac3ea297a899464c2d20d5a69d463c3f22924acb3d6a5392a2ce064ca465b2a2865a48b918e2b2931246c835a479885a00b886200f880a938932a2f489aea518a3e35d81364c092960398176773884a7764acb196918e46c922e2a291e60b0896605e8a0e4648a0e05e8bc2253835a2f68e622029896a0b8f4a3d48d56a0a903a3ce8d7e2b28dce7298d1e4a0519346c91e600b803e04d8a624c080e6779518f196922e0d68a8a47982c22f68e622f1880a938932a46492569de92c64cd9cfa2e38f663d3918e4c4894e94490ba4a5882e74a518f216886246351930d6880a938932a4cd83da2168c62310a76e9dfa40e11f8aad463cbd26f54b4b1459ced2a2ca8a19687aa48b8b4a1e4879ea824b4b1e483e64b593369db9b264fc879e4caa572a7a4a8b1e4918e0f58a8a0b88bee75f8b1a2d2518f196918e4c491b20b0804a00f81e649581a24cd92563188c4273e990a4ca8e1a381a0412d2c3d62a282e22fb802e0148c6a0128c52310803e6ff83ca2e083521e8879e1e481ea11a9d7e12c93e22138b4a0d287f6348910247d927a93b92612a2c04a00f8a89463c65a0b0918e48b91b22f0a62a1fe879e4b1518f19691b2463865a3188c4248b925605e9bfe2e09b26386932a3819f29463c65a0f59255461c79e48f4baf35fa56d2a2d00207a93f1196c2c22a283eea269c268eea5f62978bae196922246e835a398880a476465b0fba89a2818b462f882c21e4865a4619c2e6be465b0b0894e012803e0e681e61969072484465b253865a41c9199461d1ee46195324904baf709930a48587924b2a5721e792a92a2c2c23188c424638a8a0fc8a56292a4da2979e5a2e08bae3018e1a2bb9192467924670b9315467c3f246783c2493519f2538bda299912e4848e62939835a8e3512f216912d464c85a47591d2477912f2828e0621aa3652a2d18e2a291c670b91e92a2d906638918e0b08a8a46483e247b9186490912e547924d464c02e00f813621680520129e5a0ae9192484921e460886a0399e25464d19246e9e464be519321682828179ee621a817a4664a8b48592464bd919e0f880e62849e5a2a29309463cbe21ea82c20e6835e46983f264198e2547918e4a38bae46d9d0e0b4835e78b91924739211464c35e46451b746f91d649d9179463d18e46f91d647792ae45e518f39791b60d7918e743d2164c29193202a4e1463c35e2f6894e78b9d0e2ec8f6627391927a0a84646351b747a931646d9e2f48891ba4be80e63c4551f2169b026e3873a54751cf89c9181469c02e0149e5a0aea5f68ee839a1ea82c2216804a00f91ce07981369b9918245e919e46691a621a828281751cf97d9e5a00b803e297825225b813d464e5fa473931e4645cfb20f883a4a7a8464b55cef11d86668865907216802e217803e2d098f62949905)) (q (ReplayFast.packedGroup 6 0x29c8a6a29d8b76733832e7319afe34b9cde58e872613f9b869778a7e73589ba25f987266984ce1bb9c6272c876a1b244a302184fea72432f29a8076708a43603e8922980848a2e48b7626d85d21c9a44103ec48a72a80767088b9229a8b766a58c0a0c0832e73384a213885d26bf9cd608580fa2299cc503ec97e03e432f01d9c2212287266a59caa2e48a6a2dd8caa57885020cb9cde9279286a00801e6bf85d273189ba6e19cd625f8a7e61c99a613286ee7189cb21da93b9302c076708848a1c99a9672a8b9229a8b763028caa57885020cb9cde9279286a00805a6bf856e1749cc626e9b860859cd625f8a7e413a3fe669905609f8f0a0654c0b01d9c221229a9672a9cce1389afe128856e1749cd631d8f2a73188faa5d897e1dc911243f8c0a3424f2b01d9c222e48a6a2dd88a7980a43628f89b5128dcce01d9c2212287266a58af22b7a442731894223e84a238aa7f273788a66e144a37319afe72a8b922dd9cd626e85ae12848a76a58076708848a1c9a44273188fa72a84e229a8a7e25b98651e5c79643b448b1229cb601d9c221cd8e8673746df29a896d131c232969448b2e58b9a1fa8a7601d9c2229aa9026bf9cb629c8a761b39cb272f87ae6e1837e1b796850cbc502a75407701d832e6e1429b334a99901dc076737951e10685d638a85dd01dd89a0a6807608c9bd901ec08a44540770a6951e15b80763cb9cce32086fe10d8f8a1dc989a1229cc601e88f2732823e6f6448b6268b9a2e48a6e29d808a1319c6210380ba960429b547856e01d8f2e7338c821bf84360a69cc61229c62131cf2e733989a0228f8e432951e1068a6a13188a6236829d131ccb2177448b626808a13c80ba54c81310a7cc8213198f90a6d51e15b80763cb9cce32086fe10d8f8a1dc8f863ca8f7a8fc989a1068a7229a8a7629fa3fe01e91ba236829e12e84f27189afe05e829a003825a1229cb21d486ca1c385d50a7ca6a0a791b93cbd89a547856e29a850a85f9cc601f8c9a63d832e6e199065789cde29f91ba1bf84363e287723cba3fe01e88da0a7c1420c0829e05e9afd578c72e578432f62680820cb5907547841a17558f76268a6a85f9cc66f6841a547989a63d9b866bf81fa01f856e08f823273285de1759b3225d8e2a0539cde063a41e8ff58f729a8a760cda8b1626dcaa6a598f6732822201884d66268f7e3f2951e15b868963dd51e10685de36f9a9663d9cd963eccd234258f701884d66268f7e3f2951e15ba47a72f58eb181a8ed626d51e15b9e421098c9632086d673795e2733547f336947d590ca7e25f98f958eca6a29d872a9cf560f1ea92414a9c8fa4a94e2b1cb8e29578ca7229a9ecd54cc33e6f6551f72a951e2129bd9547dcb6166830d51fca7229b8c9e99b547b175951951cc5d60c353e3027820a03d532f177830d0cbdbda29a8a760cb82b9286cade95747e321c87e2286459715d9fb9164d32e1659f6a1649f89165c5be165a2754cbdf9a8a0858e8b5530b4c2859e16b857a871530b4c29f4e15c9f7d4c2c57e1689f314bec59e16b9c514bde43a86fa40d38accae38a52f325e9d89078c03e01281e10cece3e0ce52e77599f914b7df0658e52a30daa6614a7d2a24a752db21387920fd52cb381a8614a8c12ea2192a14adc8fa21d52af01b98994aad216a5952a7019a9cd03ec06603e5297017a7d94a3cb329be4a4b2ef8a4903fcbb203f4b2701fa879048c3e60484a872c98a8549ecb3699952773919471491c59ea69487b3268879055c57e05552431bb98e92d7c0d62d74c93142aa3101ecc9201e522337aaa1534bc08634b521f173a8c1486c166a144d530598d51485db5604b52136de812d47fc6424398c4a923447320e847147bc85aa4e51df2cb960d05cc85205c51db2f6a829475cbd2a294a432f48a4121ec07e21e51d30d7a676473c83e8e048af0d588ad46fc2e282ca529469d56a0a0969d16dc5b6466c5e60c35197140a9ad461c64e958415717d81566a4518301b897a081818d45ec5a216b9f0144bc59e0c34fc334f9ac93b8e0667baa07616b830d0f1e9e215683660f14e0f323a3b136cc2de3734a4b2839e71196c65a36c8a4a0c34db3868a1de18d9ff1292c5ae7cb86067d4465b876a1b21809ffd120c64a6f1431319ea46612042cf58584765a042c7861a15e84a947e84341df36c81de65d42c30ba86c285542af17a84aa2b0412f0b193360c4a3a635f88aa314865a0b382ae0d5839a0b0804a00f92d69a681f612d929e06a88425f99fe68018f6e0f9847642391b24a089d604b465b0b182ce0ab83560c4865a4cda5ca2ba91c61b593369728e3239b88aa4b5925e006929e6009281196ca8a78d88aa4cd42c73188c420b18e1e2168e0e38642c724f885a6e382ce0ab83120b0802e318805219683ee1e48a4a4cb8e6e798879e2e09c0e4ad82c61b2a06293aa1621fc87a2a6aa4d1292c2ce0c482ae0b0865a2168a4a2c883ee0d58e06949a19221a879e2a392a9292cb22) (ReplayFast.packedGroup 6 0x4be852e71442573528412095853244b9c3114ccb9229c8a6e29a8b761cb912e7169c4a336947e31b92fa7148ca614bc9ba5909c41095c6d629a8cd214b870e1cb82566c8896e5d742570958cd2a668f963df924670a9c5a096853270e452f70c9b421678426154a999149ce8e76a41571c987361c4800e01d8412352852e1b58b9a2e58af62be87e612086761df864e169852671f9b7e71b9b2a01a837e1eb81568fd45271698b962e687e61a8869e14946a36d29d6214884cea1582991a7c37e1a79b3a1eb87565a8469f17f837e01a85a68fd8f029088fde3f4881e91f87ae1339d19193dd067569b967509d2e6d0864e71d4677352841229c8a6e33c864631b845265a464f09685331d584ce0a6a42aa8b452f29c8a6e3368caa31b45276c784ea6ea452374b9b9e6c59b4913ac20273444036ec897e6e9432f16785a670c427ba2784363259db105ac06e01a9b75003c00e1c38169095cc8231e9c59061c9764bc416b003857a0c38512026c712175400f00386d66e4809a05a9d063569d0905ac06a15e8152144872605a8f8a9088256061821e09e9d15095c57a01a815205a8f8a9088a6a2bc8ade095832e745821e063896625e9d1e445a85e00a808a51f89450cbc51215e872609e425715e872670a806a1b59d1232684363de8f8a1dc8eee095872e749427b36f932d095c8526f8806a29a8a7e8ff817a25d91ba745823e08e9aa66ce84d6a89827a4a5409b0958726095809a003857a05484027489b927419c6e0cb806a0df8fae3ed8eba90898eaa6ca3f66a99be207e9b3a02c84a1100c712095c09a003857a14486d6095870e51c425715e81527489c6e70a832e12f8911026c256026800e15e81521b5806a10087121c6870e7549c32756832e3259b2d123c7221c79d59100c57a0549d22741832e3eba40605ac6d61c9872e70a816a7494257003857a05486d66e49bba0cb87121c68fae6dd9bbe901825505acc9610d409b003857a0548402339809a6e49bba6ea85fa0cba42e3f1867a13687126dd409b1b58d5a05a87aa026416b0df806a1fd857a05485121b58b9a2e5881e05a9136409902240b87ee1ac85ea17e85f6901a42e9089b5e14ca9b264f8c0e08584366b784ea71544032e687f600385121b58b96100848e1ea87ee1ac913617a85fa17d84b60319b5d123c6d6356809b0269d09100c7f610085122e68b961fa44030039b92026ca7229d876a1b4400f02687b62e687f62e585121a387ee05a848e6c7820215e81520039b7e1008676149448f02687b62e687f62e585121a387ee05a857a054800e6df84021499b6e90b8fc6031857a1448a6a1a081fa0859a7a128833e51e44471938785100c5ea17e85f66ee87866c7416b1fd857a05485121b5837e59185d610e961e44d866ea6c815740a881d003c09a1ed86d617b91361b5857a02687b605485ee1498fae3f88eba00387566e7400f1a786a20038c1e123409b05a87ba6e7844601b857a05484021b5825a055832e3eb8fb69018fe2109843612e84da12f8c123058c961a98eca1d4809a14b872e148452f71d9ba2750452376c93ba7284157111816a1ee852275c87ba055852e106851225485d622949531cb9d7a01b857a05486d69518f7a90b825a1009c7e2549c8230a8eae0289b4a6fe9d6a6ae833e3949d62142947e00a84c514bc4be71f415701b857a1b5852e13684be7239c765789ca232584363dea42e0558dba725452f17d857a1b5a7be9514523096844601b816a1ee857a05486d61039d7274b872e75e8c9610d8f7a3dfa42e3d18fcaa8b87523b185f6055852e75a947e75884da080857a148867d3cbca7229ba6713cac4ea9ff4ec76d2839675c4ebf34c832e3328fba4338d8130bcb96a13444705a87ba1119c39309c4ce712444705a87ba11146ab114830d05ac57a054816a1aa8c261c987366e59c7675685ee490a3e61494c277069c326dd85ee1cb85267168fae3f892411aac57a05486d6106806e309825a1aa416b05a857a05486d61aa806a0968c2630b9c323eb872e3f892427164c2f149a58e17a9b221e1832e715478733c87864394c273e9a43214c46ab15e81521b59b966dd872e01b9bbe32584363dea42e3ca832e6ee416b05a87266e5416b15e815205a8ec63ec852617c84471c99d2d05ac25a01a868e15e815214484021b586aa43b8c2e30985323eb8ebe026816a13985121d4809a111840e15e8b9a2e58a6e29d8af66e884a63a687f23cba7a6073905643f904d415c21641593cd43fc79e969505708584e24ec9abe758504f1c99aad3cbc44e639416b1038b9a2e48a6e29d816a015844e0c344471038b9a2e48a6e29d8cf20e584b205a84453cae42e3d18532149a58e30985ee1a886aa1d4825a6c783966df4f0b71d9ca21d09c19302cb762198b9226e8a6a6b5964269e48a715e830d122c302131432f17ea7b103ec1fa080813a02c9b1d01dc076708848a03e832e1c998f10cbc07670880fa021848a72a8b92))))) (q (q (ReplayFast.packedGroup 6 0x85f9c8632684363e38ed606b9c9609589763719c89095c6d67069b7e01a8c9a10d8f8a1dc8a6a21ca3fe236910a72841af34a897e358408b12e80a600380761b58a6a095806a101808a111950633981564be81ae13586a213ea17e1d486aa43586a63e29b5e764a422053820225f818d1aac6d6762870e1cb8c9a7479a8a76e46a729aa17e1b58c8e4358d2a3e38ed6358897e0619d821e289329549c011a8dad61cb8e826b841af33981564be84ba5419c566c8820218481ae3f48681055c41229c8a6e05541af080814e01a841229c8a6e908877206b9c42193a3fe0639c5a4be8cae34f8c6d193c97625f9c463719c5106bcf0e9088612080814e1048a7229b8a6a85f8ca66a18c6e0278d3e06b92fa271818e71189662264447101808a11184da2129c09111c84a6f2408b1018256029800e01d86d60cb844630d8ce619d837e150806a12e8b962bd864e72ea7f617a8e9a0229b220808f068fd408b12e9cba9fd8a7229d84da6d4a3f65978efe239a40602284363269d8519ddc321369d41193c75219d876a70a864e70e46771d484da1da9d1a758864f1eb8795150c54213684d66b345436a184e2712444712e9b62101832e09584ba029800e01d8b962bd8e9a1e084b202e8446597837e1509c31111ca7229d853a1119e39150c4d66ab44471048a7229b854262c85e5101c25612e800e01d84122e48a6a2dd844614b864e1018f2a19d853ea8aa40a32f89ba1c99d4a7569d3616b9641101c64e0038076111852e12e87361019aae6b59ae217185ae9028c0a6b0440719387360038076111852e09584ba138872601a9d4a7569d421c4950614c9d066d09d36101825a053809e2148a7e3ab90422a9464f0038076111825612e864e1cd85a614b84121aaaa2a19d869f6b58e8e6b8467729b8a76021a739193c52e12e84e21cd837e169806a3a19db21c4950614c9d266da9d96101825a053809e8fd885281c45332e48a6a2dda60290d891e26d452f1048a7229b8d3e32d8c6d111c25612e800e01d8a6a339844613887361c99db275085a60df8526172a40a5958a7e7614527750852676c444709584ba0038076111904e169837e1cd9ae214b85ca3a39ad514bca6a902965629f9ac1111c4ba003807630d80861198a6e29d841202e8056151853e1e08ecd095c4ba00380761b582561118c363399baa1389a7a1cd87260219bbe6e58466172852d111c6d6003807609580a612e841229c8a6e1119a7a1389baa1cd872632a9bbe6e58c6e34f852f3a39bb1111c4122e58b9229b8a762bd8b760218f2a02e805614faa2a3a6a40a32d9bb210089ba16b9901095c4ba1048a7229b8a6a05a9b7616784da1359baa69e9506339a17e6c79ba6053820232684363e2a4220638402055cd3e5ff40a7003807605580a66dd825612e84be1359b7e69e8cf2191a7fd095c00e01d815605a80a66dd859e0959b1e10486d629c8a6e1098f7e3f286766df8cf214b864e20a9036179425705580a66dd859e05a86d61119b7e12f84263df8fca14c9b9d029c15605a800e01d84121b580a66b9848215b882a179947e111825671d9c3209e84263df8fca1049ae6120882a179947e71d827a15b9d2e14cc5fe19e4257003807610481560299ae6120882a179844651f87aa15b864a05a8a6a0df825609e853217f896e5844533055800e01d84126b9848220a85e651f816a15b87aa111825609e86d62079026901a54670e427b12f8c25095c6d60959c1a1099bb63e1425712e91861a740a7055800e01d80a61fd85a60df825614c84ba09e9b226ca84d633c86469ff9a7109ec15605a800e01d86d605382028fd8efe901827a179852e70692ae725427b12e841251f827a3cb8cf21a7dc1a1369c8d09ec6d61d3827a706876a6fd453309585a6055816a00380761b585328fd8efe3c0a4063f7a546706864e1ea881d14cc6d66c89b2a109864e3e187aa6ed4257055816a169800e01d841209584be1b584263df8fca19d87f629c8a6a14c85e625b962e381a2ae6da4533169830d095c5a66c8a3f63bf8eba0959c4a1338299095c7f651f9199029c15605a800e01d8a6a095856e14c83fe1a79b2270c870e70a814e08080a6173825a71486a213284ce6a19c4a85f9c42214897e8f346a31808202053a47202983fe8fc8eae308a9991a7c56e1b584be1098f7e3f286766d085ce1cb9b5a3a09b6919dc60291f4533095856e055816a003807614c85ce20a8d4a1cb864e7069ca26ca9c9605382021be8f8a3dfa4223bb8fca0639182259897e7229c8619d8022022856a6a385ea135a47d19dca6a959889e72388da24884da4f89a8d193ccf2191a39600ca65e12b453315b8d4a10486d629c8a6e70c9c761798cf2191947e31b8f2e750827a32c874e7568f8a74d876a1dc98ae12a84f26ab4257055800e01d825614b912e706452f33c86469b189be00ca889095c15605a800e01d84122e48a6a2dd825612f84ca1339c327129a861cb947e85f9c5a) (ReplayFast.packedGroup 5 0x29a8ade022818615b85a603ea40a6e59d4232d852e74d846600880869c29aaea8688fa1f9986629f848d061c00e01d806a0228dd2172800a0298dcd022c72610e808a0c380fb16985ae752408b00280a600380762bc8af614b84e633f400b1c98b760228b9214c89ba01a8a6a00285062c1856e03e9d4a6e59d3625f819661c82826fb833e53f40fb0028506022853201a80fa10081860df840629a962e25f886a768893258840fb2c1856e14180862dd808a2e4853226e806a02981960df9bba6ec9ba66db8c8a06b80724439112906a42221c88da03e93d206382320539b1d002cb760228b9214c89ba01a80a600285a60959a7a6b09ad60df897e0654257169808a14c806a0858256100837e09e84073a29d8909ec5320618a6a25f9da20c3843a58b937221a8a5a58842571698b760228b9214c89ba01a80a6065837e6ee9bb20959ba632281ad095c05e08591064448ed68fca4223f598ea063867e6df814e17a84ee33990e66c74197589843a593400b7529aae6e59d5274d85ae085805e322897e06b910e444a41a3baa4222a9818e065800a0a080f1022ccaa00380762e48b7634f852e1728d12371a40a26b8d7901ac00e01d825601a840601a825602284be003807609e9c320a5c5ce0c3427b01a808a09e84be3278a7229a8e1a3a19c5901ac25602284ca12f80a62e48a6a2dd806a6dd827a7159a86714a17e26e9c42322897e06b910e906a3fe716872e179a09670c406b0a587f6095808a13384ca029800e01d87121cd85261a78b762e4853226e80862c1806a3a19db901ac3fe01a9bba6e99b926ef8cd634a885232281ae379a37501ac41229b8a7601a837e3a39dc27658606322897e06b966e444853e90880568fd80b26da429702284ce0ff80a61c99b967529d5275087121cd8d2a33585327419d5a74d8de63218a7e2148c321dc8aa5095c5a616b82564be8726752425719c85a615b808a13284be12e800e01d8a6a0959b7609e9a860cb872e716a17e3278d3e2e48a6a2dd9c4229f91ba6f58d79095de22413408b02282560a585a61c99c750a5c2560228b9229a8b761118296980a43614c89b672389221389a8d0a5c08a1119c96095841a6df806a0299c9e12e86d62e48b7672189ba322897e06b910e444a41a3c9a4228ff8f0a728837e1c8a3f6065964e71b9b2a085844e0a59a8e1229bd1111c2560038076101c5ca0c342570229b7e01a80a672784ba1b58a6a706859e13684d67239a8e)) (ReplayFast.packedGroup 4 0x3ca7664d400b002808a095919a09586d601a800a05a808a03e84263df8fca029800e6eea47a6e7400f1b5806a002816a02280fa1098f7e3f28f863f780a600387aa9179d5291e9d2d003c6d6003807601a808a002816a03e84263df8fca005914e9f7800a05a86d601a808a03e84263e2a4223df8fca0299b5e91e852109ec33e050425702298c5065c9229664187184867d03ec00a02280fa631919903ec00a0299b76022806a00380760a59c320df86de2e58af63a69635022c00a05a806a029800e01d856e16792fa0cb9b76715808a05581867108d1203e41870558ce67068a6a85f9a8608598ea0288f963e7a4263bb80f6236aa461c380221cb9c2a9c2960e71640fb219864e2e48b762b78dc62fd89ae61d408b003807600292fa34f80a6167856e01a841229c8a6e2bc8af61b7808a31b80fa33f408b167800a0038076029806a15b92fa1b7808a7109b7629a8cae7168a7e35b9872060962d03edc562e58b922bc8af647f8a026c88e9a08091fe6c898862719c4603e8a4e4f740fb7128fc23949c59022cd3e71584122e58b9229c8a6e2bc8af632c8c6e33f91fe2809b223a698862719c462678d79002c726002806a00380762e68b96)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(1,14317174956040),(2,14524141822477),(3,28368791731),(4,14315832778760),(6,86580),(14,8388060300262544),(17,4421283068725254309),(19,7755433902163608),(30,16315023723145),(36,4403268670215762066),(38,12943602047658),(42,8986678215394452),(43,29711496874),(45,11565176787588),(47,4439367835568378503),(54,7931145443436184),(55,19524392069132),(63,4088545417140809),(64,3500503712831706249),(66,984109663875323186975876),(67,8177644760814215),(70,14320670941829),(71,7894171539812496),(72,22722978446),(73,27019784849),(75,105667),(80,13766483845257),(81,66972847),(82,19251257945105),(85,16317849118379),(87,2310156276534588028047),(91,2309884862016245805200),(92,472901975265379155712518),(97,5480285985354817551),(98,1007151529888315349514),(100,6838640511356036),(101,14596634151561),(107,6561154026616150029),(109,58550957),(110,7893690234510900),(115,3500961729889246852),(116,17548478867635),(117,3970641080187719812),(118,27287956622),(119,34279874207),(120,13423693340815),(123,14179607584911),(124,5174290599591316502),(147,2586296804684985543695),(152,12803069782666),(153,16655125145237),(154,16797136160921),(155,16174088808091),(156,12252776573075),(158,13766486204553),(166,10351427526348303),(167,24753123380773),(171,1087826157248697011297833),(175,28501422229),(176,3357094069506178098),(177,1116197322051418265829484),(178,161565),(179,3284965267565465116),(183,31602348200),(185,8670639898833543),(186,42024595),(193,37587527688),(194,435270455049298007042056),(195,88108),(196,1839371977499889703),(198,16309915047562),(202,6488884845309349897),(206,4457805617201508002),(224,4041781398425057805),(225,2649236575264828042257),(228,6146150981033273356),(229,32125832847),(231,19657937923086),(232,19662099986966),(233,19662099986958),(234,577218187818277337841174),(235,10066995192540174),(237,7894105345779741),(239,11016497343630),(240,21516596374),(241,6556273527832735),(242,21516594318),(243,21381065870),(247,30253334161),(250,59060881),(254,20075359784997),(264,26757124263),(266,32677140652),(267,34279888073),(268,13353363513988),(269,10280715588487684),(271,30256771261),(279,12392635386500),(280,15692245061797),(281,15691170269828),(282,15692244011652),(283,15692245060228),(284,1952535676790284430896671),(286,32946903732),(287,59091651),(288,32126883471),(289,10351220965264902),(292,14249539490446),(296,11360360534662),(297,12530342776454),(298,15829952975015),(299,15828877659782),(300,15829951401606),(301,15829952974470),(305,5922058785329796),(314,3697732239498765),(318,31320526473),(330,8636282449259699),(333,1911746575155615242),(336,8177296181584425),(340,151333),(342,12805221734026),(343,16105367754923),(344,16103756617354),(345,16105367230090),(346,16105367754378),(356,16243074031661),(357,4258020138482423308),(365,61962404),(399,4267729238553),(406,2199420005961155763748),(413,4186777297999651369),(421,34291150495),(427,4511953607518947994),(431,4902630611648519176),(432,12806297577106),(433,16655125670067),(434,16654588274322),(435,16655125145234),(436,16655125669522),(438,8597929985124405),(440,16317833628297),(444,16042559885449),(445,3785890217501),(466,7755433906367141),(470,1126370396328040090650),(471,8595168697018909),(472,32945563827),(473,5174429134292276250),(476,207685),(492,8316455009966139),(495,11052161512006698),(496,3680999869645070861),(497,8122879207965),(503,25282045098),(504,923799119578130554884),(539,11405519212284420),(540,11406618723912196),(541,11406619797654020),(542,22276404709925),(549,8600753134480005),(552,15695473642116),(554,66942647),(555,9998689913027089),(557,276136581428261460399113226),(559,8989219225161359),(562,8670639898832007),(563,31058927306),(564,27564006052),(565,15833181032070),(567,2129786263060124182),(568,5849485163033),(570,27564006058),(571,15147331832453),(576,849632535856824985617),(577,5911824375046506504),(578,880042067967815525622822),(579,9857678891561489),(581,7367231530934409),(585,31998186126),(591,59085507),(599,16797136145029),(600,16108059989642),(603,108713),(612,2093475991198667276),(614,15693453019780),(617,15693453019797),(618,14664816235181),(620,31730014916),(623,16448427742887),(626,11759150178276422),(627,1126911498020117295633),(628,6020684891277516305),(629,11759150042456590),(630,1356409523169436475604502),(631,1130697148568806995342474),(636,16383207118022),(637,14321487285390),(638,17551302664846),(639,3212407602299559465),(640,16383071587470),(646,17209454072986),(649,32002907849),(654,59087561),(656,14664816235153),(658,22825489685009),(661,30251761809),(672,11970670340647492),(673,11969020128410137),(674,30120445557),(675,59087513),(682,32805067465),(683,15147331848340),(684,16796599294612),(685,16796599290004),(686,16797136160916),(687,15490522110117),(688,3212407602298773033),(690,57594886676),(692,3085761198471752987665),(694,7642263195390348310),(703,665327331016819347974),(704,15691170269833),(705,31317904009),(713,2960444330364965),(722,3068292414222129705),(724,10911423888386582),(725,5118802502559740948),(727,26349670917),(731,295536007888346133676176406),(732,16448426692230),(738,17281662946454),(739,19662107328025),(747,66940527),(761,2032878054890896442522),(765,30256771280),(766,8354807199127697),(767,30256771232),(768,30256767136),(769,30255718560),(779,66968787),(804,31329689737),(819,31736307343),(823,34285388962),(841,14041632284717),(843,64309897),(848,8425243860378778),(851,17273598334602),(852,27291900075),(865,6597182617747481127),(869,16860746704530),(874,8989225404423842),(875,4602202692570930850),(876,16386972553384),(884,23129511976),(888,29979920429),(893,8707264019253396),(895,17212950832818),(899,10281332988987913),(904,64334004),(905,31722920617),(906,32945579709),(907,16383207119558),(914,4169151857939541654),(915,1168550028691361324145802),(917,6058736369181),(924,8847113526539938),(925,15489719176334),(934,34291182830),(935,217903),(936,66974958),(937,66972910),(938,34290130107),(940,203625),(941,32928518309),(942,203559),(943,2003295967061759498),(944,2272956331818542517910),(947,6556823552086183),(948,8989296682960034),(950,6795092920134543368),(951,31998186697),(952,8315353613486100),(953,969752721797568008708),(954,203529),(956,17548610459295),(957,156453),(958,201485),(964,2784860963086856),(965,146193),(967,217873),(968,17555470255266),(970,15828877396617),(974,215833),(976,16798740150284),(979,213789),(982,219933),(983,221981),(984,10915271640109599),(988,219935),(989,221983),(991,201509),(992,8142874722520726),(996,16310720352421),(998,21516594315),(1002,7614145051569800),(1007,217901),(1008,16868134967467),(1014,147229),(1016,203571),(1017,10104245042033684),(1019,213813),(1020,215861),(1022,1071499419315082643476),(1023,211767),(1024,34271477919),(1025,215863),(1027,211771),(1028,213819),(1031,5678693757856812054),(1036,199487),(1037,8530935482505890),(1038,7444245549811274778),(1039,16730165448872),(1041,10386271933336068),(1042,11442425605167148),(1044,4087236384799258),(1046,6274522567694890),(1047,1018473647945519507741355025),(1048,12254091696683),(1049,215881),(1050,30255718048),(1051,2128589581273279505),(1052,1534043924424062495),(1053,5849222494746),(1054,217933),(1055,219981),(1056,211791),(1058,3091958432413905595406),(1059,217935),(1060,219983),(1062,16105769883291),(1064,2114708356470792),(1065,215893),(1067,219989),(1069,7443259973730594329),(1070,7516303143849202714),(1071,215929),(1072,7732475925962986522),(1073,199535),(1074,208745),(1076,188269),(1078,10488935200871949),(1079,20217631100425),(1080,8529765377337492),(1081,15828877659791),(1082,31724494509),(1086,27295046827),(1087,6379935585079940),(1088,15965241806889),(1090,16867600208040),(1094,19523452548121),(1095,12392635386517),(1096,20287171644462),(1097,66974966),(1098,11546325554582033),(1100,2254473557982238286980),(1104,4087236379032089),(1105,1659510221278818836),(1106,16448428265639),(1107,16311526184591),(1108,8597928898748461),(1109,2784588235816465),(1110,7568867561991580686),(1112,213885),(1113,6838365632402564),(1117,8599858836490885),(1118,11291497620013),(1121,32122162831),(1123,59087505),(1124,10068165572442649),(1125,32944507524),(1127,59085457),(1128,1660425014953128468),(1129,8949220439779349),(1130,520199608588817691063318),(1133,16799256062476),(1134,28491950096),(1135,3843903804776723089),(1137,14872046561432),(1139,10101975558667802),(1140,4060769173009),(1141,3844292071432464516),(1142,3811454284453059009050),(1143,960674628298933282824),(1146,2032985824551996826756),(1147,1206522923133316787170964),(1151,11842745355919),(1156,66946705),(1157,66953411),(1158,27702433451),(1159,31859234459),(1160,33216123572),(1167,59063961),(1169,10281065629633037),(1170,1534008740051973663),(1171,3768005399301863953),(1174,5851894030819369),(1175,66974895),(1176,34274635423),(1181,17548074113195),(1182,7931148401453193),(1185,26488164517),(1186,32935078037),(1187,37595394580),(1188,5849088813593),(1189,9291426235685385),(1191,51207214),(1192,17548748612767),(1193,3699591022661129),(1194,17551437684386),(1197,5840366359381545476),(1198,7894104567213621),(1200,14592727389828),(1202,45656349257),(1203,2994729975557140),(1206,15418443775120),(1207,22860087341),(1208,30254926005),(1209,8598475693645836),(1213,2033040466503014632085),(1217,22860037165),(1218,16240656540205),(1222,24607800977),(1223,10068167183053329),(1224,14538715437474318),(1227,31720032300),(1233,30790490825),(1240,8989219225161895),(1245,17554119159458),(1253,8670639495398041),(1264,22550610727441),(1269,17552509595286),(1272,4758337853920645636),(1273,5851608816311849),(1274,4087236250592285),(1275,3284754176798179487),(1276,34267545230),(1277,7049264363806857),(1278,4422058226711889058),(1279,1485003184223974591591962),(1280,16861684125861),(1281,17547939893415),(1282,11429480550953),(1284,1533409364335669777),(1291,27831123601),(1294,3681350754518710797),(1295,8316453934626861),(1299,2899531624674938615325),(1303,3826100923738925065),(1305,3785890217498),(1315,19730826814493),(1321,23529862289),(1328,3716535675418321423),(1330,49109664),(1338,45656336925),(1339,3609013347925107209),(1345,16034633436815),(1348,28491966992),(1350,14591656800300),(1352,5439181568529),(1353,520199608483265648538638),(1354,11014210855438),(1355,576997368096435623181838),(1358,1959072183070367490191),(1368,185097),(1371,6415946446025239),(1386,539329297475363698656260),(1423,5438644695569),(1475,5845903618882065),(1482,3068225480511735821),(1484,2784864855931409),(1485,1443936741721647121),(1487,7425738431041672204),(1488,305071053644831502460243746953),(1490,558052327427864606288913),(1528,6415604758167185),(1529,19661164658202),(1530,59095241),(1531,10002613239036442),(1532,8989020060222626),(1533,1736990112672209195556),(1534,19253272785428),(1536,4155541796699674),(1537,31998450349),(1539,5638851964182024),(1540,4439367835568381575),(1573,38133316108),(1575,14592729737758),(1576,11013382480399),(1577,1089783610352114347025),(1578,16799269720072),(1581,8950868622981645),(1582,978561762944125771786),(1583,849867392365554577940),(1584,7367644654674063),(1585,49637932),(1586,4257390401121187379),(1587,5119330199421596689),(1588,5849216727577),(1589,16309646347919),(1590,34273574542),(1591,11422413334),(1592,59087555),(1594,20218437193225),(1595,2995696216324634),(1596,31320001161),(1598,12673602937704487),(1599,2078699619099150),(1603,27566103185),(1604,997550031683802380826),(1615,12530342776463),(1617,16036111405223),(1622,17555603364910),(1626,16448965138603),(1628,1903299597025624728079),(1629,34288017038),(1637,8601226628323876),(1638,1958964095570115061790),(1644,24474890292),(1691,16247770136621),(1693,15972892217385),(1695,33204556433),(1696,3356741605425482884),(1702,15897598187146),(1704,5922471102452356),(1706,34150115894),(1709,28501960856),(1711,4582214040905596432),(1713,2310120247737564354731),(1714,16868142848172),(1716,4403372845578627644),(1718,8531072653024930),(1721,32123213455),(1725,997568046151027143697),(1728,30254925972),(1731,16860476166309),(1732,3212344186721561108),(1734,3825678988572967576),(1741,25271017097),(1747,5849224067609),(1760,4259644135578360484),(1763,32808217284),(1768,16036109831814),(1771,4403830242407389756),(1776,30255718093),(1789,16448427479207),(1791,41759897),(1793,132034028366029406945637230457878),(1796,23529861777),(1799,49102489),(1801,59091609),(1803,66962079),(1807,23529860241),(1815,37595394568),(1817,19661164658193),(1818,33603536538),(1820,5922058382938758),(1828,25854119800345),(1833,19246962977809),(1835,9997661133616145),(1840,4296624496732703),(1844,3697732239499279),(1848,21310432104991),(1853,17556665624210),(1855,8599498025885717),(1856,27836125871),(1868,1996074744839839223940),(1875,4402422312391179324),(1879,4402422312391178288),(1883,7895466451964444),(1885,1007656318998974965025924),(1891,8989294794986146),(1894,496791068624948602080260),(1895,11978433175173),(1897,12874882309805),(1899,7755220623109253),(1901,5660817893910927901),(1903,8386824965545642),(1905,32946874533),(1912,1588048768432087560),(1915,29167271578),(1918,2562834687804584462),(1919,4087720769235988),(1921,28642218644),(1922,7048441742037636),(1925,16313948932745),(1926,22859012653),(1936,10280714513697284),(1939,11704626863624),(1942,59091616),(1943,10844765995952660),(1945,4185966406041653301),(1947,3391923568417982984),(1951,25146769567),(1952,19661701529113),(1955,4087232486191633),(1965,4601991104767824016),(1967,11016496292491),(1969,24603868826),(1970,8988677133927586),(1975,6625946055496231),(1980,2356219340088009656976),(1989,28100862601),(2001,16654588274325),(2002,15968194580525),(2011,8596272369131565),(2017,16310720090277),(2033,3970394376047501961),(2034,31326309001),(2038,4259644135578359460),(2069,11968745252874777),(2074,2273100658525699920039),(2090,8354807868920492),(2092,7505286945907333),(2095,25854111673897),(2100,2356417672327721208482),(2112,16796194523781),(2119,2787442124183145030158),(2127,8636488332961964),(2129,23129574037),(2130,31720030253),(2131,12388863850512),(2142,34279874190),(2146,4259470416373979850),(2157,5378642594998538279),(2158,30791802573),(2159,32927468181),(2165,8389985924372134),(2169,4439755275991592073),(2181,4085449005219357),(2183,16380380142246),(2185,1893238906763878415),(2188,739295614647971359761),(2201,4131853532327646341),(2209,8596684682844709),(2210,10280714513697293),(2211,1064787474190183441),(2251,3753903960814033468),(2255,16860475116164),(2268,16040145817797),(2270,62509165),(2271,25140739734),(2273,41756302),(2274,5660817893913029149),(2277,16448965138058),(2278,17557202495122),(2279,6626087655202312),(2280,16247378778820),(2281,66968763),(2282,30253355662),(2283,27835850399),(2285,174877),(2286,59087520),(2287,2310120247737570400922),(2288,213845),(2289,13839371951271),(2290,6836922257054852),(2292,16935246204054),(2293,16310720350852),(2294,217929),(2295,193335),(2296,211743),(2298,146201),(2299,9893138809500692),(2300,199463),(2302,27295045803),(2304,15695473642133),(2305,203557),(2306,26486067365),(2307,16797136956100),(2308,20278834384912),(2309,16797136956052),(2310,203589),(2315,199467),(2317,28506688165),(2318,27432946341),(2319,11759150178277958),(2320,26488166565),(2322,4294045636832810511),(2324,34289608370),(2326,49152838190),(2328,32943204531),(2330,20278834386984),(2331,16860746438821),(2333,8989294401258658),(2334,10703685445507112),(2336,30256742553),(2337,17556526153366),(2338,3500750621911618697),(2340,11422951961),(2341,32808217236),(2342,1965296500801282052),(2343,16035842445477),(2344,59091664),(2345,59093197),(2346,566865534806481813436712090),(2347,6274508877487655),(2348,577218187818277337052182),(2349,34274623647),(2350,30256742033),(2351,2236207379969595496098),(2352,11416121878),(2353,4041781111600467999),(2354,1089476908180620981270),(2355,2994940296313369),(2356,8596278272615957),(2358,59095185),(2359,8423450695245967),(2360,5849216201753),(2361,45656324633),(2362,29711496882),(2364,7982875949593),(2365,34284598967),(2366,30120448089),(2367,30256766624),(2368,3099870775226902),(2369,5851608277340689),(2370,7329355268373009),(2371,4511425704497870495),(2372,19526677969434),(2374,1551522721221557243621896),(2375,16317309627028),(2376,1659437721558722568),(2377,6058736368154),(2379,29975465615),(2381,32930621093),(2382,38133316116),(2384,4185966541855019532),(2386,17005043355816),(2387,10915272581729305),(2388,7367300252774537),(2390,4088957734001225),(2394,66974903),(2395,66968759),(2396,5849088813597),(2397,1803166914215944196),(2398,13386364314761276),(2399,3970782161138690180),(2401,10068163423646225),(2402,11757019470249489),(2404,7047339142091398),(2405,19657938711054),(2406,14595962014345),(2407,11757088458445326),(2409,5921439236297348),(2410,59091615),(2411,12389946037892),(2412,7047339814490758),(2413,25140472974),(2414,64345780),(2415,16245767606917),(2416,171807),(2417,10105484690101262),(2418,66972859),(2419,12389946035844),(2423,16310719302276),(2424,30256763552),(2427,1040916718495980977208977),(2428,10351839440555526),(2429,59085472),(2430,38401764895),(2431,5154901806030795798),(2432,28507736741),(2433,28395928590921),(2434,16247379040923),(2435,16995225774216),(2436,3811453721503374023194),(2438,33752991924),(2439,11422415386),(2440,7933291039),(2441,64343732),(2442,1660109527728273937),(2443,548607702796184329402897),(2444,11759150178277902),(2445,3825679535355226653),(2446,2996179809112588),(2447,8809037422996115),(2449,1163827537165161588665478),(2450,32528492181),(2451,16313948932740),(2452,22343102517285),(2453,8987851014893218),(2458,4401152509595106833),(2461,19661701529105),(2462,19661701529102),(2463,4602343361617167522),(2465,1182874106877835327127194),(2466,38267547167),(2467,34290114223),(2469,34279889606),(2470,66942639),(2472,32946890917),(2475,34279889550),(2476,27836898958),(2477,16868812356261),(2478,31197601455),(2482,12006270256068668),(2483,27552717960),(2485,58131757588),(2486,11416648217),(2487,4902734380209021448),(2488,16103756617349),(2490,16789057577487),(2491,34150116471),(2492,49371811),(2493,17483249020500),(2495,4041782090474219024),(2496,30117277785),(2497,8213862748890262),(2498,16311525660298),(2499,30120423513),(2500,25277581357),(2501,2309849960700758283930),(2502,2180107296821870860808),(2503,30120437877),(2505,66972893),(2506,150285),(2507,1893238906763354116),(2508,4061845011982),(2509,25140739731),(2512,6132957785691273),(2513,1182753896725525078029450),(2514,19251265810961),(2515,20218434833935),(2516,66974937),(2517,7982882241049),(2518,19662099986969),(2519,4402138080173124125),(2520,17557063024282),(2521,34287505583),(2522,8989226218652834),(2523,34283536543),(2524,6054435633689),(2525,15969947823752),(2526,7121680921),(2527,34282487967),(2530,2079111937008140),(2531,34139074076),(2533,1016014860524095028762),(2534,11422416413),(2535,12674015933009960),(2536,49364625),(2537,3500961728144154244),(2538,7259957204161673),(2539,34286444233),(2541,8988401584932002),(2542,2106899606564699736713),(2544,58544168),(2545,10351839440555529),(2546,14317050222218),(2547,7931148401453188),(2548,4006810749039628455),(2549,4582072343223623208),(2552,17487963188404),(2553,15972892756009),(2554,16035036089990),(2555,8600477313896613),(2556,16310720350869),(2557,12530342776457),(2559,15828877659785),(2560,30645766805),(2562,17557085608657),(2563,3717099190057197582),(2564,4042696871241345567),(2565,34146969717),(2566,2051487103507484191878),(2568,32943463082),(2569,8070026430335114),(2572,59091661),(2573,59091601),(2574,34273575071),(2575,7516303142908893722),(2577,66940591),(2578,8354461990884038),(2582,59091663),(2586,4401152921913539097),(2587,31736304273),(2588,11422416409),(2589,17281526635188),(2591,13975829765705225),(2593,66962127),(2595,6133578140294794),(2597,3753620561691179021),(2598,30253596825),(2600,27556651662),(2602,31729223825),(2603,9997661137811994),(2605,12944406305444),(2606,27556651656),(2607,3098358543817736),(2609,14316375978641),(2610,28642218677),(2611,8316386694486697),(2612,3100283361309204),(2613,15147331844789),(2614,16317309628629),(2615,15829951401615),(2616,49378979),(2617,8951423206175253),(2618,1903155066357981917199),(2620,33065617046),(2621,2309344430060961598596),(2622,188199),(2623,8314513383508493),(2625,17557080868002),(2626,8600133716494996),(2627,9997661003594266),(2628,24201998485),(2629,4602273061315110050),(2630,17551302691985),(2631,8072092585397444),(2632,25869826420249),(2633,7442766773364734481),(2634,64864973),(2635,16248581745325),(2637,4403829690235648045),(2639,8530729728574626),(2640,28367743155),(2642,15692245060245),(2643,4367839246761165986),(2645,6627054722830468),(2646,31198650573),(2647,4313616547761430152),(2648,32004741829),(2650,59078801),(2651,3100011436192793),(2652,16310720088708),(2653,11407241090701833),(2654,6415949295079045),(2655,16867597052072),(2656,21586252686365),(2657,16317849112744),(2658,12390349482628),(2660,17273598859435),(2663,4830535838628321796),(2664,2473829706062095981060),(2666,13010976459396),(2667,32927468164),(2669,16861684124292),(2670,3718014944998923913),(2671,23441402243084),(2672,5849222494732),(2673,3392345773231579661),(2676,19661703626254),(2680,12805221734031),(2681,30111983656),(2682,8984405769264692),(2684,4041781952206625823),(2685,16105367754383),(2686,1995876232958808756356),(2687,52769425),(2688,1021971353181759667769385),(2689,49361553),(2690,7894724658161822),(2691,6627054722293387),(2692,14179604701327),(2695,59095193),(2696,33730407566),(2699,10774465299375634),(2701,33212944009),(2702,3537448199273871401),(2703,11565311006345),(2704,11006000505359),(2706,11052161374640666),(2708,2199835731973388825),(2709,34284596889),(2711,59091657),(2713,24603604113)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s32969,get4 s32969 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s32969 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x39b8e5e05aa846368814665ea7b62ba8e3220e8522388a71e8ca883235c8dcea4f9d8e667983682f847244e416b1938b7ea878ba66ff977a0ab83822028bc62e7992e05a82761e4997a1a894321a7a9d23da9006738a9e51a8c35a3f9a6751a7c19a06a89fa66d416b2df8e6605a8b7ea87864e2e99bfe0e0977a64b883e388a71e1e4997a0aba2e61a79432a7f801a6679836738a3de82f469f5de992e20f81fa9e2819e087817a810a35a63099a9193cb7ea878ba66ff83820ab8e661a782760a4816a1e4864d1a7c3820ab869e2dfaa1e2e99bfe1a887925e446a33828b7ea878ba66ff92524958e5e95c97d67978b3e3fa900e8e2883618d97591a7c38298887922dfaa1e0ab83822028e0a1a786aa1a899ee1c28b7ea878e6e2e99bfea828e6605a86a61e898511aacaca3fd46a712e8b3e2dfaa1e4b48b962fa841a18da7d20cd91011a7cb7ea8792d239b8ba66ffaa0a1a8869e67b46a3202835a41d469f3998b962df8bea2cf816a123a4760c7a705193e8125f5452f3d69cad111c02296b438b771a7ed0e0c2ae14b88162f18e6e0e2830209f8b329de84465ea85320e0a96e672a84614f45333998e6a39b8ba62df83daa9994a69df82ea4fc884e6ad8092a7d8832a088e1d0e0ce6e0e2a77a2f1881609f84462e794520e08d9e3b7997695b8ea667e819a6728b0a039928e9a58f3e6808f1e1af43830e28bc6205827e9de844639b94525ea8b9e683864e67e8532672928e9248f366858f4e037838205e89aa6804533a11853295b464f2d98b622d68b320398a1222c83063cc908242d89ca2eb99c9111cb3239b8b7e70ba4da5faa8864ec979a5e880e62f68a1222ca5220c18b622d98f3242d90825e08bae272438b2058bc639b8b7e0e2959a111a4da5faa8860d59352562959298a98ee563a832565438b38288162f18e6e2e98b7e6ffaa1e5ea83560e29052685438b39b8ba66ff8b7ea8797aa3998b3e05a82761e4838a672463739a8b7e18d438b0d58e6e4bb92ea39a8b7e0e28f4a8f897e6650863736885229ed41e3217812e48481e23678a0114bce6e2df852e554aa1e662452f39b82ae14b99866628e6639b8b7e70ba4a2a0da88609597662818a46507998209d973665f452f39b82ae2df8e066629c2e93697667a3941d111d59a70b94cd0abce6e11196ce0ab84465a642af14b844698896b61e482ad14bcba60ab9bfe11196050abc2ae52c84470ab8e6e2dfaa1e527949670b9486988949a95b8d7ea11a4da5faa886524933a52894aa53089d64258f7699d442720da4ae24242f720d84250abc2ae5a68b7e70b95ea5faa886936968a5a4963e4df42af0c08e6639b8b7e18d9c2e5b38e0a1ff82ae0bd86c65ad869214b9ab50bddc2e19385ea14f42af18d9c2e0c08e6639a8e6e2e9a6261a785ea1a896320abaa6611182f64e6a39a0f380e2009a5a6a7d90e679342af58c96ce1b196b61a482ad1a8c69e17a8e663878c7232b8ca232e9dc639b863670b96ce1ff8e5e12e8dde3738a0635f8d9e5be85321b196b60b5869238d88362d4a30a92ca30687aa2ba4028b6601f85a295d9092274469f3998e1e32b8ca218d9c2e9d9967918dce6639b863658196ce0b4a6225ad869e1a8a6263878ca239b96ce0d7922e48a8e662e7a84695b967a35f8d9e20f96fa06a83ae3d98f6e404908ea92965a4fe8a0646aa6325b789aa5bb46a31a7863639b96ce581a6225ad8e460b48e0a48b922a0c08e662fa86a2099a8464dda56e59e8c36367883e5be840606a8aee1e3a042439877d1a8ce6e5b3a6225ad8e662df90e22ae8b3a5b7835e48b922a02a937695b967a2238d7e367883e5bb96fa75b91a91a7c63639b96ce581a6225ad8e0a0c082be38897020a2a0c620f864fa11967918dce6e18d864e5b2a87257c464f18d8e220c082be2df87fe382864e580828a82e9ab6212896e95b8c0297895de37095f6341a0d9193cb7e0b4a4da63791ba5faa8865b6963e5bd46379288a062df8e660958276a0d8e6e382863657c936e29197eaa2195fa57d95fe03988b20c18f323cd90823fba43e7978d7e95b95ed18dcb7e399825609d8b325fe8f32420a3e20b4a4a2a0d8e6e18d839e0d7938639b8b7e29197eaa2196c25afa58a5b146372df8e6609582762cc97fa3cca3e2a0d8e6e18da6227a0869e4c7a886193469f4dea8464e0464f5aba84659c46374e181a2a2196c5111ce46111a56d14fe56e36785333918ba6a9982f611183cea84a39914be302149c84a0baa77e0244523a368dce123cca6328a40d122cd7237344470bd877e0f3878e46144278bc884a0b044033a58e662e78b7e2fa90e2100a8da101928a26e440730d8b962df80929038036097888699144032df804e4718e963998e1e91d809233b825e2e2434f2c28ea50cbd8521a4985d0b2e53a0b2a9810a5c1020d342572cd90e105acb3e43840fb82887ba82240a7099877d022e22a18da2d901dc5d69c4830d01ac5da50f830d005de76134a2d1) (ReplayFast.packedGroup 6 0x149e14278a82167c7448b32084de79044730178ee510fccb617489a5101c80a6d34403385a4150e0cb9e2dfa1890bece6639a8dae9ed42f720d97590bbdeae79b9e3d0abe1723a0a175099deae3a09ea500dc26605aa84600d9ab50a3c40e104865500dc0360518aea077812e05a8b7e0138635099c2ee39b8e6600d853e1b19c2e05a82ae0e0880a0d690760bd8b32a5b99ee0bb8e6e0e082ae202816a00d9c2e14f8e661b182f609f8e0a0d6911a3d48ff21c2841a2f1a5220358b32a5b82662df840214c828e1e994420399d8e67488862ce850e8f189410bdd58255186920bd42ef00d853e05a99b10a3ce660a3426739b8e6600d853e1b19c2e05a8b7e311840aa448e1e4af86da1499ab500dc03605a9ab6399803605a82ae0e0835a2df8266936a886095a4a229182ee09da53a3d28f528f88f3a0be840655b843e4a3976110fe5fa0e799725064407531a5fa55342fb94e8f5641e82fa101a6224d3957a5458a4a55d44074cf94da5358a4a52f42fb94e8f5641e8f523cea77a4a3972e4eb978a2929785099c26600d816a0ab83823998e6e0be99b20e2a77a5e4838a09f86c6202869282897461118e0a353a3023879dc632b943d0bec16a00d8b7e10099b200d816a0e084060ab426700d816a0e082ae39b8b7e20c826610082fa0bb84070e2a77a5e4827e202835a39a8e5e1a482d64948e0a38d870692c8fee20d913e5d69c923688d02122438b538a62256042ef2df816a1008e6639b97ea2cd82569288a4601382ee18d84460e2a825100c05200b885a47a42fb05a803666c42ef2df8e6605a804e0a3ce6a5fc9eca3a9426700d816a6ad40d31a4847100dc16a0ab83822028e662df8e46a1180361058c46102a912a3c8aee0138e1e03486da10f86aa49440d3472923a63492b100dce6639b80360bea84695b8d922e781e22df8aee7b280d24388e2225b84ae0bb86ce05a82ae0e0880a39a828e32d826620c884a171840285798ca861426732a8cb60be8b0e2bb884e101856e1159166099aa0e18f85da3a0a2d5176ce82895a02e7a985da8d2463f7aba25e8d4a0368b785db0829cd1101c55e54687b23a0a9350a3ce6639b80360bea84695b8d922e781e22df8aee7b280d2438896e12b82ee1b38b0e05a82ae0e0880a39a828e36e84062139fda176943e54644073998e6e00d82faa11a56e3648b9e0788b7e2bb9eca03490e2388896e12b884a20c8e6a0ab838205a8b0e0bb86ce0a3a93e3708bf636e835aa0985de008a9f604f82421a8a70262aa526517428f388880a0a391020e986da20c884a15b8d72177a9f662a8e0a854a1128669f2a7fb821688944033a0a12e86387ba85843a760c971263494f10a3c266008856aa0988326c6884d099c13204fa86e296a849034c78ea11a56e35f8d9e00d8e662e781e27b28e462bb82762df816a0af848e0bb82b60208bea1018cba9dd840239b82fa36484ae0ab8382a368e6a111856a771826603491025c84267202843e01a40d305a82ae0e0880a0d68bc6034883e099a77a5514267602953662f991d034c16a0ab83822028bc645183a6559403795b8d92a118e4605a8e6639b8036099877e1e384ae029c01e97340372fa8b7e2e58e6e3998e4695b8d9e034869e1a986b202983820a3883e95b8d92367869e1a980362c6a84605a82ae9dc95450a3cbea2df8b9639b8e66391a56e3678b9ea1181e27b280d21a786a61ac80a635f816a0ab863e0a39dc632883a6a1d8a4e07b83f61e3a13a8609fe683b84daa3a43a70ab816a18f95ca55195ae56f81aa282a63297083a50a3cb7e9478c7295b8d922ae91ee3308ca638282ae0e0880a39ba0c68caa35e884828e20c856e8b99eb613681fa95d46b395b8d92367a846034869e1a980362c6816a0ab83820d68b7e3888b4e936878e9dc81429499542517883e3829eb91a9e56e364a846391816a0ab83823998e6e2df8bea5fa86a60af8e221aae77a574875e20f95451a9c8ca2ce90e2099877e1e384ad1a7e56e364a846391816a0e082ae3998e6e2df8bea1a797ea1a888ca2ce90e2099877e00684ad1a8d566202835a93899bd1a7e56e3678d92a11816a0e082ae2df869e00d8b1a2d3a4da00686a253c9536555955e45593491a8c01aa34828246e992a60c819e63f40373918b962fa93d63b088d61df80368e6469f3918e6639b8b962df8bea0299566391869e1a3992e20f948e7a0469f1df801a439a7fe64b99b6667983620f81aa77e40d395b8d9e35fa84605a82ae0e0880a0d68bc63998b7e03494c65d397725dea4da5fa93aa5da81a693889d65dd90860958f4e5fb40d305a82ae0e0880a0d6a56e3678d92a118e463998e6e2e58b7e2fa907603494e253797ea029cb360958ec202940d341d8e0a2f1827e2cc911a948a5023d48ad63fc90be396870a1c184de1a3877e1e384ae5c8971e034a3d1193c27e240448b122a7b511cc83611d875905acb7ea87864e4b18ba66ff977a4af82ae0e0880a3998e6a)) (q (ReplayFast.packedGroup 6 0x972a3a667b8b1235fa74a96d8f3206693212d4d702574822e69a8b2f0b48b2e972a3a638c8d7e9a6995e276919108bc22e0fc83e22d891ba28e8b5268f8b5a5f64b639298ae62918a3a2f3895638b81d739d8da676781d52d6d5d658f9a612d4c02a08bd32a4c99a6a08b8a3e2d3d346337422f69aa70e5c08bc66858e620d695d24ca932668e8aca67ba96e66f822e5f583da33791ba35ba74a3cd8f4e2b3830e20ba92d08bda160e6822e0fd85920c34b0f60098892bec19a06781a2657a6b2697402b28e8bce291a4a66388aea4498ea62e78e6636489b62b1802a07546bfa94995d08bd5d25c093260e6aa520fd86be65740df0378f1608b4af325b98891e2c5161e24acf0d698cd2b2ce46449878200d469f20d9db5164ca4e35d990e389882e178869e1644ac7359a94d280ca0204b4aa75f6a7726704a6f28f934527cc8263bc498b2629a51176ce6e176498b26297c270b9a55262c98a56e83ee9208b7e2d18c0669583ea97d8a2e95a925e46e9a2269199d66538b2a0b69c6638d8385262c98a46e896e61c9a569368b7e5baa56a49783566759466653498f398944d262c98a691a886695498b0b481a25baa5963da8f3a729896e61c45db0da8bee97285da8e9496b40da8cd0c5c3168ee9a550c5c7aa0c5a4fd1eac94e698894a1eaa4fe97d8a2e68f8c062b989f627c819a1208da6658898a25a8a1662591ba3d283de8f88a6d262c80a85aa12614599162a9882e2bc43172f39a560d6880a3988bc60c599162b28aa62b38ac62bc90c240e882e45b8f4a3a4838e28ba8950c5cb320d68bc635781829448f523d58f3a41e898a263a5f668f8a1623d91ba0c583de0b497d92b2cbce695880a2cc8aa629d8af220b9bf21e08aca67c4af30c08e2267082bea1a4adf6fa9c1620b8e212b2c35a2028e622f1a96e0b599c22db882e6fa4aa72dea81620b835a2028e622f18e823948aa60fc83e246e97da273817a72ba78a0b49a623d499623ce9d020529a3d2a9e5f685ca16e25b9a3e35c8dc6348a16a2338a0a6984a775c18b829bd9ec65f6a77a1e099c129be5965f649d7275a43a1d24a331de87763b049eb4868ba9275c8ee4bda33ea42487b9948879274cbee1b286c2a508dfa94349cb7fd86fe7f549ab9c485d637449a70718a360f68249254c952269859a1679fc1269df6e8b74953883a1e21699f5515ce12e83f857285449477cea1ca16ba1ed250cc3e40f49134189059242dfd21bb9fa50a6c6029048299240c0a23349d99239e48a14348a78a9861280247b321887b1160c8a62398582166a115239e0e215da0dd229e0ea846857284d489f217886227c812d15fc57e0c3489b27c88736b98da635489f5219cdd63368ddd1ecc85e1ec812d216cda604b9ad9214cbdaa0f482b454882a7f0857a8aa482b16985767e0481f20784ce1329de9207ddd21389f65165ddd67d684d27e545930918482375457f164857e207857a165481f15fa2a21699f7d15fc5aa16b857e7dc47ef4b7830d1edc45e02182411e5c7961ed824a1fb8a5a008a70a1598d8e36c479705684829c2879615947ef1ed824a0908a5a04f803202e856636386611edc55aa78824a09080320088a5a04f47b328d89f50e4c2922ee839253a47af073a3c91e5cdd63738a5a0b7478b786a12916ec5ba45ea0fa1679f2516ee0e2a3f9f09161d30a16143bf05883bd162c0469034587161858a16e9729162df361629f691e1c0224b0408302082b51d9c35e1d9a5f91d7c08611746c71b186c23158042159475b2129e591d3c446a62a7451c7c8260c3470b1e684651c1c0b207b81ea0d99bfea8f46fb30f84691b7c8aa1e946cf9f598191aac6d61e7801a050468f5c7984e46e986661c987e0b6a2310e9c69210943a35c8985e61482da0e68e620d7883a49f928258c880a0e88e3662486aa09d879e5428b8e9338f66622a4b23d39012458868e1f285120e98e0291486ce374882e51385e21148d7640d9ecaa428e422df8e991b3c80a2f1927e0d7a8ae22baa4a61d93da60586bf29392a90e9c80a2f18e620e946ab2028bc620e91461e795091a9cd5e3a443a795e880a20e8e620d5a5fa8858f66374901220b93fd0e8c6aa1af97125859822607835e0b6880a38d883a1b383a660c8b460fb8e06a878bce301982a1b786a672b8fda0e846df2958a3260988de60b46cf2cd8bca6079712608883a202835ea8794f2a0d8b8e1a98f663d39cae92998291afc6be5c6961e0d5a77a20594fa0fb9e5a41d98591afc6be58697169de94f62d198560fb9c268ee83eaa21a5f6301984e61186a6612924e61046bf382a6221a495de4fa835a5c79e5a0fb94ba1accb32a5b46ab60d985293197211a9d3ce4f293c698893a11a8ce6ea41469f3758dde36486f118fea1254e45874c2a1da8a085867e6432f0cb98350dcc562354855e0dc8ba918dd09a9c545db2bda6850f3c15e0f345d36e3a40292545c719280b227a823614c453f322807221c453305681e9) (ReplayFast.packedGroup 6 0xe3a78a5ec97ce5e38bda25381a620da59e421901242e869e8e29b3e0c3882e5dd43a75f5824e398880a1e499ee73086bd0e3d7565cc99550c5d25e05ac79e05a424f09383a60c59c2e5c1431709396020c596ca0e391ba1a396761b797051eae58a28b96f51b7c19e0e9824e08b898a93da3a6a2196b235f96f6719894e283a5c51a3c24e9a697050e3c3a609383f21b797050c5c24e580835e398822e2628bbe52b83a60c591ba27396f6a2197050c5c24e0e983f29368a5e3018b7e2ba91265c1424f0e9824e0c59c2e575431709383a6537868e294822e26283160e391ba1ea954206795d693da88655f81ee5718842283a0391eac24e0c5a69a575468f08b898a0e98316093838e1ea95c6a2195d50e3c3f21b795d5093c3a60c5824e0da83e20f08aee3018a5e243424f1a383a6093a5f60c5822e1b791ba2629a3e285a50a28b838d1a3c3a60938a5e3018b1a0c586de21388222a9455724e88c636d454726291ba25a971e0d5868d093c31615588260e983f2093822e21c8a2e2b18b425fa88c22de80ae27d8546767a74274c4ac70e98a2ea21896e08b898a46e817a51781427798a1668f48730fc8872262496b2838a1668b487304b8826a38896e46e88725fa8a522df896aa41838d25acd723458ddd21cc1ee46e817a51781427779dd6772860a5d59522655455708b898a0e983f20c5951a155884a46e817a25b896a28b97ea28988c221c80ad155d51a08b83a60fc824e0c5884a25b898a46e817a2b18b425fa8a5202ba7ca008aa3e1559d322c288c69728db6376a0aa375490f08b898a46e817a0e9a5f625b945e243424f09383a628b8da6375a6ba3278a260c5822e25b8d220b78ce68878d79093c24e46e822e26283169a6838d2b1c96e25ad45e050881a776438f2f097da698835628389ce5cc8e7e25a424f0c583a69a6822e2628bc20fc8a5e2138c061fd88262c697da0c383560b481820e38f4a3d4a3e23ce824e965496b05e8bc2253a9265cf46df213882225b86dd243c14277347ab46e8f1225b945d0c5c3a61ea9c2e68683a670b95d60e9822e26283e297d9c2e68f83166988a0a2538bda398880a0d68bc224391ba72b9af63d28d5e3a0903a2b7830d243c3e292e8a5e2e09dee30147ab17683a608b898a1ea9596686a88625a8b0e46e47ab1ea91ba24394de5759522a2195c5243c17a2029cae3d28f528f88f3a24397da2b182d2548a78a9659ca669899620668492623490f2029cae3d2a3e205e8e62a218af224397cea11a78a6554af372b8f5242f8f4a2f0894e2738a0e2bc9af635f8d563a0a56e373a9225e347ab0fca4da2978b7e3018aea1ea91265754a7722c8a0a06a95251eac3f22978c062c68a569368e622f08b0e5f6831668f8bde0b49a6222c8a0a1ea8a767014b0f0fc8afb2978c062baa7269364af328391d92b1d7da97e99f125ac17a1768bc25e99a0a2538a0e2739732a498e7e5cf490f678a5fa5f345db0d5835a5e943a75c095d208b8bd60e9890e1769a69243d7d60d583a624399ee9de8e3669aa69a0068b0e657490f0e988cf22a9a69220c53a2fba5b619786522bb8b12366896a81a47972e78ba21f9469700da569164c35aa4343a708b898a5c095d269a83a666f80369de97d61a59ab50e9da6a685880a0d695d29c3878267b83a65f5859246e9cae3d48f3a2438af1164d32a4c98cde30d9a160f6896e21393f2400988a439882e1e5995e2d2830d0e9da6a1e099ee398835a4ca932620ea5fa3d98f4e404a5120c3882e5138452337422f08b8a8e5c083a670797d60d5932a2e388826979a3a93e9a6a22aa5ca8e9a69a67b8e3235f995e0b689da210a5fd0e9c22e2a3822e6859a6a164879267b88ce5f582e26ff93f2400a4862e983620d9879e06e995e22f8e3a3a886d28e583a5233c22e1e499ee98886bf1e799bd164da6a4ca932608b83d60f997d646e8afa1648a3e4aa995e20f91d299d830e3db8d763a788663778dd629ba6563478d7e67ba11e622459369a85920d3cd9e0d3a695164e4fa68e822e0f991ba0f597d62be9a6a5c0880a697859267ba846391995e07b912620f91d280798c605a45930b68e365d2422f08ba3ba164822e5c095d24ca8b8e2209a5e68e9a6a92d8b2e5f545931649a3a28f932a4c98b4e69a45935c0822e4ca932669a85922558d9e9a58a222338b0a3a68b7e399a4762b1a3a23298dc9164da6a5749a164ca932669785925f593f2400995e3378c3a35ba9f61af8432293a5bea2e46bf20288da46ea9ba0399e1e62a878a6318e21164da6a6858e624c9a77a58f99be46e8592293830e4aa86bd08bc22e2d48b6e4ca8b612dbca3a9298aea9729a3d2d8cb5208b9a3a220d32628f9a6a97286a22ba8b0a220a91d2d4c22e2d48b960f88b6d2d4cb520e68b960fc8b612e5cb5208b8b8f69a8b5b367a3a52d4cb520f8822e2d68b6f5f6a92a9724b5b2d483f246e822e9298aea9728b592d4da5e574822e2d497d60f691ba69a88aa))) (q (q (ReplayFast.packedGroup 6 0x4dc49c328b8cde4f789c27769ea67a6897e51a49c31329f5e895a24a25f938d06be43a06b89c22988be26c0a6a23b1826506bcef27769ea67aa8fb27a69e5634a8c8a2e490d206b4fc3897a24a29fa07d3eee602247a4a114fddda7a99eaa3ec9e9a14f8d2a25f8c8a4124ec70859b067eb9f127bd9fc24e58ec53edc50216d4013776821e0044ef30859fbe7ee8ef27d7420b0829dda0809df5178c2167eb457f178857d3ece71a776420b08282167b64faf0859ea93e9cfa609984e28d44fa70998e82138a3493e7c4e2132a251030c0c20794f8fa6b8f873a0a25d3deca2a04ba93d3dddd5a74d8a7e6e54f6f79a9eaa79585ee19e8fce3f18eba90ba1b5229e32a3a0a32117dc8a617e85f680c44d71359e3e138a201135c4da1359ea13d6d7f613584be7954f478d0821280b4f3f18186128004ccb3328cd689445539d385520fe4f330cfa5513c1c8fa3c14f2f190a88d3c9c222082a025353c41239c8d4d3bccd2a3bc4f1718ca2c53bdd8ea181a469383e1a688a85a2895418788aa1a6895a25a8008e0e3bd81853c4e2d63c3ce828b74f0b80b8e8280d4c8315b806a541a22a869a2568968e0e3df8fca91ea24501fcc9a01f84c202888f6411a5f104ec0b204e4c1b93a89ad121cc1a121429f247a439000cc82334829e43c90f68fc8f7e12180027904f070198c7e4f895629e74f031de8b153bcd8eaa3e8b91061c20a0614d0b3038c1a342413b08d81393bbd66e5b981aa57e4ee74dc948a03996213b5d38e58980ea5b54ecb36886bd3b1ca7e5174ec306996e605f96513abda1e67d88366594e9f4dc948a58a963e5884e973a5939206a93793a5c19e06896713a3d5fa57d886a580496b25a97a539fd6f221a96e109bc26e2ea4ad32538ad10b1de1a0b14e7716ba0511d0dee67c68a7e7ca473f1d0873ea424ad32f790ba3d990862b442b70ada98a98f4e5f1e5a3f9393c59e83a4e4715b88312d3db0e2d3845d38bc41e19ca0e1011cb3e910804609a4e27167a1fd264cd5e2644e035cc95cd37ee9c67c447eb39c87e9379c8269e84dd341d822d36cc3e221342cb09d82c90f3cbee0f34daf00d912536ae7fe0914d8708c8661358de768b388f68b249db2ca89d9356ce3e38747b304b81c61ec4cef79d81fe8034cbb2e09dad329cd320288cd61878c974488485323d9521459a01321e0b275d4ac705d8ac531ecb5273d4c3f2558db52eecbba2f089891fae4be1fa4c332cd8bca90385d290e8ca61434c2b4fd92790f4c3d246f4b933358d85277cb922774c2731f92b5151ce6e151448b018848914fc97e14f45cf1738fc11c8c72294d4a872ee8a85308cc824914b7b3648d8a367812e31b48b730d8e4d215c85622d43ab20e83a9277cb7a2774c1f2cc90b5305d31a5f84c1332fa6b5302c40e4fb4aab32ba13d22bca0a98e47472f188ad125d52a628820a603436f78187462aa41930db81929e984961984c032cca8d12ebc7369254b2f9108abd073cda202a81ce1af41c30708b2e97b4b9f0ad88ee1774b8f2538b8d0a5c2e20f49ebe0a542a736881c21af41cf0ac82a60734a03217886228042fb0be8da92e6e13285486ea8384b9704b8a362274b8f282a59d2dbc64636d4b6329a97412d4ea128e1488b2228ab527dc9f604b4b4f9109175221c8862ad4b2f10384121944af335d830d2b7c12e9e94adb2f6a6112b1c18251a4aa767d989211d9965287c03212d496b5e6886a5e7493b666976d243ca1e38b42930a491a5233cd1ea1b48c3367892521cc56200884651eac0b214c46df816a16629fa1751b4e00e912a275022c08a80346bf3a98ea22c4aa21170e5ca2c4a5b5151c36a1fc43bf8e584820ef4427161932d078c86207843a77f68069057cbd6057438f2148f650c5c622170424f12fa1fd08bc3165c0824e0c5822e48f960108bc3a60e391ba0c58bde0e6824e5c097060fba5f61e7a88693da69a972822e5b6969638896f607b96b238c908e2ca8e0a06888b26d982da2b6422f0e391ba0c5824e08b898a97da89a1ea96d90e9c3165b2838e46e831609383a65ac82da38d97025c183ee97da8865b698a65bd43a70c5824e5c0aa565c1438f0c5824e0fa97010c5c24e1af83ee97da89a28b8a5e10987920c591ba08b898a05e83a50c5c22e26291ba05e824e0c59c1e9a6a3a63888dc2213896e1fd85460e3866e7e58e527e746bf093831623399ee70797d61e78e229c79a6a9a6a5ca2fa995e2ba8af625b88429f4988a1a3c47689a44271e7824d0e9ce22a059f290c5c3a6093831648f9a150e9c24e0c583a610945db19a9f69109c3d66ff8b829209a690e9c3d64009bfe0d883d61e482e29218e3a1b48ba64fc88be3a883668e59c2e67b995e1e784261a4a9e90c5c24e08b898a0c597a668583eea268a5e28b91ba5489a090c5c5da0e9831608b898a09397da0fba89a29791ba28b9522698431709383eea268a5e46e8a2e2818b462ff8b7e97d822e262a56a0c581ee05e8bc22028e62) (ReplayFast.packedGroup 6 0xf98f0e1c8e9ae1cd872202587a6488a97e388877e2968b3a3ea417316d81728958c327958c8b34b8f8530cc17288a85b63e7865332aa2563e3a22a01a802e7d782163f0417316d81720ff84ce194a34a34b8e828d44653021806a32a98f234b86aa1c4879e24c81329698dd600fa9165208f463a09fc2080a03514fc65265943ff364a2d505cc5b605c84ce1329ea20998caaa6b87369869222a5f809644988da5208c3214f41730ff806a062a2d679d9f8a13480a28b48caaa00a0923f4802e0258cde8b2948232280ea05c825a8ad87223c44fe73f4a2d50c8c32284d4fc33379481130cf5a130a1cd03dc0a203d44631e488aaa8fa395117c4621178c3a9b84fbb2e0a609287df5e795821a893455b33d8a1e1564eab33c9bf612b803222aa39518bc0c614c461b18b861923cceaa8d3a02a18ea31d186c8fe7a641af06ba33606b8fb9185c616186462f23c88f67a84623799a351185c6228008616802462318b8622888461b807a246186a2910e9c1ae8d083a67ee4fbb25d9fb93aaccda1379eaa77d863a7a54cdb8829ff618ea1f525ec4a612a80326a649733a68eaaa6446278e9a9923a8461f187862689686168a9461f8a4a326187a2451d3cc2e2faa56e3a98aea9f4462718c862688843a725da33506be32e25e89727eb418b06b8cda3688d8a06283a63778a2e04b8a462948a5e1d3a2d601a85b615aa43a5fca2ca7e2857e25f8fea5b9966e4e381a68034cdb06283a63778a46294874e8b585b690ea2ca5bc897e7e243a706b8cda370921601a8ce206b874e0628cda3688dc2928a2d60e98e828b78ca23868dea9724cdb06b874e062a2d616d8dc2928a2ce3f08cda28e8fba8b289725bc4fc3347850690d9e768b288f65b84d9334b8f0d33be2c61858fc1130c4c279d418b06b8fe6062443b33b9f89062cd92062874e8b5806a06b970a367812e58c967a15a93764528439364c1ae3f9874e06281ae0e9970a22a914a58c967a10ee22a11d96b5062c1ae3f981ae5c285b61d39ce68b59cea01a967a7e2857e1129022377818a10e856b32f8f0d10ecd9e04b8d9236297f291d9376972856a43e996a010816210e86c22eaa9163b0cbd2388418b3628d9e3fca00e408a2d231d814e29888da2e48cc2110a2ca3b08189408cd9e04b8d8a3469d8e9da4fe736897093f0c4e688a420f083a00d3e9c6e68244f0b52d80e65b843230d083222c5406b102841201a43a701a8d4a0e9413f00c802204f4e9f3a795dd30ccdc263c80111d3c5b606b874e30c8f0a29783f2377a5f63364f0b30c874e16d81ae5c29632368967a199830e3c2884d3ddcf7608b4f0b484840a0f990423374ce332a8cdd30cc74e16d81ae30c8fa63698da23668db258d939e15f86461928fe60828dc232a8cda34b86f2928a80228e902208b8ce23c295fa06896e53e9c1ae1d38c3216d8fc23679c2e07881ee213840a0fb8cde32a8cbe3778a52954820a3e99371410c45240fc6961e94fc358d939e363c66e59f4c335c29632368967a19b93991d3c5b606b8fc23698da2363970a2f884e614084fe25b87a21e68dde29a8bca2cd8b2e2948a4623b844230c874e9f34fc316d81ae15f903e1128fc25c2444b2338d4a484850225b87a21e68dde293a43a00d840a337912632f84421128aea0adcab60ad855d40fc1ae15f8d4a16d903e2f8850225b87a21e68dde29a8bca2cd88ee2cb8a2e2948a46110a57e174874f986874d004cfda004503f06b857e35285b65c28d9e3fc84fe082939940bcbd21234c7b39b811e0fd8c7a1f94ceb33a84be133a20133ae1a6136a251232e16e8419cd27f8410f352864a14c902a36d82f20438bee33a88ca9805027409a33140ac64a93750278089cd289250237eb82028084ff725b879a4754b933678b9126fd27626f4ff304b840a6b9a0d23fae5ca1204fe73fa82023f94feb7ed84ce7d74fe780a84ce8004fdf85b84ce8414fdb08882167ec4cdb3368caa3484fd71b687da2ea9c326e586fe7564f277fda01a1b99fd53b5cf267a7821277d4b6f3528cf22db4ec70219aa10a7c97e25ea2ca0a7a2cd06bc5b63738caa375840a06b8a462888ec506bcdce37581ae8b585b63f5829e8b29f8a25f96ee2978a523b59e761aa98f13f5c5b61408dcd3f4e9ae3c34c973358c95243c90e2b99bc106bc5b63738caa06b8dd62888a461028ec704b8ec5030c15a07980c260441af06b8dcd0eac2da0ea4fc3a0d896d03dc05e03d4f3f7ef86067d74f2f2b98aea33fccfe99f4ef30568f2d06bc5b606b98f23759f1624c86a906bc1ae16d8dd62e58a5e3bc400b0029b053bcccaa1028ec73379709338cce229f9bad338e0b67bd897e82b491f3cfa25a180a03106bc1ae338891e3754ce33ed81ae236857e14f89c216d8caa1028dd628a939e2e4c12e33749c308282165419fbe7ee9f5e34a860663a8cd644841af16d8caa3eda80290e840a348a54a3758c4e3148ce233981ae2708a626c091ba9a88fc209984ca)) (q (ReplayFast.packedGroup 6 0x104805e34f889e25b87a2112830e35e896614181fa37882460ab815a875831a35385ea156807e22481921ab455b1a1859e3f3a1a6882a87e78f407f01fa229141c05e04e8d3e104889e35e8bd2259830e520884e8758e720478de228783721ab85ea05c807e0878e2501fe1ce8b69e768b3807e8b244ef112989105cdf8a3f69dd9005c01605ca229133e2ca25da2cd05cc01605c44870288485132cfae7ef44c315e9e6905ccf9e795413b1308076102805e32d813a2e58cdd04ec05e01d84c2132817213f8dda0218cb6102846613a813a133a7ae04b44eb2808cdd05cc08630b8bea32d840a37185062c1889e35a97f23a6817291d44cb195855a13b84ea132856a0859e6a15e8f6d15ac656187941513bc01613ba25a888a22a17e9415156c4c2017807632d840a371889e33745337bd9fae29f9fc113bc0169509e56085a229004c01279d9f8a086a2cd13adfbe7d79f723299dd9132c4ca88a44cf32d840a35d8d6a5fc84ce3a689e691d88c629844d703d9e750abdf8a0ab9f5d001e2ce893a3463bd8005133d7f233f44cb89da2da3299e7506bd7f206b44c3195861e659424f8b3824e893446333aa22a7b7a2d1112c4c23d6a22910ec55a25c43ff197874d096c25a8e9a56e3b3429f37ea135096c6463aa420f17d86d105acea21e68035033c4d68739e76137a2d101ac6be05a8ea1017c05e01a8cf2033857e16d86463ca84e619191863aa824628d8b6d033c05e16d84e6017806a33c918615f86466fd84ae00c80ce8e5a5b64b6418f31e884d01ac05e3738dd633985b613b8caa063806a2968d21063c4ee541857d01ac05e3738dd616d806a32a84ee15f8062062c20a520416b05a83f5053d892520996619ba2da803863a8b1410f8739e768b28afe03de2ca23ea2d101cced60839e7501ac4ee24c808678240635418a021038cdd017c06216d84fe01a80623eda252895a22a7d785ae16d857e12e9e56085868a3f38fca9068eea3bea976892805e8008dde3738cce03d8d4a3fc9481017c05e08585aea6793e2236807103dca4e233a43901cc96625fa43a892406b16d806213f806201a829e1e685b615f818a3778dce2938a3635280f608e864a1128db6989a16e394a17501ac29e16d857e0188dde3738d4a0438a2201a85c640a864a12085321e6aa123fc9c1e029878e006948236d9966313a6268e786ca01c82163d04073824a2de1bba2b501ac5b601884fe0a78dde0438a2204b896616d818a01a806212e820a1e6801a05380723308fc1053c20a16d9e768b49f8a096a00e017a442053856e0638efe3ba8e524a5a2de09f928a824410f15f829e3738d4a37785b601883fe3338a623fc896e2ce810d0ffc29e16d818a01884fe03dc4ba082879a10e807290ea442236856e1a28fce3ac8eea0ff80f67b69cd27ed443b8b59e768b49f8a0968c76017a43a2368901082c20a10e43830e0a75290343ff7a99ea231d98f90e9e1ce21ea2c90c8c22e2f59ad22ea41af7638e9901cc1ae0c890261a280723f38fca3ba8efa0e980f623ea34aa68a0290e9dea213a9df50c8cfb216b81828d2a02e8cd86024a941af7ed9fba77681ae7eb42af3cfa41277698ea7ef429f3ed8061061c18678f427317f85ee8a4420f083a2cd099e2b63e9a1cd061c3fa7a6417332480b69c1408b2478089018c06209c8dde7c5806209c8dce099806a05c85b63688d9e04b98164f6818619a830e2138cde1c1833e114861611887a509cc06a09c8dc2099921633885b509cc06237589323cc884d099c172624409773a9ce60c840630188dde05c98929d99816025a86e29385b690e82668929e5689488fa61a426707e8dde096860217f884e08ea01d096e2d679da2d28b281af31d88fa0198901025c09605c9892018a76660593da06ba22a79582167d741af16d818617fa39e0859fa9061c06a8b5856a2e44097373806305c8096795a22a0618dc2893822201882664f6406388aa2563838062869418705c809679581860998651061ce0e0c38c82061409705c85b602581ae0968dc215f825209183e6192872260585fe229425b06b809605c8dd6213823a247866260541af02585b632a817201a81ae37080124f7918a33741af15f809605c81ae27093d906bdea67aa8fb21818cd634a867a3f190c6360409716d81728b581ae3f98096a2a9f8a0a7987506bde7616d81720968dc28b38fe602581ae26c9f8a08693d1096c0a28b5a2da8b18d2a18c8c95018c062926401700584ce1329ea105cc172096a25632285b505cc25a88a81727958f5a3e78267895a1060f987223e1425b05c82660ff84ce0968dde08fa16d096c5b609998f21c486d62c1856e32aa80234b81720ff81fa1e7827282da3568be825a8c885fe1d58682a8b8fe23f3427309c823e0ab427306288661bc8d22a2a83a624d8ab608b8e8282e828256f410309c81010ffc3fe16d426705c84c230c84ce1329ea278783e61c8826530cc4c205ca2d679d84d28b4a136) (ReplayFast.packedGroup 6 0x368801604580761ea805e000811601d8dba118808a01f8dbe3678da234d80060488136157a5ca1e687a20634137000805e045807636f841204d807d005c05e0008dbe36e8172005811614381234f6808b0489b36048808a01f805e0008dbe4858da234d824a0f9811601d841204e821a157813e9728aea2c2a84a5fc413b01d841236f8137485812b35c8cdd045c05e0008dbe01f92160454123017800201f8dbe485824604580761049ae61208d721a84117102810732d8cdd022c07e017800236f921636e8d3602281066cd850d041c79a1028cb65fc8dad022c07e017800236f92163688d360918122045808a01d879a25b8dae10480363378aea32c8cae35c82b5022c05e0008dbe02240a30018932082408b13f824501fc08a12e805e01f8d7215b800236f8dba34d810607e80a2172878e13f812a04d996609ca22217ca24504dc68a3f38eba3ac85ea366813604e8166888a24e795815262e88fe34241674378cd27a5831239487567ab852a7a2413b8a7a2527a8815212198b904ddf5e7ed90de776412b8b4a2ce89d9e7623f8cee12f40a304181fa017800201f808a02884ba35d856e36f8dba143812a08c896e7858a7a04d868a3f3a40604e8162308a0e9058e2020fea33104edf3e0fe9fad04dc2ba0e9410701780020228dbe520817213f80a2017800236f807e5208d76175864a659970a0418136087a24e17fa31904ddf5e17f9fa9041c1367e240a302284ba017807e35d856e0008dbe36e80065208106091812a78584fe058868a4098fce90183fa869a2020a69ff5001c0060288205022c08a017800236e9892005813a08c8fde84d413b01f805e0008dba62484621728016021a95643f808b017807e06485ca185853d01fc05e022807e32d80861c2a3d5041df8a7d781667ed407f022830e017800236f8dba34da712378807e1049ae604e81921e6896e05b8116041824e32ba61a11e8df235e8bd2a3d9ac505bc192017800236e896e1e8879a1e3830e9c4808a36f8d361128bd205b8d5215889ae21f823505bc05e35b80020c3a71201f8de236f8dba34d8d9a213824ea1d852a05b9ac5112c30e35e8cae0934193017800236e8191022c30e017800236f8dba34d844a32d801235e896602294821e6896e9b3846e9108a7a2f4895e6b9805a26ba62627b8db617a84ce35884ea186a29a15e9fb113ae29e15e9fb5133c01612f86863f38eba906886e7a6a24a437a33112fc01688a9f8a8b4847279d408b017800236e8089112c05e0008dba14380890aec4ce7e2429f8c69faa25da315093c24e7d2413b217886227d40070019ed9000c13a0178d3e000a3a687585ca35c829e02c914e04b889e9a38dc62ba84624a0896e1e687a2471429f017813a34f80028e984128758d7213a41af32781ad086c31a9a6a709081e00e081a2cd02cc4123c840077e282127ec4003001805e04e8d3e0008cb61728dda2fe8006376805e04e8d3e00085ca32d80b235e89a2265a96252084fe1728cb634f829e1e687a225ba1d6a5ca94a04788ee2aea61a28640b3001813a01780021728cb61198086022c0166244003001805e04e8d3e104800235b8d760c38ddaa588a4e28f8a2226589a204b8de2086850e25b879a1e882369c2884e022811e02ca4aa96ca6262ae423700ca591000c0060178dda118821a14382ba15b800207e8a5a08f823678588ca88aa1ce8b6a00e154a2c9000c2ba04e8006086850e520879a1e8878e000970a04dc17a696400302280b215b84627e29fbe7d78f3e0009faa332831265988da1d5853a04d9fa200986c10cee2ca167a1f90aec30e001813a7d2805e0abcd3e35e8cae093ce52254421b00181931189891000c4627e29f5e7cf9fb63cf8001059c29a7b640432789219001c13a001804201786e21728dc605c94829b3815a9c285027e1a40a1c48e5e306404304e805e00185ca3278191001c0061428041058e1ce133a00e8b2806e0fea72aa6740a30878202809408b198808a6594043001805e0108d767f28dc662480a2093aa3a25d9a59010c006142805e371800604e82ae112815a09283e60ab805e371813a001844a056824a0f6816205980420088032104889e086830e01f8de23278d3e04f891a24d892aa4f8a427f182ba2df84be2c5833a37d87a512fc2fe875876e1f9444b0c68d8621342af0c39892520970a05d80a1086c05e327813a064cd3e35e40a37e29f5e12f9f3d01fdc32739859e6c140070178c9e04e8dc611284ee3448d1e055879a25b87a2006878e01f856e35d817252082520f68006659a39e0288192896860e89141933bd85fe8c940a388a8f168b64007091844a05c82ae15b8a7a17aa8b607281be00188d602886863f3a4063aea41a06488a290080261b082fe1b6a7e22a68b1671e9d569f19ab1064c1862d7819225d88f621b4193892a7c68ce40a3112a22a873a2da79da7c60288f963258f7e303a28905cc172064a2ce3f69e9d064c21a0879e7501fc13a)))) (q (q (q (ReplayFast.packedGroup 6 0xf8967e99e960904ac84a97d4123048807e26281fa1fd95c2101810668198b61c7412301f96f1045c35a2b6410f05f8991041c282a6fa4e503ecbde0b68e3607ca5f903dc8b22ca8bde0b68e364179159031c8b230740bb2da8e91028c2d6016409f00da56a6ad40970f8a3b9022d1de3b68ad6396407f212a3b901bc2d638d906d002cbb6002406b56a8a81019de327ca82168544063934a1621bfa0e5017c2ea1eb405b0a092cd010ce36953403398899dd005c7d627a40132cca055002cbbe2624003000803201780160048042439993e46180c6213823271c800a1e4876a01d8706050914e1e58edd002ccf633e8c360218b023b1a5de78280b60d0809606d800a3924043004800200c8642031884e08c84a201d401300080320059186031884e00490e664fa7ea95b8dda08e87826599482624a62619b8065004c00200c864217a8016461805e01d80621d4849ea11877a1e487821da98923e4856e01b805a52080123718041016c00200c801646185ea190806e01d805e977802e32d840e3e48d6a31b805a15b9286a00884e07e823a376970a34888da01a406f89da2c67e2a2da8ad815234c853501ac6823f38fc6906a42e40c90c601b8e2229e807e022806a7ef408b211a45a21da2961eea2f501fe3160a7886d01bcdfe2df8aba08b9d4e0a480fa211406b8a9a2fe1ee90d9018c05e00c8002190807632d85ea005884e46180c6103a8de6e88c5237682fa08e989252080621cd806601b8041019e2d2394a2dd010c4ca01082161389fb5018c23aa378cf61088cb6a0080c698987a63e4a5de4a1aa0ea5e83460c983d635d80261f783762e28ab607989e202740437a89dda79a81523af401700084f201a8016018800200c80c60178076635a52e453862e3bc8d7235d836a01984f61e3879a006896e213a3a65c28dda12da62629a83ba520804228a8f820288baa3f587da9008136022807e03d82167ed40a32a58a9218882ee01f808b689817a3d0407f03d88fa178406b005806200c8002017807603198d6453815a37981f628d84f61e38396376406736f8d9e05c9481018c00200c8642139807500cc002019806201aa7fe33ca7f600ca56e053406b00084f2019c20a00c806201a818a0198002505825a083407330d808901ac0660188032000840e0178cf245284ae00f8dba01a8dbe01c93da0338cb64dd406b5208dbe01c40670188032000840e017820a0198a02520941695ba3a6083812a10e4067082806200c8002017948201a80660c3406b367812e1038129019c9be01f4063000810602e810e018803201781162808dda04e807634f884e0cf8142a8f813224588da2498a3e24b89222588026016806a01d8d3e103989252080a2048806604fa2d28738c7e05884b21e9a81a30d8c4e0bf8d7a220856e05541631dd8f01055c4b21e9a81a31386d60bf8e7a10d83b22ea8f8a2f5877229e887504fc13e1369f3e0809ff504fdfb6080a02904ecec6021879e9774107043806200c8002103805e08294824f68da20338a02041412319d9ce5045c0ba1918b7201d87923b1410f00084f20008032103818a368925e2808ea63c88b7e25b80f32ba8521028dd4673a84da70d40630178dba03c8c9e0008ce600c8d2201880a2520406301883fd03cc4f6000409f3dd8321022cc4a35e406f13a84e21309dd9019c10e8b2403303c806600080321d380f20178002019803201b8dda02281162139966624823e23c408b083996501bcce63718da900cc0f22808066000840e01b808a2faa69a30ba8460518f222ba8b1222d8032a06408b01b830e03c8066000805e0488dda293813a01d9f4a34f8d7a2138cb208f808a033809e61e818258c413b32d8f921198d7a1e0801e31284b1048cce63278dc6091865e2c184faa8d815637887768798d2101bc0f22808002103805e35c8cde03c8066000805e01b8dda62481227c580cd048c5ca197406f35d8d6a35c8a0207e840e3398dc631b82461978a727f284faa8d86e21dd8d2223689362468b1670d9d566d19b0a74f9d3a01b89c625d8c9a1f8411734f85ca32d8871043e332136a1f903cc066000805e33c8dbe09180ba9ff84b2191807632d80861e08469027df8a7b69dda3c19fbd019c0660c3813a00084f63768a4e139805e7d282ae9c4408b0ce9fad019c96e29e801a1e8879a1e3805e35c856e04e800213d8dda28d8a5a29384f213984ba07e824205a83da5c28066228a402007802601682fe022a1ce099a09236586fe8b7408b15b84ba07e868a3f38eea027996612d808a98989ca80d409f29a84ba07e849aa2d88d61b086da0488f269f88a9a0278b1603c827e6e6406704580660438fce336868a1358b25045dfae87ea332045a2c904ec0020178dbe13c824504dde3e7ab86ea7a2412378f9e021b99e89043c0663f3867e8039e76027810d019e4069068186058848a87e8066309411701ba72d022c612182a32501fc4e69c440171398003022807e0008d9e) (ReplayFast.packedGroup 6 0x15ba88604b8be247094c6337a9c208b8bca2cba8da04a40673628036497856e2f8806605540bb02e800a027801200d925e95a856ea21807e1fd8832972a3a62bd8e3235f81620599c260fb83ea08ba5f6a268b2228180f639599a103dc35605b8392648996e509999206a80f505bc35605d943a503a79651641670d58036497a56aa2195b6556953e55d81aa21082da0eb8f662768f4e8f095a21d194ea467aa5e46e41633628036497856e2f898d2055c22e04fe4a22f28b2e36f812b0dc858502ec00a70b801201f976e02780364979752a2197be15b8e0a02e94d670983ea38893b607b87c20699ee102ec00a004803695a80ba03fc75a08b40bb0c0803b29e9ab5004c09e00e822e004800a1fd812a01980fe1e7a8862c38182381813e4d795a628580b904fc8ae5cc935503fc22e0199c2e060a8861e794da22b94d1019c1820414013027803a08b8a66208800aa21807e2c880fe04f8bde0198156398816293683ea4678b7e56d95a295a925e22c957654f8e360b68011058c79e4d6415756383ea512406700e822e38181fa212806504fc00a70b807e1e794d500ec8220029c2e15ba88604b807e9288b362f2a8361cf8166368925e051852200e8ed103fc00a70b809e01f87f6381a4e60a0914242ca6d65e7409f04f80fe00283ea027415338d82da237409fa0d809d04fc0fe002803670ba56a05b813e4e1937e4dba6224e0413f01f80fe0029c2e00da56a05b817220c87f6a21925e07b8186063813e0548e969cc41531a48036497a88670b95fe5798bbe3828e622538a0e20d81a605595f696790863fb901245887021ef8e92106851235585dd04fc0fe0029c2e05b807e00da56a05ca88649781860638e3607b813e57c96c659a8e960b68e0a28388420558162054418f57a96865a48bde0d78e962ef8e6225389ce54b9496299818b709822d061c0364979c2ea2181ee95a95ee5a096a25ab8bbe382835e3a58e622538a0e273815652696a6709907208b41735a396c257ea6225aa416f04f871d058cb2a22c908a9624157294aa5e388a04504fc56e03f8832002a88604f856e03f807e22aa69a70b81ee055936e4e0937a8538e96357884280f8aaa8104157002a5ca2baa8869a69c2e07ba3a604b807e15b80fe00d884a7968bfe3018e222e08dc236f9c6a12586a2065896e1d78cc504fc00aa21807e4e380fe00d9c2e95a925e57e96aa59b8eee07b866a210a01103fc84a03f8afa00240ff058884a97d800aa2180fe796822e055938a04f939105ad96a18941670598ea2189852239a8d7a161416736f996a16140ff2129e5a058800a01fa88697d816658095fe57d8e8e2ec8b22381894e28292ca22b80fe956909e42a8d0235f90828f6907a2e3890626081fe355936e2978dc9059dc2e002416301f884a0588a565b5800a70b95fa20896c2796898a2c88a66936a8862df96e695a88b203e96a9058c07e212938e796898a055ce06019e5f61aa872e019413f208813e4e141535af8826592414f928822d045c27646840c70c080e23b940bb0608991004d01e1a7400b00483ea01f800a004a8362ee822e0fc919e1fd8e0603181164b2886a429916a02e8a5e0548e220a482be05341531fd882220b959e0c38e621a940bb0028012a0d822e1fd807e46780c62ee81164b290a645a886a38183f20a080ba0c3882e38882be833a59a297825102ecd5e02e8155045e83608b8e0629983f246795b2297a4e64508c0642797ba2bb83de8df9a3667f8e6204540c7a0d822e3818a660fc9a2a570a4e6450a4da42797ca2e083de7b19a4e6778bda0314013002801201f87f651b815246ea4a27969c262948a2e0f8936a51894764ef83569de943620b830e3579911054c00a0048bc601f946e381884a97d94624b2886a42a907a0548b46a26906a281947625380fe95689823408d7e8de415351b94624b290b23d7886a3818b2229e87f64da82820548e2250d82be8338ffa25ba37282793de136a0d9054c7f6208882e51581520c3415721a82822a1a3b62d541530d68b55002c0124e7a836004939e0fc919e002807e08b8e2239fa8160fa8a5e0af94b6a39814f833a59a094413f2539249002c01201f87f6208882e4e7919ea0d800a08b8e065bc830e35796d25b88e629b292c9004c75a004413b28b99b904dd9ae570a77a5f2412358f96e1004c7f60048b460fb822e3018b2204d812204f923e05e8b2228b813a22b99ba39597d104fc22e01f99ae395923e5f2413b97d8a2e5ee973268d4137004822e38183ee2d18c0601f813638896f297d8a2e5b896fe4b2909e420a6ea2e3413708b807e04d96f1048c79e004c12201f80122ee822e05e8e0604e8e220af82927bf413b1fd817a0418e06208882e0c38d5e5678e620d68e9214b916d004c22e048813652d969e004884a25b90aa97d96368f6912a5b841372ec87f6208882e5b4965e3818e623578e92457916e8f8907e42b8a4a4b296fe5b88a268eaa5f6369819a)) (q (ReplayFast.packedGroup 6 0x8eb9a5a2929a6504fc00a019882e646970a2f1882268780425208ace3d2900e39899661a79aa9010c79e019800a20b882204f99665c29a1e398991a576878267d8eae1a7901640180421e68aa5055cd762938fb9046ca5a046413f1e68c15019c79e019412b826a2ea29fa2ed045c83a1d940ff2e08aee07040fb12085dd03de3ee4a34013004a53903cca4e60140df167a0fd01ae68a1d1406720b830e002806648a922e01a9606337882e20880f20f684320a980de116872e0f1822e381857103cc00a019806a581882220b939a212800a5b39002a0e967a0f196b6145866a03c409f0ac8b3a222406b019800a52c8066208800a5b3809e019800a489922a2cc9212398835e0b48bde1fd80f659ea84605180ba02a82fa5ad8e3208b96fa31c883a1d9a5fa92c8a663818bb677f851e1468f661a680fa0a1a3c221490ba21588ba01a40f70d791ce7a0409f002806620896ce0028066208839a4e6922e474967aa1180ba5ad822e1e6883a50483a1019c82e0c3809e019882e208800a56680f653883da0a9a83a4fc83c61e69546560993e2d2950903dc822002959a398835a48487f603d9546145883e1f2901640690063dc80fe1e0958103fd1e24849ce2a74950a06681aa5728a3636789fa3768dd625681ad03dc00a4788822566a84602e82fa560822e1e6872e1c9883a381950a884a2e613685a28d78c9e8d840f320da27902ecda20a380b102ac1ca85e409f019809e02a800a20892ea357818248487f6041822e02c994202e97aa0f680df9dba77ea3540bb0608356a2b8f4a3d5a3e23efa75a965860a0c540b3368925e05182fa2df80f102ac0660d687f6938822e212921220b88221ca872602a816a4b740ab368828e02a409f0198822002809e680800a20892ea02e8a4e02c921220b882205a8cde1e687821c38c3635b84aa0b140bb293800a20892ea48487f60f68cde5ea80ba0d5a4e208b409f398835a00287f6938822e02780de29380b248480ba1e68782337927e4b4840e4f99299037ca4e484800a0f680b202e8cde4a6aa5249440bb2f48d6e2238e160e040b34aa8da20a3409f0d687f6938822e398809e002930e48480b2654aa525f184329dba77e337872e22540b3484872a02a409f002930e3988b324848bc61fd83da5f1aa52654811602a406720b830e02c8066208800a027959902cc06606087f6357810608b809e208800a4bb92ea2129f263378e163279f2a3949f21027cd5e0608bc225987f61648e623d791723a48e522129f267c88dc636e8c9e349921602c406720b80660c3407f2ce8885019c00a0199366019800a56f8822002959a05d98963d4906600291e2479834e33795ca29b95ae4f0879a5424067019807e0028822514835a46b91b21fda4e208b8bd23378e16223872a2ae407f0029469019c06601f8176208800a1fd810608b836e02780ba4bb92ea3378bd286e8e162239a0e903963e9df97a902ec00a20887f605d810608b836e02798963d48f3a9d280ba2818a1203d878236799e502ec1766258f5e45c8f563c78f523ce906639880e61fd810608b8bd22f1882e208a51a0898e920669e1a9ab841205a872a04b80a9027c1764c092fe67e835a6258f4a8f88cde2f4a1ba385888e68ca40e961a77e5ed407f00283f605d882e20887f62f1810608b836e2f4809e039807e4bb92ea33781ce86e8e1622399426838aba19a8a1209d80dd01fc0e605d8ace3d48f563ce8f1e9d280ba2818a1203d8da2656996a01f40f74858dd695b8ea635b8d664b497f102ec1769b782260668eca6369939027d3024bf99fa073994a05a807f14585d9019c17620b882200287f62f19a02041835a3988ace08b8f4a8f880666ba9aee40e894a01f9a2603986aa773407f4c4930e6808b3a10b9a4a96197c6400a76e33799520f1a8da1e2406700293124c3882e20883f60739952323816a176403b38c9125004e3ea4a3400b00e83ee97d809e709822e00283ea0198036497a56a70ba88601f87f6004835602e907607b8e2208b8e0603d942a506815250840f75cca66a64940bb0d58b2241d8356668996e648942666482da38d81aa0e1839d004c09e00e9c2608b8b220fba89a281a5f600283ea019803695a801270ba88601f989e02e80f603f93a64eb882695c93b103fc09e00e9c2608b807e002a8860199c2e0fa83ee97da89a2818b22004989e02e80f653a90aa41e8bba1fd817a0e48b660d6830e261882625a40f74ea977224ea62d02ec09e00e9c2608b800a019803695a9c2e004807e5ce976e5e1882695c979d00ec00a00e80676318013004856e002809e1fd80ba20c80668e9818203d9c260fb822e388a89a36f8d5e46d40f70d58182a2180f608b8392634955e22b9732555919e4d240f78e98d8a9728af600d925e15b8be204f403b00da56a00e80fd019c09e02e81820029c2e004856e1fd8832972a3a62ba8af601980f670983ee388989ea268dbe3579fd103dcd8a06080364979c2e) (ReplayFast.packedGroup 6 0x1a407b01e806a0f894c901ec07a209a96a01a407b01a81da01e87821e4a4f604c950e58d97269de983904cc07a06b81f608a819e01aa4f61e0977e01a87921e0882604c8149067c06a0d580e293d878209699320678b32a2f425b2f18816193422b07d81ae01e806a93d93be08a813201a424f9de943508ac22e544a4f107dc1ae01e806a93d87824e7960a07d822e9288a0659f82d2038866e067822a3c68f3a72941f70b498de5a741af209806a01e87821e4a4f652d8132052956904cc7922f881da29a8b362f2a4a292997ea28b814228c8131052c22e0afa63504cc1da2098bca92889d602d85e501ec06a53283ee076813201e86ce06b822e2cd8bca928a4a65fa8a2e3a781f64f797260b4a75a3da8f3a052986d07dc1f64d041af58d950e238972501ec06a53283ee07687a62f8882601e822e29a8b362f2a4a206ba7d25fa85e605080b7371910101ec13201a94ca0fb81da1e98826096807a1cc87361c4a4ea1f797ea17281420a180e209c82827808e8a783407b096806a532813229e83ee07687a601e828603880b609982820c18f368f0a4e502dc4aa45299461298cf6376824e0078bf202d42672099102099910a09ccd8e09c42874e7a6da4ef425b01a94ca04c8a7a09683ee07687a6209936a52d954a19b82861cc873698082910a1c06a53283ee04c94e629e936a552819e19b81da1e9807a0a1994664fa01677c84de7fc429375792e60df8e8682742870768a7a532806a0fb87a604c807a4408266442936a209828619b95490a1d25a09c94ee03a884255c427379d8e867a1407b09683ee07688261aaaa3e9d08a522d082668ea85d61798dda152807a1554267209a8e25fa893e3438d162e0a4ea1ad87e9096ca4635d8bce26d8dd62198d4630f424f1509a9d08ec99e17941f752e94fe548950104cd4ca9728e3a390806a0fb81da1e98826a3881e208f8cdd02fd7f297240b707d91029f980b602f8131057c8421a3406b209815e09c825a093806a70781da08e87a5096c782099406b09c824e0578826099878270795da65981da1e98aa601a99f60b59c1e0768de65769892520866e038a4c27949a6a1aaa8ca5c39a59093c15e093970a09697de576a77a08e99c5096c826057970a1e78265093c15e076882609c9892000824e1e0825a5f742730579709099c24e000425b0d599f65199965093c81667141f79fdaa0106bc7321cd871293aa415059c1fe440415f2098e6e2fa81da06b8166707836a4a892621e987123a8a5ca1708af6234815d059e69a07d81ae08b8b22076816660d97223959631059c8aa39b88269728e322c28aea076936206b9ab608ba8e20788cde213833e000a71e0938d02341940a115a9fa05997b65b799d2652837a600424f2c88e5a44e8ffe09187c65de992e3d89979091d6b65819ce259e41af076824670792621e98de606b424722aa69a091879e209a8e207681e2337884e9728d720cc81f293a9cf600985e6a6b824d091c1da1e981f79a68245076c1f625ba8362f281da1e8879a1e38826036a5aa1f7853a099939e52d96ba582967e7198f6a5fa8f3a3c29c5d07dc1da5c2825a1e8879a070ce6e07041db07687a2006879a1e3896e209884e07d8b362f2a836036a4a20f887de14e82665faa4a628b8c2a07b881608293bd099dc2e09641c306c81c1076c39a1e8801a1e6878e25b882609681da2cd8bcaa0d80da5faa4a292987de28b8c2a14ea77a0e681ee205820a4da425b209a8e29a681e23378d72095c442179424f2cf928609a8ab693a82aa1be9f45091c042078a5ca8e9a8e23908e3a2de823f40da92d08ec04214e809a7694237010800100cc03266b40fb35d8a4e64380f2a28a8c64a180f908cc1b633742273e6a7aa0f2421b0f59bfe2e98ea2367812e497a77e0d9836270784320a5a266337420f1239101081c3d208b405f32e805d07fe1be4a1808e44c41f720981db2058001070d25e07040932d48e3a2c48aea2f481f202480a6111928a11e81ea07689b907ccaea38e90e1073c03649741c395a91263a88e3a3678b521b2854627c92a106cc3da0ba8036484925e9dba56a44993f29df87a66ad8e3a06c88be024804e771922223941b70108c3a1148d726e041af010a8e24a8a5ca8e9871a1c58aea2e48ab22ad8d7201f9ef103fc3da70f80fe52941972028001031c1fa03141939ee8195063c04239141870028db105ec0422aa41732e189dd05bc04220c416b01087b5059c81e1654163134847104fcbca095406b64f84a60bca5b5019c81a00040431e7800a01980425f7970a2089a1e0d68e6220b991a576aa520b4996604f948201a874667d8f4a3d4a3e23ce839e9619ca60669a66124989104fc00a01995da2089a1e01097de20b991a5c2835a1fd878267da5fa3d98f6a3d38f3aa2b9c5e69680d6293884a09440431e78066002970a20b991a01094822f1882268795da1018ace08b8f523d58f3a41e813e0589a429d29aa9058c066002836e))) (q (q (ReplayFast.packedGroup 6 0x1a803202480b270b971a0d580e20c0927249b875203587a5038d4fa1e79c26608a61e08b40b302480b203887a21e3806a25ba4a21e6804e5ae40e302480b225ba4a21e8801a1e6878e01a80e20139e5a0f8a622582404f2cd8bca01391c629a800a2f89c2e00d91263a881f211182622ea8d4205c899609597f1038d6d270b816502cc03202c961a2b2963502cc032024806a58780b258d809200c91f247d806a035c0c608c40b3585a6225779c2e58d409300c80b202480e203d806a1e399ca0d6801a1fe827e4b592d21e68bc69dea5225e499f600080d600d8cde2128ea23468442a5793f103dd8521e0869662440e3024803258c878e5ad409302c803201a8092038879a006827e004827e01e8bc69de80f668780025ea835200d884a9d840e30b5875261783a2202805a08b80e20008042212832e0b040e34a0883662480ba605409302c803201a963225b879a00683025b380e21a482d65c296ce39881ae38d8a6a48b875200d80ba07491263a881da2c48d9e8bca4b2024884a0d4a76e0f340b300c80b2033411753c879260740cf033878e1e8958102cc03201a80b2045896e1e6801a1e8807a478959a479a6225388002576884a00d80ba337a77e0baa76e4498ea235c8b1207c83be2e7411702c87520e8950a61783d60b8879e60d832e95c822e62481ce9dba48660581f220d82c9038e62258140cf542879261440b352c809b1e89631017d8d24ef403305180b2017800a2f884ba01a8bc600c87821e4811604e835a202809a038a52209d828208b8b362f2a4a204f9b0238f92862d880cd026c78204e880a0618792002809a5398b36928a4a628b8e0204d413b1e4878207d41174da818607f403302c8bc6051805e002806a00c813a083835a202818604580e294882760a0822e2cd8bca92892e292584021cd823a06480cf03385e5045c79e0028e62202835a56194e697e81163d985123d39cae23a95c1083c13a01a805e02c814600c879e061959e03899ce5eb8b320b69de29309a12a16822d04ec06a01780b205180325158186202835a1e7800a01a94464da93be938801297e9abe08b82763d9a4964048736263403312e87a60fb820e0898a8e709a89a061822e38880325e5a5725df40332998a06398880a0d68bc6002803285d8ad23848139089dc26061822e663a79a5eb420f0fb800a515880a7098e22544a175033cdc603341ff09393bd07dc00a07d9e5a052998d07dc3e25678197663a77a5eb41470178aca06584ba0028145078c80a20ea5fa8b18f663d39012625898e08582021139e96131a01d06dc98e09d8bad065c1960179c2e002806a07881b69bc8cdd077c00a213419712e805e054c1521e94167527938657c816608b8bca92897ea28b96be58f96c5059d49e5a8a4925a140b302c81961e0879e017800a01a8db25b48166582419702c805e01a8186065939e5b4969e52d960a0b498fe63781a208ba85a5bf41971e496d25a7a78e39887fe5ae83aa582415300283ee21340b3017800a12e80b2051c84e0fb903e031c00aa21925e368814604b8e660a38f22390823d02cc0b201a805e0549c2e06d81e2065822a0318cdd065c78212e822a07d847620d829102cc06a017815248381b602c415370b800a2f884ba1a587a60fb8b462a3aa1e7098b7608b8e229f4a88697d81de0548e0606541df0a18271065e2368b782661ff82cd054d6a257c96c25b196be3818151059d39e5ae94b60b6a28d031c66e45f40b34828cdd017c06a02c805e1e0879207f405f02c816612e806a031805e04cc0420659a1d017c7a604c884a687933667d9332671a62295c97de08b82e20179bfd031c0b2059806a03180421e7800221383f6077812e069c80a3a1959a672a75602e822d031c1ce05940b35c2922a48b939a05984ba05182fa4978da202c8e3a30e8d7200d8dd6373822e010879e3288f7a381800252c86aa0318e8a7b4416701a81661e0879206981ff1a59482687835a671825a57641a705987821a59709059c06a0a7829a212804212e87a606999424a799664a6993a64ba57200d8cdea7c822e4d88ea2449975a2cf8d9e2c482ea9db822607c848e05941a706982a652041a712e87a600d93623a891263678aea2c4812e0ac94424b499e619b8cde069a80e0ba93f29db822698381fe083863d0acc1d294194529bf8ac10abe9f25d6429f01a829a04c81b6000829e52099660a9c66e67d84ba11d8eae0a4429f20292ea4bb8cdd0a6c4ba4e696b659e81da11d866e0a4e22e3b3914a64fa27a8b8862a80442870a1866e59a966298895e50a1d36e4e1a6224df42734e0866e599426759a87fe598422b4a791fa33741f7481920233741db5ad967a20d96cd06bd6ce1ff9699067d6b659e96ce27f969904cc07a00040af58196b65b3a6225a6407b20583b501ac82601e853a1f7806a76f86ba209a8e22168d7243a409b55a814a52d406b01a882601e853a1f781da02687a501ac82601e853a02baa1e) (ReplayFast.packedGroup 6 0x9a83360a8a64a2df8b821fc824205680320c640b700b8b3e1e780b21e483ea00583e600981120aa829698380b60e840c32cf80061e78b4e0f9800616e830d02de5ca62440171e4879e005407b01ca985005c07a00580fd01ec01612e83e6001807a0c34017a8180fa1f387d202c80169a6854e03c802e02c83ea12e83e6001830e049825209091fe06f864a02d8dce030a49ea5f831e32199c610780f666540b712e8f9202d40c312e8006373a49ea5f80c267140f300b8336040401703e84ba0f980060c3897a11780166b9824a36f85b9030c0060c3841e3b899961bb8945005c3e600184ba049845e1f483ea0c3a3a6043831a008815a092824228d8a4e37183360d285ce993a7e62ad822e2f5801603080f1043c4ba001845e0c38dce0b799c66598562107815a19640fb001816e03e40ff001830e0f992dd03ec3ea001830e000805b206805903dc042002a71d03cdcf273f9b89003c00e09b40bf00b80b296e80bd039c006a6d8022010a5ba15940e317f8161036c84a16e40d7001816d034c84a031c0061fb40b302c804a00292bd02cc0060c38c66104840a1038c4610580b24c1891203187561ba8e1e8a1a235031c412102840e10593062448756868a19e15e9f2d030c66665940b3012800a4b4804a1e4884a002800605b9e7e478922a9de9251014c812000404b001830e104840a9c4403f3e4857d00bc12e00b8c5a318805231a885e0128c4200f80c24cd80069a58b7a35ea3a66a080b1030c47e0308e0608b40c303180c204ba8866389315031c0c20028c623108e1a04b8862316885e2598a2e001830e35e889a357a2b28d585768bb40c3001830e04b8862217932a2a29336a46842e9a5921646c93024c48a0604340b3001830e00b8c4215f899a16140af00c824102acb1e0b582820398309028c5767bb8a7e7de4093169858e8218a7e89f408b39d9ee501ecf92852406b7c29f121669f01016c8122019685013e40a1d2403b910858900cc1ca2b7401365e977a210992d001c06a001801225b878e1e6801a1e8a83600e8bc601e803226981b204b80fe68795da0d6a6ee67d86920b58eae932403301eaa0a016835a0e2827e2cc91a25e4869238d82d6398804e92c80ba00c405b5eaa77a566403ba0d80ae06c9709004c00600483f2077401300e989200e806a0048132001806a004803a01680921e495da0f69ec605587b250b8b3267193326999a5a382827e10c811a6908d0603b8a0a022409301a8006004803a016809201e80a267d8e620d6800657680aa671929208b933603f40ab65980d267140a30f682ea1b09c120b88c0a65983ca67d8ac21a481b9024c06a00e9a1d016c132013da1e67197de9dea622576879267d403b01a8012001803a617880a0138236617869660d928249f98521e9a572081404f2b283a100ec00600e80429e8803a1e0879e010806a004800220292ee06999ca5ea86f6650403b1a58036004800601383da1e9a9fe0b883ca071812e016997a4b499d20f48d0608b803a1f1405b0019c1201a821a4ae92bd013c036497803601a80061e9804ea7f83e665e99d23828b2a34180fa4498ea26768e3235f8d9e39699e69819139013c03601a801201e80061e9a9fe0f993624498ea2013835a00c8e6235f80fa36782ae034977a66799aa29d99b5013d9fa66297aa6508d06382884211da262488815d00cc83a0bd40130018032010a7a25c280321e0806a0e8804200480020018e623a1922e5ad96060d7804e02a80ba36896fa08b80f25bb838e97e404f58196b659e82464028ffe3dc913aa74a0be06681aa5b788c25be40335c2903e5c2806a1e4809a00180327049bfe2e08ba20d89406274819d00cc06a1e480ad004c06a5b34007024801225ba4a21e8801a1e6878e00180b201a804e6739e5a0f8958609f8c025e54013001803201680121e09855004c03202480b2001806a004805a028880a031a4a279683e22f28b3629a83020028be24f787a62948a2e291814227585e626a820aa3680c235685d1031c05a02c809200c806a001801220280a20c0822e0af8282634800a388a0ba061989d028c0a21e7878253d40a300280a2709950d028c1160528792615405b02c806a00c809200180120d69c2e2b2971649a9266202805a53d98d208b8b362f287a62cca8d209d80f5016c79e7098dd2607401360f8aca6184007024800625ba4a21e8801a1e6875202c800a01a80da01380120d687fa1a4a2f220e9e5a0f886b25394013567a5aa065400702c809200c80d600180121e7805a08b8bca2cd879e00293de2ff83e20789725016c0a254340131d487a6062a57260e400703580b2024803270b80060b580e2031923248d805a004822e09d8b362f280f71008cdd031c09200180d620e80b2238822e038a5fa3da8f3a3d9901200281b64a340070249c2e02c80d60d6800a00c80e21e7934252e880a97e8f663d39caea2180c653f81ee2918005038c0921d48151035c03201a9862)) (q (ReplayFast.packedGroup 6 0x24801e009cd36042401f014884a007801a027401f027809201a800604a810e01c819a010801e009878202a80be02584b267d865601740bf06980ee7e340ab0338c5e042409f014806a023409301a805232d808f212807501ac03a014884a01a8d3e040406b34f8006042800232b8e8625440530148d3e001810a32b8c9e32d806a004818e1f38b9a01e859e83d8e5283f407b7ca9f021ba9f0d01ac05234f80060428cb601a405304180060318cb6006811604a8126023819e014809e02f4053001807204180c6047801a04a878232d811600784b2067812610280aa01e8096024800201480f203f411f00181061608106001819a009c7de32d811600980061c486ca1e38129045c006044879a04341070018042031812a04d8102011896e1e380262578c5634e8b821b2811d02acd3600180aa031410302a800503fd70a2009a1d03bc5a615d9f7502fc10208b408f32d808e043403b00a8006002809600e806e16d8d3e04f403b00a8006025800a00e85b62548d3e39480be7d2403b001800a00e822e980896e05780a234f80ab32d810900ec0062cd8bca062879a00e409700a800a01d857e32d806e0248bca5fa85d1024c076001822e980896e057809101bc0061cd819e062896d00fc03e01d405f1d48ead013c192001403b0138039016c13e001402b0018bce936806e016802a291939e0538096206805d01bc05a00a8bce463aa1e4da405b0258a3a01681fa29189562f3a4a22fd890e2b981d5016c06e00a8bce2918bf62d18006053881a05d805a04194e5016ca462f38bf62d1805a001806e00a80aa0d587460688f4a8f8a5860e782da561406f00a8bce291a4a22fd8a3a08b8b46299805a01b80aa04894b501bd5fe57d948601b95ed02ac0aa00a8bce67aaa1e01640ab00a8bce29196fe2f18356001aa1e5fa814e20695ce02a9a35016c78e1e0805900aca46928802903acd6e030405b03a80fe58594960018bce291800a9288bf628e969e388822e2ba968a463a5ca38180ee050805a7ab40ff2f3a4da291814e03a800603f8bce0028a7a0af9ab62b2a3ba5fa827a20481160a294b5045e06e780841e3b940eb0018bce291800a46397ea92882be388822e03a880e9d740eb050881a04582824d294f25558e0603a9ead045ce0682e40ff291928603f8af226c40ff4a1812a26c40e706d80e67b5821e7f740e7084aa4101ac0e601a85a639340e701aa13616ca0e102fcc9e04240874378fa24328cd231f8329011c14a1e3811621280460108502039815202180220028cbe986a5ba06380be1fc80fe051864a373414709081c503ec01200280f9039c84a039411f1fc818d039c0e60108ec205140e701080460548086304819aa2e818e37b8cbe9188e2a008814a02f80e61fc800a0618502376864a07140e701081be2b8803a25b40470548086008801e010813a0528b822e88ba6039921e3048dea06689aea028dbe2938a22011811e00284e619581ea071c496520411f002811e0634047010804638840e707187d203941c7212a149060c4fe06041c32a78e21018c0626c4a06106fc9a28ef41bb83ca15a1baa19506de1427c782027fa41b36f39b721b99be505bc0421f3816d06adbce6f7859e6bc4013010800a00481b206a956670780d506ac30200481b2010800a671804207080d5004c00a01099c6035839a002804200188aa8e9a5ca9a6969a65e8d7e3678e32004992e0d582da66d81aa0eb8f663da89da3d390066678746738943269f983506cc042002977906bc056449401b0068005069e2c67ea857a8a4419f15b8eb5066c56e10a403f15b803d01ec56e01e404f15b804d00ec56e00e4007001830d01cc56e01c419715b911d064c56e3fd404715b8045062c56e2cb418715b8319060c56e1d7416b15b816905ec56e2af417315b837105bc56e1b1416715b8635058c56e9c2415f15ba145056c56e927415715b98d5054c56ea6d414b15b9401051c56e05e413f15b9ac904ec56e910413715ba3d504cc56e9fc412f15b9ae504ac56e3e4412715ba409046c56e8fe411715ba46d044c56e11b410f15b8465042c56e35e40ff15b8561014c7321cd8ab5006c79a25b801a15b8b2e01440a303f80a216985aa7f39fd229f9ef9040c6de1d0858e848a04e29fa12d024c82a0249d5e14c857a8228a7e8a540a304a85be4b9409302480a24b940ff757853216ba0b68cd8a7e8d540fb5c2827e57640bb001a3a69a68d8a158402f00b80b903cc02e3cb40cf00b8f21030c02e33740b700b8109026c02e2f9405700b97f100cc02e01540171e8802e00c80b6293879e02c80162cf8cde35b902e3774017026802e0fa801600c822e1e780b202d8a4e0c080ce60d8e361f18d02a568cdd026c3ea005809902dc3ea005989100cc79e00c83ea00583e60c080060c3812608b9632033987661a983695c818222b98926178b5a620403300b83e600181262cf83ea005879e1e480b203080b6993842a0f4847a0e88ab6) (ReplayFast.packedGroup 5 0x38135002c006212800a8524013212800600292dd003c01e840896d002c0060088042004884a0058132002878600f8e2203d8b9a0378079002c022010801604c884a06a80220078bd229a8042005813221280364878d3e004800a00386ae06f8172009826a9038aea4498b9a01e81ba08780525204017212802200d80161e8878e25b816e012803200b404b008801e0108046840a97100dc7d6035403306c801100bcd3e0078bd2947802e29a884a487801200286ae2ab8aee2c683c25c297de9dc95d900bc04202c803606b4017212802201080b2004812a03587ce1f5801600b804a32b806100bc00a6244017008804204a884a00780b235b80c2004841e8388012107800a19c948200580fa8124023035802201180d9008c0da0018042002818200b884a01c8dce04b8022005a60e97281c5008c0722128042001802e060813a1f38012002805a0088112a6a8032090896e013807e0229eb603e405b2128042001802e060805a05a8069016c0722128042001802e060813a25b8ab62ae8b3a2f4805a090805d01cc84a010800600b818206587a2111806a373812e090406b001805e125812e373405f00280ba520405b377800a07e8a623338495015c0062068806015403f1f3816100cc03200f400f01087ce046800d015c03a5b3403300c84ba14084e6017805a7b4a36e89ba36a015a361017e0d6832a0c2783a08223e8216038405b1bba30e8c4a23e8c29e92015c5fe02140338bba09a1bba2bd00bc50205640271ce803211180a603580060118e2200b884a2a88a6a4a2a5ba02c85ba32b805a11e87629868dea4b787d202680520098bee9cd81be020801200287f65c295da52081761499f0a08890a1009c84a001801200281e6015802638b9891015c84a002805613c81c5015c00a1988dbe0399481014c006a2e8a4e020824a097815604b877e376850a1e940331ce928a38882a20158ca238792220aa919602c833203580061e88942014854e00c80b60b98dc669b4057035873a38882aa02c83360cc80ae0c78a6a98981c2001802e01187921e8a7e2014854e00c80562c5a06a032910212593dd015da769f04053109843e034404b8e9912634d8055003c00e059403f2429ef9009c00a520401f014801e01a884a0018076006803d007c072014806a0078026010807632d805e0fc804a033970901cc0520078006010805e0fc8065017c00600e8ac65bb817e4e6402701a804201d8cb60098005007c006))))) (q (q (ReplayFast.packedGroup 2 0x4800a0008006049815e00880262ae822d00ac016001401b01b800600a801e002812605e822e0578025000c71200040170059709002c00a006402700280a1008c00a93a4003002800600088122069699004c00a00440170028065004c056000400f16d800b004800a0018046010812a) (ReplayFast.packedGroup 1 0x600e800a1048002003801e03a8015002c00202380c6000c01a102800232d80c200a40030028006067801a)) (ReplayFast.packedGroup 0 0x0)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z146:=zu 3 0 [2,7,11] (by decide)
  have Z152:=zu 3 0 [1,7,11] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z249:=zu 5 0 [4,7,13] (by decide)
  have Z258:=zu 5 0 [7,1,13] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z388:=zu 7 1 [6,15,39] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z460:=zu 9 0 [8,11,13] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z476:=zu 9 0 [13,1,25] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z597:=zu 11 1 [10,15,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z603:=zu 11 1 [9,15,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z608:=zu 11 1 [15,3,27] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z610:=zu 11 1 [15,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z679:=zu 13 0 [12,5,29] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z692:=zl 13 0 [12,15,9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z697:=zl 13 0 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z751:=zu 14 1 [15,12,10] (by decide)
  have Z752:=zu 14 1 [15,12,6] (by decide)
  have Z755:=zu 14 1 [15,10,6] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z808:=zu 15 1 [14,11,7] (by decide)
  have Z809:=zu 15 1 [14,11,31] (by decide)
  have Z811:=zu 15 1 [14,7,31] (by decide)
  have Z812:=zu 15 1 [14,7,47] (by decide)
  have Z813:=zu 15 1 [14,31,47] (by decide)
  have Z820:=zu 15 1 [11,7,31] (by decide)
  have Z821:=zu 15 1 [11,7,47] (by decide)
  have Z822:=zu 15 1 [11,31,47] (by decide)
  have Z823:=zu 15 1 [7,31,47] (by decide)
  have Z825:=zl 15 1 [14,13,11,7,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z898:=zu 17 0 [19,25,49] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z925:=zu 17 1 [19,1,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z928:=zu 17 1 [21,1,49] (by decide)
  have Z929:=zu 17 1 [25,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z954:=zu 18 0 [22,26,50] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1050:=zu 20 0 [21,28,4] (by decide)
  have Z1051:=zu 20 0 [21,28,52] (by decide)
  have Z1057:=zu 20 0 [22,28,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1088:=zu 20 1 [28,4,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1261:=zu 24 0 [25,28,56] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1280:=zl 24 0 [26,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1329:=zl 25 0 [24,27,29,17,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1334:=zu 25 1 [24,27,29] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1344:=zu 25 1 [27,29,17] (by decide)
  have Z1345:=zu 25 1 [27,29,9] (by decide)
  have Z1346:=zu 25 1 [27,29,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1441:=zu 27 1 [26,25,19] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1450:=zu 27 1 [25,31,19] (by decide)
  have Z1451:=zu 27 1 [25,31,11] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1529:=zu 29 0 [28,13,61] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1538:=zu 29 0 [25,13,61] (by decide)
  have Z1539:=zu 29 0 [21,13,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1546:=zu 29 1 [28,31,25] (by decide)
  have Z1547:=zu 29 1 [28,31,21] (by decide)
  have Z1550:=zu 29 1 [28,25,21] (by decide)
  have Z1556:=zu 29 1 [31,25,21] (by decide)
  have Z1570:=zl 29 1 [28,25,21,13,61] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1663:=zu 31 1 [29,27,15] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1753:=zl 33 0 [32,35,37,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1777:=zu 33 1 [41,49,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1843:=zu 35 0 [34,39,51] (by decide)
  have Z1844:=zu 35 0 [34,39,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1913:=zl 36 0 [37,38,32,52,4] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1947:=zu 37 0 [36,39,5] (by decide)
  have Z1953:=zu 37 0 [36,53,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1968:=zl 37 0 [36,33,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2095:=zu 39 1 [47,55,7] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2192:=zu 41 1 [43,45,33] (by decide)
  have Z2194:=zu 41 1 [43,45,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2479:=zu 47 1 [43,39,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2744:=zu 53 0 [52,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2959:=zu 57 0 [59,61,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3069:=zu 59 0 [63,51,43] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3167:=zu 61 0 [60,53,29] (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3183:=zl 61 0 [60,57,53,45,29] (by decide)
  have Z3248:=zu 62 1 [60,58,54] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3327:=zb 0 5 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3335:=m.conC 9 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3376:=zb 5 3 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3380:=zb 5 5 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3392:=zb 7 0 (by decide)
  have Z3393:=zb 7 1 (by decide)
  have Z3394:=zb 7 2 (by decide)
  have Z3395:=zb 7 3 (by decide)
  have Z3412:=zb 9 0 (by decide)
  have Z3415:=zb 9 2 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3418:=zb 9 4 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3436:=zb 11 3 (by decide)
  have Z3437:=zb 11 4 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3451:=zb 13 0 (by decide)
  have Z3452:=zb 13 1 (by decide)
  have Z3454:=zb 13 2 (by decide)
  have Z3455:=zb 13 3 (by decide)
  have Z3456:=zb 13 4 (by decide)
  have Z3458:=zb 13 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3463:=zb 14 2 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3467:=zb 14 5 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  have Z3493:=zb 17 3 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3501:=zb 18 2 (by decide)
  have Z3505:=zb 18 4 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3517:=zb 20 0 (by decide)
  have Z3519:=zb 20 1 (by decide)
  have Z3521:=zb 20 2 (by decide)
  have Z3522:=zb 20 3 (by decide)
  have Z3524:=zb 20 4 (by decide)
  have Z3525:=zb 20 5 (by decide)
  have Z3531:=zb 21 3 (by decide)
  have Z3540:=zb 22 3 (by decide)
  have Z3545:=zb 23 0 (by decide)
  have Z3546:=zb 23 1 (by decide)
  have Z3547:=zb 23 2 (by decide)
  have Z3550:=zb 23 4 (by decide)
  have Z3551:=zb 23 5 (by decide)
  have Z3553:=zb 24 0 (by decide)
  have Z3555:=zb 24 1 (by decide)
  have Z3557:=zb 24 2 (by decide)
  have Z3559:=zb 24 3 (by decide)
  have Z3563:=zb 25 0 (by decide)
  have Z3564:=zb 25 1 (by decide)
  have Z3566:=zb 25 2 (by decide)
  have Z3569:=zb 25 4 (by decide)
  have Z3570:=zb 25 5 (by decide)
  have Z3572:=zb 26 0 (by decide)
  intro h16 h60 h62 h64 h70 h78 h88 h92 h95 h96 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u32 := (R u96 (m.sepC 31 (by decide)) 96)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u56 := (R u120 (m.sepC 55 (by decide)) 120)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have u63 := (R u64 (R u62 (R u60 (zu 63 0 [62,61,59] (by decide)) 60) 62) 64)
  have u48 := (R u64 (R u62 (R u60 (zu 63 0 [61,59,47] (by decide)) 60) 62) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s32969 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 26 1 (by decide)),(zp false [6,18,29] [] 0 0 (by decide)),bk1.1.1.1.1.2.1⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [7,21,47] [] 0 0 (by decide)) u48 48),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1527,(R (zp true [19,21,47] [] 0 0 (by decide)) u48 48),Z1527,Z1527⟩,⟨(R Z2485 u128 128),(R (zp false [15,33] [40] 1 0 (by decide)) u16 16),(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨Z172,(zb 51 5 (by decide)),(R (R (zp false [15,18,23] [] 0 0 (by decide)) u16 16) u88 88),Z172⟩,⟨(R u92 Z1030 92),(zp true [11,19,38] [] 0 0 (by decide)),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1858,(R (zp true [21,37,62] [] 0 0 (by decide)) u63 63),Z1858,Z1858⟩,⟨Z2628,(R (zp false [23,57] [46] 0 1 (by decide)) u88 88),Z2628,Z2628⟩⟩,⟨⟨Z356,(R (zp true [13,26] [16] 1 0 (by decide)) u78 78),(zp false [17,29,51] [] 0 0 (by decide)),Z356⟩,⟨Z1154,(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),Z1154,Z1154⟩,⟨Z2048,(R (zp true [28,37,47] [] 0 0 (by decide)) u48 48),Z2048,Z2048⟩,⟨Z2946,(zp false [3,9,29] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨Z565,(R (zp true [35,47] [32] 0 1 (by decide)) u48 48),(zp false [24,29,57] [] 0 0 (by decide)),Z565⟩,⟨(R Z1329 u28 28),(R (R (zp true [13,41,47] [] 0 0 (by decide)) u48 48) u78 78),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨bk107.2.1.1.2.1.1,(R (R (zp false [5,23] [46] 0 1 (by decide)) u70 70) u88 88),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨Z3376,(R (R (zp false [5,15,17] [] 0 0 (by decide)) u16 16) u70 70),Z3376,Z3376⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(zb 33 0 (by decide)),(R (zp false [6,30,57] [] 0 0 (by decide)) u95 95),bk65.1.1.2.2.2.1⟩,⟨Z922,(R (zp true [7,26,47] [] 0 0 (by decide)) u48 48),Z922,Z922⟩,⟨Z1589,(zp true [19,26,35] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨bk113.1.1.1.1.2.2,(zp false [17,33] [40] 1 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨Z192,(zb 59 2 (by decide)),(R (R (zp false [15,23,39] [] 0 0 (by decide)) u16 16) u88 88),Z192⟩,⟨Z1072,(zp true [11,22,41] [] 0 0 (by decide)),Z1072,Z1072⟩,⟨Z1887,(R (zp true [22,28,47] [] 0 0 (by decide)) u48 48),Z1887,Z1887⟩,⟨bk113.2.2.2.1.1,(zp false [29,51] [40] 1 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),(zp true [14,35] [32] 0 1 (by decide)),(zp false [18,24,57] [] 0 0 (by decide)),(R (R Z400 u70 70) u88 88)⟩,⟨Z1186,(R (zp true [13,21,26] [] 0 0 (by decide)) u78 78),Z1186,Z1186⟩,⟨Z2088,(R (R (zp true [35,47,62] [] 0 0 (by decide)) u48 48) u63 63),Z2088,Z2088⟩,⟨bk107.2.2.2.2.2.2,(zp false [3,17,33] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨Z609,(zp true [7,11,19] [] 0 0 (by decide)),(zp false [29,39,53] [] 0 0 (by decide)),Z609⟩,⟨Z1351,(zp true [14,21,41] [] 0 0 (by decide)),Z1351,Z1351⟩,⟨bk107.2.1.2.2.2.1,(zp false [6,29] [40] 1 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨Z3437,(R (R (zp false [5,17,30] [] 0 0 (by decide)) u70 70) u95 95),Z3437,Z3437⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 38 0 (by decide)),(zp false [9,18,53] [] 0 0 (by decide)),bk65.1.2.1.2.2.1⟩,⟨Z958,(R (R (zp true [7,47,62] [] 0 0 (by decide)) u48 48) u63 63),Z958,Z958⟩,⟨Z1769,(R (zp true [19,38,47] [] 0 0 (by decide)) u48 48),Z1769,Z1769⟩,⟨bk49.1.2.1.2.1,(R (zp false [18,30] [46] 0 1 (by decide)) u95 95),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨Z267,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),(R (R (zp false [15,30,51] [] 0 0 (by decide)) u16 16) u95 95),Z267⟩,⟨Z1100,(R (zp true [11,26,47] [] 0 0 (by decide)) u48 48),Z1100,Z1100⟩,⟨Z1964,(zp true [25,28,38] [] 0 0 (by decide)),Z1964,Z1964⟩,⟨(R (R Z2809 u56 56) u63 63),(zp false [33,39] [40] 1 0 (by decide)),(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩,⟨⟨Z472,(R (zp true [19,47] [32] 0 1 (by decide)) u48 48),(R (zp false [20,23,53] [] 0 0 (by decide)) u88 88),Z472⟩,⟨(R (R Z1225 u32 32) u56 56),(R (zp true [13,25,26] [] 0 0 (by decide)) u78 78),(R (R Z1225 u32 32) u56 56),(R (R Z1225 u32 32) u56 56)⟩,⟨Z2176,(R (zp false [3,15] [46] 0 1 (by decide)) u16 16),Z2176,Z2176⟩,⟨(R u64 (R u62 Z3169 62) 64),(R (zp false [3,23,51] [] 0 0 (by decide)) u88 88),(R u64 (R u62 Z3169 62) 64),(R u64 (R u62 Z3169 62) 64)⟩⟩,⟨⟨(R Z692 u16 16),(R (zp true [7,13,26] [] 0 0 (by decide)) u78 78),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u96 (R u92 Z1440 92) 96),(zp true [14,26,28] [] 0 0 (by decide)),(R u96 (R u92 Z1440 92) 96),(R u96 (R u92 Z1440 92) 96)⟩,⟨bk109.1.2.2.1.2,(zp false [9,18] [46] 0 1 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3491,(R (zp false [5,20,57] [] 0 0 (by decide)) u70 70),Z3491,Z3491⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 42 4 (by decide)),(R (zp false [9,30,53] [] 0 0 (by decide)) u95 95),bk65.2.1.1.2.1.1⟩,⟨Z992,(zp true [11,14,22] [] 0 0 (by decide)),Z992,Z992⟩,⟨bk107.1.1.2.1.2.2,(R (zp true [21,25,62] [] 0 0 (by decide)) u63 63),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.1.2.1.2.1,(R (zp false [20,30] [46] 0 1 (by decide)) u95 95),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨Z334,(zp true [11,14] [16] 1 0 (by decide)),(R (zp false [17,20,30] [] 0 0 (by decide)) u95 95),Z334⟩,⟨Z1119,(R (zp true [11,37,62] [] 0 0 (by decide)) u63 63),Z1119,Z1119⟩,⟨Z1996,(R (zp true [25,41,62] [] 0 0 (by decide)) u63 63),Z1996,Z1996⟩,⟨(R u120 Z2872 120),(zp false [54,57] [40] 1 0 (by decide)),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z509,(R (zp true [25,47] [32] 0 0 (by decide)) u48 48),(R (zp false [23,24,57] [] 0 0 (by decide)) u88 88),Z509⟩,⟨Z1301,(R (zp true [13,28,37] [] 0 0 (by decide)) u78 78),Z1301,Z1301⟩,⟨bk43.1.2.2.2.1.1,(zp false [3,33] [40] 1 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z3322,(zp false [3,39,51] [] 0 0 (by decide)),Z3322,Z3322⟩⟩,⟨⟨(R Z773 u95 95),(zp true [7,19,21] [] 0 0 (by decide)),(R Z773 u95 95),(R Z773 u95 95)⟩,⟨Z1488,(zp true [14,37,41] [] 0 0 (by decide)),Z1488,Z1488⟩,⟨bk45.2.1.2.1.1,(zp false [9,57] [46] 0 0 (by decide)),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,⟨Z3540,(R (zp false [5,29,57] [] 0 0 (by decide)) u70 70),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 28 1 (by decide)),(R (R (zp false [6,23,30] [] 0 0 (by decide)) u88 88) u95 95),bk1.1.1.2.2.2.1⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [7,22,41] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R u62 Z1537 62),(zp true [19,22,37] [] 0 0 (by decide)),(R u62 Z1537 62),(R u62 Z1537 62)⟩,⟨bk49.1.1.1.2.2.1,(R (zp false [15,53] [46] 0 1 (by decide)) u16 16),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩⟩,⟨⟨Z178,(zb 53 4 (by decide)),(R (zp false [15,18,57] [] 0 0 (by decide)) u16 16),Z178⟩,⟨Z1042,(zp true [11,21,22] [] 0 0 (by decide)),Z1042,Z1042⟩,⟨Z1866,(R (zp true [21,41,47] [] 0 0 (by decide)) u48 48),Z1866,Z1866⟩,⟨(R u120 Z2661 120),(zp false [24,33] [40] 1 0 (by decide)),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z363,(R (zp true [13,35] [32] 0 1 (by decide)) u78 78),(R (zp false [17,30,57] [] 0 0 (by decide)) u95 95),Z363⟩,⟨Z1158,(R (zp true [13,19,22] [] 0 0 (by decide)) u78 78),Z1158,Z1158⟩,⟨Z2056,(R (zp true [28,38,62] [] 0 0 (by decide)) u63 63),Z2056,Z2056⟩,⟨(R u62 Z2965 62),(zp false [3,9,57] [] 0 0 (by decide)),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R Z589 u28 28),(R (zp true [37,47] [32] 0 1 (by decide)) u48 48),(zp false [24,51,53] [] 0 0 (by decide)),(R Z589 u28 28)⟩,⟨(R u92 Z1335 92),(zp true [14,19,25] [] 0 0 (by decide)),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [5,51] [46] 0 1 (by decide)) u70 70),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3392,(R (R (zp false [5,15,29] [] 0 0 (by decide)) u16 16) u70 70),Z3392,Z3392⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 33 4 (by decide)),(R (R (zp false [9,15,23] [] 0 0 (by decide)) u16 16) u88 88),bk65.1.2.1.1.1⟩,⟨Z927,(R (zp true [7,28,47] [] 0 0 (by decide)) u48 48),Z927,Z927⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [19,26,47] [] 0 0 (by decide)) u48 48),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.1.2.1.2.1,(zp false [17,53] [40] 1 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 59 5 (by decide)),(R (R (zp false [15,23,57] [] 0 0 (by decide)) u16 16) u88 88),bk1.2.2.1.1.2.2⟩,⟨Z1083,(zp true [11,25,28] [] 0 0 (by decide)),Z1083,Z1083⟩,⟨Z1913,(R (zp true [22,37,47] [] 0 0 (by decide)) u48 48),Z1913,Z1913⟩,⟨bk113.2.1.2.2.2.1,(zp false [29,54] [40] 1 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),(R (zp true [14,47] [16] 1 0 (by decide)) u48 48),(zp false [18,29,51] [] 0 0 (by decide)),(R (R Z405 u70 70) u88 88)⟩,⟨(R (R Z1195 u88 88) u95 95),(R (zp true [13,21,38] [] 0 0 (by decide)) u78 78),(R (R Z1195 u88 88) u95 95),(R (R Z1195 u88 88) u95 95)⟩,⟨(R u120 Z2092 120),(R (zp true [37,41,47] [] 0 0 (by decide)) u48 48),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R u64 (R u60 Z3063 60) 64),(R (zp false [3,18,23] [] 0 0 (by decide)) u88 88),(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩,⟨⟨Z618,(zp true [7,11,28] [] 0 0 (by decide)),(zp false [29,51,57] [] 0 0 (by decide)),Z618⟩,⟨Z1360,(zp true [14,22,37] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨bk45.1.2.2.2.2.2,(zp false [6,51] [40] 1 0 (by decide)),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,⟨Z3454,(R (zp false [5,17,54] [] 0 0 (by decide)) u70 70),Z3454,Z3454⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 38 4 (by decide)),(R (zp false [9,23,29] [] 0 0 (by decide)) u88 88),bk65.1.2.2.2.1.1⟩,⟨Z967,(R (zp true [11,13,22] [] 0 0 (by decide)) u78 78),Z967,Z967⟩,⟨Z1775,(R (R (zp true [19,47,62] [] 0 0 (by decide)) u48 48) u63 63),Z1775,Z1775⟩,⟨bk49.1.2.2.2.2.2,(zp false [18,51] [46] 0 1 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨Z272,(zp true [7,26] [32] 0 1 (by decide)),(R (zp false [15,33,57] [] 0 0 (by decide)) u16 16),Z272⟩,⟨Z1104,(zp true [11,28,38] [] 0 0 (by decide)),Z1104,Z1104⟩,⟨Z1969,(zp true [25,35,37] [] 0 0 (by decide)),Z1969,Z1969⟩,⟨(R u120 Z2818 120),(zp false [33,54] [40] 1 0 (by decide)),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z478,(R (zp true [21,47] [16] 1 0 (by decide)) u48 48),(R (zp false [20,29,30] [] 0 0 (by decide)) u95 95),Z478⟩,⟨Z1255,(R (zp true [13,25,38] [] 0 0 (by decide)) u78 78),Z1255,Z1255⟩,⟨Z2192,(zp false [3,18] [46] 0 1 (by decide)),Z2192,Z2192⟩,⟨(R u62 Z3183 62),(zp false [3,24,53] [] 0 0 (by decide)),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨Z696,(R (zp true [7,13,38] [] 0 0 (by decide)) u78 78),Z696,Z696⟩,⟨(R u96 (R u92 Z1445 92) 96),(R (zp true [14,26,47] [] 0 0 (by decide)) u48 48),(R u96 (R u92 Z1445 92) 96),(R u96 (R u92 Z1445 92) 96)⟩,⟨bk109.1.2.1.2.2.2,(zp false [9,24] [40] 1 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3498,(R (R (zp false [5,23,33] [] 0 0 (by decide)) u70 70) u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 44 2 (by decide)),(zp false [9,39,57] [] 0 0 (by decide)),bk65.2.1.1.1.2.2⟩,⟨Z999,(zp true [11,14,35] [] 0 0 (by decide)),Z999,Z999⟩,⟨bk107.1.1.2.2.2.1,(R (zp true [21,26,47] [] 0 0 (by decide)) u48 48),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk49.2.1.1.2.2.2,(zp false [20,51] [46] 0 1 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z341,(zp true [11,35] [32] 0 1 (by decide)),(R (R (zp false [17,23,30] [] 0 0 (by decide)) u88 88) u95 95),Z341⟩,⟨Z1139,(R (zp true [11,41,47] [] 0 0 (by decide)) u48 48),Z1139,Z1139⟩,⟨Z2020,(R (zp true [26,35,47] [] 0 0 (by decide)) u48 48),Z2020,Z2020⟩,⟨(R u120 (R Z2889 u88 88) 120),(R (zp false [3,5,18] [] 0 0 (by decide)) u70 70),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [26,47] [16] 1 0 (by decide)) u48 48),(R (zp false [23,29,51] [] 0 0 (by decide)) u88 88),bk43.1.1.1.1.1⟩,⟨Z1306,(R (R (zp true [13,28,62] [] 0 0 (by decide)) u63 63) u78 78),Z1306,Z1306⟩,⟨bk43.1.2.1.2.2.1,(zp false [3,51] [46] 0 1 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨Z3327,(zp false [3,53,57] [] 0 0 (by decide)),Z3327,Z3327⟩⟩,⟨⟨Z808,(zp true [7,19,37] [] 0 0 (by decide)),Z808,Z808⟩,⟨Z1500,(R (zp true [14,38,62] [] 0 0 (by decide)) u63 63),Z1500,Z1500⟩,⟨bk109.2.1.2.2.1,(R (zp false [15,18] [40] 1 0 (by decide)) u16 16),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨Z3550,(R (zp false [5,53,57] [] 0 0 (by decide)) u70 70),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 29 0 (by decide)),(zp false [6,29,33] [] 0 0 (by decide)),bk65.1.1.1.2.1⟩,⟨Z898,(zp true [7,25,35] [] 0 0 (by decide)),Z898,Z898⟩,⟨(R u96 Z1546 96),(zp true [19,25,28] [] 0 0 (by decide)),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨bk49.1.1.2.1.1,(zp false [17,20] [40] 1 0 (by decide)),bk49.1.1.2.1.1,bk49.1.1.2.1.1⟩⟩,⟨⟨Z184,(zb 54 2 (by decide)),(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),Z184⟩,⟨Z1057,(zp true [11,21,37] [] 0 0 (by decide)),Z1057,Z1057⟩,⟨Z1876,(zp true [22,25,37] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨(R Z2678 u124 124),(zp false [24,54] [40] 1 0 (by decide)),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z372,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),(zp false [18,20,29] [] 0 0 (by decide)),Z372⟩,⟨Z1162,(R (zp true [13,19,35] [] 0 0 (by decide)) u78 78),Z1162,Z1162⟩,⟨(R u120 Z2078 120),(zp true [35,37,41] [] 0 0 (by decide)),(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R (R Z2995 u124 124) u126 126),(R (R (zp false [3,15,30] [] 0 0 (by decide)) u16 16) u95 95),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨Z596,(R (zp true [38,62] [32] 0 1 (by decide)) u63 63),(R (zp false [29,30,53] [] 0 0 (by decide)) u95 95),Z596⟩,⟨Z1342,(R (zp true [14,19,47] [] 0 0 (by decide)) u48 48),Z1342,Z1342⟩,⟨(R u60 bk43.2.1.2.2.1.1 60),(zp false [6,17] [40] 1 0 (by decide)),(R u60 bk43.2.1.2.2.1.1 60),(R u60 bk43.2.1.2.2.1.1 60)⟩,⟨Z3412,(R (R (zp false [5,15,51] [] 0 0 (by decide)) u16 16) u70 70),Z3412,Z3412⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 35 1 (by decide)),(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),bk1.1.2.1.1.2.2⟩,⟨Z931,(R (zp true [7,35,62] [] 0 0 (by decide)) u63 63),Z931,Z931⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [19,28,62] [] 0 0 (by decide)) u63 63),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.2.1.1.2.2,(zp false [18,20] [40] 1 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 61 1 (by decide)),(R (zp false [15,24,57] [] 0 0 (by decide)) u16 16),bk65.2.1.2.2.2.2⟩,⟨Z1091,(zp true [11,25,41] [] 0 0 (by decide)),Z1091,Z1091⟩,⟨Z1939,(R (zp true [22,41,62] [] 0 0 (by decide)) u63 63),Z1939,Z1939⟩,⟨(R Z2757 u56 56),(R (zp false [30,51] [40] 1 0 (by decide)) u95 95),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [19,25] [32] 0 1 (by decide)),(R (zp false [18,30,51] [] 0 0 (by decide)) u95 95),bk65.2.2.2.2.2.2⟩,⟨(R (R Z1199 u88 88) u95 95),(R (zp true [13,22,25] [] 0 0 (by decide)) u78 78),(R (R Z1199 u88 88) u95 95),(R (R Z1199 u88 88) u95 95)⟩,⟨Z2097,(R (zp true [38,41,62] [] 0 0 (by decide)) u63 63),Z2097,Z2097⟩,⟨(R u62 bk45.2.2.2.1.1 62),(zp false [3,18,51] [] 0 0 (by decide)),(R u62 bk45.2.2.2.1.1 62),(R u62 bk45.2.2.2.1.1 62)⟩⟩,⟨⟨bk109.1.1.1.2.1,(zp true [7,11,41] [] 0 0 (by decide)),(R (zp false [30,53,57] [] 0 0 (by decide)) u95 95),bk109.1.1.1.2.1⟩,⟨(R Z1383 u28 28),(zp true [14,25,26] [] 0 0 (by decide)),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨bk45.1.2.1.2.2.2,(zp false [6,54] [46] 0 1 (by decide)),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,⟨Z3460,(R (R (zp false [5,18,30] [] 0 0 (by decide)) u70 70) u95 95),Z3460,Z3460⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 41 1 (by decide)),(zp false [9,24,29] [] 0 0 (by decide)),bk1.2.1.2.1.1⟩,⟨Z981,(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),Z981,Z981⟩,⟨Z1780,(zp true [21,22,38] [] 0 0 (by decide)),Z1780,Z1780⟩,⟨bk113.1.2.2.1.2.1,(zp false [18,57] [40] 1 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨Z309,(zp true [7,38] [32] 0 1 (by decide)),(R (zp false [17,18,23] [] 0 0 (by decide)) u88 88),Z309⟩,⟨Z1108,(zp true [11,35,37] [] 0 0 (by decide)),Z1108,Z1108⟩,⟨Z1983,(zp true [25,37,38] [] 0 0 (by decide)),Z1983,Z1983⟩,⟨(R u120 Z2822 120),(zp false [39,53] [40] 1 0 (by decide)),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z489,(R (zp true [22,62] [32] 0 1 (by decide)) u63 63),(zp false [20,29,53] [] 0 0 (by decide)),Z489⟩,⟨Z1276,(R (zp true [13,26,28] [] 0 0 (by decide)) u78 78),Z1276,Z1276⟩,⟨Z2200,(R (zp false [3,23] [46] 0 1 (by decide)) u88 88),Z2200,Z2200⟩,⟨(R (R Z3261 u95 95) u128 128),(zp false [3,29,51] [] 0 0 (by decide)),(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩,⟨⟨(R Z747 u16 16),(zp true [7,14,19] [] 0 0 (by decide)),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u96 (R u92 Z1456 92) 96),(zp true [14,28,38] [] 0 0 (by decide)),(R u96 (R u92 Z1456 92) 96),(R u96 (R u92 Z1456 92) 96)⟩,⟨bk109.1.2.1.1.2,(R (zp false [9,30] [46] 0 1 (by decide)) u95 95),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3506,(R (zp false [5,24,29] [] 0 0 (by decide)) u70 70),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z158,(zb 48 0 (by decide)),(R (R (zp false [15,17,23] [] 0 0 (by decide)) u16 16) u88 88),Z158⟩,⟨Z1008,(R (zp true [11,14,47] [] 0 0 (by decide)) u48 48),Z1008,Z1008⟩,⟨Z1841,(R (zp true [21,28,47] [] 0 0 (by decide)) u48 48),Z1841,Z1841⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [23,24] [46] 0 1 (by decide)) u88 88),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z347,(R (zp true [11,47] [16] 1 0 (by decide)) u48 48),(R (zp false [17,23,57] [] 0 0 (by decide)) u88 88),Z347⟩,⟨(R (R Z1145 u70 70) u88 88),(R (zp true [13,14,21] [] 0 0 (by decide)) u78 78),(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨Z2026,(zp true [26,38,41] [] 0 0 (by decide)),Z2026,Z2026⟩,⟨Z2893,(R (zp false [3,5,33] [] 0 0 (by decide)) u70 70),Z2893,Z2893⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [28,38] [32] 0 1 (by decide)),(R (R (zp false [23,30,54] [] 0 0 (by decide)) u88 88) u95 95),bk107.1.1.1.1.1⟩,⟨Z1314,(R (R (zp true [13,35,62] [] 0 0 (by decide)) u63 63) u78 78),Z1314,Z1314⟩,⟨bk107.1.2.2.2.2.2,(zp false [3,57] [40] 1 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨Z3339,(R (zp false [5,6,57] [] 0 0 (by decide)) u70 70),Z3339,Z3339⟩⟩,⟨⟨(R u96 Z813 96),(zp true [7,21,22] [] 0 0 (by decide)),(R u96 Z813 96),(R u96 Z813 96)⟩,⟨(R Z1514 u95 95),(zp true [19,21,22] [] 0 0 (by decide)),(R Z1514 u95 95),(R Z1514 u95 95)⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (zp false [15,24] [40] 1 0 (by decide)) u16 16),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨Z3557,(R (zp false [6,15,29] [] 0 0 (by decide)) u16 16),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 30 0 (by decide)),(zp false [6,29,54] [] 0 0 (by decide)),bk65.1.1.2.1.2.1⟩,⟨Z907,(R (zp true [7,25,47] [] 0 0 (by decide)) u48 48),Z907,Z907⟩,⟨(R (R Z1570 u78 78) u126 126),(zp true [19,25,41] [] 0 0 (by decide)),(R (R Z1570 u78 78) u126 126),(R (R Z1570 u78 78) u126 126)⟩,⟨(R u49 Z2505 49),(zp false [17,29] [40] 1 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z188,(m.conC 9 (by decide)),(R (R (zp false [15,23,24] [] 0 0 (by decide)) u16 16) u88 88),Z188⟩,⟨Z1067,(R (zp true [11,21,62] [] 0 0 (by decide)) u63 63),Z1067,Z1067⟩,⟨Z1882,(R (zp true [22,25,62] [] 0 0 (by decide)) u63 63),Z1882,Z1882⟩,⟨bk49.2.2.1.2.1,(R (zp false [29,30] [46] 0 1 (by decide)) u95 95),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z384,(zp true [14,19] [16] 1 0 (by decide)),(R (zp false [18,23,51] [] 0 0 (by decide)) u88 88),Z384⟩,⟨Z1166,(R (R (zp true [13,19,47] [] 0 0 (by decide)) u48 48) u78 78),Z1166,Z1166⟩,⟨Z2084,(R (zp true [35,38,47] [] 0 0 (by decide)) u48 48),Z2084,Z2084⟩,⟨Z2999,(R (zp false [3,15,57] [] 0 0 (by decide)) u16 16),Z2999,Z2999⟩⟩,⟨⟨(R u92 Z603 92),(R (R (zp true [47,62] [16] 1 0 (by decide)) u48 48) u63 63),(zp false [29,33,51] [] 0 0 (by decide)),(R u92 Z603 92)⟩,⟨(R u92 Z1347 92),(zp true [14,21,28] [] 0 0 (by decide)),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u60 bk43.2.2.1.1.1 60),(zp false [6,20] [40] 1 0 (by decide)),(R u60 bk43.2.2.1.1.1 60),(R u60 bk43.2.2.1.1.1 60)⟩,⟨Z3432,(R (zp false [5,17,20] [] 0 0 (by decide)) u70 70),Z3432,Z3432⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 37 0 (by decide)),(zp false [9,17,51] [] 0 0 (by decide)),bk1.1.2.2.1.1⟩,⟨Z936,(zp true [7,38,41] [] 0 0 (by decide)),Z936,Z936⟩,⟨Z1754,(zp true [19,37,41] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨Z2522,(zp false [18,24] [46] 0 1 (by decide)),Z2522,Z2522⟩⟩,⟨⟨Z258,(zb 61 5 (by decide)),(R (zp false [15,29,53] [] 0 0 (by decide)) u16 16),Z258⟩,⟨Z1096,(zp true [11,26,35] [] 0 0 (by decide)),Z1096,Z1096⟩,⟨Z1955,(zp true [25,26,38] [] 0 0 (by decide)),Z1955,Z1955⟩,⟨(R u120 Z2773 120),(R (zp false [30,54] [40] 1 0 (by decide)) u95 95),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z455,(zp true [19,28] [32] 0 1 (by decide)),(R (zp false [20,23,24] [] 0 0 (by decide)) u88 88),Z455⟩,⟨Z1213,(R (zp true [13,22,38] [] 0 0 (by decide)) u78 78),Z1213,Z1213⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [3,6] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨bk109.2.2.1.2.2.1,(zp false [3,20,39] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(R (zp true [7,13,19] [] 0 0 (by decide)) u78 78),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨(R u92 Z1390 92),(zp true [14,25,38] [] 0 0 (by decide)),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨bk109.1.2.2.2.2.2,(R (zp false [9,15] [46] 0 1 (by decide)) u16 16),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨Z3465,(R (zp false [5,20,29] [] 0 0 (by decide)) u70 70),Z3465,Z3465⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 41 5 (by decide)),(zp false [9,29,51] [] 0 0 (by decide)),bk65.2.1.2.1.2.2⟩,⟨Z986,(R (R (zp true [11,13,47] [] 0 0 (by decide)) u48 48) u78 78),Z986,Z986⟩,⟨bk43.1.1.2.1.2.2,(zp true [21,25,35] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.1.2.2.2.1,(zp false [20,24] [40] 1 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨Z328,(R (zp true [7,47] [32] 0 1 (by decide)) u48 48),(zp false [17,18,53] [] 0 0 (by decide)),Z328⟩,⟨Z1112,(R (zp true [11,35,62] [] 0 0 (by decide)) u63 63),Z1112,Z1112⟩,⟨(R Z1992 u70 70),(zp true [25,38,41] [] 0 0 (by decide)),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2833,(zp false [51,57] [40] 1 0 (by decide)),Z2833,Z2833⟩⟩,⟨⟨Z505,(zp true [25,41] [16] 1 0 (by decide)),(zp false [20,53,57] [] 0 0 (by decide)),Z505⟩,⟨Z1281,(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),Z1281,Z1281⟩,⟨Z2204,(zp false [3,29] [46] 0 1 (by decide)),Z2204,Z2204⟩,⟨Z3318,(R (zp false [3,30,39] [] 0 0 (by decide)) u95 95),Z3318,Z3318⟩⟩,⟨⟨Z751,(zp true [7,14,28] [] 0 0 (by decide)),Z751,Z751⟩,⟨Z1468,(zp true [14,35,41] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨bk45.2.1.2.2.1,(zp false [9,53] [40] 1 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3522,(R (zp false [5,29,39] [] 0 0 (by decide)) u70 70),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z162,(zb 51 0 (by decide)),(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),Z162⟩,⟨(R u92 Z1023 92),(zp true [11,19,25] [] 0 0 (by decide)),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1849,(R (zp true [21,35,47] [] 0 0 (by decide)) u48 48),Z1849,Z1849⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [23,33] [40] 1 0 (by decide)) u88 88),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z351,(R (zp true [13,19] [16] 1 0 (by decide)) u78 78),(zp false [17,24,57] [] 0 0 (by decide)),Z351⟩,⟨Z1150,(R (zp true [13,14,28] [] 0 0 (by decide)) u78 78),Z1150,Z1150⟩,⟨Z2043,(R (zp true [26,41,62] [] 0 0 (by decide)) u63 63),Z2043,Z2043⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [3,6,23] [] 0 0 (by decide)) u88 88),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [28,62] [32] 0 1 (by decide)) u63 63),(R (zp false [24,29,30] [] 0 0 (by decide)) u95 95),bk107.1.1.1.2.1.2⟩,⟨Z1324,(R (R (zp true [13,37,62] [] 0 0 (by decide)) u63 63) u78 78),Z1324,Z1324⟩,⟨bk107.1.2.2.1.2.1,(R (R (zp false [5,15] [46] 0 1 (by decide)) u16 16) u70 70),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z3359,(R (R (zp false [5,9,23] [] 0 0 (by decide)) u70 70) u88 88),Z3359,Z3359⟩⟩,⟨⟨(R u96 Z823 96),(zp true [7,21,35] [] 0 0 (by decide)),(R u96 Z823 96),(R u96 Z823 96)⟩,⟨(R Z1518 u95 95),(zp true [19,21,35] [] 0 0 (by decide)),(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨Z2479,(R (zp false [15,29] [46] 0 0 (by decide)) u16 16),Z2479,Z2479⟩,⟨Z3566,(R (zp false [6,17,23] [] 0 0 (by decide)) u88 88),Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 26 2 (by decide)),(R (zp false [6,18,30] [] 0 0 (by decide)) u95 95),bk1.1.1.1.2.2.1⟩,⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [7,21,62] [] 0 0 (by decide)) u63 63),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R u62 Z1528 62),(R (zp true [19,21,62] [] 0 0 (by decide)) u63 63),(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨(R Z2486 u128 128),(R (zp false [15,39] [40] 0 0 (by decide)) u16 16),(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨Z173,(zb 53 0 (by decide)),(R (zp false [15,18,29] [] 0 0 (by decide)) u16 16),Z173⟩,⟨Z1031,(zp true [11,19,41] [] 0 0 (by decide)),Z1031,Z1031⟩,⟨Z1859,(zp true [21,38,41] [] 0 0 (by decide)),Z1859,Z1859⟩,⟨(R u60 Z2648 60),(zp false [24,29] [40] 1 0 (by decide)),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z357,(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),(zp false [17,29,53] [] 0 0 (by decide)),Z357⟩,⟨Z1155,(R (R (zp true [13,14,47] [] 0 0 (by decide)) u48 48) u78 78),Z1155,Z1155⟩,⟨Z2049,(R (zp true [28,37,62] [] 0 0 (by decide)) u63 63),Z2049,Z2049⟩,⟨(R u62 (R u60 Z2958 60) 62),(R (zp false [3,9,30] [] 0 0 (by decide)) u95 95),(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(zp true [37,38] [32] 0 1 (by decide)),(R (zp false [24,30,33] [] 0 0 (by decide)) u95 95),(R (R Z586 u16 16) u28 28)⟩,⟨(R Z1330 u28 28),(R (R (zp true [13,41,62] [] 0 0 (by decide)) u63 63) u78 78),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨bk107.2.1.1.1.2.1,(R (zp false [5,29] [40] 1 0 (by decide)) u70 70),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨Z3378,(R (R (zp false [5,15,20] [] 0 0 (by decide)) u16 16) u70 70),Z3378,Z3378⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 33 1 (by decide)),(zp false [6,39,57] [] 0 0 (by decide)),bk65.1.1.2.2.1.1⟩,⟨Z923,(R (zp true [7,26,62] [] 0 0 (by decide)) u63 63),Z923,Z923⟩,⟨(R (R Z1594 u32 32) u63 63),(zp true [19,26,37] [] 0 0 (by decide)),(R (R Z1594 u32 32) u63 63),(R (R Z1594 u32 32) u63 63)⟩,⟨bk113.1.1.1.1.2.1,(zp false [17,39] [40] 1 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨Z193,(m.conC 8 (by decide)),(R (R (zp false [15,23,51] [] 0 0 (by decide)) u16 16) u88 88),Z193⟩,⟨Z1076,(R (zp true [11,22,47] [] 0 0 (by decide)) u48 48),Z1076,Z1076⟩,⟨Z1888,(R (zp true [22,28,62] [] 0 0 (by decide)) u63 63),Z1888,Z1888⟩,⟨bk113.2.2.1.2.2.2,(zp false [29,51] [46] 0 1 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),(zp true [14,37] [32] 0 1 (by decide)),(R (zp false [18,29,30] [] 0 0 (by decide)) u95 95),(R (R Z402 u70 70) u88 88)⟩,⟨Z1187,(R (zp true [13,21,28] [] 0 0 (by decide)) u78 78),Z1187,Z1187⟩,⟨(R u120 Z2089 120),(zp true [37,38,41] [] 0 0 (by decide)),(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨bk107.2.2.2.2.2.1,(zp false [3,17,39] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨(R u92 Z610 92),(zp true [7,11,21] [] 0 0 (by decide)),(zp false [29,39,54] [] 0 0 (by decide)),(R u92 Z610 92)⟩,⟨Z1352,(R (zp true [14,21,47] [] 0 0 (by decide)) u48 48),Z1352,Z1352⟩,⟨bk107.2.1.2.2.1.2,(zp false [6,29] [46] 0 1 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨Z3439,(R (zp false [5,17,33] [] 0 0 (by decide)) u70 70),Z3439,Z3439⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 38 1 (by decide)),(R (zp false [9,20,23] [] 0 0 (by decide)) u88 88),bk65.1.2.1.1.2.2⟩,⟨Z959,(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),Z959,Z959⟩,⟨Z1771,(R (zp true [19,38,62] [] 0 0 (by decide)) u63 63),Z1771,Z1771⟩,⟨bk49.1.2.2.2.1,(zp false [18,33] [40] 1 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨Z268,(zp true [7,14] [32] 0 1 (by decide)),(R (R (zp false [15,30,53] [] 0 0 (by decide)) u16 16) u95 95),Z268⟩,⟨Z1101,(R (zp true [11,26,62] [] 0 0 (by decide)) u63 63),Z1101,Z1101⟩,⟨Z1965,(zp true [25,28,41] [] 0 0 (by decide)),Z1965,Z1965⟩,⟨(R Z2810 u56 56),(zp false [33,51] [40] 1 0 (by decide)),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z474,(zp true [21,37] [16] 0 0 (by decide)),(R (zp false [20,23,57] [] 0 0 (by decide)) u88 88),Z474⟩,⟨(R (R Z1226 u32 32) u56 56),(R (zp true [13,25,28] [] 0 0 (by decide)) u78 78),(R (R Z1226 u32 32) u56 56),(R (R Z1226 u32 32) u56 56)⟩,⟨Z2177,(zp false [3,17] [40] 1 0 (by decide)),Z2177,Z2177⟩,⟨(R u64 (R u62 Z3171 62) 64),(R (zp false [3,23,57] [] 0 0 (by decide)) u88 88),(R u64 (R u62 Z3171 62) 64),(R u64 (R u62 Z3171 62) 64)⟩⟩,⟨⟨(R Z693 u16 16),(R (zp true [7,13,28] [] 0 0 (by decide)) u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u92 Z1441 92),(zp true [14,26,37] [] 0 0 (by decide)),(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨bk109.2.1.1.2.1,(zp false [9,20] [40] 1 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨Z3493,(R (R (zp false [5,23,24] [] 0 0 (by decide)) u70 70) u88 88),Z3493,Z3493⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 42 5 (by decide)),(R (zp false [9,30,57] [] 0 0 (by decide)) u95 95),bk65.2.1.1.2.1.2⟩,⟨Z993,(zp true [11,14,25] [] 0 0 (by decide)),Z993,Z993⟩,⟨bk107.1.1.2.2.1.2,(zp true [21,26,37] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨Z2574,(zp false [20,33] [40] 1 0 (by decide)),Z2574,Z2574⟩⟩,⟨⟨Z335,(zp true [11,14] [32] 0 1 (by decide)),(zp false [17,20,53] [] 0 0 (by decide)),Z335⟩,⟨Z1126,(zp true [11,38,41] [] 0 0 (by decide)),Z1126,Z1126⟩,⟨Z2006,(R (R (zp true [25,47,62] [] 0 0 (by decide)) u48 48) u63 63),Z2006,Z2006⟩,⟨(R u120 Z2878 120),(zp false [54,57] [46] 0 1 (by decide)),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R Z510 u78 78),(R (zp true [25,47] [32] 0 1 (by decide)) u48 48),(R (R (zp false [23,29,30] [] 0 0 (by decide)) u88 88) u95 95),(R Z510 u78 78)⟩,⟨Z1302,(R (zp true [13,28,38] [] 0 0 (by decide)) u78 78),Z1302,Z1302⟩,⟨bk43.1.2.2.1.2.1,(zp false [3,39] [40] 1 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨Z3324,(zp false [3,39,53] [] 0 0 (by decide)),Z3324,Z3324⟩⟩,⟨⟨(R Z774 u95 95),(zp true [7,19,25] [] 0 0 (by decide)),(R Z774 u95 95),(R Z774 u95 95)⟩,⟨Z1489,(R (zp true [14,37,47] [] 0 0 (by decide)) u48 48),Z1489,Z1489⟩,⟨(R u62 bk45.2.2.1.2.1 62),(zp false [9,57] [46] 0 1 (by decide)),(R u62 bk45.2.2.1.2.1 62),(R u62 bk45.2.2.1.2.1 62)⟩,⟨Z3545,(R (R (zp false [5,30,39] [] 0 0 (by decide)) u70 70) u95 95),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.1.2,(zb 28 2 (by decide)),(R (zp false [6,23,51] [] 0 0 (by decide)) u88 88),bk1.1.1.2.2.1.2⟩,⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [7,22,47] [] 0 0 (by decide)) u48 48),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R u62 Z1538 62),(R (zp true [19,22,47] [] 0 0 (by decide)) u48 48),(R u62 Z1538 62),(R u62 Z1538 62)⟩,⟨bk49.1.1.1.1.2.1,(R (zp false [15,57] [40] 0 0 (by decide)) u16 16),bk49.1.1.1.1.2.1,bk49.1.1.1.1.2.1⟩⟩,⟨⟨Z179,(zb 53 5 (by decide)),(R (R (zp false [15,20,23] [] 0 0 (by decide)) u16 16) u88 88),Z179⟩,⟨Z1044,(zp true [11,21,26] [] 0 0 (by decide)),Z1044,Z1044⟩,⟨Z1870,(R (zp true [21,41,62] [] 0 0 (by decide)) u63 63),Z1870,Z1870⟩,⟨(R u120 Z2666 120),(zp false [24,39] [40] 1 0 (by decide)),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z365,(R (zp true [13,37] [32] 0 1 (by decide)) u78 78),(zp false [17,53,57] [] 0 0 (by decide)),Z365⟩,⟨Z1159,(R (zp true [13,19,25] [] 0 0 (by decide)) u78 78),Z1159,Z1159⟩,⟨Z2062,(R (zp true [28,41,47] [] 0 0 (by decide)) u48 48),Z2062,Z2062⟩,⟨Z2992,(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),Z2992,Z2992⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (zp true [37,62] [32] 0 1 (by decide)) u63 63),(R (zp false [29,30,33] [] 0 0 (by decide)) u95 95),(R (R Z590 u16 16) u28 28)⟩,⟨(R u92 Z1336 92),(zp true [14,19,26] [] 0 0 (by decide)),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u107 Z2241 107),(R (zp false [5,53] [46] 0 1 (by decide)) u70 70),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3393,(R (R (R (zp false [5,15,30] [] 0 0 (by decide)) u16 16) u70 70) u95 95),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 33 5 (by decide)),(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),(R u65 Z34 65)⟩,⟨Z928,(R (zp true [7,28,62] [] 0 0 (by decide)) u63 63),Z928,Z928⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(R (zp true [19,26,62] [] 0 0 (by decide)) u63 63),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,⟨bk113.1.2.1.1.1,(zp false [17,54] [40] 1 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(m.conC 0 (by decide)),(R (R (zp false [15,24,30] [] 0 0 (by decide)) u16 16) u95 95),bk1.2.2.1.2.2.2⟩,⟨Z1088,(zp true [11,25,35] [] 0 0 (by decide)),Z1088,Z1088⟩,⟨bk109.1.1.2.1.1,(zp true [22,38,41] [] 0 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2734,(zp false [29,54] [46] 0 1 (by decide)),Z2734,Z2734⟩⟩,⟨⟨Z406,(R (zp true [14,47] [32] 0 1 (by decide)) u48 48),(zp false [18,29,53] [] 0 0 (by decide)),Z406⟩,⟨(R (R Z1196 u88 88) u95 95),(R (zp true [13,21,41] [] 0 0 (by decide)) u78 78),(R (R Z1196 u88 88) u95 95),(R (R Z1196 u88 88) u95 95)⟩,⟨Z2093,(R (zp true [37,41,62] [] 0 0 (by decide)) u63 63),Z2093,Z2093⟩,⟨(R u64 (R u60 Z3069 60) 64),(zp false [3,18,29] [] 0 0 (by decide)),(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩,⟨⟨bk45.1.1.1.1.1,(zp true [7,11,35] [] 0 0 (by decide)),(zp false [29,53,57] [] 0 0 (by decide)),bk45.1.1.1.1.1⟩,⟨Z1371,(zp true [14,22,41] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨bk45.1.2.2.1.2.2,(zp false [6,51] [46] 0 1 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨Z3455,(R (zp false [5,17,57] [] 0 0 (by decide)) u70 70),Z3455,Z3455⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 38 5 (by decide)),(R (R (zp false [9,23,30] [] 0 0 (by decide)) u88 88) u95 95),bk65.1.2.1.1.2.1⟩,⟨Z968,(R (zp true [11,13,25] [] 0 0 (by decide)) u78 78),Z968,Z968⟩,⟨Z1777,(zp true [21,22,28] [] 0 0 (by decide)),Z1777,Z1777⟩,⟨bk49.1.2.2.2.2.1,(zp false [18,53] [40] 1 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨Z273,(zp true [7,28] [32] 0 1 (by decide)),(R (zp false [15,39,57] [] 0 0 (by decide)) u16 16),Z273⟩,⟨Z1105,(zp true [11,28,41] [] 0 0 (by decide)),Z1105,Z1105⟩,⟨Z1972,(zp true [25,35,38] [] 0 0 (by decide)),Z1972,Z1972⟩,⟨(R u120 Z2819 120),(zp false [33,57] [40] 1 0 (by decide)),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z480,(R (zp true [21,47] [32] 0 1 (by decide)) u48 48),(zp false [20,29,33] [] 0 0 (by decide)),Z480⟩,⟨Z1261,(R (zp true [13,25,41] [] 0 0 (by decide)) u78 78),Z1261,Z1261⟩,⟨Z2194,(zp false [3,20] [40] 1 0 (by decide)),Z2194,Z2194⟩,⟨Z3248,(R (zp false [3,29,30] [] 0 0 (by decide)) u95 95),Z3248,Z3248⟩⟩,⟨⟨(R Z697 u16 16),(R (zp true [7,13,41] [] 0 0 (by decide)) u78 78),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u92 Z1447 92),(R (zp true [14,26,62] [] 0 0 (by decide)) u63 63),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨bk109.1.2.2.1.1,(zp false [9,29] [40] 1 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3500,(R (R (zp false [5,23,51] [] 0 0 (by decide)) u70 70) u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z141,(zb 44 4 (by decide)),(zp false [9,51,53] [] 0 0 (by decide)),Z141⟩,⟨Z1001,(zp true [11,14,37] [] 0 0 (by decide)),Z1001,Z1001⟩,⟨Z1833,(R (zp true [21,26,62] [] 0 0 (by decide)) u63 63),Z1833,Z1833⟩,⟨bk49.2.1.1.1.2.1,(zp false [20,53] [40] 1 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z343,(zp true [11,37] [32] 0 1 (by decide)),(R (zp false [17,23,51] [] 0 0 (by decide)) u88 88),Z343⟩,⟨(R (R Z1142 u70 70) u88 88),(R (zp true [11,41,62] [] 0 0 (by decide)) u63 63),(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨Z2021,(zp true [26,37,41] [] 0 0 (by decide)),Z2021,Z2021⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R (zp false [3,5,23] [] 0 0 (by decide)) u70 70) u88 88),(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [26,47] [32] 0 1 (by decide)) u48 48),(R (zp false [23,29,53] [] 0 0 (by decide)) u88 88),bk43.1.1.1.1.2.2⟩,⟨Z1307,(R (zp true [13,35,37] [] 0 0 (by decide)) u78 78),Z1307,Z1307⟩,⟨bk43.2.1.1.2.1.2,(zp false [3,53] [40] 1 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z3328,(R (R (zp false [5,6,15] [] 0 0 (by decide)) u16 16) u70 70),Z3328,Z3328⟩⟩,⟨⟨(R u96 Z809 96),(zp true [7,19,41] [] 0 0 (by decide)),(R u96 Z809 96),(R u96 Z809 96)⟩,⟨Z1501,(R (zp true [14,41,47] [] 0 0 (by decide)) u48 48),Z1501,Z1501⟩,⟨(R (R Z2381 u78 78) u126 126),(R (zp false [15,18] [46] 0 1 (by decide)) u16 16),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,⟨Z3551,(zp false [6,9,29] [] 0 0 (by decide)),Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 29 2 (by decide)),(zp false [6,29,39] [] 0 0 (by decide)),bk65.1.1.1.2.2.1⟩,⟨Z904,(zp true [7,25,37] [] 0 0 (by decide)),Z904,Z904⟩,⟨(R u96 Z1547 96),(zp true [19,25,35] [] 0 0 (by decide)),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨bk49.1.1.2.2.2.2,(R (zp false [17,23] [46] 0 1 (by decide)) u88 88),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩⟩,⟨⟨Z185,(zb 54 3 (by decide)),(R (zp false [15,20,39] [] 0 0 (by decide)) u16 16),Z185⟩,⟨Z1063,(zp true [11,21,38] [] 0 0 (by decide)),Z1063,Z1063⟩,⟨Z1877,(zp true [22,25,38] [] 0 0 (by decide)),Z1877,Z1877⟩,⟨Z2681,(zp false [24,57] [40] 1 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨(R Z375 u16 16),(R (R (zp true [13,47] [16] 0 0 (by decide)) u48 48) u78 78),(R (zp false [18,23,24] [] 0 0 (by decide)) u88 88),(R Z375 u16 16)⟩,⟨Z1163,(R (zp true [13,19,37] [] 0 0 (by decide)) u78 78),Z1163,Z1163⟩,⟨Z2080,(R (zp true [35,37,47] [] 0 0 (by decide)) u48 48),Z2080,Z2080⟩,⟨(R Z2996 u124 124),(R (zp false [3,15,33] [] 0 0 (by decide)) u16 16),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u92 Z597 92),(R (zp true [41,47] [16] 1 0 (by decide)) u48 48),(R (zp false [29,30,54] [] 0 0 (by decide)) u95 95),(R u92 Z597 92)⟩,⟨(R u92 Z1344 92),(R (zp true [14,19,62] [] 0 0 (by decide)) u63 63),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨bk43.2.1.2.1.1,(zp false [6,17] [46] 0 1 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3415,(R (R (zp false [5,15,53] [] 0 0 (by decide)) u16 16) u70 70),Z3415,Z3415⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 35 2 (by decide)),(R (zp false [9,17,23] [] 0 0 (by decide)) u88 88),bk1.1.2.1.2.1.1⟩,⟨Z932,(zp true [7,37,41] [] 0 0 (by decide)),Z932,Z932⟩,⟨Z1731,(zp true [19,35,41] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨bk113.1.2.1.1.2.1,(zp false [18,20] [46] 0 1 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(m.conC 7 (by decide)),(R (zp false [15,29,33] [] 0 0 (by decide)) u16 16),bk65.2.2.1.1.1⟩,⟨Z1093,(R (zp true [11,25,47] [] 0 0 (by decide)) u48 48),Z1093,Z1093⟩,⟨Z1943,(R (R (zp true [22,47,62] [] 0 0 (by decide)) u48 48) u63 63),Z1943,Z1943⟩,⟨(R u120 Z2763 120),(R (zp false [30,51] [46] 0 1 (by decide)) u95 95),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [19,26] [16] 1 0 (by decide)),(R (zp false [18,30,53] [] 0 0 (by decide)) u95 95),bk65.2.2.2.2.1.2⟩,⟨Z1202,(R (zp true [13,22,26] [] 0 0 (by decide)) u78 78),Z1202,Z1202⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (R (zp true [38,47,62] [] 0 0 (by decide)) u48 48) u63 63),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨bk109.2.2.2.2.2.2,(R (zp false [3,20,23] [] 0 0 (by decide)) u88 88),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [7,11,47] [] 0 0 (by decide)) u48 48),(zp false [33,39,57] [] 0 0 (by decide)),bk109.1.1.1.1.2⟩,⟨(R Z1385 u28 28),(zp true [14,25,28] [] 0 0 (by decide)),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨bk45.1.2.1.2.1,(zp false [6,57] [40] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z3462,(R (zp false [5,18,51] [] 0 0 (by decide)) u70 70),Z3462,Z3462⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 41 2 (by decide)),(zp false [9,24,57] [] 0 0 (by decide)),bk1.2.1.1.2.1.2⟩,⟨Z983,(R (zp true [11,13,37] [] 0 0 (by decide)) u78 78),Z983,Z983⟩,⟨Z1781,(zp true [21,22,41] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨bk113.1.2.1.2.2.2,(zp false [18,57] [46] 0 1 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨Z310,(zp true [7,41] [16] 1 0 (by decide)),(zp false [17,18,29] [] 0 0 (by decide)),Z310⟩,⟨Z1109,(zp true [11,35,38] [] 0 0 (by decide)),Z1109,Z1109⟩,⟨Z1986,(zp true [25,37,41] [] 0 0 (by decide)),Z1986,Z1986⟩,⟨(R u120 Z2823 120),(zp false [39,57] [40] 0 0 (by decide)),(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨Z495,(zp true [25,35] [32] 0 1 (by decide)),(zp false [20,29,54] [] 0 0 (by decide)),Z495⟩,⟨Z1278,(R (zp true [13,26,35] [] 0 0 (by decide)) u78 78),Z1278,Z1278⟩,⟨Z2201,(zp false [3,24] [40] 1 0 (by decide)),Z2201,Z2201⟩,⟨(R (R Z3262 u95 95) u128 128),(zp false [3,29,53] [] 0 0 (by decide)),(R (R Z3262 u95 95) u128 128),(R (R Z3262 u95 95) u128 128)⟩⟩,⟨⟨(R Z748 u16 16),(zp true [7,14,21] [] 0 0 (by decide)),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R u92 Z1463 92) u124 124),(zp true [14,28,41] [] 0 0 (by decide)),(R (R u92 Z1463 92) u124 124),(R (R u92 Z1463 92) u124 124)⟩,⟨bk109.2.1.2.1.1,(zp false [9,33] [40] 1 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3517,(R (zp false [5,24,53] [] 0 0 (by decide)) u70 70),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z159,(zb 48 1 (by decide)),(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),Z159⟩,⟨(R u92 Z1017 92),(R (zp true [11,14,62] [] 0 0 (by decide)) u63 63),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1843,(R (zp true [21,28,62] [] 0 0 (by decide)) u63 63),Z1843,Z1843⟩,⟨bk113.2.1.2.1.1,(R (zp false [23,29] [40] 1 0 (by decide)) u88 88),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z348,(R (zp true [11,47] [32] 0 1 (by decide)) u48 48),(zp false [17,24,29] [] 0 0 (by decide)),Z348⟩,⟨(R (R Z1147 u70 70) u88 88),(R (zp true [13,14,22] [] 0 0 (by decide)) u78 78),(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨Z2029,(R (zp true [26,38,47] [] 0 0 (by decide)) u48 48),Z2029,Z2029⟩,⟨bk49.2.2.2.1.1,(R (zp false [3,5,39] [] 0 0 (by decide)) u70 70),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [28,41] [32] 0 1 (by decide)),(R (R (zp false [23,30,57] [] 0 0 (by decide)) u88 88) u95 95),bk107.1.1.1.1.2.1⟩,⟨Z1315,(R (zp true [13,37,38] [] 0 0 (by decide)) u78 78),Z1315,Z1315⟩,⟨bk107.1.2.2.2.1.2,(zp false [3,57] [46] 0 1 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z3351,(R (R (zp false [5,9,15] [] 0 0 (by decide)) u16 16) u70 70),Z3351,Z3351⟩⟩,⟨⟨(R u96 Z820 96),(zp true [7,21,25] [] 0 0 (by decide)),(R u96 Z820 96),(R u96 Z820 96)⟩,⟨(R Z1515 u95 95),(zp true [19,21,25] [] 0 0 (by decide)),(R Z1515 u95 95),(R Z1515 u95 95)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [15,24] [46] 0 1 (by decide)) u16 16),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3559,(R (R (zp false [6,15,30] [] 0 0 (by decide)) u16 16) u95 95),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 30 3 (by decide)),(zp false [6,29,57] [] 0 0 (by decide)),bk65.1.1.2.1.2.2⟩,⟨Z908,(R (zp true [7,25,62] [] 0 0 (by decide)) u63 63),Z908,Z908⟩,⟨Z1583,(R (zp true [19,25,47] [] 0 0 (by decide)) u48 48),Z1583,Z1583⟩,⟨bk113.1.1.1.2.1,(zp false [17,29] [46] 0 1 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨Z189,(m.conC 2 (by decide)),(R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u88 88),Z189⟩,⟨Z1068,(zp true [11,22,25] [] 0 0 (by decide)),Z1068,Z1068⟩,⟨Z1883,(zp true [22,26,28] [] 0 0 (by decide)),Z1883,Z1883⟩,⟨bk113.2.2.1.2.1,(zp false [29,33] [40] 1 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z386,(zp true [14,19] [32] 0 1 (by decide)),(R (zp false [18,23,57] [] 0 0 (by decide)) u88 88),Z386⟩,⟨Z1167,(R (R (zp true [13,19,62] [] 0 0 (by decide)) u63 63) u78 78),Z1167,Z1167⟩,⟨(R u120 Z2085 120),(R (zp true [35,38,62] [] 0 0 (by decide)) u63 63),(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R u60 bk43.2.2.2.1.2.1 60),(zp false [3,17,18] [] 0 0 (by decide)),(R u60 bk43.2.2.2.1.2.1 60),(R u60 bk43.2.2.2.1.2.1 60)⟩⟩,⟨⟨(R u92 Z605 92),(R (R (zp true [47,62] [32] 0 1 (by decide)) u48 48) u63 63),(zp false [29,33,53] [] 0 0 (by decide)),(R u92 Z605 92)⟩,⟨(R u92 Z1348 92),(zp true [14,21,35] [] 0 0 (by decide)),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨bk107.2.1.2.1.2.2,(R (zp false [6,23] [46] 0 1 (by decide)) u88 88),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨Z3433,(R (R (zp false [5,17,23] [] 0 0 (by decide)) u70 70) u88 88),Z3433,Z3433⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 37 1 (by decide)),(zp false [9,17,53] [] 0 0 (by decide)),bk1.1.2.2.1.2.2⟩,⟨Z941,(R (zp true [7,38,62] [] 0 0 (by decide)) u63 63),Z941,Z941⟩,⟨Z1755,(R (zp true [19,37,47] [] 0 0 (by decide)) u48 48),Z1755,Z1755⟩,⟨bk49.1.2.1.2.2.2,(zp false [18,29] [40] 1 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨Z261,(m.conC 6 (by decide)),(R (zp false [15,29,57] [] 0 0 (by decide)) u16 16),Z261⟩,⟨Z1097,(zp true [11,26,37] [] 0 0 (by decide)),Z1097,Z1097⟩,⟨Z1956,(zp true [25,26,41] [] 0 0 (by decide)),Z1956,Z1956⟩,⟨(R u120 Z2776 120),(R (zp false [30,54] [46] 0 1 (by decide)) u95 95),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z459,(zp true [19,38] [32] 0 1 (by decide)),(R (zp false [20,23,29] [] 0 0 (by decide)) u88 88),Z459⟩,⟨(R Z1222 u32 32),(R (zp true [13,22,41] [] 0 0 (by decide)) u78 78),(R Z1222 u32 32),(R Z1222 u32 32)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [3,6] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨bk109.2.2.1.2.1,(R (zp false [3,23,29] [] 0 0 (by decide)) u88 88),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨(R Z665 u78 78),(R (zp true [7,13,21] [] 0 0 (by decide)) u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u92 Z1394 92),(zp true [14,25,41] [] 0 0 (by decide)),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨bk109.1.2.2.2.2.1,(zp false [9,17] [40] 1 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z3467,(R (R (zp false [5,20,30] [] 0 0 (by decide)) u70 70) u95 95),Z3467,Z3467⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 42 0 (by decide)),(zp false [9,29,53] [] 0 0 (by decide)),bk65.2.1.1.2.2.2⟩,⟨Z988,(R (R (zp true [11,13,62] [] 0 0 (by decide)) u63 63) u78 78),Z988,Z988⟩,⟨bk43.1.1.2.2.1.2,(zp true [21,25,37] [] 0 0 (by decide)),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,⟨bk113.1.2.2.1.2.2,(zp false [20,29] [40] 1 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨Z329,(R (zp true [7,62] [32] 0 1 (by decide)) u63 63),(R (zp false [17,20,23] [] 0 0 (by decide)) u88 88),Z329⟩,⟨Z1113,(zp true [11,37,38] [] 0 0 (by decide)),Z1113,Z1113⟩,⟨(R Z1993 u70 70),(R (zp true [25,38,47] [] 0 0 (by decide)) u48 48),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2839,(zp false [51,57] [46] 0 1 (by decide)),Z2839,Z2839⟩⟩,⟨⟨(R Z506 u78 78),(zp true [25,41] [32] 0 1 (by decide)),(R (zp false [23,24,29] [] 0 0 (by decide)) u88 88),(R Z506 u78 78)⟩,⟨Z1287,(R (R (zp true [13,26,47] [] 0 0 (by decide)) u48 48) u78 78),Z1287,Z1287⟩,⟨Z2205,(R (zp false [3,30] [40] 0 0 (by decide)) u95 95),Z2205,Z2205⟩,⟨Z3319,(R (zp false [3,30,54] [] 0 0 (by decide)) u95 95),Z3319,Z3319⟩⟩,⟨⟨Z752,(zp true [7,14,37] [] 0 0 (by decide)),Z752,Z752⟩,⟨Z1471,(R (zp true [14,35,47] [] 0 0 (by decide)) u48 48),Z1471,Z1471⟩,⟨(R u62 bk45.2.1.2.2.2.1 62),(zp false [9,53] [46] 0 1 (by decide)),(R u62 bk45.2.1.2.2.2.1 62),(R u62 bk45.2.1.2.2.2.1 62)⟩,⟨Z3524,(R (zp false [5,29,51] [] 0 0 (by decide)) u70 70),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z164,(zb 51 1 (by decide)),(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),Z164⟩,⟨(R u92 Z1024 92),(zp true [11,19,26] [] 0 0 (by decide)),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1850,(R (zp true [21,35,62] [] 0 0 (by decide)) u63 63),Z1850,Z1850⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [23,51] [46] 0 1 (by decide)) u88 88),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z352,(R (zp true [13,19] [32] 0 1 (by decide)) u78 78),(R (zp false [17,29,30] [] 0 0 (by decide)) u95 95),Z352⟩,⟨Z1151,(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),Z1151,Z1151⟩,⟨Z2044,(R (R (zp true [26,47,62] [] 0 0 (by decide)) u48 48) u63 63),Z2044,Z2044⟩,⟨bk113.2.2.2.2.1.2,(zp false [3,6,29] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [35,37] [32] 0 1 (by decide)),(zp false [24,29,33] [] 0 0 (by decide)),bk107.1.1.1.2.2.1⟩,⟨Z1325,(R (zp true [13,38,41] [] 0 0 (by decide)) u78 78),Z1325,Z1325⟩,⟨bk107.1.2.2.1.2.2,(R (zp false [5,17] [46] 0 1 (by decide)) u70 70),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z3372,(R (zp false [5,9,29] [] 0 0 (by decide)) u70 70),Z3372,Z3372⟩⟩,⟨⟨(R Z825 u78 78),(zp true [7,21,37] [] 0 0 (by decide)),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1519,(zp true [19,21,37] [] 0 0 (by decide)),Z1519,Z1519⟩,⟨(R Z2482 u128 128),(R (R (zp false [15,30] [40] 0 0 (by decide)) u16 16) u95 95),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3569,(zp false [6,17,29] [] 0 0 (by decide)),Z3569,Z3569⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 26 4 (by decide)),(zp false [6,20,29] [] 0 0 (by decide)),bk1.1.1.2.1.2.1⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [7,22,25] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R u62 Z1529 62),(zp true [19,22,25] [] 0 0 (by decide)),(R u62 Z1529 62),(R u62 Z1529 62)⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [15,51] [40] 1 0 (by decide)) u16 16),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩⟩,⟨⟨Z176,(zb 53 1 (by decide)),(R (R (zp false [15,18,30] [] 0 0 (by decide)) u16 16) u95 95),Z176⟩,⟨(R u92 Z1035 92),(R (zp true [11,19,47] [] 0 0 (by decide)) u48 48),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1862,(R (zp true [21,38,47] [] 0 0 (by decide)) u48 48),Z1862,Z1862⟩,⟨(R Z2651 u56 56),(R (zp false [24,30] [40] 1 0 (by decide)) u95 95),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z359,(R (zp true [13,28] [16] 1 0 (by decide)) u78 78),(zp false [17,29,54] [] 0 0 (by decide)),Z359⟩,⟨Z1156,(R (R (zp true [13,14,62] [] 0 0 (by decide)) u63 63) u78 78),Z1156,Z1156⟩,⟨Z2050,(zp true [28,38,41] [] 0 0 (by decide)),Z2050,Z2050⟩,⟨(R u62 (R u60 Z2959 60) 62),(zp false [3,9,39] [] 0 0 (by decide)),(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩,⟨⟨(R Z587 u16 16),(zp true [37,41] [32] 0 1 (by decide)),(R (zp false [24,30,53] [] 0 0 (by decide)) u95 95),(R Z587 u16 16)⟩,⟨(R Z1333 u28 28),(R (R (R (zp true [13,47,62] [] 0 0 (by decide)) u48 48) u63 63) u78 78),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [5,29] [46] 0 1 (by decide)) u70 70),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z3380,(R (R (R (zp false [5,15,23] [] 0 0 (by decide)) u16 16) u70 70) u88 88),Z3380,Z3380⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 33 2 (by decide)),(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),bk65.1.1.2.2.1.2⟩,⟨Z925,(zp true [7,28,37] [] 0 0 (by decide)),Z925,Z925⟩,⟨(R u96 (R u92 Z1663 92) 96),(zp true [19,26,38] [] 0 0 (by decide)),(R u96 (R u92 Z1663 92) 96),(R u96 (R u92 Z1663 92) 96)⟩,⟨bk113.1.1.2.1.2.2,(zp false [17,51] [40] 1 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨Z194,(zb 59 3 (by decide)),(R (R (zp false [15,23,53] [] 0 0 (by decide)) u16 16) u88 88),Z194⟩,⟨Z1077,(R (zp true [11,22,62] [] 0 0 (by decide)) u63 63),Z1077,Z1077⟩,⟨Z1890,(R (zp true [22,35,47] [] 0 0 (by decide)) u48 48),Z1890,Z1890⟩,⟨bk113.2.2.1.2.2.1,(zp false [29,53] [40] 1 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),(zp true [14,38] [32] 0 1 (by decide)),(zp false [18,29,33] [] 0 0 (by decide)),(R (R Z403 u70 70) u88 88)⟩,⟨Z1190,(R (zp true [13,21,35] [] 0 0 (by decide)) u78 78),Z1190,Z1190⟩,⟨Z2090,(R (zp true [37,38,47] [] 0 0 (by decide)) u48 48),Z2090,Z2090⟩,⟨bk107.2.2.1.2.2.1,(zp false [3,17,51] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨(R u92 Z611 92),(zp true [7,11,25] [] 0 0 (by decide)),(zp false [29,51,53] [] 0 0 (by decide)),(R u92 Z611 92)⟩,⟨Z1353,(R (zp true [14,21,62] [] 0 0 (by decide)) u63 63),Z1353,Z1353⟩,⟨bk107.2.1.1.2.2.1,(R (zp false [6,30] [40] 1 0 (by decide)) u95 95),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3451,(R (zp false [5,17,51] [] 0 0 (by decide)) u70 70),Z3451,Z3451⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 38 2 (by decide)),(zp false [9,20,29] [] 0 0 (by decide)),bk65.1.2.1.2.1.1⟩,⟨Z960,(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),Z960,Z960⟩,⟨Z1772,(R (zp true [19,41,47] [] 0 0 (by decide)) u48 48),Z1772,Z1772⟩,⟨bk49.1.2.2.1.2.2,(zp false [18,39] [40] 1 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨Z269,(zp true [7,19] [32] 0 1 (by decide)),(R (R (zp false [15,30,54] [] 0 0 (by decide)) u16 16) u95 95),Z269⟩,⟨Z1102,(zp true [11,28,35] [] 0 0 (by decide)),Z1102,Z1102⟩,⟨Z1967,(R (zp true [25,28,47] [] 0 0 (by decide)) u48 48),Z1967,Z1967⟩,⟨(R u120 Z2815 120),(zp false [33,53] [40] 1 0 (by decide)),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z475,(zp true [21,37] [16] 1 0 (by decide)),(R (zp false [20,24,30] [] 0 0 (by decide)) u95 95),Z475⟩,⟨(R (R Z1227 u32 32) u56 56),(R (zp true [13,25,35] [] 0 0 (by decide)) u78 78),(R (R Z1227 u32 32) u56 56),(R (R Z1227 u32 32) u56 56)⟩,⟨Z2178,(zp false [3,17] [46] 0 1 (by decide)),Z2178,Z2178⟩,⟨(R u64 (R u62 Z3173 62) 64),(zp false [3,24,29] [] 0 0 (by decide)),(R u64 (R u62 Z3173 62) 64),(R u64 (R u62 Z3173 62) 64)⟩⟩,⟨⟨(R Z694 u16 16),(R (zp true [7,13,35] [] 0 0 (by decide)) u78 78),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u92 Z1442 92),(zp true [14,26,38] [] 0 0 (by decide)),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨bk109.2.1.1.2.2.2,(R (zp false [9,23] [40] 1 0 (by decide)) u88 88),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3495,(R (R (zp false [5,23,29] [] 0 0 (by decide)) u70 70) u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 44 0 (by decide)),(zp false [9,33,53] [] 0 0 (by decide)),bk65.2.1.1.2.2.1⟩,⟨Z995,(zp true [11,14,26] [] 0 0 (by decide)),Z995,Z995⟩,⟨bk107.1.1.2.2.1.1,(zp true [21,26,38] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk49.2.1.2.1.2.1,(zp false [20,39] [40] 1 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨Z336,(zp true [11,25] [16] 1 0 (by decide)),(R (zp false [17,23,24] [] 0 0 (by decide)) u88 88),Z336⟩,⟨Z1128,(R (zp true [11,38,47] [] 0 0 (by decide)) u48 48),Z1128,Z1128⟩,⟨Z2017,(R (zp true [26,28,47] [] 0 0 (by decide)) u48 48),Z2017,Z2017⟩,⟨(R (R u120 Z2887 120) u128 128),(R (zp false [3,5,6] [] 0 0 (by decide)) u70 70),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨(R Z511 u78 78),(zp true [26,37] [32] 0 1 (by decide)),(R (zp false [23,29,33] [] 0 0 (by decide)) u88 88),(R Z511 u78 78)⟩,⟨Z1304,(R (zp true [13,28,41] [] 0 0 (by decide)) u78 78),Z1304,Z1304⟩,⟨bk43.1.2.2.1.1,(zp false [3,39] [46] 0 1 (by decide)),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,⟨Z3325,(zp false [3,39,54] [] 0 0 (by decide)),Z3325,Z3325⟩⟩,⟨⟨(R Z775 u95 95),(zp true [7,19,26] [] 0 0 (by decide)),(R Z775 u95 95),(R Z775 u95 95)⟩,⟨Z1490,(R (zp true [14,37,62] [] 0 0 (by decide)) u63 63),Z1490,Z1490⟩,⟨bk109.2.2.1.1.1,(R (zp false [15,17] [40] 1 0 (by decide)) u16 16),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨Z3546,(R (R (zp false [5,30,54] [] 0 0 (by decide)) u70 70) u95 95),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 28 4 (by decide)),(zp false [6,24,29] [] 0 0 (by decide)),(R u1 Z18 1)⟩,⟨Z883,(zp true [7,25,26] [] 0 0 (by decide)),Z883,Z883⟩,⟨(R u62 Z1539 62),(R (zp true [19,22,62] [] 0 0 (by decide)) u63 63),(R u62 Z1539 62),(R u62 Z1539 62)⟩,⟨bk49.1.1.2.1.2.1,(zp false [17,18] [40] 1 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨Z180,(zb 54 0 (by decide)),(R (zp false [15,20,29] [] 0 0 (by decide)) u16 16),Z180⟩,⟨Z1050,(zp true [11,21,28] [] 0 0 (by decide)),Z1050,Z1050⟩,⟨Z1873,(R (R (zp true [21,47,62] [] 0 0 (by decide)) u48 48) u63 63),Z1873,Z1873⟩,⟨(R u120 Z2667 120),(zp false [24,51] [40] 1 0 (by decide)),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z366,(R (zp true [13,38] [32] 0 1 (by decide)) u78 78),(R (zp false [18,20,23] [] 0 0 (by decide)) u88 88),Z366⟩,⟨Z1160,(R (zp true [13,19,26] [] 0 0 (by decide)) u78 78),Z1160,Z1160⟩,⟨(R Z2072 u56 56),(R (zp true [28,41,62] [] 0 0 (by decide)) u63 63),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R (R Z2993 u124 124) u126 126),(R (R (zp false [3,15,23] [] 0 0 (by decide)) u16 16) u88 88),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(zp true [38,41] [32] 0 1 (by decide)),(R (zp false [29,30,39] [] 0 0 (by decide)) u95 95),(R (R Z591 u16 16) u28 28)⟩,⟨(R u92 Z1337 92),(zp true [14,19,28] [] 0 0 (by decide)),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨Z2242,(R (zp false [5,57] [46] 0 1 (by decide)) u70 70),Z2242,Z2242⟩,⟨Z3394,(R (R (zp false [5,15,33] [] 0 0 (by decide)) u16 16) u70 70),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z35,(zb 34 0 (by decide)),(R (zp false [9,15,29] [] 0 0 (by decide)) u16 16),Z35⟩,⟨Z929,(zp true [7,35,37] [] 0 0 (by decide)),Z929,Z929⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [19,28,41] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.1.2.2.2.2,(zp false [17,57] [40] 1 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(m.conC 1 (by decide)),(R (zp false [15,24,39] [] 0 0 (by decide)) u16 16),bk65.2.2.1.2.2.2⟩,⟨Z1089,(zp true [11,25,37] [] 0 0 (by decide)),Z1089,Z1089⟩,⟨bk109.1.1.2.2.2.2,(R (zp true [22,38,47] [] 0 0 (by decide)) u48 48),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2744,(zp false [29,57] [40] 1 0 (by decide)),Z2744,Z2744⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [19,21] [16] 1 0 (by decide)),(zp false [18,29,54] [] 0 0 (by decide)),bk1.2.2.2.2.1.2⟩,⟨(R Z1197 u88 88),(R (R (zp true [13,21,47] [] 0 0 (by decide)) u48 48) u78 78),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u120 Z2094 120),(R (R (zp true [37,47,62] [] 0 0 (by decide)) u48 48) u63 63),(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨(R u60 (R Z3076 u28 28) 60),(R (zp false [3,18,30] [] 0 0 (by decide)) u95 95),(R u60 (R Z3076 u28 28) 60),(R u60 (R Z3076 u28 28) 60)⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(zp true [7,11,37] [] 0 0 (by decide)),(R (zp false [30,39,57] [] 0 0 (by decide)) u95 95),bk45.1.1.1.1.2.1⟩,⟨(R Z1381 u28 28),(R (zp true [14,22,47] [] 0 0 (by decide)) u48 48),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨bk45.2.1.1.1.2.1,(zp false [6,53] [40] 1 0 (by decide)),bk45.2.1.1.1.2.1,bk45.2.1.1.1.2.1⟩,⟨Z3456,(R (R (zp false [5,18,23] [] 0 0 (by decide)) u70 70) u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z88,(zb 39 1 (by decide)),(R (zp false [9,23,53] [] 0 0 (by decide)) u88 88),Z88⟩,⟨Z969,(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),Z969,Z969⟩,⟨Z1778,(zp true [21,22,35] [] 0 0 (by decide)),Z1778,Z1778⟩,⟨bk49.1.2.1.1.2.2,(zp false [18,53] [46] 0 1 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z300,(zp true [7,35] [32] 0 1 (by decide)),(R (zp false [15,51,57] [] 0 0 (by decide)) u16 16),Z300⟩,⟨Z1106,(R (zp true [11,28,47] [] 0 0 (by decide)) u48 48),Z1106,Z1106⟩,⟨Z1975,(zp true [25,35,41] [] 0 0 (by decide)),Z1975,Z1975⟩,⟨(R u120 Z2820 120),(zp false [33,57] [46] 0 0 (by decide)),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z484,(R (zp true [22,47] [16] 1 0 (by decide)) u48 48),(zp false [20,29,39] [] 0 0 (by decide)),Z484⟩,⟨Z1267,(R (R (zp true [13,25,47] [] 0 0 (by decide)) u48 48) u78 78),Z1267,Z1267⟩,⟨Z2195,(zp false [3,20] [46] 0 1 (by decide)),Z2195,Z2195⟩,⟨(R Z3258 u128 128),(zp false [3,29,33] [] 0 0 (by decide)),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z724,(R (R (zp true [7,13,47] [] 0 0 (by decide)) u48 48) u78 78),Z724,Z724⟩,⟨(R u96 (R u92 Z1450 92) 96),(zp true [14,28,35] [] 0 0 (by decide)),(R u96 (R u92 Z1450 92) 96),(R u96 (R u92 Z1450 92) 96)⟩,⟨bk109.1.2.1.2.2.1,(zp false [9,29] [46] 0 1 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3501,(R (R (zp false [5,23,53] [] 0 0 (by decide)) u70 70) u88 88),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z146,(m.conC 4 (by decide)),(zp false [9,51,57] [] 0 0 (by decide)),Z146⟩,⟨Z1002,(zp true [11,14,38] [] 0 0 (by decide)),Z1002,Z1002⟩,⟨Z1837,(zp true [21,28,38] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨bk113.2.1.2.1.2.2,(zp false [20,54] [40] 1 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z344,(zp true [11,38] [32] 0 1 (by decide)),(R (zp false [17,23,53] [] 0 0 (by decide)) u88 88),Z344⟩,⟨(R Z1143 u88 88),(R (R (zp true [11,47,62] [] 0 0 (by decide)) u48 48) u63 63),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2022,(R (zp true [26,37,47] [] 0 0 (by decide)) u48 48),Z2022,Z2022⟩,⟨(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (zp false [3,5,29] [] 0 0 (by decide)) u70 70),(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [28,35] [32] 0 1 (by decide)),(R (zp false [23,29,54] [] 0 0 (by decide)) u88 88),bk43.1.1.1.2.2.1⟩,⟨Z1312,(R (zp true [13,35,41] [] 0 0 (by decide)) u78 78),Z1312,Z1312⟩,⟨(R u43 Z2225 43),(zp false [3,53] [46] 0 1 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3335,(R (zp false [5,6,29] [] 0 0 (by decide)) u70 70),Z3335,Z3335⟩⟩,⟨⟨(R u96 Z811 96),(R (zp true [7,19,47] [] 0 0 (by decide)) u48 48),(R u96 Z811 96),(R u96 Z811 96)⟩,⟨Z1510,(R (zp true [14,41,62] [] 0 0 (by decide)) u63 63),Z1510,Z1510⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3553,(R (zp false [6,9,30] [] 0 0 (by decide)) u95 95),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 29 3 (by decide)),(zp false [6,29,51] [] 0 0 (by decide)),bk65.1.1.1.1.1⟩,⟨Z905,(zp true [7,25,38] [] 0 0 (by decide)),Z905,Z905⟩,⟨Z1550,(zp true [19,25,37] [] 0 0 (by decide)),Z1550,Z1550⟩,⟨bk49.1.1.2.2.2.1,(zp false [17,24] [40] 1 0 (by decide)),bk49.1.1.2.2.2.1,bk49.1.1.2.2.2.1⟩⟩,⟨⟨Z186,(m.conC 3 (by decide)),(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),Z186⟩,⟨Z1064,(zp true [11,21,41] [] 0 0 (by decide)),Z1064,Z1064⟩,⟨Z1879,(zp true [22,25,41] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [29,30] [40] 0 0 (by decide)) u95 95),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨(R Z378 u16 16),(R (R (zp true [13,47] [16] 1 0 (by decide)) u48 48) u78 78),(R (zp false [18,23,29] [] 0 0 (by decide)) u88 88),(R Z378 u16 16)⟩,⟨Z1164,(R (zp true [13,19,38] [] 0 0 (by decide)) u78 78),Z1164,Z1164⟩,⟨(R u120 Z2081 120),(R (zp true [35,37,62] [] 0 0 (by decide)) u63 63),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R Z2997 u126 126),(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u92 Z599 92),(R (zp true [41,47] [32] 0 1 (by decide)) u48 48),(R (zp false [29,30,57] [] 0 0 (by decide)) u95 95),(R u92 Z599 92)⟩,⟨(R u92 Z1345 92),(zp true [14,21,22] [] 0 0 (by decide)),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R u60 bk43.2.1.1.2.2.2 60),(zp false [6,18] [40] 1 0 (by decide)),(R u60 bk43.2.1.1.2.2.2 60),(R u60 bk43.2.1.1.2.2.2 60)⟩,⟨Z3417,(R (R (zp false [5,15,57] [] 0 0 (by decide)) u16 16) u70 70),Z3417,Z3417⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 35 3 (by decide)),(zp false [9,17,24] [] 0 0 (by decide)),bk1.1.2.2.1.2.1⟩,⟨Z933,(R (zp true [7,37,47] [] 0 0 (by decide)) u48 48),Z933,Z933⟩,⟨Z1742,(R (zp true [19,35,47] [] 0 0 (by decide)) u48 48),Z1742,Z1742⟩,⟨bk113.1.1.1.1.1,(R (zp false [18,23] [46] 0 1 (by decide)) u88 88),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩⟩,⟨⟨(R Z244 u70 70),(zb 61 2 (by decide)),(R (zp false [15,29,39] [] 0 0 (by decide)) u16 16),(R Z244 u70 70)⟩,⟨Z1094,(R (zp true [11,25,62] [] 0 0 (by decide)) u63 63),Z1094,Z1094⟩,⟨Z1947,(zp true [25,26,35] [] 0 0 (by decide)),Z1947,Z1947⟩,⟨(R u120 Z2764 120),(R (zp false [30,53] [40] 1 0 (by decide)) u95 95),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zp true [19,26] [32] 0 1 (by decide)),(R (zp false [18,30,57] [] 0 0 (by decide)) u95 95),bk65.2.2.2.1.2.1⟩,⟨Z1204,(R (zp true [13,22,28] [] 0 0 (by decide)) u78 78),Z1204,Z1204⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (R (zp true [41,47,62] [] 0 0 (by decide)) u48 48) u63 63),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨bk109.2.2.2.2.2.1,(zp false [3,20,29] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (zp true [7,11,62] [] 0 0 (by decide)) u63 63),(zp false [33,53,57] [] 0 0 (by decide)),bk109.1.1.1.1.1⟩,⟨(R u92 Z1388 92),(zp true [14,25,35] [] 0 0 (by decide)),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨bk45.2.1.1.2.2.2,(zp false [6,57] [40] 1 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z3463,(R (R (zp false [5,20,23] [] 0 0 (by decide)) u70 70) u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.1,(zb 41 3 (by decide)),(R (zp false [9,29,30] [] 0 0 (by decide)) u95 95),bk1.2.1.1.2.2.1⟩,⟨Z984,(R (zp true [11,13,38] [] 0 0 (by decide)) u78 78),Z984,Z984⟩,⟨Z1782,(R (zp true [21,22,47] [] 0 0 (by decide)) u48 48),Z1782,Z1782⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [20,23] [40] 1 0 (by decide)) u88 88),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨Z320,(zp true [7,41] [32] 0 1 (by decide)),(R (zp false [17,18,30] [] 0 0 (by decide)) u95 95),Z320⟩,⟨Z1110,(zp true [11,35,41] [] 0 0 (by decide)),Z1110,Z1110⟩,⟨Z1990,(R (zp true [25,37,47] [] 0 0 (by decide)) u48 48),Z1990,Z1990⟩,⟨Z2828,(zp false [51,53] [40] 1 0 (by decide)),Z2828,Z2828⟩⟩,⟨⟨Z500,(zp true [25,37] [32] 0 1 (by decide)),(zp false [20,29,57] [] 0 0 (by decide)),Z500⟩,⟨Z1279,(R (zp true [13,26,37] [] 0 0 (by decide)) u78 78),Z1279,Z1279⟩,⟨Z2202,(zp false [3,24] [46] 0 1 (by decide)),Z2202,Z2202⟩,⟨(R Z3263 u95 95),(zp false [3,29,54] [] 0 0 (by decide)),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨(R Z749 u16 16),(zp true [7,14,25] [] 0 0 (by decide)),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1466,(R (zp true [14,28,47] [] 0 0 (by decide)) u48 48),Z1466,Z1466⟩,⟨(R u109 Z2328 109),(zp false [9,51] [40] 1 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3519,(R (R (zp false [5,29,30] [] 0 0 (by decide)) u70 70) u95 95),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z160,(zb 48 2 (by decide)),(R (zp false [15,17,29] [] 0 0 (by decide)) u16 16),Z160⟩,⟨Z1018,(zp true [11,19,21] [] 0 0 (by decide)),Z1018,Z1018⟩,⟨Z1844,(zp true [21,35,37] [] 0 0 (by decide)),Z1844,Z1844⟩,⟨bk113.2.1.1.2.2.1,(R (zp false [23,29] [46] 0 1 (by decide)) u88 88),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨Z349,(R (zp true [11,62] [32] 0 1 (by decide)) u63 63),(R (zp false [17,24,30] [] 0 0 (by decide)) u95 95),Z349⟩,⟨Z1148,(R (zp true [13,14,25] [] 0 0 (by decide)) u78 78),Z1148,Z1148⟩,⟨Z2032,(R (zp true [26,38,62] [] 0 0 (by decide)) u63 63),Z2032,Z2032⟩,⟨bk113.2.2.2.1.2.2,(R (zp false [3,5,51] [] 0 0 (by decide)) u70 70),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [28,47] [16] 1 0 (by decide)) u48 48),(R (zp false [23,33,53] [] 0 0 (by decide)) u88 88),bk107.1.1.2.1.1⟩,⟨Z1316,(R (zp true [13,37,41] [] 0 0 (by decide)) u78 78),Z1316,Z1316⟩,⟨bk107.2.1.1.1.1,(R (R (zp false [5,15] [40] 0 0 (by decide)) u16 16) u70 70),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z3353,(R (zp false [5,9,17] [] 0 0 (by decide)) u70 70),Z3353,Z3353⟩⟩,⟨⟨Z821,(zp true [7,21,26] [] 0 0 (by decide)),Z821,Z821⟩,⟨(R Z1516 u95 95),(zp true [19,21,26] [] 0 0 (by decide)),(R Z1516 u95 95),(R Z1516 u95 95)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (zp false [15,29] [40] 0 0 (by decide)) u16 16),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3563,(R (zp false [6,15,39] [] 0 0 (by decide)) u16 16),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(m.conC 5 (by decide)),(R (zp false [6,30,39] [] 0 0 (by decide)) u95 95),bk65.1.1.1.2.2.2⟩,⟨Z920,(zp true [7,26,37] [] 0 0 (by decide)),Z920,Z920⟩,⟨Z1584,(R (zp true [19,25,62] [] 0 0 (by decide)) u63 63),Z1584,Z1584⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [17,30] [40] 1 0 (by decide)) u95 95),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨Z190,(zb 59 0 (by decide)),(R (R (R (zp false [15,23,30] [] 0 0 (by decide)) u16 16) u88 88) u95 95),Z190⟩,⟨Z1070,(zp true [11,22,35] [] 0 0 (by decide)),Z1070,Z1070⟩,⟨Z1884,(R (zp true [22,26,47] [] 0 0 (by decide)) u48 48),Z1884,Z1884⟩,⟨bk113.2.2.1.1.2.2,(zp false [29,33] [46] 0 1 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z388,(zp true [14,25] [16] 1 0 (by decide)),(R (zp false [18,24,30] [] 0 0 (by decide)) u95 95),Z388⟩,⟨Z1168,(R (zp true [13,21,22] [] 0 0 (by decide)) u78 78),Z1168,Z1168⟩,⟨Z2086,(R (zp true [35,41,47] [] 0 0 (by decide)) u48 48),Z2086,Z2086⟩,⟨bk107.2.2.2.1.1,(R (zp false [3,17,23] [] 0 0 (by decide)) u88 88),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨(R u92 Z607 92),(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),(zp false [29,33,54] [] 0 0 (by decide)),(R u92 Z607 92)⟩,⟨(R u92 Z1349 92),(zp true [14,21,37] [] 0 0 (by decide)),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨bk107.2.1.2.1.2.1,(zp false [6,24] [40] 1 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3434,(R (zp false [5,17,24] [] 0 0 (by decide)) u70 70),Z3434,Z3434⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 37 3 (by decide)),(zp false [9,17,57] [] 0 0 (by decide)),bk1.1.2.2.2.1.1⟩,⟨Z954,(R (zp true [7,41,47] [] 0 0 (by decide)) u48 48),Z954,Z954⟩,⟨Z1756,(R (zp true [19,37,62] [] 0 0 (by decide)) u63 63),Z1756,Z1756⟩,⟨bk49.1.2.2.1.1,(zp false [18,29] [46] 0 1 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨Z262,(zp true [7,11] [32] 0 1 (by decide)),(R (R (zp false [15,30,33] [] 0 0 (by decide)) u16 16) u95 95),Z262⟩,⟨Z1098,(zp true [11,26,38] [] 0 0 (by decide)),Z1098,Z1098⟩,⟨Z1959,(R (zp true [25,26,47] [] 0 0 (by decide)) u48 48),Z1959,Z1959⟩,⟨(R Z2785 u126 126),(R (zp false [30,57] [40] 1 0 (by decide)) u95 95),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z460,(zp true [19,41] [32] 0 1 (by decide)),(R (R (zp false [20,23,30] [] 0 0 (by decide)) u88 88) u95 95),Z460⟩,⟨(R (R Z1223 u32 32) u56 56),(R (R (zp true [13,22,47] [] 0 0 (by decide)) u48 48) u78 78),(R (R Z1223 u32 32) u56 56),(R (R Z1223 u32 32) u56 56)⟩,⟨Z2155,(zp false [3,9] [40] 1 0 (by decide)),Z2155,Z2155⟩,⟨(R Z3153 u126 126),(R (R (zp false [3,23,30] [] 0 0 (by decide)) u88 88) u95 95),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z679,(R (zp true [7,13,22] [] 0 0 (by decide)) u78 78),Z679,Z679⟩,⟨(R u92 Z1395 92),(R (zp true [14,25,47] [] 0 0 (by decide)) u48 48),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨bk109.1.2.2.2.1,(zp false [9,17] [46] 0 1 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3488,(R (zp false [5,20,33] [] 0 0 (by decide)) u70 70),Z3488,Z3488⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 42 2 (by decide)),(zp false [9,29,57] [] 0 0 (by decide)),bk65.2.1.2.1.1⟩,⟨Z989,(zp true [11,14,19] [] 0 0 (by decide)),Z989,Z989⟩,⟨bk43.1.1.2.2.2.2,(zp true [21,25,41] [] 0 0 (by decide)),bk43.1.1.2.2.2.2,bk43.1.1.2.2.2.2⟩,⟨bk113.2.1.1.1.1,(zp false [20,29] [46] 0 1 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z331,(R (zp true [11,13] [16] 1 0 (by decide)) u78 78),(zp false [17,20,24] [] 0 0 (by decide)),Z331⟩,⟨Z1114,(zp true [11,37,41] [] 0 0 (by decide)),Z1114,Z1114⟩,⟨(R Z1994 u70 70),(R (zp true [25,38,62] [] 0 0 (by decide)) u63 63),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u120 Z2867 120),(zp false [53,57] [40] 1 0 (by decide)),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R Z507 u78 78),(R (zp true [25,47] [16] 0 0 (by decide)) u48 48),(R (R (zp false [23,24,30] [] 0 0 (by decide)) u88 88) u95 95),(R Z507 u78 78)⟩,⟨Z1293,(R (R (zp true [13,26,62] [] 0 0 (by decide)) u63 63) u78 78),Z1293,Z1293⟩,⟨Z2206,(R (zp false [3,30] [40] 1 0 (by decide)) u95 95),Z2206,Z2206⟩,⟨Z3320,(R (zp false [3,30,57] [] 0 0 (by decide)) u95 95),Z3320,Z3320⟩⟩,⟨⟨Z755,(zp true [7,14,41] [] 0 0 (by decide)),Z755,Z755⟩,⟨Z1477,(R (zp true [14,35,62] [] 0 0 (by decide)) u63 63),Z1477,Z1477⟩,⟨bk45.2.1.2.1.2.2,(zp false [9,54] [40] 1 0 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,⟨Z3525,(R (zp false [5,29,53] [] 0 0 (by decide)) u70 70),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z166,(zb 51 2 (by decide)),(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),Z166⟩,⟨Z1025,(zp true [11,19,28] [] 0 0 (by decide)),Z1025,Z1025⟩,⟨Z1853,(zp true [21,37,41] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [23,54] [46] 0 1 (by decide)) u88 88),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z353,(R (zp true [13,22] [16] 1 0 (by decide)) u78 78),(zp false [17,29,33] [] 0 0 (by decide)),Z353⟩,⟨Z1152,(R (zp true [13,14,37] [] 0 0 (by decide)) u78 78),Z1152,Z1152⟩,⟨Z2046,(R (zp true [28,35,47] [] 0 0 (by decide)) u48 48),Z2046,Z2046⟩,⟨bk113.2.2.2.2.2.2,(R (zp false [3,6,30] [] 0 0 (by decide)) u95 95),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [35,41] [32] 0 1 (by decide)),(zp false [24,29,53] [] 0 0 (by decide)),bk107.1.1.1.2.2.2⟩,⟨Z1326,(R (R (zp true [13,38,47] [] 0 0 (by decide)) u48 48) u78 78),Z1326,Z1326⟩,⟨bk107.1.2.2.1.1,(R (zp false [5,18] [46] 0 1 (by decide)) u70 70),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z3373,(R (zp false [5,9,53] [] 0 0 (by decide)) u70 70),Z3373,Z3373⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [7,21,38] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1525,(zp true [19,21,38] [] 0 0 (by decide)),Z1525,Z1525⟩,⟨Z2483,(R (R (zp false [15,30] [40] 1 0 (by decide)) u16 16) u95 95),Z2483,Z2483⟩,⟨Z3570,(R (zp false [6,17,30] [] 0 0 (by decide)) u95 95),Z3570,Z3570⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 28 0 (by decide)),(R (zp false [6,23,29] [] 0 0 (by decide)) u88 88),bk1.1.1.2.1.2.2⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [7,22,37] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1536,(zp true [19,22,35] [] 0 0 (by decide)),Z1536,Z1536⟩,⟨bk49.1.1.1.2.1,(R (zp false [15,51] [46] 0 1 (by decide)) u16 16),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩⟩,⟨⟨Z177,(zb 53 2 (by decide)),(R (zp false [15,18,53] [] 0 0 (by decide)) u16 16),Z177⟩,⟨(R Z1038 u88 88),(R (zp true [11,19,62] [] 0 0 (by decide)) u63 63),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1863,(R (zp true [21,38,62] [] 0 0 (by decide)) u63 63),Z1863,Z1863⟩,⟨(R u120 Z2660 120),(R (zp false [24,30] [46] 0 1 (by decide)) u95 95),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z360,(R (zp true [13,28] [32] 0 1 (by decide)) u78 78),(zp false [17,29,57] [] 0 0 (by decide)),Z360⟩,⟨Z1157,(R (zp true [13,19,21] [] 0 0 (by decide)) u78 78),Z1157,Z1157⟩,⟨Z2053,(R (zp true [28,38,47] [] 0 0 (by decide)) u48 48),Z2053,Z2053⟩,⟨(R u60 Z2962 60),(zp false [3,9,53] [] 0 0 (by decide)),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (zp true [37,47] [16] 1 0 (by decide)) u48 48),(zp false [24,33,53] [] 0 0 (by decide)),(R (R Z588 u16 16) u28 28)⟩,⟨(R u92 Z1334 92),(zp true [14,19,21] [] 0 0 (by decide)),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨bk107.1.2.1.2.2.1,(R (R (zp false [5,30] [40] 0 0 (by decide)) u70 70) u95 95),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3388,(R (R (zp false [5,15,24] [] 0 0 (by decide)) u16 16) u70 70),Z3388,Z3388⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 33 3 (by decide)),(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),bk65.1.1.2.2.2.2⟩,⟨Z926,(zp true [7,28,41] [] 0 0 (by decide)),Z926,Z926⟩,⟨(R (R u96 (R (R Z1675 u88 88) u95 95) 96) u128 128),(zp true [19,26,41] [] 0 0 (by decide)),(R (R u96 (R (R Z1675 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1675 u88 88) u95 95) 96) u128 128)⟩,⟨bk113.1.1.2.2.1,(zp false [17,51] [46] 0 1 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 59 4 (by decide)),(R (R (zp false [15,23,54] [] 0 0 (by decide)) u16 16) u88 88),bk1.2.2.1.2.1.2⟩,⟨Z1082,(zp true [11,25,26] [] 0 0 (by decide)),Z1082,Z1082⟩,⟨bk45.1.1.2.2.1,(zp true [22,37,41] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨bk113.2.1.2.2.2.2,(zp false [29,53] [46] 0 1 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨(R Z404 u88 88),(zp true [14,41] [32] 0 1 (by decide)),(zp false [18,29,39] [] 0 0 (by decide)),(R Z404 u88 88)⟩,⟨Z1193,(R (zp true [13,21,37] [] 0 0 (by decide)) u78 78),Z1193,Z1193⟩,⟨(R u120 Z2091 120),(R (zp true [37,38,62] [] 0 0 (by decide)) u63 63),(R u120 Z2091 120),(R u120 Z2091 120)⟩,⟨(R Z3047 u124 124),(zp false [3,18,20] [] 0 0 (by decide)),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z613,(zp true [7,11,26] [] 0 0 (by decide)),(zp false [29,51,54] [] 0 0 (by decide)),Z613⟩,⟨Z1358,(zp true [14,22,25] [] 0 0 (by decide)),Z1358,Z1358⟩,⟨(R Z2294 u124 124),(R (zp false [6,30] [46] 0 1 (by decide)) u95 95),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3452,(R (zp false [5,17,53] [] 0 0 (by decide)) u70 70),Z3452,Z3452⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 38 3 (by decide)),(zp false [9,20,57] [] 0 0 (by decide)),bk65.1.2.2.1.2.2⟩,⟨Z962,(R (zp true [11,13,21] [] 0 0 (by decide)) u78 78),Z962,Z962⟩,⟨Z1774,(R (zp true [19,41,62] [] 0 0 (by decide)) u63 63),Z1774,Z1774⟩,⟨bk49.1.2.2.1.2.1,(zp false [18,51] [40] 1 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨Z270,(zp true [7,22] [32] 0 1 (by decide)),(R (R (zp false [15,30,57] [] 0 0 (by decide)) u16 16) u95 95),Z270⟩,⟨Z1103,(zp true [11,28,37] [] 0 0 (by decide)),Z1103,Z1103⟩,⟨Z1968,(R (zp true [25,28,62] [] 0 0 (by decide)) u63 63),Z1968,Z1968⟩,⟨(R u120 Z2817 120),(zp false [33,53] [46] 0 1 (by decide)),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z476,(zp true [21,37] [32] 0 0 (by decide)),(zp false [20,24,53] [] 0 0 (by decide)),Z476⟩,⟨Z1254,(R (zp true [13,25,37] [] 0 0 (by decide)) u78 78),Z1254,Z1254⟩,⟨Z2179,(zp false [3,18] [40] 1 0 (by decide)),Z2179,Z2179⟩,⟨(R u62 Z3176 62),(zp false [3,24,39] [] 0 0 (by decide)),(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨(R Z695 u16 16),(R (zp true [7,13,37] [] 0 0 (by decide)) u78 78),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u96 (R u92 Z1444 92) 96),(zp true [14,26,41] [] 0 0 (by decide)),(R u96 (R u92 Z1444 92) 96),(R u96 (R u92 Z1444 92) 96)⟩,⟨bk109.2.1.1.1.2,(R (zp false [9,23] [46] 0 1 (by decide)) u88 88),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3496,(R (R (R (zp false [5,23,30] [] 0 0 (by decide)) u70 70) u88 88) u95 95),Z3496,Z3496⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 44 1 (by decide)),(zp false [9,33,57] [] 0 0 (by decide)),bk65.2.1.1.1.2.1⟩,⟨Z996,(zp true [11,14,28] [] 0 0 (by decide)),Z996,Z996⟩,⟨bk107.1.1.2.2.2.2,(zp true [21,26,41] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk49.2.1.2.1.1,(zp false [20,51] [40] 1 0 (by decide)),bk49.2.1.2.1.1,bk49.2.1.2.1.1⟩⟩,⟨⟨Z340,(zp true [11,26] [32] 0 1 (by decide)),(R (zp false [17,23,29] [] 0 0 (by decide)) u88 88),Z340⟩,⟨Z1130,(R (zp true [11,38,62] [] 0 0 (by decide)) u63 63),Z1130,Z1130⟩,⟨Z2018,(R (zp true [26,28,62] [] 0 0 (by decide)) u63 63),Z2018,Z2018⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R (zp false [3,5,15] [] 0 0 (by decide)) u16 16) u70 70),(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨Z512,(zp true [26,38] [32] 0 1 (by decide)),(R (zp false [23,29,39] [] 0 0 (by decide)) u88 88),Z512⟩,⟨Z1305,(R (R (zp true [13,28,47] [] 0 0 (by decide)) u48 48) u78 78),Z1305,Z1305⟩,⟨bk43.2.1.1.1.2.2,(zp false [3,51] [40] 1 0 (by decide)),bk43.2.1.1.1.2.2,bk43.2.1.1.1.2.2⟩,⟨Z3326,(zp false [3,39,57] [] 0 0 (by decide)),Z3326,Z3326⟩⟩,⟨⟨(R Z776 u95 95),(zp true [7,19,28] [] 0 0 (by decide)),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1497,(zp true [14,38,41] [] 0 0 (by decide)),Z1497,Z1497⟩,⟨bk109.2.1.2.2.2.2,(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,⟨Z3547,(R (zp false [5,33,53] [] 0 0 (by decide)) u70 70),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 28 5 (by decide)),(R (zp false [6,29,30] [] 0 0 (by decide)) u95 95),bk65.1.1.1.1.2.1⟩,⟨Z894,(zp true [7,25,28] [] 0 0 (by decide)),Z894,Z894⟩,⟨(R Z1540 u32 32),(zp true [19,25,26] [] 0 0 (by decide)),(R Z1540 u32 32),(R Z1540 u32 32)⟩,⟨bk49.1.1.2.1.2.2,(zp false [17,18] [46] 0 1 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩⟩,⟨⟨Z183,(zb 54 1 (by decide)),(R (R (zp false [15,20,30] [] 0 0 (by decide)) u16 16) u95 95),Z183⟩,⟨Z1051,(zp true [11,21,35] [] 0 0 (by decide)),Z1051,Z1051⟩,⟨Z1875,(zp true [22,25,35] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨(R u120 Z2673 120),(zp false [24,53] [40] 1 0 (by decide)),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z369,(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),(zp false [18,20,24] [] 0 0 (by decide)),Z369⟩,⟨Z1161,(R (zp true [13,19,28] [] 0 0 (by decide)) u78 78),Z1161,Z1161⟩,⟨Z2077,(R (R (zp true [28,47,62] [] 0 0 (by decide)) u48 48) u63 63),Z2077,Z2077⟩,⟨(R (R Z2994 u124 124) u126 126),(R (zp false [3,15,29] [] 0 0 (by decide)) u16 16),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R u92 Z594 92),(R (zp true [38,47] [32] 0 1 (by decide)) u48 48),(R (zp false [29,30,51] [] 0 0 (by decide)) u95 95),(R u92 Z594 92)⟩,⟨Z1338,(zp true [14,19,41] [] 0 0 (by decide)),Z1338,Z1338⟩,⟨bk43.2.1.2.1.2.1,(zp false [6,9] [40] 1 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3395,(R (R (zp false [5,15,39] [] 0 0 (by decide)) u16 16) u70 70),Z3395,Z3395⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 34 5 (by decide)),(R (zp false [9,15,33] [] 0 0 (by decide)) u16 16),bk1.1.2.1.2.1.2⟩,⟨Z930,(zp true [7,35,41] [] 0 0 (by decide)),Z930,Z930⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [19,28,47] [] 0 0 (by decide)) u48 48),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.1.2.2.2.1,(zp false [17,57] [46] 0 1 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 61 0 (by decide)),(R (zp false [15,24,53] [] 0 0 (by decide)) u16 16),bk65.2.2.2.1.1⟩,⟨Z1090,(zp true [11,25,38] [] 0 0 (by decide)),Z1090,Z1090⟩,⟨bk109.1.1.2.2.2.1,(R (zp true [22,41,47] [] 0 0 (by decide)) u48 48),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R u62 Z2754 62),(zp false [29,57] [46] 0 1 (by decide)),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zp true [19,21] [32] 0 1 (by decide)),(zp false [18,29,57] [] 0 0 (by decide)),bk65.2.2.2.2.2.1⟩,⟨(R (R Z1198 u88 88) u95 95),(R (R (zp true [13,21,62] [] 0 0 (by decide)) u63 63) u78 78),(R (R Z1198 u88 88) u95 95),(R (R Z1198 u88 88) u95 95)⟩,⟨(R u120 Z2095 120),(R (zp true [38,41,47] [] 0 0 (by decide)) u48 48),(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨Z3105,(zp false [3,18,39] [] 0 0 (by decide)),Z3105,Z3105⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [7,11,38] [] 0 0 (by decide)),(R (zp false [30,51,57] [] 0 0 (by decide)) u95 95),bk45.1.1.1.2.2.1⟩,⟨(R Z1382 u28 28),(R (zp true [14,22,62] [] 0 0 (by decide)) u63 63),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨bk45.1.2.2.1.1,(zp false [6,54] [40] 1 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z3458,(R (zp false [5,18,29] [] 0 0 (by decide)) u70 70),Z3458,Z3458⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 41 0 (by decide)),(R (zp false [9,23,57] [] 0 0 (by decide)) u88 88),bk1.2.1.2.1.2.2⟩,⟨Z980,(R (zp true [11,13,28] [] 0 0 (by decide)) u78 78),Z980,Z980⟩,⟨Z1779,(zp true [21,22,37] [] 0 0 (by decide)),Z1779,Z1779⟩,⟨bk113.1.2.2.1.1,(zp false [18,54] [40] 1 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨Z308,(zp true [7,37] [32] 0 1 (by decide)),(zp false [17,18,20] [] 0 0 (by decide)),Z308⟩,⟨Z1107,(R (zp true [11,28,62] [] 0 0 (by decide)) u63 63),Z1107,Z1107⟩,⟨Z1981,(R (zp true [25,35,47] [] 0 0 (by decide)) u48 48),Z1981,Z1981⟩,⟨(R u120 Z2821 120),(zp false [33,57] [46] 0 1 (by decide)),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨Z485,(R (zp true [22,47] [32] 0 1 (by decide)) u48 48),(zp false [20,29,51] [] 0 0 (by decide)),Z485⟩,⟨Z1275,(R (R (zp true [13,25,62] [] 0 0 (by decide)) u63 63) u78 78),Z1275,Z1275⟩,⟨Z2197,(R (zp false [3,23] [40] 1 0 (by decide)) u88 88),Z2197,Z2197⟩,⟨(R (R Z3260 u95 95) u128 128),(zp false [3,29,39] [] 0 0 (by decide)),(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩,⟨⟨(R Z746 u16 16),(R (R (zp true [7,13,62] [] 0 0 (by decide)) u63 63) u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u96 (R u92 Z1451 92) 96),(zp true [14,28,37] [] 0 0 (by decide)),(R u96 (R u92 Z1451 92) 96),(R u96 (R u92 Z1451 92) 96)⟩,⟨bk109.1.2.1.2.1,(R (zp false [9,30] [40] 1 0 (by decide)) u95 95),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3505,(R (R (zp false [5,23,57] [] 0 0 (by decide)) u70 70) u88 88),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z152,(m.conC 10 (by decide)),(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),Z152⟩,⟨Z1005,(zp true [11,14,41] [] 0 0 (by decide)),Z1005,Z1005⟩,⟨Z1840,(zp true [21,28,41] [] 0 0 (by decide)),Z1840,Z1840⟩,⟨bk113.2.1.2.2.1,(zp false [20,57] [40] 1 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z346,(zp true [11,41] [32] 0 1 (by decide)),(R (zp false [17,23,54] [] 0 0 (by decide)) u88 88),Z346⟩,⟨(R (R Z1144 u70 70) u88 88),(R (zp true [13,14,19] [] 0 0 (by decide)) u78 78),(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨Z2025,(R (zp true [26,37,62] [] 0 0 (by decide)) u63 63),Z2025,Z2025⟩,⟨(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R (zp false [3,5,30] [] 0 0 (by decide)) u70 70) u95 95),(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [28,37] [32] 0 1 (by decide)),(R (zp false [23,29,57] [] 0 0 (by decide)) u88 88),bk107.1.1.1.2.1.1⟩,⟨Z1313,(R (R (zp true [13,35,47] [] 0 0 (by decide)) u48 48) u78 78),Z1313,Z1313⟩,⟨bk107.1.2.2.2.2.1,(zp false [3,54] [40] 1 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z3337,(R (R (zp false [5,6,30] [] 0 0 (by decide)) u70 70) u95 95),Z3337,Z3337⟩⟩,⟨⟨Z812,(R (zp true [7,19,62] [] 0 0 (by decide)) u63 63),Z812,Z812⟩,⟨(R Z1513 u95 95),(R (R (zp true [14,47,62] [] 0 0 (by decide)) u48 48) u63 63),(R Z1513 u95 95),(R Z1513 u95 95)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (R (zp false [15,23] [46] 0 1 (by decide)) u16 16) u88 88),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3555,(R (R (zp false [6,15,23] [] 0 0 (by decide)) u16 16) u88 88),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 29 4 (by decide)),(zp false [6,29,53] [] 0 0 (by decide)),bk65.1.1.1.1.2.2⟩,⟨Z906,(zp true [7,25,41] [] 0 0 (by decide)),Z906,Z906⟩,⟨(R u96 Z1556 96),(zp true [19,25,38] [] 0 0 (by decide)),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨bk49.1.2.1.1.2.1,(zp false [17,24] [46] 0 1 (by decide)),bk49.1.2.1.1.2.1,bk49.1.2.1.1.2.1⟩⟩,⟨⟨Z187,(zb 54 5 (by decide)),(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),Z187⟩,⟨Z1065,(R (zp true [11,21,47] [] 0 0 (by decide)) u48 48),Z1065,Z1065⟩,⟨Z1881,(R (zp true [22,25,47] [] 0 0 (by decide)) u48 48),Z1881,Z1881⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [29,30] [40] 1 0 (by decide)) u95 95),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨(R Z379 u16 16),(R (R (zp true [13,47] [32] 0 1 (by decide)) u48 48) u78 78),(R (R (zp false [18,23,30] [] 0 0 (by decide)) u88 88) u95 95),(R Z379 u16 16)⟩,⟨Z1165,(R (zp true [13,19,41] [] 0 0 (by decide)) u78 78),Z1165,Z1165⟩,⟨(R u120 Z2083 120),(zp true [35,38,41] [] 0 0 (by decide)),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R (R Z2998 u124 124) u126 126),(R (zp false [3,15,53] [] 0 0 (by decide)) u16 16),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z602,(R (zp true [41,62] [32] 0 1 (by decide)) u63 63),(zp false [29,33,39] [] 0 0 (by decide)),Z602⟩,⟨(R u92 Z1346 92),(zp true [14,21,26] [] 0 0 (by decide)),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨bk43.2.1.1.2.2.1,(zp false [6,18] [46] 0 1 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3418,(R (zp false [5,17,18] [] 0 0 (by decide)) u70 70),Z3418,Z3418⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 36 2 (by decide)),(zp false [9,17,29] [] 0 0 (by decide)),bk1.1.2.1.2.2.2⟩,⟨Z934,(R (zp true [7,37,62] [] 0 0 (by decide)) u63 63),Z934,Z934⟩,⟨Z1753,(R (zp true [19,35,62] [] 0 0 (by decide)) u63 63),Z1753,Z1753⟩,⟨(R u113 Z2521 113),(zp false [18,24] [40] 1 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z249,(zb 61 4 (by decide)),(R (zp false [15,29,51] [] 0 0 (by decide)) u16 16),Z249⟩,⟨Z1095,(zp true [11,26,28] [] 0 0 (by decide)),Z1095,Z1095⟩,⟨Z1953,(zp true [25,26,37] [] 0 0 (by decide)),Z1953,Z1953⟩,⟨(R u120 Z2772 120),(R (zp false [30,53] [46] 0 1 (by decide)) u95 95),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zp true [19,28] [16] 1 0 (by decide)),(zp false [18,53,57] [] 0 0 (by decide)),bk65.2.2.2.2.1.1⟩,⟨Z1207,(R (zp true [13,22,37] [] 0 0 (by decide)) u78 78),Z1207,Z1207⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [3,5] [46] 0 1 (by decide)) u70 70),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨bk109.2.2.2.2.1,(R (zp false [3,20,30] [] 0 0 (by decide)) u95 95),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),(zp false [51,53,57] [] 0 0 (by decide)),bk109.1.1.1.2.2.2⟩,⟨(R u92 Z1389 92),(zp true [14,25,37] [] 0 0 (by decide)),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u45 Z2312 45),(R (zp false [9,15] [40] 1 0 (by decide)) u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3464,(R (zp false [5,20,24] [] 0 0 (by decide)) u70 70),Z3464,Z3464⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 41 4 (by decide)),(zp false [9,29,33] [] 0 0 (by decide)),bk1.2.1.1.1.2.2⟩,⟨Z985,(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),Z985,Z985⟩,⟨Z1784,(R (zp true [21,22,62] [] 0 0 (by decide)) u63 63),Z1784,Z1784⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [20,23] [46] 0 1 (by decide)) u88 88),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨Z323,(R (zp true [7,47] [16] 1 0 (by decide)) u48 48),(zp false [17,18,51] [] 0 0 (by decide)),Z323⟩,⟨Z1111,(R (zp true [11,35,47] [] 0 0 (by decide)) u48 48),Z1111,Z1111⟩,⟨(R Z1991 u70 70),(R (zp true [25,37,62] [] 0 0 (by decide)) u63 63),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2831,(zp false [51,53] [46] 0 1 (by decide)),Z2831,Z2831⟩⟩,⟨⟨Z501,(zp true [25,38] [32] 0 1 (by decide)),(R (zp false [20,30,53] [] 0 0 (by decide)) u95 95),Z501⟩,⟨Z1280,(R (zp true [13,26,38] [] 0 0 (by decide)) u78 78),Z1280,Z1280⟩,⟨Z2203,(zp false [3,29] [40] 1 0 (by decide)),Z2203,Z2203⟩,⟨Z3317,(zp false [3,29,57] [] 0 0 (by decide)),Z3317,Z3317⟩⟩,⟨⟨Z750,(zp true [7,14,26] [] 0 0 (by decide)),Z750,Z750⟩,⟨Z1467,(R (zp true [14,28,62] [] 0 0 (by decide)) u63 63),Z1467,Z1467⟩,⟨Z2329,(zp false [9,51] [46] 0 1 (by decide)),Z2329,Z2329⟩,⟨Z3521,(R (zp false [5,29,33] [] 0 0 (by decide)) u70 70),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z161,(zb 48 4 (by decide)),(R (R (zp false [15,17,30] [] 0 0 (by decide)) u16 16) u95 95),Z161⟩,⟨Z1019,(zp true [11,19,22] [] 0 0 (by decide)),Z1019,Z1019⟩,⟨Z1847,(zp true [21,35,41] [] 0 0 (by decide)),Z1847,Z1847⟩,⟨bk113.2.1.1.2.1,(R (R (zp false [23,30] [46] 0 1 (by decide)) u88 88) u95 95),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z350,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),(zp false [17,24,53] [] 0 0 (by decide)),Z350⟩,⟨Z1149,(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),Z1149,Z1149⟩,⟨Z2038,(R (zp true [26,41,47] [] 0 0 (by decide)) u48 48),Z2038,Z2038⟩,⟨bk113.2.2.2.2.1.1,(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (zp true [28,47] [32] 0 1 (by decide)) u48 48),(R (zp false [23,53,57] [] 0 0 (by decide)) u88 88),bk107.1.1.2.1.2.1⟩,⟨Z1317,(R (R (zp true [13,37,47] [] 0 0 (by decide)) u48 48) u78 78),Z1317,Z1317⟩,⟨bk107.1.2.2.2.1.1,(R (R (zp false [5,15] [46] 0 0 (by decide)) u16 16) u70 70),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z3357,(R (zp false [5,9,20] [] 0 0 (by decide)) u70 70),Z3357,Z3357⟩⟩,⟨⟨(R u96 Z822 96),(zp true [7,21,28] [] 0 0 (by decide)),(R u96 Z822 96),(R u96 Z822 96)⟩,⟨Z1517,(zp true [19,21,28] [] 0 0 (by decide)),Z1517,Z1517⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp false [15,29] [40] 1 0 (by decide)) u16 16),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3564,(R (zp false [6,15,57] [] 0 0 (by decide)) u16 16),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(m.conC 11 (by decide)),(R (zp false [6,30,53] [] 0 0 (by decide)) u95 95),bk65.1.1.2.1.1⟩,⟨Z921,(zp true [7,26,41] [] 0 0 (by decide)),Z921,Z921⟩,⟨Z1586,(zp true [19,26,28] [] 0 0 (by decide)),Z1586,Z1586⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [17,30] [46] 0 1 (by decide)) u95 95),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨Z191,(zb 59 1 (by decide)),(R (R (zp false [15,23,33] [] 0 0 (by decide)) u16 16) u88 88),Z191⟩,⟨Z1071,(zp true [11,22,37] [] 0 0 (by decide)),Z1071,Z1071⟩,⟨Z1885,(R (zp true [22,26,62] [] 0 0 (by decide)) u63 63),Z1885,Z1885⟩,⟨bk113.2.2.1.1.1,(zp false [29,39] [46] 0 1 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z397,(zp true [14,25] [32] 0 1 (by decide)),(zp false [18,24,53] [] 0 0 (by decide)),Z397⟩,⟨Z1173,(R (zp true [13,21,25] [] 0 0 (by decide)) u78 78),Z1173,Z1173⟩,⟨(R u120 Z2087 120),(R (zp true [35,41,62] [] 0 0 (by decide)) u63 63),(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨bk107.2.2.1.2.2.2,(zp false [3,17,29] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨(R u92 Z608 92),(zp true [7,11,14] [] 0 0 (by decide)),(zp false [29,33,57] [] 0 0 (by decide)),(R u92 Z608 92)⟩,⟨Z1350,(zp true [14,21,38] [] 0 0 (by decide)),Z1350,Z1350⟩,⟨bk107.2.1.2.1.1,(zp false [6,29] [40] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3436,(R (zp false [5,17,29] [] 0 0 (by decide)) u70 70),Z3436,Z3436⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 37 4 (by decide)),(zp false [9,18,29] [] 0 0 (by decide)),bk1.1.2.1.1.2.1⟩,⟨Z957,(R (zp true [7,41,62] [] 0 0 (by decide)) u63 63),Z957,Z957⟩,⟨Z1768,(zp true [19,38,41] [] 0 0 (by decide)),Z1768,Z1768⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [18,30] [40] 1 0 (by decide)) u95 95),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨Z263,(R (zp true [7,13] [16] 1 0 (by decide)) u78 78),(R (R (zp false [15,30,39] [] 0 0 (by decide)) u16 16) u95 95),Z263⟩,⟨Z1099,(zp true [11,26,41] [] 0 0 (by decide)),Z1099,Z1099⟩,⟨Z1962,(zp true [25,28,37] [] 0 0 (by decide)),Z1962,Z1962⟩,⟨Z2787,(R (zp false [30,57] [46] 0 1 (by decide)) u95 95),Z2787,Z2787⟩⟩,⟨⟨Z471,(R (zp true [19,47] [16] 1 0 (by decide)) u48 48),(R (zp false [20,23,33] [] 0 0 (by decide)) u88 88),Z471⟩,⟨(R Z1224 u56 56),(R (R (zp true [13,22,62] [] 0 0 (by decide)) u63 63) u78 78),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z2175,(zp false [3,9] [46] 0 1 (by decide)),Z2175,Z2175⟩,⟨(R u62 Z3167 62),(R (zp false [3,23,39] [] 0 0 (by decide)) u88 88),(R u62 Z3167 62),(R u62 Z3167 62)⟩⟩,⟨⟨Z688,(R (zp true [7,13,25] [] 0 0 (by decide)) u78 78),Z688,Z688⟩,⟨(R Z1412 u95 95),(R (zp true [14,25,62] [] 0 0 (by decide)) u63 63),(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨bk109.2.1.1.1.1,(zp false [9,18] [40] 1 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3489,(R (zp false [5,20,53] [] 0 0 (by decide)) u70 70),Z3489,Z3489⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 42 3 (by decide)),(R (zp false [9,30,39] [] 0 0 (by decide)) u95 95),bk65.2.1.2.1.2.1⟩,⟨Z990,(zp true [11,14,21] [] 0 0 (by decide)),Z990,Z990⟩,⟨Z1807,(R (zp true [21,25,47] [] 0 0 (by decide)) u48 48),Z1807,Z1807⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [20,30] [40] 1 0 (by decide)) u95 95),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨Z332,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),(zp false [17,20,29] [] 0 0 (by decide)),Z332⟩,⟨Z1115,(R (zp true [11,37,47] [] 0 0 (by decide)) u48 48),Z1115,Z1115⟩,⟨(R Z1995 u70 70),(R (zp true [25,41,47] [] 0 0 (by decide)) u48 48),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R u120 Z2869 120),(zp false [53,57] [46] 0 1 (by decide)),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R Z508 u78 78),(R (zp true [25,47] [16] 1 0 (by decide)) u48 48),(R (zp false [23,24,53] [] 0 0 (by decide)) u88 88),(R Z508 u78 78)⟩,⟨Z1299,(R (zp true [13,28,35] [] 0 0 (by decide)) u78 78),Z1299,Z1299⟩,⟨bk43.1.2.2.2.2.2,(R (zp false [3,30] [46] 0 1 (by decide)) u95 95),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,⟨Z3321,(zp false [3,33,39] [] 0 0 (by decide)),Z3321,Z3321⟩⟩,⟨⟨Z772,(R (zp true [7,14,62] [] 0 0 (by decide)) u63 63),Z772,Z772⟩,⟨Z1487,(zp true [14,37,38] [] 0 0 (by decide)),Z1487,Z1487⟩,⟨(R u62 bk45.2.1.2.1.2.1 62),(zp false [9,57] [40] 1 0 (by decide)),(R u62 bk45.2.1.2.1.2.1 62),(R u62 bk45.2.1.2.1.2.1 62)⟩,⟨Z3531,(R (zp false [5,29,54] [] 0 0 (by decide)) u70 70),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z167,(zb 51 4 (by decide)),(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),Z167⟩,⟨(R u92 Z1029 92),(zp true [11,19,37] [] 0 0 (by decide)),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1856,(R (zp true [21,37,47] [] 0 0 (by decide)) u48 48),Z1856,Z1856⟩,⟨Z2626,(R (zp false [23,57] [40] 1 0 (by decide)) u88 88),Z2626,Z2626⟩⟩,⟨⟨Z354,(R (zp true [13,25] [32] 0 1 (by decide)) u78 78),(zp false [17,29,39] [] 0 0 (by decide)),Z354⟩,⟨Z1153,(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),Z1153,Z1153⟩,⟨Z2047,(R (zp true [28,35,62] [] 0 0 (by decide)) u63 63),Z2047,Z2047⟩,⟨Z2942,(zp false [3,6,39] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨Z559,(R (zp true [35,47] [16] 1 0 (by decide)) u48 48),(zp false [24,29,54] [] 0 0 (by decide)),Z559⟩,⟨Z1327,(R (R (zp true [13,38,62] [] 0 0 (by decide)) u63 63) u78 78),Z1327,Z1327⟩,⟨bk107.2.1.1.1.2.2,(R (zp false [5,20] [40] 1 0 (by decide)) u70 70),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨Z3375,(R (zp false [5,9,57] [] 0 0 (by decide)) u70 70),Z3375,Z3375⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [7,21,41] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R u62 Z1526 62),(zp true [19,21,41] [] 0 0 (by decide)),(R u62 Z1526 62),(R u62 Z1526 62)⟩,⟨(R Z2484 u128 128),(R (R (zp false [15,30] [46] 0 0 (by decide)) u16 16) u95 95),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3572,(zp false [6,17,53] [] 0 0 (by decide)),Z3572,Z3572⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
