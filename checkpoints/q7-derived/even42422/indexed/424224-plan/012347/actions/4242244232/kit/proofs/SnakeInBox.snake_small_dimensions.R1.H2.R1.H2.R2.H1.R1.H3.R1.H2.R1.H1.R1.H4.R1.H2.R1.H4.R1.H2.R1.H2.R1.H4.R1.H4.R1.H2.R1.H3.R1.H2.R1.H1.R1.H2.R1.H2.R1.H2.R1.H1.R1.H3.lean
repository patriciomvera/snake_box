import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s34358 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 12528860032016) (lf 26348652592) (lf 3589)) (node (lf 25812090000) (lf 13764315330584) (lf 25812090000) (lf 25812090000)) (node (lf 34141465758) (lf 17482441071660) (lf 34141465758) (lf 34141465758)) (node (lf 29152811) (lf 28371355696) (lf 29152811) (lf 29152811))) (node (node (lf 20573393543) (lf 12391424747550) (lf 8175715893671974) (lf 20573393543)) (node (lf 31317117577) (lf 7473126079240216) (lf 31317117577) (lf 31317117577)) (node (lf 22825220474892) (lf 33341614138) (lf 22825220474892) (lf 22825220474892)) (node (lf 65400503) (lf 5850382196022280) (lf 65400503) (lf 65400503))) (node (node (lf 10877042234502) (lf 34138572340) (lf 10877042234502) (lf 10877042234502)) (node (lf 16537127) (lf 14183076237340) (lf 16537127) (lf 16537127)) (node (lf 114375) (lf 15349981412364) (lf 114375) (lf 114375)) (node (lf 214297) (lf 16239308101644) (lf 214297) (lf 214297))) (node (node (lf 41758343) (lf 17062869086224) (lf 41758343) (lf 41758343)) (node (lf 16791892478100) (lf 17477876602920) (lf 16791892478100) (lf 16791892478100)) (node (lf 100003) (lf 14522132745252) (lf 100003) (lf 100003)) (node (lf 216397) (lf 8316450161850382) (lf 216397) (lf 216397)))) (node (node (node (lf 99979) (lf 11566789447704) (lf 6696460157996068) (lf 99979)) (node (lf 5263726381305709572) (lf 6415121007530008) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 5840188786643076100) (lf 34141726772) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 62245581) (lf 16795918985266) (lf 62245581) (lf 62245581))) (node (node (lf 3938827) (lf 33337195550) (lf 6697972791801898) (lf 3938827)) (node (lf 31451858058) (lf 14039999593500) (lf 31451858058) (lf 31451858058)) (node (lf 32132404879) (lf 17070937909324) (lf 32132404879) (lf 32132404879)) (node (lf 66975475) (lf 15964429144072) (lf 66975475) (lf 66975475))) (node (node (lf 21647138445) (lf 50415162) (lf 21647138445) (lf 21647138445)) (node (lf 7933291059) (lf 7189178004557854) (lf 7933291059) (lf 7933291059)) (node (lf 56994457) (lf 28357193742) (lf 56994457) (lf 56994457)) (node (lf 202021) (lf 6907838048785420) (lf 202021) (lf 202021))) (node (node (lf 21649239689) (lf 13215383698448) (lf 21649239689) (lf 21649239689)) (node (lf 16929599868054) (lf 14591099696168) (lf 16929599868054) (lf 16929599868054)) (node (lf 61196965) (lf 16383598451748) (lf 61196965) (lf 61196965)) (node (lf 218459) (lf 6626089265810452) (lf 218459) (lf 218459)))) (node (node (node (lf 39129733) (lf 33328803864) (lf 6626916047021092) (lf 39129733)) (node (lf 24606232199) (lf 17065555548184) (lf 24606232199) (lf 24606232199)) (node (lf 19172871) (lf 33333736502) (lf 19172871) (lf 19172871)) (node (lf 122601) (lf 15971287879740) (lf 122601) (lf 122601))) (node (node (lf 3896777221) (lf 14594745608232) (lf 13081949796400) (lf 3896777221)) (node (lf 14645748269) (lf 23100676124) (lf 14645748269) (lf 14645748269)) (node (lf 108179) (lf 15347295998984) (lf 108179) (lf 108179)) (node (lf 17556546632894) (lf 6696731277808648) (lf 17556546632894) (lf 17556546632894))) (node (node (lf 11415071251) (lf 27431632972) (lf 11415071251) (lf 11415071251)) (node (lf 8202250803) (lf 17478947727390) (lf 8202250803) (lf 8202250803)) (node (lf 128723) (lf 28361959444) (lf 128723) (lf 128723)) (node (lf 205107) (lf 6697968765270028) (lf 205107) (lf 205107))) (node (node (lf 41760403) (lf 13218336499728) (lf 41760403) (lf 41760403)) (node (lf 5660817894048293930) (lf 17070123162664) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 61198023) (lf 15971282112550) (lf 61198023) (lf 61198023)) (node (lf 202089) (lf 8316450967156756) (lf 202089) (lf 202089)))) (node (node (node (lf 43848327) (lf 50349596) (lf 6626366559638566) (lf 43848327)) (node (lf 7661178377) (lf 25809679384) (lf 7661178377) (lf 7661178377)) (node (lf 52791945) (lf 17483249002550) (lf 52791945) (lf 52791945)) (node (lf 33484557013) (lf 16385217453124) (lf 33484557013) (lf 33484557013))) (node (node (lf 14038137640068) (lf 33331119660) (lf 15968178829368) (lf 14038137640068)) (node (lf 31859235469) (lf 25817541660) (lf 31859235469) (lf 31859235469)) (node (lf 45651) (lf 16385201724424) (lf 45651) (lf 45651)) (node (lf 208137) (lf 8386818101245960) (lf 208137) (lf 208137))) (node (node (lf 28635902613) (lf 14595960645708) (lf 28635902613) (lf 28635902613)) (node (lf 15719492133) (lf 17069315231774) (lf 15719492133) (lf 15719492133)) (node (lf 58987) (lf 16383594257428) (lf 58987) (lf 58987)) (node (lf 207165) (lf 11426504657934) (lf 207165) (lf 207165))) (node (node (lf 21650812559) (lf 34141708304) (lf 21650812559) (lf 21650812559)) (node (lf 50428596) (lf 14591636567084) (lf 50428596) (lf 50428596)) (node (lf 33481412265) (lf 14526160865322) (lf 33481412265) (lf 33481412265)) (node (lf 215971) (lf 12254388970534) (lf 215971) (lf 215971))))) (node (node (node (node (lf 4650039322884967428) (lf 26222862352) (lf 32791128112) (lf 4650039322884967428)) (node (lf 20003) (lf 33325856792) (lf 20003) (lf 20003)) (node (lf 25953925280) (lf 12531119189044) (lf 25953925280) (lf 25953925280)) (node (lf 65920747) (lf 31733897264) (lf 65920747) (lf 65920747))) (node (node (lf 22720877189) (lf 21918938142) (lf 12254897004586) (lf 22720877189)) (node (lf 15965644998792) (lf 17070118968344) (lf 15965644998792) (lf 15965644998792)) (node (lf 53840525) (lf 33338523720) (lf 53840525) (lf 53840525)) (node (lf 66973367) (lf 9776433994760) (lf 66973367) (lf 66973367))) (node (node (lf 14177456430726) (lf 25817597494) (lf 14177456430726) (lf 14177456430726)) (node (lf 29130283) (lf 33339512860) (lf 29130283) (lf 29130283)) (node (lf 102039) (lf 16797519636492) (lf 102039) (lf 102039)) (node (lf 212253) (lf 6625950753114124) (lf 212253) (lf 212253))) (node (node (lf 78361) (lf 11839088900112) (lf 78361) (lf 78361)) (node (lf 7664854567) (lf 7260372725164072) (lf 7664854567) (lf 7664854567)) (node (lf 30724709) (lf 29973569572) (lf 30724709) (lf 30724709)) (node (lf 221519) (lf 11291507836948) (lf 221519) (lf 221519)))) (node (node (node (lf 68101) (lf 13423423281176) (lf 6626366291203108) (lf 68101)) (node (lf 24337795717) (lf 7189177199251480) (lf 24337795717) (lf 24337795717)) (node (lf 30791799493) (lf 17481637859380) (lf 30791799493) (lf 30791799493)) (node (lf 16317982808236) (lf 28371355704) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 37558923) (lf 12392097146920) (lf 8386822664648746) (lf 37558923)) (node (lf 6588487181) (lf 11842310131740) (lf 6588487181) (lf 6588487181)) (node (lf 106185) (lf 34156423252) (lf 106185) (lf 106185)) (node (lf 60013) (lf 11288260397064) (lf 60013) (lf 60013))) (node (node (lf 42279567) (lf 27431573562) (lf 42279567) (lf 42279567)) (node (lf 5516420955310679586) (lf 17477337108510) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 17071611154584) (lf 14525348215822) (lf 17071611154584) (lf 17071611154584)) (node (lf 197927) (lf 8596687921632268) (lf 197927) (lf 197927))) (node (node (lf 11015690987656) (lf 6344751189086224) (lf 11015690987656) (lf 11015690987656)) (node (lf 7664855577) (lf 14044587137064) (lf 7664855577) (lf 7664855577)) (node (lf 64342725) (lf 15347303863334) (lf 64342725) (lf 64342725)) (node (lf 213345) (lf 6696732888421396) (lf 213345) (lf 213345)))) (node (node (node (lf 43326085) (lf 26213891100) (lf 12941289091108) (lf 43326085)) (node (lf 15829951401634) (lf 13218338596888) (lf 15829951401634) (lf 15829951401634)) (node (lf 102985) (lf 33336421430) (lf 102985) (lf 102985)) (node (lf 30729779) (lf 16383604743228) (lf 30729779) (lf 30729779))) (node (node (lf 10346576397) (lf 13424502269996) (lf 16380497262640) (lf 10346576397)) (node (lf 14641547789) (lf 14179318126620) (lf 14641547789) (lf 14641547789)) (node (lf 11968745254193172) (lf 28355620872) (lf 11968745254193172) (lf 11968745254193172)) (node (lf 203659) (lf 13074970468360) (lf 203659) (lf 203659))) (node (node (lf 11415071237) (lf 28505374804) (lf 11415071237) (lf 11415071237)) (node (lf 8201201189) (lf 17479216163870) (lf 8201201189) (lf 8201201189)) (node (lf 8811378329097370) (lf 15347299144724) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 213303) (lf 8386818638116876) (lf 213303) (lf 213303))) (node (node (lf 8194894349) (lf 13218604936208) (lf 8194894349) (lf 8194894349)) (node (lf 5660817893911712794) (lf 34156400680) (lf 5660817893911712794) (lf 5660817893911712794)) (node (lf 60657319) (lf 16383598976038) (lf 60657319) (lf 60657319)) (node (lf 199021) (lf 8316588406111252) (lf 199021) (lf 199021)))) (node (node (node (lf 52252295) (lf 26894700572) (lf 13078997000230) (lf 52252295)) (node (lf 6587435529) (lf 14588952212504) (lf 6587435529) (lf 6587435529)) (node (lf 8177644761352328) (lf 28504533050) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 17075377129684) (lf 16386429344872) (lf 17075377129684) (lf 17075377129684))) (node (node (lf 14041896524420) (lf 12531146714164) (lf 8175856285416508) (lf 14041896524420)) (node (lf 16243074880652) (lf 50361372) (lf 16243074880652) (lf 16243074880652)) (node (lf 42519) (lf 15344344246284) (lf 42519) (lf 42519)) (node (lf 208141) (lf 5850382732893196) (lf 208141) (lf 208141))) (node (node (lf 14592727393412) (lf 34145404494) (lf 14592727393412) (lf 14592727393412)) (node (lf 25414690453) (lf 17482168965150) (lf 25414690453) (lf 25414690453)) (node (lf 118501) (lf 29974151206) (lf 118501) (lf 118501)) (node (lf 202053) (lf 11701382566926) (lf 202053) (lf 202053))) (node (node (lf 25677344399) (lf 17482165295120) (lf 25677344399) (lf 25677344399)) (node (lf 16545335) (lf 14044588185644) (lf 16545335) (lf 16545335)) (node (lf 33481411273) (lf 16247771682858) (lf 33481411273) (lf 33481411273)) (node (lf 212349) (lf 22858981418) (lf 212349) (lf 212349))))) (node (node (node (node (lf 83589) (lf 14594739316752) (lf 31985818680) (lf 83589)) (node (lf 85667) (lf 6344065068055576) (lf 85667) (lf 85667)) (node (lf 35395) (lf 25817019444) (lf 35395) (lf 35395)) (node (lf 61707947) (lf 28366630962) (lf 61707947) (lf 61707947))) (node (node (lf 27022144137) (lf 13765814292510) (lf 13491852304426) (lf 27022144137)) (node (lf 15489579) (lf 34156392472) (lf 15489579) (lf 15489579)) (node (lf 31863442061) (lf 34144878668) (lf 31863442061) (lf 31863442061)) (node (lf 17144231350488) (lf 10188750858248) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 6581132813) (lf 14044993460278) (lf 6581132813) (lf 6581132813)) (node (lf 29130255) (lf 33341614108) (lf 29130255) (lf 29130255)) (node (lf 45653) (lf 14521858541582) (lf 45653) (lf 45653)) (node (lf 220445) (lf 11426236222476) (lf 220445) (lf 220445))) (node (node (lf 11960332821) (lf 25807566864) (lf 11960332821) (lf 11960332821)) (node (lf 5586648824694721558) (lf 12529508576296) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 28625477) (lf 14525085546532) (lf 28625477) (lf 28625477)) (node (lf 217429) (lf 12940775290900) (lf 217429) (lf 217429)))) (node (node (node (lf 18092549) (lf 21917365272) (lf 22026412068) (lf 18092549)) (node (lf 6345029317903492) (lf 6345027140737048) (lf 6345029317903492) (lf 6345029317903492)) (node (lf 30791797381) (lf 7473267276291124) (lf 30791797381) (lf 30791797381)) (node (lf 66969319) (lf 31733897272) (lf 66969319) (lf 66969319))) (node (node (lf 40705675) (lf 13424769657896) (lf 13080607614000) (lf 40705675)) (node (lf 14641550885) (lf 25813864476) (lf 14641550885) (lf 14641550885)) (node (lf 105105) (lf 15343537888264) (lf 105105) (lf 105105)) (node (lf 26129806186556) (lf 5992768952880136) (lf 26129806186556) (lf 26129806186556))) (node (node (lf 42279561) (lf 28505319482) (lf 42279561) (lf 42279561)) (node (lf 32662973107) (lf 7470927861274654) (lf 32662973107) (lf 32662973107)) (node (lf 114397) (lf 15971275821070) (lf 114397) (lf 114397)) (node (lf 204075) (lf 13075507339276) (lf 204075) (lf 204075))) (node (node (lf 14864921995400) (lf 7470651104317456) (lf 14864921995400) (lf 14864921995400)) (node (lf 21448141334568) (lf 34141720616) (lf 21448141334568) (lf 21448141334568)) (node (lf 118375) (lf 28363485222) (lf 118375) (lf 118375)) (node (lf 220075) (lf 13076581081108) (lf 220075) (lf 220075)))) (node (node (node (lf 51726981) (lf 26217568284) (lf 6697971986495524) (lf 51726981)) (node (lf 86569) (lf 7471476811786264) (lf 86569) (lf 86569)) (node (lf 11547632701049924) (lf 17481638383670) (lf 11547632701049924) (lf 11547632701049924)) (node (lf 65922739) (lf 16247776925758) (lf 65922739) (lf 65922739))) (node (node (lf 4830535840238408708) (lf 26217575468) (lf 16791473516594) (lf 4830535840238408708)) (node (lf 23264578189) (lf 12531118139420) (lf 23264578189) (lf 23264578189)) (node (lf 32941386437) (lf 14525346642952) (lf 32941386437) (lf 32941386437)) (node (lf 207763) (lf 16785836367880) (lf 207763) (lf 207763))) (node (node (lf 4974933052512019460) (lf 66683043) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 15717393957) (lf 14589757518878) (lf 15717393957) (lf 15717393957)) (node (lf 130783) (lf 28358766612) (lf 130783) (lf 130783)) (node (lf 205113) (lf 11703823127566) (lf 205113) (lf 205113))) (node (node (lf 19524392069132) (lf 25807582224) (lf 19524392069132) (lf 19524392069132)) (node (lf 8202770973) (lf 17066634537004) (lf 8202770973) (lf 8202770973)) (node (lf 24753131276328) (lf 28364529706) (lf 24753131276328) (lf 24753131276328)) (node (lf 209261) (lf 22053675044) (lf 209261) (lf 209261)))) (node (node (node (lf 9804456457) (lf 28505319452) (lf 12254361707558) (lf 9804456457)) (node (lf 14103628297) (lf 14044582942744) (lf 14103628297) (lf 14103628297)) (node (lf 5948486421909898250) (lf 33338462266) (lf 5948486421909898250) (lf 5948486421909898250)) (node (lf 16868812368052) (lf 16799283079276) (lf 16868812368052) (lf 16868812368052))) (node (node (lf 10611335695) (lf 25817073204) (lf 8176268602279996) (lf 10611335695)) (node (lf 12867087) (lf 65041436) (lf 12867087) (lf 12867087)) (node (lf 111315) (lf 14522663326732) (lf 111315) (lf 111315)) (node (lf 198933) (lf 5991532539160588) (lf 198933) (lf 198933))) (node (node (lf 14430743) (lf 34146977364) (lf 14430743) (lf 14430743)) (node (lf 32930883221) (lf 17483242711070) (lf 32930883221) (lf 32930883221)) (node (lf 117411) (lf 55394360) (lf 117411) (lf 117411)) (node (lf 211273) (lf 6626913094231054) (lf 211273) (lf 211273))) (node (node (lf 7824008820894862) (lf 34156388368) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 25954184863) (lf 34141722668) (lf 25954184863) (lf 25954184863)) (node (lf 65393321) (lf 16797527500842) (lf 65393321) (lf 65393321)) (node (lf 13420736819216) (lf 13491876431914) (lf 13420736819216) (lf 13420736819216))))) (node (node (node (node (lf 83591) (lf 21917349912) (lf 16792827258940) (lf 83591)) (node (lf 5262036981152760836) (lf 17063676492824) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 100933) (lf 34138518580) (lf 100933) (lf 100933)) (node (lf 12814616116631596) (lf 14526162962482) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 7048439726935172) (lf 14182426123294) (lf 6697285597029418) (lf 7048439726935172)) (node (lf 23130358922) (lf 12528165338140) (lf 23130358922) (lf 23130358922)) (node (lf 22967089927182) (lf 66711744) (lf 22967089927182) (lf 22967089927182)) (node (lf 33484820696) (lf 12253577372680) (lf 33484820696) (lf 33484820696))) (node (node (lf 18698144586764) (lf 14594749278262) (lf 18698144586764) (lf 18698144586764)) (node (lf 12868113) (lf 6344753068134430) (lf 12868113) (lf 12868113)) (node (lf 45593) (lf 14522663851022) (lf 45593) (lf 45593)) (node (lf 218399) (lf 6274519346467852) (lf 218399) (lf 218399))) (node (node (lf 5047131659050690568) (lf 34129066000) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 33201942183) (lf 17066901924904) (lf 33201942183) (lf 33201942183)) (node (lf 26511909) (lf 15971281588260) (lf 26511909) (lf 26511909)) (node (lf 218455) (lf 6696320571557908) (lf 218455) (lf 218455)))) (node (node (node (lf 9710085) (lf 13770107686936) (lf 16239836553252) (lf 9710085)) (node (lf 8034429470852228) (lf 7048714587756568) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 8036632260609156) (lf 17483248478260) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 34288291535) (lf 32807643192) (lf 34288291535) (lf 34288291535))) (node (node (lf 53302923) (lf 26222874664) (lf 25517649968) (lf 53302923)) (node (lf 8200149541) (lf 33330057244) (lf 8200149541) (lf 8200149541)) (node (lf 43603) (lf 15346490689544) (lf 43603) (lf 43603)) (node (lf 34290392767) (lf 6696456399899656) (lf 34290392767) (lf 34290392767))) (node (node (lf 40708755) (lf 66684474) (lf 40708755) (lf 40708755)) (node (lf 8527149196461202) (lf 12390727444510) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 114379) (lf 16383592684558) (lf 114379) (lf 114379)) (node (lf 203057) (lf 16374054805516) (lf 203057) (lf 203057))) (node (node (lf 7616011) (lf 13217262753808) (lf 7616011) (lf 7616011)) (node (lf 8471737899) (lf 17481634713640) (lf 8471737899) (lf 8471737899)) (node (lf 31247911) (lf 15349719791654) (lf 31247911) (lf 31247911)) (node (lf 202083) (lf 8597238751192084) (lf 202083) (lf 202083)))) (node (node (node (lf 10231303) (lf 24470383644) (lf 8386821859342372) (lf 10231303)) (node (lf 14103629349) (lf 13218607033368) (lf 14103629349) (lf 14103629349)) (node (lf 52792969) (lf 7473267544726582) (lf 52792969) (lf 52792969)) (node (lf 13096641922902068) (lf 15972900589636) (lf 13096641922902068) (lf 13096641922902068))) (node (node (lf 23257750149) (lf 13770112929836) (lf 6909217538604082) (lf 23257750149)) (node (lf 31855040141) (lf 14592710305820) (lf 31855040141) (lf 31855040141)) (node (lf 7755433910044820) (lf 15972884860936) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 220423) (lf 6697968228399112) (lf 220423) (lf 220423))) (node (node (lf 28628560531) (lf 14595423774792) (lf 28628560531) (lf 28628560531)) (node (lf 15719494197) (lf 14594340333598) (lf 15719494197) (lf 15719494197)) (node (lf 54885) (lf 14526155098132) (lf 54885) (lf 54885)) (node (lf 212283) (lf 12940773718030) (lf 212283) (lf 212283))) (node (node (lf 19662099985422) (lf 13769702936592) (lf 19662099985422) (lf 19662099985422)) (node (lf 16017949) (lf 7471616935095340) (lf 16017949) (lf 16017949)) (node (lf 24753130737704) (lf 14525087119402) (lf 24753130737704) (lf 24753130737704)) (node (lf 205173) (lf 15964972306468) (lf 205173) (lf 205173)))) (node (node (node (lf 4758337232222555140) (lf 11566791020574) (lf 13078997004326) (lf 4758337232222555140)) (node (lf 14107824649) (lf 34141712408) (lf 14107824649) (lf 14107824649)) (node (lf 105037) (lf 34144819258) (lf 105037) (lf 105037)) (node (lf 31247927) (lf 5990982246471688) (lf 31247927) (lf 31247927))) (node (node (lf 20717063) (lf 14182431890484) (lf 8389848737566780) (lf 20717063)) (node (lf 29123111) (lf 27699223580) (lf 29123111) (lf 29123111)) (node (lf 111255) (lf 29967282188) (lf 111255) (lf 111255)) (node (lf 206101) (lf 11703822603276) (lf 206101) (lf 206101))) (node (node (lf 40185479) (lf 6062176698642448) (lf 40185479) (lf 40185479)) (node (lf 32930876053) (lf 11842313803816) (lf 32930876053) (lf 32930876053)) (node (lf 124651) (lf 31197053032) (lf 124651) (lf 124651)) (node (lf 221513) (lf 16374323245070) (lf 221513) (lf 221513))) (node (node (lf 25946308241) (lf 12389920552984) (lf 25946308241) (lf 25946308241)) (node (lf 25819966622) (lf 7473128763594796) (lf 25819966622) (lf 25819966622)) (node (lf 120427) (lf 58486832) (lf 120427) (lf 120427)) (node (lf 11564209948176) (lf 16790411339818) (lf 11564209948176) (lf 11564209948176)))))) (node (node (node (node (node (lf 5639) (lf 13424763366416) (lf 31180509232) (lf 5639)) (node (lf 13215790084240) (lf 14039194286104) (lf 13215790084240) (lf 13215790084240)) (node (lf 25954187937) (lf 17070929520684) (lf 25954187937) (lf 25954187937)) (node (lf 62773995) (lf 29981968432) (lf 62773995) (lf 62773995))) (node (node (lf 22720877191) (lf 13424498599966) (lf 8316453383075878) (lf 22720877191)) (node (lf 22726396040) (lf 17069850531864) (lf 22726396040) (lf 22726396040)) (node (lf 22829382013964) (lf 34146920506) (lf 22829382013964) (lf 22829382013964)) (node (lf 66973427) (lf 5991119685426184) (lf 66973427) (lf 66973427))) (node (node (lf 7258857692533894) (lf 34142513204) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 11292175) (lf 33338462236) (lf 11292175) (lf 11292175)) (node (lf 126687) (lf 15350786721804) (lf 126687) (lf 126687)) (node (lf 218393) (lf 16789063919628) (lf 218393) (lf 218393))) (node (node (lf 48053911) (lf 17475185946640) (lf 48053911) (lf 48053911)) (node (lf 16792832788628) (lf 6415947788740648) (lf 16792832788628) (lf 16792832788628)) (node (lf 8530729332999330) (lf 15346766466084) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 210255) (lf 8386818906552334) (lf 210255) (lf 210255)))) (node (node (node (lf 83603) (lf 11565290770456) (lf 8174203796737060) (lf 83603)) (node (lf 24338846373) (lf 11565288411160) (lf 24338846373) (lf 24338846373)) (node (lf 5840189336398889988) (lf 7261748725321780) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 62245549) (lf 28369254456) (lf 62245549) (lf 62245549))) (node (node (lf 7084555) (lf 34142501918) (lf 6909079025907754) (lf 7084555)) (node (lf 88621) (lf 14589757504540) (lf 88621) (lf 88621)) (node (lf 8389164117101710) (lf 17483254769740) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 66975467) (lf 16239307053064) (lf 66975467) (lf 66975467))) (node (node (lf 38084237) (lf 51216442) (lf 38084237) (lf 38084237)) (node (lf 7933290003) (lf 7259546749259806) (lf 7933290003) (lf 7933290003)) (node (lf 65385161) (lf 29967806478) (lf 65385161) (lf 65385161)) (node (lf 204069) (lf 8174475453420556) (lf 204069) (lf 204069))) (node (node (lf 21649238665) (lf 7469963909544976) (lf 21649238665) (lf 21649238665)) (node (lf 16930540702870) (lf 33330066472) (lf 16930540702870) (lf 16930540702870)) (node (lf 64346853) (lf 16385209064484) (lf 64346853) (lf 64346853)) (node (lf 221531) (lf 11702187873300) (lf 221531) (lf 221531)))) (node (node (node (lf 43324037) (lf 33337192472) (lf 6697284791723044) (lf 43324037)) (node (lf 31052354215) (lf 17477872408600) (lf 31052354215) (lf 31052354215)) (node (lf 60658375) (lf 34139042870) (lf 60658375) (lf 60658375)) (node (lf 121577) (lf 15972898492476) (lf 121577) (lf 121577))) (node (node (lf 6047408653) (lf 34135426600) (lf 13494268229680) (lf 6047408653)) (node (lf 14642600461) (lf 25814915100) (lf 14642600461) (lf 14642600461)) (node (lf 109141) (lf 28355616776) (lf 109141) (lf 109141)) (node (lf 8989227831901374) (lf 8385581150655496) (lf 8989227831901374) (lf 8989227831901374))) (node (node (lf 11416119827) (lf 27699267150) (lf 11416119827) (lf 11416119827)) (node (lf 7664330277) (lf 12528166399006) (lf 7664330277) (lf 7664330277)) (node (lf 108187) (lf 14521860114452) (lf 108187) (lf 108187)) (node (lf 207155) (lf 6909074999375884) (lf 207155) (lf 207155))) (node (node (lf 41760395) (lf 7471475738044432) (lf 41760395) (lf 41760395)) (node (lf 5660817894048293914) (lf 17482440023080) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 61197991) (lf 15972892725286) (lf 61197991) (lf 61197991)) (node (lf 204137) (lf 8597925945964564) (lf 204137) (lf 204137)))) (node (node (node (lf 52236935) (lf 50415132) (lf 12254360133670) (lf 52236935)) (node (lf 14107824679) (lf 13764315345944) (lf 14107824679) (lf 14107824679)) (node (lf 31325522569) (lf 34156407862) (lf 31325522569) (lf 31325522569)) (node (lf 33484556981) (lf 16795923703876) (lf 33484556981) (lf 33484556981))) (node (node (lf 7189451020506244) (lf 33337202732) (lf 16243057784888) (lf 7189451020506244)) (node (lf 12942525941900) (lf 14592978742300) (lf 12942525941900) (lf 12942525941900)) (node (lf 45639) (lf 16795907975176) (lf 45639) (lf 45639)) (node (lf 199949) (lf 8597924335351816) (lf 199949) (lf 199949))) (node (node (lf 12389946041476) (lf 33339573836) (lf 12389946041476) (lf 12389946041476)) (node (lf 15717386773) (lf 17481632092190) (lf 15717386773) (lf 15717386773)) (node (lf 54851) (lf 16795911120916) (lf 54851) (lf 54851)) (node (lf 209815) (lf 6626088460504078) (lf 209815) (lf 209815))) (node (node (lf 25677872791) (lf 7472850127589392) (lf 25677872791) (lf 25677872791)) (node (lf 50428588) (lf 33331115052) (lf 50428588) (lf 50428588)) (node (lf 31333388969) (lf 15350794586154) (lf 31333388969) (lf 31333388969)) (node (lf 199555) (lf 22322114598) (lf 199555) (lf 199555))))) (node (node (node (node (lf 69253) (lf 13770105589776) (lf 23932727346) (lf 69253)) (node (lf 22051) (lf 34131163160) (lf 22051) (lf 22051)) (node (lf 50691232) (lf 7471618008837172) (lf 50691232) (lf 50691232)) (node (lf 62772939) (lf 31999188016) (lf 62772939) (lf 62772939))) (node (node (lf 22722978441) (lf 26213905438) (lf 22831718442) (lf 22722978441)) (node (lf 31182900360) (lf 17482435828760) (lf 31182900360) (lf 31182900360)) (node (lf 58038925) (lf 34143830088) (lf 58038925) (lf 58038925)) (node (lf 64868023) (lf 6624438387743752) (lf 64868023) (lf 64868023))) (node (node (lf 14177456166022) (lf 26222881846) (lf 14177456166022) (lf 14177456166022)) (node (lf 29120015) (lf 34144819228) (lf 29120015) (lf 29120015)) (node (lf 126615) (lf 14519711049742) (lf 126615) (lf 126615)) (node (lf 215325) (lf 6696319497816076) (lf 215325) (lf 215325))) (node (node (lf 7656975893) (lf 12388846811152) (lf 7656975893) (lf 7656975893)) (node (lf 15986880051) (lf 7471478959269928) (lf 15986880051) (lf 15986880051)) (node (lf 27576901) (lf 14523743364132) (lf 27576901) (lf 27576901)) (node (lf 211285) (lf 11703824700436) (lf 211285) (lf 211285)))) (node (node (node (lf 3412485) (lf 12391423174680) (lf 6696735035905060) (lf 3412485)) (node (lf 30783394469) (lf 7470652178059288) (lf 30783394469) (lf 30783394469)) (node (lf 30791801541) (lf 7473129837336628) (lf 30791801541) (lf 30791801541)) (node (lf 122479) (lf 31193878584) (lf 122479) (lf 122479))) (node (node (lf 40704651) (lf 12392071981096) (lf 8597928898754602) (lf 40704651)) (node (lf 14642600491) (lf 12392068042780) (lf 14642600491) (lf 14642600491)) (node (lf 106129) (lf 58540115) (lf 106129) (lf 106129)) (node (lf 59965) (lf 11288262494216) (lf 59965) (lf 59965))) (node (node (lf 21647137417) (lf 27691621434) (lf 21647137417) (lf 21647137417)) (node (lf 5516420680164066322) (lf 6345027946043422) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 38427) (lf 15349981936654) (lf 38427) (lf 38427)) (node (lf 202023) (lf 12250870472716) (lf 202023) (lf 202023))) (node (node (lf 14864921996436) (lf 11564214669328) (lf 14864921996436) (lf 14864921996436)) (node (lf 7664849433) (lf 14182026091560) (lf 7664849433) (lf 7664849433)) (node (lf 64342693) (lf 28363481126) (lf 64342693) (lf 64342693)) (node (lf 215393) (lf 12251944214548) (lf 215393) (lf 215393)))) (node (node (node (lf 51714693) (lf 22591328284) (lf 13078728568868) (lf 51714693)) (node (lf 15828072088710) (lf 7049264343574552) (lf 15828072088710) (lf 15828072088710)) (node (lf 9816541705) (lf 34141727798) (lf 9816541705) (lf 9816541705)) (node (lf 65923827) (lf 16797532219452) (lf 65923827) (lf 65923827))) (node (node (lf 4829408839209325572) (lf 12530072972332) (lf 16792815695920) (lf 4829408839209325572)) (node (lf 14645746189) (lf 14591636559900) (lf 14645746189) (lf 14645746189)) (node (lf 11970669802988564) (lf 29966233608) (lf 11970669802988564) (lf 11970669802988564)) (node (lf 204035) (lf 13487288901640) (lf 204035) (lf 204035))) (node (node (lf 11422413333) (lf 65110179) (lf 11422413333) (lf 11422413333)) (node (lf 8201201173) (lf 25811252254) (lf 8201201173) (lf 8201201173)) (node (lf 58043085) (lf 28358762516) (lf 58043085) (lf 58043085)) (node (lf 198969) (lf 8597924872222732) (lf 198969) (lf 198969))) (node (node (lf 19520230533132) (lf 7471613176998928) (lf 19520230533132) (lf 19520230533132)) (node (lf 96829) (lf 13218343839788) (lf 96829) (lf 96829)) (node (lf 8671741968485542) (lf 16385209588774) (lf 8671741968485542) (lf 8671741968485542)) (node (lf 200045) (lf 8598063384919060) (lf 200045) (lf 200045)))) (node (node (node (lf 70153) (lf 27431573532) (lf 15965226033190) (lf 70153)) (node (lf 14105727525) (lf 33325872152) (lf 14105727525) (lf 14105727525)) (node (lf 20748875) (lf 65110074) (lf 20748875) (lf 20748875)) (node (lf 17075377129652) (lf 16798749354088) (lf 17075377129652) (lf 17075377129652))) (node (node (lf 73231) (lf 13424772803636) (lf 8316593774820412) (lf 73231)) (node (lf 16243074877580) (lf 26862449692) (lf 16243074877580) (lf 16243074877580)) (node (lf 36375) (lf 29972568076) (lf 36375) (lf 36375)) (node (lf 211217) (lf 9776968768524) (lf 211217) (lf 211217))) (node (node (lf 14592728181380) (lf 33341654612) (lf 14592728181380) (lf 14592728181380)) (node (lf 32932981427) (lf 17070120541214) (lf 32932981427) (lf 32932981427)) (node (lf 120549) (lf 28364587050) (lf 120549) (lf 120549)) (node (lf 204101) (lf 6626363338413070) (lf 204101) (lf 204101))) (node (node (lf 7821947101064334) (lf 17070116871184) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 8471211551) (lf 14182027140140) (lf 8471211551) (lf 8471211551)) (node (lf 33481411241) (lf 16383600024618) (lf 33481411241) (lf 33481411241)) (node (lf 213919) (lf 12254925841450) (lf 213919) (lf 213919))))) (node (node (node (node (lf 99973) (lf 33328799760) (lf 15968193531964) (lf 99973)) (node (lf 87715) (lf 6414433812757528) (lf 87715) (lf 87715)) (node (lf 101059) (lf 14180391875636) (lf 101059) (lf 101059)) (node (lf 8812479994762410) (lf 15349722937394) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 5921439234722948) (lf 13770109259806) (lf 16240641859626) (lf 5921439234722948)) (node (lf 28079659) (lf 11566088993820) (lf 28079659) (lf 28079659)) (node (lf 8318657665534092) (lf 33340096590) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 33484826856) (lf 6624850704607240) (lf 33484826856) (lf 33484826856))) (node (node (lf 6581132809) (lf 14180682603574) (lf 6581132809) (lf 6581132809)) (node (lf 10629947431865358) (lf 34146920476) (lf 10629947431865358) (lf 10629947431865358)) (node (lf 23374409) (lf 15346492262414) (lf 23374409) (lf 23374409)) (node (lf 210207) (lf 6626088192068620) (lf 210207) (lf 210207))) (node (node (lf 9855475836790792) (lf 14175560022032) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 5588619561984091174) (lf 13218611227688) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 28625445) (lf 15349719267364) (lf 28625445) (lf 28625445)) (node (lf 218453) (lf 13078214245396) (lf 218453) (lf 218453)))) (node (node (node (lf 5511685) (lf 26212332568) (lf 12941289087012) (lf 5511685)) (node (lf 8034429471640226) (lf 6415395885439000) (lf 8034429471640226) (lf 8034429471640226)) (node (lf 8036632798268098) (lf 17070126308404) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 62770895) (lf 31999188024) (lf 62770895) (lf 62770895))) (node (node (lf 44899979) (lf 22591337512) (lf 16241715602480) (lf 44899979)) (node (lf 8199099917) (lf 13766462820380) (lf 8199099917) (lf 8199099917)) (node (lf 103057) (lf 14519709476872) (lf 103057) (lf 103057)) (node (lf 34291445487) (lf 11425699351560) (lf 34291445487) (lf 34291445487))) (node (node (lf 11014615144584) (lf 65095226) (lf 11014615144584) (lf 11014615144584)) (node (lf 32662447763) (lf 17065557121054) (lf 32662447763) (lf 32662447763)) (node (lf 113363) (lf 15972886433806) (lf 113363) (lf 113363)) (node (lf 216365) (lf 13487825772556) (lf 216365) (lf 216365))) (node (node (lf 79387) (lf 17065016578064) (lf 79387) (lf 79387)) (node (lf 10981448363298840) (lf 7191378370007080) (lf 10981448363298840) (lf 10981448363298840)) (node (lf 29151847) (lf 29974097958) (lf 29151847) (lf 29151847)) (node (lf 221537) (lf 12251945788436) (lf 221537) (lf 221537)))) (node (node (node (lf 69127) (lf 24201947164) (lf 6909078220601380) (lf 69127)) (node (lf 6587436581) (lf 17066629294104) (lf 6587436581) (lf 6587436581)) (node (lf 11546531175368712) (lf 7473130105772086) (lf 11546531175368712) (lf 11546531175368712)) (node (lf 8813030826419378) (lf 16383605267518) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 4830535840239196676) (lf 25814976044) (lf 6697973865543730) (lf 4830535840239196676)) (node (lf 31855040165) (lf 24174422044) (lf 31855040165) (lf 31855040165)) (node (lf 32941386389) (lf 15349980363784) (lf 32941386389) (lf 32941386389)) (node (lf 208131) (lf 6626912288924680) (lf 208131) (lf 208131))) (node (node (lf 4974933053048890372) (lf 66682947) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 15717393941) (lf 33327445022) (lf 15717393941) (lf 15717393941)) (node (lf 114335) (lf 14525081352212) (lf 114335) (lf 114335)) (node (lf 207161) (lf 21512085518) (lf 207161) (lf 207161))) (node (node (lf 81439) (lf 14587878470672) (lf 81439) (lf 81439)) (node (lf 16021037) (lf 17478951397420) (lf 16021037) (lf 16021037)) (node (lf 12673603213496360) (lf 29975142442) (lf 12673603213496360) (lf 12673603213496360)) (node (lf 205711) (lf 12254120535076) (lf 205711) (lf 205711)))) (node (node (node (lf 9808650761) (lf 65095196) (lf 6626916315456550) (lf 9808650761)) (node (lf 7663276553) (lf 14182021897240) (lf 7663276553) (lf 7663276553)) (node (lf 61709003) (lf 34143768634) (lf 61709003) (lf 61709003)) (node (lf 17075373451444) (lf 16799286225004) (lf 17075373451444) (lf 17075373451444))) (node (node (lf 20718095) (lf 26222880820) (lf 8317006091683900) (lf 20718095)) (node (lf 29123115) (lf 66614300) (lf 29123115) (lf 29123115)) (node (lf 114393) (lf 15347297047564) (lf 114393) (lf 114393)) (node (lf 199957) (lf 10189285632012) (lf 199957) (lf 199957))) (node (node (lf 14433815) (lf 66711747) (lf 14433815) (lf 14433815)) (node (lf 25414683285) (lf 34156395550) (lf 25414683285) (lf 25414683285)) (node (lf 120551) (lf 58540088) (lf 120551) (lf 120551)) (node (lf 213321) (lf 8386131711779854) (lf 213321) (lf 213321))) (node (node (lf 7824008685366414) (lf 10878086297624) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 34276212407) (lf 7472853885685804) (lf 34276212407) (lf 34276212407)) (node (lf 61182633) (lf 28366627888) (lf 61182633) (lf 61182633)) (node (lf 26210220048) (lf 15965777612842) (lf 26210220048) (lf 26210220048))))) (node (node (node (node (lf 99975) (lf 26212317208) (lf 11429457447972) (lf 99975)) (node (lf 5263726381306497570) (lf 17475993353240) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 11428729413) (lf 14182029237300) (lf 11428729413) (lf 11428729413)) (node (lf 62248653) (lf 15971285258290) (lf 62248653) (lf 62248653))) (node (node (lf 7048439728771718) (lf 14590448019486) (lf 8315766725174314) (lf 7048439728771718)) (node (lf 31452124834) (lf 21221620764) (lf 31452124834) (lf 31452124834)) (node (lf 22967089925134) (lf 17070936860744) (lf 22967089925134) (lf 22967089925134)) (node (lf 33484296408) (lf 21510516744) (lf 33484296408) (lf 33484296408))) (node (node (lf 18698144586760) (lf 33337207862) (lf 18698144586760) (lf 18698144586760)) (node (lf 12866065) (lf 6415121812836382) (lf 12866065) (lf 12866065)) (node (lf 23368217) (lf 15347297571854) (lf 23368217) (lf 23368217)) (node (lf 220447) (lf 11701116228620) (lf 220447) (lf 220447))) (node (node (lf 9857679021583368) (lf 5921851526102032) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 13081309170838) (lf 17479218785320) (lf 13081309170838) (lf 13081309170838)) (node (lf 62247653) (lf 15972892200996) (lf 62247653) (lf 62247653)) (node (lf 221527) (lf 8596276678510612) (lf 221527) (lf 221527)))) (node (node (node (lf 18098693) (lf 14182424550424) (lf 16377276031012) (lf 18098693)) (node (lf 85543) (lf 7189452077160472) (lf 85543) (lf 85543)) (node (lf 8036632797480068) (lf 34156406836) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 17486886587598) (lf 14525360274492) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 7118946179815563) (lf 13770111881256) (lf 31165804592) (lf 7118946179815563)) (node (lf 6588484109) (lf 34135363612) (lf 6588484109) (lf 6588484109)) (node (lf 109267) (lf 14522125405192) (lf 109267) (lf 109267)) (node (lf 17557085609182) (lf 8174200038640648) (lf 17557085609182) (lf 17557085609182))) (node (node (lf 47000211) (lf 26893960776) (lf 47000211) (lf 47000211)) (node (lf 16654319568018) (lf 13218340169758) (lf 16654319568018) (lf 16654319568018)) (node (lf 128735) (lf 16385203297294) (lf 128735) (lf 128735)) (node (lf 207153) (lf 16786373238796) (lf 207153) (lf 207153))) (node (node (lf 15481371) (lf 17065553451024) (lf 15481371) (lf 15481371)) (node (lf 8202774059) (lf 7473128226723880) (lf 8202774059) (lf 8202774059)) (node (lf 27037223) (lf 14525354507302) (lf 27037223) (lf 27037223)) (node (lf 207203) (lf 12939141607444) (lf 207203) (lf 207203)))) (node (node (node (lf 4722237929827078151) (lf 26220194844) (lf 8597928093448228) (lf 4722237929827078151)) (node (lf 7663276583) (lf 7471614250740760) (lf 7663276583) (lf 7663276583)) (node (lf 31325523593) (lf 17070126832694) (lf 31325523593) (lf 31325523593)) (node (lf 33484564181) (lf 16246167885892) (lf 33484564181) (lf 33484564181))) (node (node (lf 27560059533) (lf 14591657289772) (lf 8316592432643122) (lf 27560059533)) (node (lf 25412586125) (lf 33333209116) (lf 25412586125) (lf 25412586125)) (node (lf 8600134121530516) (lf 16246152157192) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 198921) (lf 6909074462504968) (lf 198921) (lf 198921))) (node (node (lf 28635900563) (lf 33338525256) (lf 28635900563) (lf 28635900563)) (node (lf 7664323093) (lf 33336409118) (lf 7664323093) (lf 7664323093)) (node (lf 58981) (lf 15971277393940) (lf 58981) (lf 58981)) (node (lf 217403) (lf 13078212672526) (lf 217403) (lf 217403))) (node (node (lf 19662099983374) (lf 14182019800080) (lf 19662099983374) (lf 19662099983374)) (node (lf 16013853) (lf 17066902973484) (lf 16013853) (lf 16013853)) (node (lf 65393383) (lf 15349720840234) (lf 65393383) (lf 65393383)) (node (lf 207221) (lf 16239850215460) (lf 207221) (lf 207221)))) (node (node (node (lf 4758337233296296964) (lf 13422887981086) (lf 15965226037286) (lf 4758337233296296964)) (node (lf 22726658697) (lf 7472851201331224) (lf 22726658697) (lf 22726658697)) (node (lf 14649955853) (lf 14596199980090) (lf 14649955853) (lf 14649955853)) (node (lf 65400563) (lf 9638992943112) (lf 65400563) (lf 65400563))) (node (node (lf 20725263) (lf 14592731031604) (lf 8390123615475772) (lf 20725263)) (node (lf 16540175) (lf 28504533020) (lf 16540175) (lf 16540175)) (node (lf 108231) (lf 14525079255052) (lf 108231) (lf 108231)) (node (lf 208149) (lf 21511561228) (lf 208149) (lf 208149))) (node (node (lf 48050839) (lf 6343651677450256) (lf 48050839) (lf 48050839)) (node (lf 12943601780884) (lf 13217269045288) (lf 12943601780884) (lf 12943601780884)) (node (lf 120515) (lf 31733923948) (lf 120515) (lf 120515)) (node (lf 209227) (lf 6697969033705486) (lf 209227) (lf 209227))) (node (node (lf 25946305169) (lf 12527360030744) (lf 25946305169) (lf 25946305169)) (node (lf 34141732534) (lf 17069855774764) (lf 34141732534) (lf 34141732534)) (node (lf 29153899) (lf 28369254448) (lf 29153899) (lf 29153899)) (node (lf 13422884311056) (lf 23932724272) (lf 13422884311056) (lf 13422884311056)))))) (node (node (node (node (node (lf 9735) (lf 21915268112) (lf 31717382192) (lf 9735)) (node (lf 25812086928) (lf 14176633763864) (lf 25812086928) (lf 25812086928)) (node (lf 25953925280) (lf 17483246381100) (lf 25953925280) (lf 25953925280)) (node (lf 65919723) (lf 31197024304) (lf 65919723) (lf 65919723))) (node (node (lf 22722974343) (lf 12528863702046) (lf 8386822127777830) (lf 22722974343)) (node (lf 31182900388) (lf 17482167392280) (lf 31182900388) (lf 31182900388)) (node (lf 53843597) (lf 66711610) (lf 53843597) (lf 53843597)) (node (lf 64874167) (lf 9776431897608) (lf 64874167) (lf 64874167))) (node (node (lf 14175577117830) (lf 24470385718) (lf 14175577117830) (lf 14175577117830)) (node (lf 29120039) (lf 34143768604) (lf 29120039) (lf 29120039)) (node (lf 114327) (lf 15972885909516) (lf 114327) (lf 114327)) (node (lf 220441) (lf 5992632050796556) (lf 220441) (lf 220441))) (node (node (lf 48049799) (lf 10877012555792) (lf 48049799) (lf 48049799)) (node (lf 93751) (lf 12392069621800) (lf 93751) (lf 93751)) (node (lf 117349) (lf 14522669618212) (lf 117349) (lf 117349)) (node (lf 213327) (lf 8597925140658190) (lf 213327) (lf 213327)))) (node (node (node (lf 99987) (lf 13422886408216) (lf 11704335356964) (lf 99987)) (node (lf 23264053893) (lf 13216727978008) (lf 23264053893) (lf 23264053893)) (node (lf 5840189336935760900) (lf 7472854959427636) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 62233261) (lf 29979867192) (lf 62233261) (lf 62233261))) (node (node (lf 11278859) (lf 11842341328936) (lf 8175716430542890) (lf 11278859)) (node (lf 6588487205) (lf 33327430684) (lf 6588487205) (lf 6588487205)) (node (lf 54368969) (lf 34156419148) (lf 54368969) (lf 54368969)) (node (lf 34157225194) (lf 16789062871048) (lf 34157225194) (lf 34157225194))) (node (node (lf 21647138441) (lf 26886311994) (lf 21647138441) (lf 21647138441)) (node (lf 15449482771) (lf 7470652983365662) (lf 15449482771) (lf 15449482771)) (node (lf 56988313) (lf 14525079779342) (lf 56988313) (lf 56988313)) (node (lf 207141) (lf 8315212942824460) (lf 207141) (lf 207141))) (node (node (lf 29165431433) (lf 17063674395664) (lf 29165431433) (lf 29165431433)) (node (lf 8668436843023510) (lf 34135372840) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 62245573) (lf 16795915315236) (lf 62245573) (lf 62245573)) (node (lf 207763) (lf 6274520420209684) (lf 207763) (lf 207763)))) (node (node (node (lf 51712645) (lf 34142498840) (lf 8315765919867940) (lf 51712645)) (node (lf 31052353159) (lf 6415945641256984) (lf 31052353159) (lf 31052353159)) (node (lf 60661447) (lf 13769712898102) (lf 60661447) (lf 60661447)) (node (lf 62511336) (lf 16246165788732) (lf 62511336) (lf 62511336))) (node (node (lf 10342375949) (lf 34142507048) (lf 15968178829360) (lf 10342375949)) (node (lf 8199096845) (lf 13766999693340) (lf 8199096845) (lf 8199096845)) (node (lf 15725791765) (lf 29966229512) (lf 15725791765) (lf 15725791765)) (node (lf 197891) (lf 18268315656) (lf 197891) (lf 197891))) (node (node (lf 7121154581) (lf 27700068430) (lf 7121154581) (lf 7121154581)) (node (lf 7664330261) (lf 7471615056047134) (lf 7664330261) (lf 7664330261)) (node (lf 128715) (lf 14522128550932) (lf 128715) (lf 128715)) (node (lf 208179) (lf 8175712404011020) (lf 208179) (lf 208179))) (node (node (lf 21247108234) (lf 17066627196944) (lf 21247108234) (lf 21247108234)) (node (lf 5660817894048289818) (lf 17070928472104) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 62770855) (lf 16246160021542) (lf 62770855) (lf 62770855)) (node (lf 207209) (lf 6909213512072212) (lf 207209) (lf 207209)))) (node (node (node (lf 43851399) (lf 50365980) (lf 22294847526) (lf 43851399)) (node (lf 14103629321) (lf 14039194301464) (lf 14103629321) (lf 14103629321)) (node (lf 56988297) (lf 26893914170) (lf 56988297) (lf 56988297)) (node (lf 33484548789) (lf 16248990390376) (lf 33484548789) (lf 33484548789))) (node (node (lf 14041896524426) (lf 34136475180) (lf 16380497262648) (lf 14041896524426)) (node (lf 16243074880676) (lf 33333734428) (lf 16243074880676) (lf 16243074880676)) (node (lf 45591) (lf 9776977943564) (lf 45591) (lf 45591)) (node (lf 203021) (lf 8386955540200456) (lf 203021) (lf 203021))) (node (node (lf 14588969297028) (lf 14596229081166) (lf 14588969297028) (lf 14588969297028)) (node (lf 5552520258781471764) (lf 7473126884546590) (lf 5552520258781471764) (lf 5552520258781471764)) (node (lf 58947) (lf 29973626916) (lf 58947) (lf 58947)) (node (lf 222127) (lf 6696457205206030) (lf 222127) (lf 222127))) (node (node (lf 25677872783) (lf 17481628422160) (lf 25677872783) (lf 25677872783)) (node (lf 49637548) (lf 34136421420) (lf 49637548) (lf 49637548)) (node (lf 65393381) (lf 15971283161130) (lf 65393381) (lf 65393381)) (node (lf 201607) (lf 12941583743014) (lf 201607) (lf 201607))))) (node (node (node (node (lf 71301) (lf 14182422453264) (lf 25274906680) (lf 71301)) (node (lf 26147) (lf 5921852599843864) (lf 26147) (lf 26147)) (node (lf 50690208) (lf 17066905070644) (lf 50690208) (lf 50690208)) (node (lf 62772907) (lf 32002333744) (lf 62772907) (lf 62772907))) (node (node (lf 27017945737) (lf 25812614174) (lf 12942094393386) (lf 27017945737)) (node (lf 31182899336) (lf 17070924277784) (lf 31182899336) (lf 31182899336)) (node (lf 62233229) (lf 14595959859276) (lf 62233229) (lf 62233229)) (node (lf 33485089513) (lf 6694807132445704) (lf 33485089513) (lf 33485089513))) (node (node (lf 74257) (lf 13768365740086) (lf 74257) (lf 74257)) (node (lf 29130279) (lf 33340038172) (lf 29130279) (lf 29130279)) (node (lf 8670640303869078) (lf 15344344770574) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 217373) (lf 8314800625960972) (lf 217373) (lf 217373))) (node (node (lf 7656975881) (lf 12526286288912) (lf 7656975881) (lf 7656975881)) (node (lf 8470687271) (lf 17066633488424) (lf 8470687271) (lf 8470687271)) (node (lf 27576869) (lf 28362960932) (lf 27576869) (lf 27576869)) (node (lf 212309) (lf 21513658388) (lf 212309) (lf 212309)))) (node (node (node (lf 5509637) (lf 12528862129176) (lf 8315216164049956) (lf 5509637)) (node (lf 24338844293) (lf 17065018675224) (lf 24338844293) (lf 24338844293)) (node (lf 28642216581) (lf 17069857871924) (lf 28642216581) (lf 28642216581)) (node (lf 66969323) (lf 31197024312) (lf 66969323) (lf 66969323))) (node (node (lf 44898955) (lf 13424501221416) (lf 23905461296) (lf 44898955)) (node (lf 8199099941) (lf 12529507520540) (lf 8199099941) (lf 8199099941)) (node (lf 105161) (lf 15343269451784) (lf 105161) (lf 105161)) (node (lf 55869) (lf 6625950216243208) (lf 55869) (lf 55869))) (node (node (lf 38083209) (lf 27700010042) (lf 38083209) (lf 38083209)) (node (lf 5516420955041973266) (lf 6415396690745374) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 63003) (lf 14526153525262) (lf 63003) (lf 63003)) (node (lf 197931) (lf 18805186572) (lf 197931) (lf 197931))) (node (node (lf 14863981684872) (lf 13216725880848) (lf 14863981684872) (lf 14863981684872)) (node (lf 7664325145) (lf 14594342955048) (lf 7664325145) (lf 7664325145)) (node (lf 60132005) (lf 29974093862) (lf 60132005) (lf 60132005)) (node (lf 217441) (lf 19878928404) (lf 217441) (lf 217441)))) (node (node (node (lf 43330181) (lf 26216517660) (lf 15964957601828) (lf 43330181)) (node (lf 8104935117636742) (lf 7190001832978456) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 11964549641) (lf 7472855227863094) (lf 11964549641) (lf 11964549641)) (node (lf 64349875) (lf 15350799829054) (lf 64349875) (lf 64349875))) (node (node (lf 4830534739116168196) (lf 13424770706476) (lf 12943168139314) (lf 4830534739116168196)) (node (lf 5408123594653062156) (lf 33331107868) (lf 5408123594653062156) (lf 5408123594653062156)) (node (lf 32941388501) (lf 14525078206472) (lf 32941388501) (lf 32941388501)) (node (lf 205711) (lf 15961199501320) (lf 205711) (lf 205711))) (node (node (lf 11422415381) (lf 65111744) (lf 11422415381) (lf 11422415381)) (node (lf 15719492147) (lf 13765120652318) (lf 15719492147) (lf 15719492147)) (node (lf 58042572) (lf 29969375252) (lf 58042572) (lf 58042572)) (node (lf 201017) (lf 6624851509913614) (lf 201017) (lf 201017))) (node (node (lf 19524392072212) (lf 17066895633424) (lf 19524392072212) (lf 19524392072212)) (node (lf 8202775069) (lf 7049267027929132) (lf 8202775069) (lf 8202775069)) (node (lf 119401) (lf 16795915839526) (lf 119401) (lf 119401)) (node (lf 203117) (lf 11429486808100) (lf 203117) (lf 203117)))) (node (node (node (lf 9808646663) (lf 27700010012) (lf 16240104988710) (lf 9808646663)) (node (lf 7661177353) (lf 34131178520) (lf 7661177353) (lf 7661177353)) (node (lf 28089931) (lf 66682938) (lf 28089931) (lf 28089931)) (node (lf 17075377121460) (lf 16386966215788) (lf 17075377121460) (lf 17075377121460))) (node (node (lf 10607664647) (lf 24201950260) (lf 8386962519522364) (lf 10607664647)) (node (lf 12867111) (lf 27400369180) (lf 12867111) (lf 12867111)) (node (lf 60951) (lf 15346491738124) (lf 60951) (lf 60951)) (node (lf 216337) (lf 6624438924614668) (lf 216337) (lf 216337))) (node (node (lf 77335) (lf 33341670996) (lf 77335) (lf 77335)) (node (lf 24340417173) (lf 17482437401630) (lf 24340417173) (lf 24340417173)) (node (lf 124645) (lf 29975199786) (lf 124645) (lf 124645)) (node (lf 206149) (lf 6696732083115022) (lf 206149) (lf 206149))) (node (node (lf 7824008820896918) (lf 17070922180624) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 16545311) (lf 14594344003628) (lf 16545311) (lf 16545311)) (node (lf 31332864681) (lf 16385210637354) (lf 31332864681) (lf 31332864681)) (node (lf 219517) (lf 22858985514) (lf 219517) (lf 219517))))) (node (node (node (node (lf 71303) (lf 33337188368) (lf 16243071440956) (lf 71303)) (node (lf 91811) (lf 10878093638680) (lf 91811) (lf 91811)) (node (lf 102083) (lf 14592710308916) (lf 102083) (lf 102083)) (node (lf 121453) (lf 13080613125170) (lf 121453) (lf 121453))) (node (node (lf 7047339141565572) (lf 14044987168798) (lf 16790399770666) (lf 7047339141565572)) (node (lf 5372024290913567754) (lf 11840967949340) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 22967089927238) (lf 33341669460) (lf 22967089927238) (lf 22967089927238)) (node (lf 33484826840) (lf 11703821554696) (lf 33484826840) (lf 33484826840))) (node (node (lf 6581131785) (lf 14182432414774) (lf 6581131785) (lf 6581131785)) (node (lf 10633247847369742) (lf 66711580) (lf 10633247847369742) (lf 10633247847369742)) (node (lf 23374361) (lf 14522126978062) (lf 23374361) (lf 23374361)) (node (lf 213279) (lf 8385306809617420) (lf 213279) (lf 213279))) (node (node (lf 9857674860046344) (lf 14587878455312) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 25683650215) (lf 7190141419416616) (lf 25683650215) (lf 25683650215)) (node (lf 30722629) (lf 15349987703844) (lf 30722629) (lf 30722629)) (node (lf 221525) (lf 6274108103346196) (lf 221525) (lf 221525)))) (node (node (node (lf 9705989) (lf 25812611096) (lf 13078728564772) (lf 9705989)) (node (lf 8033879178167428) (lf 11840166320152) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 7473132551373956) (lf 17482443168820) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 66969295) (lf 32002333752) (lf 66969295) (lf 66969295))) (node (node (lf 53288587) (lf 26216526888) (lf 16791473513520) (lf 53288587)) (node (lf 14645746219) (lf 14041341775900) (lf 14645746219) (lf 14645746219)) (node (lf 27702431888) (lf 28361953288) (lf 27702431888) (lf 27702431888)) (node (lf 34291445439) (lf 11425701448712) (lf 34291445439) (lf 34291445439))) (node (node (lf 13380115) (lf 65111610) (lf 13380115) (lf 13380115)) (node (lf 12531150963858) (lf 17477873981470) (lf 12531150963858) (lf 12531150963858)) (node (lf 113355) (lf 16246153730062) (lf 113355) (lf 113355)) (node (lf 216367) (lf 15961736372236) (lf 216367) (lf 216367))) (node (node (lf 8141339) (lf 17477333438480) (lf 8141339) (lf 8141339)) (node (lf 21448141328408) (lf 7472853348814888) (lf 21448141328408) (lf 21448141328408)) (node (lf 27577895) (lf 12941563557926) (lf 27577895) (lf 27577895)) (node (lf 197987) (lf 6626913899537428) (lf 197987) (lf 197987)))) (node (node (node (lf 3936775) (lf 24176781340) (lf 8175715625236516) (lf 3936775)) (node (lf 7661178405) (lf 17478946154520) (lf 7661178405) (lf 7661178405)) (node (lf 11547632701049864) (lf 17069858396214) (lf 11547632701049864) (lf 11547632701049864)) (node (lf 125557) (lf 16385215880254) (lf 125557) (lf 125557))) (node (node (lf 23257750155) (lf 26222876716) (lf 8386823738390578) (lf 23257750155)) (node (lf 25412589197) (lf 25817016348) (lf 25412589197) (lf 25412589197)) (node (lf 32939281045) (lf 14526151952392) (lf 32939281045) (lf 32939281045)) (node (lf 209815) (lf 12937530994696) (lf 209815) (lf 209815))) (node (node (lf 4974933053049678340) (lf 66684608) (lf 4974933053049678340) (lf 4974933053049678340)) (node (lf 8202250789) (lf 34132751390) (lf 8202250789) (lf 8202250789)) (node (lf 180312) (lf 15349715073044) (lf 180312) (lf 180312)) (node (lf 208185) (lf 12253578945550) (lf 208185) (lf 208185))) (node (node (lf 19657937923086) (lf 33323774992) (lf 19657937923086) (lf 19657937923086)) (node (lf 16021021) (lf 12530045447212) (lf 16021021) (lf 16021021)) (node (lf 12673603213496360) (lf 14523744937002) (lf 12673603213496360) (lf 12673603213496360)) (node (lf 218023) (lf 22053679140) (lf 218023) (lf 218023)))) (node (node (node (lf 9808654857) (lf 65111580) (lf 6697285060158502) (lf 9808654857)) (node (lf 14107828777) (lf 14594338760728) (lf 14107828777) (lf 14107828777)) (node (lf 61710027) (lf 14595931543610) (lf 61710027) (lf 61710027)) (node (lf 126583) (lf 16799551514734) (lf 126583) (lf 126583))) (node (node (lf 20717067) (lf 13768097304628) (lf 8387374836385852) (lf 20717067)) (node (lf 16540199) (lf 26893914140) (lf 16540199) (lf 16540199)) (node (lf 111303) (lf 29967278092) (lf 111303) (lf 111303)) (node (lf 202005) (lf 6624851241478156) (lf 202005) (lf 202005))) (node (node (lf 40185491) (lf 10464695169040) (lf 40185491) (lf 40185491)) (node (lf 32932981413) (lf 6345029288220712) (lf 32932981413) (lf 32932981413)) (node (lf 124647) (lf 29979918396) (lf 124647) (lf 124647)) (node (lf 214345) (lf 12938336301070) (lf 214345) (lf 214345))) (node (node (lf 21650813585) (lf 11565283686424) (lf 21650813585) (lf 21650813585)) (node (lf 34276212383) (lf 17069318901804) (lf 34276212383) (lf 34276212383)) (node (lf 33481396905) (lf 29977240624) (lf 33481396905) (lf 33481396905)) (node (lf 11222518873104) (lf 16240655521834) (lf 11222518873104) (lf 11222518873104))))) (node (node (node (node (lf 75403) (lf 11222520970264) (lf 11429459545124) (lf 75403)) (node (lf 5263725831013024772) (lf 6063277284020248) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 13576213061) (lf 14594346100788) (lf 13576213061) (lf 13576213061)) (node (lf 62248621) (lf 16246163167282) (lf 62248621) (lf 62248621))) (node (node (lf 7048439728771716) (lf 14594742986782) (lf 12942094397482) (lf 7048439728771716)) (node (lf 16103487915146) (lf 25811237916) (lf 16103487915146) (lf 16103487915146)) (node (lf 62758603) (lf 17483253721160) (lf 62758603) (lf 62758603)) (node (lf 128635) (lf 12940772145160) (lf 128635) (lf 128635))) (node (node (lf 18698144585736) (lf 34139096630) (lf 18698144585736) (lf 18698144585736)) (node (lf 20897309151248) (lf 11566093717534) (lf 20897309151248) (lf 20897309151248)) (node (lf 56994505) (lf 29967802382) (lf 56994505) (lf 56994505)) (node (lf 198949) (lf 6626363069977612) (lf 198949) (lf 198949))) (node (node (lf 9857679021582344) (lf 6344063994313744) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 16930540709030) (lf 25813873704) (lf 16930540709030) (lf 16930540709030)) (node (lf 64344805) (lf 16246159497252) (lf 64344805) (lf 64344805)) (node (lf 210267) (lf 5992770563492884) (lf 210267) (lf 210267)))) (node (node (node (lf 18106885) (lf 14590446446616) (lf 16789594464292) (lf 18106885)) (node (lf 14438951) (lf 7259820821862424) (lf 14438951) (lf 14438951)) (node (lf 101959) (lf 25817543734) (lf 101959) (lf 101959)) (node (lf 62773993) (lf 15349993995324) (lf 62773993) (lf 62773993))) (node (node (lf 72205) (lf 14182428744744) (lf 31703724080) (lf 72205)) (node (lf 14642600485) (lf 12392604915740) (lf 14642600485) (lf 14642600485)) (node (lf 108227) (lf 15346759126024) (lf 108227) (lf 108227)) (node (lf 17557085600958) (lf 11700577260552) (lf 17557085600958) (lf 17557085600958))) (node (node (lf 7400970914441363) (lf 26894762056) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 16654588003474) (lf 7471477617092638) (lf 16654588003474) (lf 16654588003474)) (node (lf 114331) (lf 16795909548046) (lf 114331) (lf 114331)) (node (lf 197939) (lf 12938067865612) (lf 197939) (lf 197939))) (node (node (lf 15482395) (lf 17477870311440) (lf 15482395) (lf 15482395)) (node (lf 8471209515) (lf 17069854726184) (lf 8471209515) (lf 8471209515)) (node (lf 62771943) (lf 15349988228134) (lf 62771943) (lf 62771943)) (node (lf 199017) (lf 16787446984724) (lf 199017) (lf 199017)))) (node (node (node (lf 37556871) (lf 42759196) (lf 11704603792422) (lf 37556871)) (node (lf 6587436553) (lf 17066897730584) (lf 6587436553) (lf 6587436553)) (node (lf 56988357) (lf 17482443693110) (lf 56988357) (lf 56988357)) (node (lf 33484564149) (lf 16247778498628) (lf 33484564149) (lf 33484564149))) (node (node (lf 27560057477) (lf 14594746656812) (lf 8598067411450930) (lf 27560057477)) (node (lf 31859235493) (lf 34138515484) (lf 31859235493) (lf 31859235493)) (node (lf 8599858840176788) (lf 16247762769928) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 201993) (lf 8175711867140104) (lf 201993) (lf 201993))) (node (node (lf 24333593221) (lf 34143831624) (lf 24333593221) (lf 24333593221)) (node (lf 15718443557) (lf 34141715486) (lf 15718443557) (lf 15718443557)) (node (lf 54887) (lf 16246155302932) (lf 54887) (lf 54887)) (node (lf 219451) (lf 11289065703438) (lf 219451) (lf 219451))) (node (node (lf 10066995192540174) (lf 14594336663568) (lf 10066995192540174) (lf 10066995192540174)) (node (lf 11122461266434076) (lf 17479219833900) (lf 11122461266434076) (lf 11122461266434076)) (node (lf 61197993) (lf 14525355555882) (lf 61197993) (lf 61197993)) (node (lf 209269) (lf 11704633152550) (lf 209269) (lf 209269)))) (node (node (node (lf 4758337233298133510) (lf 11841668929566) (lf 6697972254930982) (lf 4758337233298133510)) (node (lf 31317118629) (lf 17069313658904) (lf 31317118629) (lf 31317118629)) (node (lf 14649952781) (lf 33340038202) (lf 14649952781) (lf 14649952781)) (node (lf 66974455) (lf 6624300948789256) (lf 66974455) (lf 66974455))) (node (node (lf 21378702987) (lf 33333265972) (lf 8601367288536124) (lf 21378702987)) (node (lf 29130289) (lf 65110044) (lf 29130289) (lf 29130289)) (node (lf 126675) (lf 15349712975884) (lf 126675) (lf 126675)) (node (lf 211225) (lf 12940773193740) (lf 211225) (lf 211225))) (node (node (lf 41758355) (lf 13214578389008) (lf 41758355) (lf 41758355)) (node (lf 16792832795812) (lf 7470929203451944) (lf 16792832795812) (lf 16792832795812)) (node (lf 124611) (lf 31999213678) (lf 124611) (lf 124611)) (node (lf 211277) (lf 6909075267811342) (lf 211277) (lf 211277))) (node (node (lf 21650550928) (lf 20416313368) (lf 21650550928) (lf 21650550928)) (node (lf 34141732510) (lf 17482172635180) (lf 34141732510) (lf 34141732510)) (node (lf 28628555) (lf 29979867184) (lf 28628555) (lf 28628555)) (node (lf 12391421077520) (lf 41971760) (lf 12391421077520) (lf 12391421077520)))))) (node (node (node (node (node (lf 9739) (lf 26210235408) (lf 31985818672) (lf 9739)) (node (lf 18979) (lf 14588952197144) (lf 18979) (lf 18979)) (node (lf 50691260) (lf 34156402732) (lf 50691260) (lf 50691260)) (node (lf 62248619) (lf 31730751536) (lf 62248619) (lf 62248619))) (node (node (lf 20573393541) (lf 13424767036446) (lf 8597928361883686) (lf 20573393541)) (node (lf 15965644998792) (lf 7473263518194712) (lf 15965644998792) (lf 15965644998792)) (node (lf 62233285) (lf 14595422988360) (lf 62233285) (lf 62233285)) (node (lf 66973415) (lf 6272594664233992) (lf 66973415) (lf 66973415))) (node (node (lf 14177456430730) (lf 26220196918) (lf 14177456430730) (lf 14177456430730)) (node (lf 16537103) (lf 14183613110300) (lf 16537103) (lf 16537103)) (node (lf 126663) (lf 16385202773004) (lf 126663) (lf 126663)) (node (lf 211229) (lf 11288797267980) (lf 211229) (lf 211229))) (node (node (lf 6414433838244998) (lf 11564209944592) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 8470687283) (lf 13218342791208) (lf 8470687283) (lf 8470687283)) (node (lf 28627557) (lf 15347303339044) (lf 28627557) (lf 28627557)) (node (lf 216399) (lf 8598062579612686) (lf 216399) (lf 216399)))) (node (node (node (lf 6836920372497540) (lf 11841667356696) (lf 6274522567693348) (lf 6836920372497540)) (node (lf 30781297317) (lf 7048439709847576) (lf 30781297317) (lf 30781297317)) (node (lf 28642218693) (lf 17069320998964) (lf 28642218693) (lf 28642218693)) (node (lf 31869737645) (lf 29980392504) (lf 31869737645) (lf 31869737645))) (node (node (lf 19667467) (lf 13423427475496) (lf 8316453919946794) (lf 19667467)) (node (lf 8200149547) (lf 34132737052) (lf 8200149547) (lf 8200149547)) (node (lf 106189) (lf 34156420174) (lf 106189) (lf 106189)) (node (lf 63085) (lf 5851894024521736) (lf 63085) (lf 63085))) (node (node (lf 38084233) (lf 26894700602) (lf 38084233) (lf 38084233)) (node (lf 5514450355327091730) (lf 17065020248094) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 65385113) (lf 15349713500174) (lf 65385113) (lf 65385113)) (node (lf 208165) (lf 8385581687526412) (lf 208165) (lf 208165))) (node (node (lf 29167530633) (lf 17475991256080) (lf 29167530633) (lf 29167530633)) (node (lf 7664855593) (lf 13769709228072) (lf 7664855593) (lf 7664855593)) (node (lf 62245541) (lf 14522670142502) (lf 62245541) (lf 62245541)) (node (lf 211297) (lf 11702189970452) (lf 211297) (lf 211297)))) (node (node (node (lf 39131781) (lf 21918923804) (lf 8597240898675748) (lf 39131781)) (node (lf 12529537205382) (lf 12389922138136) (lf 12529537205382) (lf 12529537205382)) (node (lf 8106588688450694) (lf 14594346625078) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 124531) (lf 16247776401468) (lf 124531) (lf 124531))) (node (node (lf 10346570253) (lf 12392634017836) (lf 16243057784880) (lf 10346570253)) (node (lf 14645746213) (lf 14041878648860) (lf 14645746213) (lf 14645746213)) (node (lf 11970669802988612) (lf 14523736024072) (lf 11970669802988612) (lf 11970669802988612)) (node (lf 201987) (lf 12937530990600) (lf 201987) (lf 201987))) (node (node (lf 11416121877) (lf 28504573524) (lf 11416121877) (lf 11416121877)) (node (lf 15718443571) (lf 17066899303454) (lf 15718443571) (lf 15718443571)) (node (lf 128667) (lf 14522665423892) (lf 128667) (lf 128667)) (node (lf 219445) (lf 8316449893414924) (lf 219445) (lf 219445))) (node (node (lf 3899402765) (lf 17478944057360) (lf 3899402765) (lf 3899402765)) (node (lf 5660817756472759322) (lf 17483245332520) (lf 5660817756472759322) (lf 5660817756472759322)) (node (lf 64868007) (lf 16247770634278) (lf 64868007) (lf 64868007)) (node (lf 209257) (lf 8175850916707348) (lf 209257) (lf 209257)))) (node (node (node (lf 43855495) (lf 51216412) (lf 12941557522470) (lf 43855495)) (node (lf 7663276581) (lf 14176633779224) (lf 7663276581) (lf 7663276581)) (node (lf 61182601) (lf 27430787130) (lf 61182601) (lf 61182601)) (node (lf 32943483573) (lf 16248993536104) (lf 32943483573) (lf 32943483573))) (node (node (lf 14041895736452) (lf 34142509100) (lf 16792815695928) (lf 14041895736452)) (node (lf 16241060825228) (lf 34139040796) (lf 16241060825228) (lf 16241060825228)) (node (lf 42567) (lf 15343538936844) (lf 42567) (lf 42567)) (node (lf 206093) (lf 11014211902476) (lf 206093) (lf 206093))) (node (node (lf 14592728181394) (lf 33340098126) (lf 14592728181394) (lf 14592728181394)) (node (lf 25414690469) (lf 17069852104734) (lf 25414690469) (lf 25414690469)) (node (lf 6381115388755739682) (lf 28363538470) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 200005) (lf 8385307078052878) (lf 200005) (lf 200005))) (node (node (lf 25677346447) (lf 17069848434704) (lf 25677346447) (lf 25677346447)) (node (lf 97855) (lf 13769710276652) (lf 97855) (lf 97855)) (node (lf 61196969) (lf 16246161070122) (lf 61196969) (lf 61196969)) (node (lf 211325) (lf 16377557605414) (lf 211325) (lf 211325))))) (node (node (node (node (lf 75397) (lf 14590444349456) (lf 31180509240) (lf 75397)) (node (lf 84643) (lf 6062590089247768) (lf 84643) (lf 84643)) (node (lf 99907) (lf 17479221931060) (lf 99907) (lf 99907)) (node (lf 65918635) (lf 32807643184) (lf 65918635) (lf 65918635))) (node (node (lf 27022140041) (lf 26222869534) (lf 13079533871146) (lf 27022140041)) (node (lf 87595) (lf 17483241138200) (lf 87595) (lf 87595)) (node (lf 29715958413) (lf 33339572300) (lf 29715958413) (lf 29715958413)) (node (lf 33484559065) (lf 10188748761096) (lf 33484559065) (lf 33484559065))) (node (node (lf 2285640201) (lf 13770115551286) (lf 2285640201) (lf 2285640201)) (node (lf 29117967) (lf 34145344540) (lf 29117967) (lf 29117967)) (node (lf 111193) (lf 29972569102) (lf 111193) (lf 111193)) (node (lf 218397) (lf 5992769489751052) (lf 218397) (lf 218397))) (node (node (lf 7656974857) (lf 19342571536) (lf 7656974857) (lf 7656974857)) (node (lf 15986353703) (lf 17478950348840) (lf 15986353703) (lf 15986353703)) (node (lf 30726757) (lf 29973573668) (lf 30726757) (lf 30726757)) (node (lf 214357) (lf 12253580518420) (lf 214357) (lf 214357)))) (node (node (node (lf 9703941) (lf 13424765463576) (lf 12254091698212) (lf 9703941)) (node (lf 30783396517) (lf 17477335535640) (lf 30783396517) (lf 30783396517)) (node (lf 30789700229) (lf 17482174732340) (lf 30789700229) (lf 30789700229)) (node (lf 62772943) (lf 31730751544) (lf 62772943) (lf 62772943))) (node (node (lf 53287563) (lf 12529536101416) (lf 12943168136240) (lf 53287563)) (node (lf 6051088909) (lf 22563803164) (lf 6051088909) (lf 6051088909)) (node (lf 53842577) (lf 14518904167432) (lf 53842577) (lf 53842577)) (node (lf 30726717) (lf 8174062599686152) (lf 30726717) (lf 30726717))) (node (node (lf 42279565) (lf 28496930874) (lf 42279565) (lf 42279565)) (node (lf 24609384083) (lf 11840971626526) (lf 24609384083) (lf 24609384083)) (node (lf 23793335047194) (lf 15350787246094) (lf 23793335047194) (lf 23793335047194)) (node (lf 203051) (lf 12938067861516) (lf 203051) (lf 203051))) (node (node (lf 14864921996424) (lf 7189176125509648) (lf 14864921996424) (lf 14864921996424)) (node (lf 10981448363298840) (lf 33336414248) (lf 10981448363298840) (lf 10981448363298840)) (node (lf 8601235784829092) (lf 14523743888422) (lf 8601235784829092) (lf 8601235784829092)) (node (lf 218465) (lf 12939141603348) (lf 218465) (lf 218465)))) (node (node (node (lf 51718789) (lf 23128201244) (lf 16789594468388) (lf 51718789)) (node (lf 15829951136902) (lf 7260370577680408) (lf 15829951136902) (lf 15829951136902)) (node (lf 14112033289) (lf 17069321523254) (lf 14112033289) (lf 14112033289)) (node (lf 64874163) (lf 15972899016766) (lf 64874163) (lf 64874163))) (node (node (lf 4830535838627795972) (lf 23128208428) (lf 13080607617074) (lf 4830535838627795972)) (node (lf 25412589221) (lf 34136414236) (lf 25412589221) (lf 25412589221)) (node (lf 32940337813) (lf 15349711927304) (lf 32940337813) (lf 32940337813)) (node (lf 206083) (lf 16373517934600) (lf 206083) (lf 206083))) (node (node (lf 4973805503337735172) (lf 66682915) (lf 4973805503337735172) (lf 4973805503337735172)) (node (lf 7126927893) (lf 14039999607838) (lf 7126927893) (lf 7126927893)) (node (lf 114383) (lf 14523739169812) (lf 114383) (lf 114383)) (node (lf 202041) (lf 11428945218574) (lf 202041) (lf 202041))) (node (node (lf 19524392072204) (lf 17479212493840) (lf 19524392072204) (lf 19524392072204)) (node (lf 16021045) (lf 7471479496140844) (lf 16021045) (lf 16021045)) (node (lf 24753131276360) (lf 16797526452262) (lf 24753131276360) (lf 24753131276360)) (node (lf 207213) (lf 11704364717092) (lf 207213) (lf 207213)))) (node (node (node (lf 5509489161) (lf 28496930844) (lf 16377544466470) (lf 5509489161)) (node (lf 14107824677) (lf 13769705033752) (lf 14107824677) (lf 14107824677)) (node (lf 20747787) (lf 14595394670650) (lf 20747787) (lf 20747787)) (node (lf 8742593090398388) (lf 16386969361516) (lf 8742593090398388) (lf 8742593090398388))) (node (node (lf 8135183) (lf 26219672628) (lf 8598068753628220) (lf 8135183)) (node (lf 16540203) (lf 28476208156) (lf 16540203) (lf 16540203)) (node (lf 12041175985327126) (lf 15346760174604) (lf 12041175985327126) (lf 12041175985327126)) (node (lf 220433) (lf 8383657542163468) (lf 220433) (lf 220433))) (node (node (lf 8139287) (lf 34146960980) (lf 8139287) (lf 8139287)) (node (lf 32930883237) (lf 17070925850654) (lf 32930883237) (lf 32930883237)) (node (lf 117443) (lf 58540080) (lf 117443) (lf 117443)) (node (lf 209221) (lf 12938336296974) (lf 209221) (lf 209221))) (node (node (lf 7824008820896910) (lf 17483239041040) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 16543263) (lf 33336416300) (lf 16543263) (lf 16543263)) (node (lf 65393353) (lf 16795916888106) (lf 65393353) (lf 65393353)) (node (lf 211867) (lf 12942120613930) (lf 211867) (lf 211867))))) (node (node (node (node (lf 75399) (lf 34142494736) (lf 16380510395452) (lf 75399)) (node (lf 84517) (lf 7469964983286808) (lf 84517) (lf 84517)) (node (lf 104131) (lf 33333212212) (lf 104131) (lf 104131)) (node (lf 28613165) (lf 15349991373874) (lf 28613165) (lf 28613165))) (node (node (lf 7048438653193348) (lf 14178131155998) (lf 6626916852327466) (lf 7048438653193348)) (node (lf 31586604683) (lf 12390725860380) (lf 31586604683) (lf 31586604683)) (node (lf 22962927864846) (lf 34146975828) (lf 22962927864846) (lf 22962927864846)) (node (lf 17144231350488) (lf 21510512648) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 18693983049736) (lf 14592999467062) (lf 18693983049736) (lf 18693983049736)) (node (lf 12868137) (lf 6063278089326622) (lf 12868137) (lf 12868137)) (node (lf 45641) (lf 15346760698894) (lf 45641) (lf 45641)) (node (lf 217375) (lf 11701114131468) (lf 217375) (lf 217375))) (node (node (lf 9857679021583380) (lf 33323759632) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 25683644055) (lf 7471616398224424) (lf 25683644055) (lf 25683644055)) (node (lf 30722597) (lf 14526159292452) (lf 30722597) (lf 30722597)) (node (lf 217431) (lf 11289873106964) (lf 217431) (lf 217431)))) (node (node (node (lf 18094597) (lf 26222866456) (lf 15964957597732) (lf 18094597)) (node (lf 8034428933981316) (lf 13217264850968) (lf 8034428933981316) (lf 8034428933981316)) (node (lf 8036082504795268) (lf 17070931617844) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 34288293583) (lf 32804497464) (lf 34288293583) (lf 34288293583))) (node (node (lf 44906123) (lf 25813927464) (lf 25248690224) (lf 44906123)) (node (lf 14641550861) (lf 14591099686940) (lf 14641550861) (lf 14641550861)) (node (lf 108115) (lf 14521856968712) (lf 108115) (lf 108115)) (node (lf 34291441343) (lf 6626087655197704) (lf 34291441343) (lf 34291441343))) (node (node (lf 39660179) (lf 66668090) (lf 39660179) (lf 39660179)) (node (lf 16654588274338) (lf 6415946446563358) (lf 16654588274338) (lf 16654588274338)) (node (lf 128733) (lf 16247764342798) (lf 128733) (lf 128733)) (node (lf 201009) (lf 16236615327756) (lf 201009) (lf 201009))) (node (node (lf 7616019) (lf 6415394811697168) (lf 7616019) (lf 7616019)) (node (lf 21448140804120) (lf 17069317853224) (lf 21448140804120) (lf 21448140804120)) (node (lf 29150759) (lf 14525086070822) (lf 29150759) (lf 29150759)) (node (lf 200035) (lf 6697282644239380) (lf 200035) (lf 200035)))) (node (node (node (lf 10228231) (lf 26219669532) (lf 8316453114640420) (lf 10228231)) (node (lf 5513169417) (lf 12527361092632) (lf 5513169417) (lf 5513169417)) (node (lf 11547632701048840) (lf 17482175256630) (lf 11547632701048840) (lf 11547632701048840)) (node (lf 30714421) (lf 15971289976900) (lf 30714421) (lf 30714421))) (node (node (lf 27560057483) (lf 13767023562796) (lf 8597929972496434) (lf 27560057483)) (node (lf 31859235499) (lf 14180391872540) (lf 31859235499) (lf 31859235499)) (node (lf 8600134121530564) (lf 15971274248200) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 222127) (lf 15961199505416) (lf 222127) (lf 222127))) (node (node (lf 24333593235) (lf 14183106911304) (lf 24333593235) (lf 24333593235)) (node (lf 8202250773) (lf 14182023470110) (lf 8202250773) (lf 8202250773)) (node (lf 52837) (lf 14525349788692) (lf 52837) (lf 52837)) (node (lf 210235) (lf 21512089614) (lf 210235) (lf 210235))) (node (node (lf 19662099985430) (lf 34129081360) (lf 19662099985430) (lf 19662099985430)) (node (lf 16017965) (lf 13218612276268) (lf 16017965) (lf 16017965)) (node (lf 24753131261992) (lf 28364533802) (lf 24753131261992) (lf 24753131261992)) (node (lf 200053) (lf 12941315307556) (lf 200053) (lf 200053)))) (node (node (node (lf 4757210232804084740) (lf 66684444) (lf 12941557526566) (lf 4757210232804084740)) (node (lf 14105727497) (lf 33336406040) (lf 14105727497) (lf 14105727497)) (node (lf 8247326714725514) (lf 33339512890) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 31254071) (lf 11013942417416) (lf 31254071) (lf 31254071))) (node (node (lf 10611334663) (lf 13770115026996) (lf 8319479992864828) (lf 10611334663)) (node (lf 12865039) (lf 27430787100) (lf 12865039) (lf 12865039)) (node (lf 126681) (lf 15348370793484) (lf 126681) (lf 126681)) (node (lf 205077) (lf 11291505739788) (lf 205077) (lf 205077))) (node (node (lf 41759383) (lf 5921439209238544) (lf 41759383) (lf 41759383)) (node (lf 32932981397) (lf 6415398032922664) (lf 32932981397) (lf 32932981397)) (node (lf 118467) (lf 29980442686) (lf 118467) (lf 118467)) (node (lf 216393) (lf 13075775778830) (lf 216393) (lf 216393))) (node (node (lf 25946308249) (lf 11840162641944) (lf 25946308249) (lf 25946308249)) (node (lf 34275683999) (lf 17481635762220) (lf 34275683999) (lf 34275683999)) (node (lf 8741766846058664) (lf 55341104) (lf 8741766846058664) (lf 8741766846058664)) (node (lf 13421542128656) (lf 16378094476330) (lf 13421542128656) (lf 13421542128656))))) (node (node (node (node (lf 83595) (lf 13421544225816) (lf 6626091413294116) (lf 83595)) (node (lf 5263726380768838660) (lf 6344752262828056) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 13578310213) (lf 33336420404) (lf 13578310213) (lf 13578310213)) (node (lf 31871310509) (lf 16383602121778) (lf 31871310509) (lf 31871310509))) (node (node (lf 71179) (lf 33328806942) (lf 13079533875242) (lf 71179)) (node (lf 16103487915146) (lf 13765120637980) (lf 16103487915146) (lf 16103487915146)) (node (lf 62758543) (lf 34156417096) (lf 62758543) (lf 62758543)) (node (lf 63035) (lf 13490527963144) (lf 63035) (lf 63035))) (node (node (lf 19499129481) (lf 34142514230) (lf 19499129481) (lf 19499129481)) (node (lf 91699) (lf 13216729550878) (lf 91699) (lf 91699)) (node (lf 65385173) (lf 14523737596942) (lf 65385173) (lf 65385173)) (node (lf 199973) (lf 6696731814679564) (lf 199973) (lf 199973))) (node (node (lf 21649239701) (lf 10877019896848) (lf 21649239701) (lf 21649239701)) (node (lf 16930540709014) (lf 14178781262888) (lf 16930540709014) (lf 16930540709014)) (node (lf 61196997) (lf 16247770109988) (lf 61196997) (lf 61196997)) (node (lf 212315) (lf 6274245542300692) (lf 212315) (lf 212315)))) (node (node (node (lf 37032581) (lf 14594741413912) (lf 12254093272100) (lf 37032581)) (node (lf 5299825683971458054) (lf 7470927055968280) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 20746823) (lf 14592978744374) (lf 20746823) (lf 20746823)) (node (lf 122605) (lf 14526165583932) (lf 122605) (lf 122605))) (node (node (lf 3896777227) (lf 14591120418856) (lf 32779563056) (lf 3896777227)) (node (lf 8200149517) (lf 12530044393500) (lf 8200149517) (lf 8200149517)) (node (lf 124627) (lf 14522662278152) (lf 124627) (lf 124627)) (node (lf 17557083503806) (lf 6626362533106696) (lf 17557083503806) (lf 17557083503806))) (node (node (lf 76309) (lf 27430831692) (lf 76309) (lf 76309)) (node (lf 92725) (lf 17066630866974) (lf 92725) (lf 92725)) (node (lf 108235) (lf 16797520160782) (lf 108235) (lf 108235)) (node (lf 202035) (lf 16236615331852) (lf 202035) (lf 202035))) (node (node (lf 15480339) (lf 12388848396304) (lf 15480339) (lf 15480339)) (node (lf 5658706694147429402) (lf 17482171586600) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 64869095) (lf 14526159816742) (lf 64869095) (lf 64869095)) (node (lf 201065) (lf 6909076073117716) (lf 201065) (lf 201065)))) (node (node (node (lf 39654023) (lf 51147804) (lf 6274522836128806) (lf 39654023)) (node (lf 14105727527) (lf 17479214591000) (lf 14105727527) (lf 14105727527)) (node (lf 61182661) (lf 17070932142134) (lf 61182661) (lf 61182661)) (node (lf 32947153589) (lf 16383606840388) (lf 32947153589) (lf 32947153589))) (node (node (lf 11839114384516) (lf 33331168812) (lf 13494268229688) (lf 11839114384516)) (node (lf 31855037069) (lf 24442858524) (lf 31855037069) (lf 31855037069)) (node (lf 8600133718083732) (lf 16383591111688) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 206089) (lf 8316449356544008) (lf 206089) (lf 206089))) (node (node (lf 28628560517) (lf 14595952257100) (lf 28628560517) (lf 28628560517)) (node (lf 15718443541) (lf 7472852006637598) (lf 15718443541) (lf 15718443541)) (node (lf 58983) (lf 16247765915668) (lf 58983) (lf 58983)) (node (lf 220475) (lf 6625951021549582) (lf 220475) (lf 220475))) (node (node (lf 25677872795) (lf 33336401936) (lf 25677872795) (lf 25677872795)) (node (lf 25953659565) (lf 25814922284) (lf 25953659565) (lf 25953659565)) (node (lf 33481412297) (lf 15349989276714) (lf 33481412297) (lf 33481412297)) (node (lf 203659) (lf 22322110502) (lf 203659) (lf 203659)))) (node (node (node (lf 4758337233298133508) (lf 13423424854046) (lf 6909078489036838) (lf 4758337233298133508)) (node (lf 31317118601) (lf 17481630519320) (lf 31317118601) (lf 31317118601)) (node (lf 22829382014020) (lf 34145344570) (lf 22829382014020) (lf 22829382014020)) (node (lf 65400551) (lf 11014210853896) (lf 65400551) (lf 65400551))) (node (node (lf 21378702983) (lf 33337206836) (lf 21378702983) (lf 21378702983)) (node (lf 29123087) (lf 66682908) (lf 29123087) (lf 29123087)) (node (lf 108183) (lf 14525347691532) (lf 108183) (lf 108183)) (node (lf 213273) (lf 15964430192652) (lf 213273) (lf 213273))) (node (node (lf 48049811) (lf 7469551592681488) (lf 48049811) (lf 48049811)) (node (lf 16792832795796) (lf 17065559742504) (lf 16792832795796) (lf 16792832795796)) (node (lf 124579) (lf 32002359406) (lf 124579) (lf 124579)) (node (lf 212301) (lf 8175712672446478) (lf 212301) (lf 212301))) (node (node (lf 25812090008) (lf 25809664024) (lf 25812090008) (lf 25812090008)) (node (lf 17480567057566) (lf 17070124211244) (lf 17480567057566) (lf 17480567057566)) (node (lf 28628523) (lf 29980392496) (lf 28628523) (lf 28628523)) (node (lf 13424494929936) (lf 25274906672) (lf 13424494929936) (lf 13424494929936)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd54e931e18e923accfd63ac63e325c883626363df3418d0e2c14f0f3ea8f0d5bfc28e0cb4e1338496fd8f6c6420d849b70b089b58f3cd0234a63af0a287b20e6633303883295c0cb4211956fb2a987e25be80ba0f856fb2a987e28eba3320e0804d5bcca2e2aa4e13384970138dceca38d55530cb943b3d58e033f08e0138cccfe33d8b05384d55238c8cfa34a8a4e50e96f28cd8f523f58e120dd96fa8f383998edcaa21fa83da2a38d798ecc37a2aa8f4e3f782de1f6a3b1389e3b638963d73518d422c163d325f8d4232963cf1ea96f15beccfa38c8d2a2938a3e50e828e5be63c7185a1918e5c9762a589b526bc97626d484f21389ad8dfc97626b4f5f3d88f5d8ddc27619a636b0e68dff8d58dfd5bdc36a0b7813b8d283ad04dc13600581395bacbca8da562f2e68d31453c7ee1cf514b32e8cc62c14e335bd970233e8aa24528d821fa8e3258b514b5c096f28f18cfa2a88caa452914e38c962e1fa83ee5548d7a50e83761ea8c9628ca37a5be8cc28f04e3355496f20de87aa8df96ea5be8cca38c56eb5c096f21ea837a32a8a225bb829a0a396ea50e8cba331a3758dfccaa2878a4e28f943a5bea37b0a396ef25ca37938cd7025bc8d3e33e8aa28df914a45396ea38c8d7a29b8c968f396ee8e58d322ce8ce18f3c70a1f5a3cd38cc37a1f387e65bba20a1908e320d88f623ae63cf19f866e1e7a3cb190a1a58f1d6f68df88198f0cc5a8efcc622c163bb29383558edcfde3d363b338983ad8ebcaa61f883060f663ab293a3658e9c38607e83d58e1ca2a25ca3858e8cd028e7ca462f78d318e6cc0e14e637f8df96fa33287c98e5cd0232d8a3e1f98d3235e8d822de8a8e8d863930de8d3e0b986421f587863ac8fd638a83ad3f4cfd63f446cb19086c98e3c18a0389ced3c6cf1a8e2cfd63b96373293a3713c7cfc23c7637f8df97018e1c9960cba3833c68fd637f637f55496f20dd89721e58caa1f28cba331a37650e8a2a0a3a37b2658f1e3f08e160e6637733e914a4538a4e8da8d318dcc3ee0bb83558dbcb7a35d636b33e8aa22ed8b063518c5a35d63670bd83558d8c976330a2562c1635f3d88e318d6e23a0e663573f58e118d4c2f68d3cd121cf634b0e6a3473898fde383634333ea33f332a33b28f8d298cdca322aa63330e183d910ec07a10e632f2a5884e26c632b2e48b8e28663273448d798c8cb122e84fbb1088b923ee453f109853d8c7c08e073631b2c98c31381cf6238163173828e3914fcc0e05685b214f629b8a68e3d8c2cb868c2631305b8a918b5c6d634941d310aa2d5072c1ca00681d18c3ca4e0d662872e28c1a8a1849d8c2c0ca127630723e8c318bfc42a8bf63032d48cd58bfc2761b8a2758bec40e2c684368bdc76238f8fca3a662f30f287f18bbcd022918bea34b626710a872a19ea2662ba802a12762eb20888fa21262e700582013b6cf4a3b662e3208898a21162df10a8ae62bc849e00b86798b6c3928b362d700a803a1278aea19e62d31038b2e1b084358b3c14208881958b2c09e26a82d1896cc3a2c14fbb034849936ac09e8964d3736a8fb9349cd2627b8d353e0cfbe3e04dc73f28dc5362cd8a00462c7032853a2b9849d8b0c4121c486518afcc1e2a462bb3ef8f9921dc82624888758adc8222ca898a21262b3107809a1b9847139ec5462088c522ca898a23c8fb22124e0b3f18e7936bcdae38262af20988758aac0d22864fb33248d9b3b58d9a3ec8cb18a9c41e02485b611862a303284958a7cdc68a6cfca39b6297123849200a8ae61505d871079d853e8cdaa3e84e533f18e51395c41e0288b5a11b4d933648e558a4c30a1d1628f1078b5632684720078671193c26a1934e833668e818a2c8260288b5a21b4df320980a22d68871368cda237c4e5b3f18e59897c41a1318712897800a195628700a85398a0cf9e373cf4a373627f372a27b3ef8ed189dcc9a19d627310780a22d6846989bc98a51f5dcb3e68e433ef8e41767cb2601c84413dccd923dc8acd761c66a19b801e2b68471760c8fa64742133f78e25083c20e00a821175cd38a52980e26135d637589d7276486127675d7317985de7725d6375e9d8617e9d81746dd1a7589d7a17a9d81746dd1a75c85de7595d1b18085da7645d0789b9d0676085e27465d0717d85de741626f7649d0a1839d7989ac1663038541701cb8a3018c753bbcfaa3bb5c037019c0228659ff67f9a02286626719e8af215062630e1804d897cb6a11f625b20989aa2d48875895cc163048a91894ca4a0d6624f292835d892cf522eccfd63c64baf2ec8aae2eb62470e18175890c39688fcaaa88ece123f58f5188dc8d62404d6b2a88a1a35a8a9188cc2c20d6622f7639d6e17a9db188acca219d62277599d8a1319d99888cc1a150621f0cd8dfb3898fde37e621b34487f9885ca4e0d743630dd879a1e143530d889f20d4621328389ee04888d1883d1fe47e8b05882c2e60eb415f055815e2a4620709d8671880c40e10e61ff02381c1) (ReplayFast.packedGroup 6 0x250e25625088ed3cdcba23cd8f7d918c08a21a4fbf0c28fbd3c8c2de0da83a93c0c83626488fe3c08f21197c2fa013427b19782798ecce4e3cf8ba18d8ccaa8becc2a3584ce721f8935336cce62b68cd98bae2028a6e29a18e62c70be82798a5ce428804f3b3678f398a4cd1235e5dff2cf886d5f5e3820ca57d3120a29124ac8d624a57cf1b684fa1d057975e5a37d5ebca0e34c5797027886d58bcd0212753732918bea2348a0e34b4fd73638dc93f1e296384946e58b937203795865e589765f78a3e3f597ce04d8fc65f481ca0629ced3f1ca362a5894e5f5a33621f8f563ba8e0222988323f14fd74dc80de2f7895a5f481ca8cda2860628f665eb9cee77f99d63778d0222c823a3f58a198a5c40a58bd5865e597de28f8e1251b89665f380ea28d89565f5887e8cda2863d597ae3ba8d0258b88a98a1c7569294fc728fa37e3f189b1767c30a5bec0c62864fdf215a37d3f5c4ea0b6a4a13f2d5865e591a65f74fc709f8cca91883253efc2fe0134e7b1a38e793ecccb68d84faf290a4753eaca4e91e4fa70c196f93e5c68e3ec4f8f137a2f93ddca328ec443b2cc84393dbc4268a54f6b109a2c53d8cb228ba4f4b109a285193c41a1934f471039d9d3b2ca4288c46571068655194c41a194465b106865914ac41614a48432088841211c822211484b208884910dc40e10d44431038441265c972265498f25c898d10fc40e10f4433103843102dceca02d4ebf3b28ebd3cccf623cc4da73d88da5387cf623874d8f3ef8d8d37acfbe37a4dbb3ef8db93a7cfbe3a74f373f28f353d0cfca3eb4ecf3f28ecd379cfca3794e3f3f28e3d3cbcfca3e54f033ea8f01399cfaa3994ddb3ea8dd93bdcfd63bd4eff3f58efd3b1cfde3cb4eaf3f78ead238cec62384f3f3b18f8d3b7cec63b74dbf3d28dbd3a8cfa63a84def3e98ded2b3cfc62b34d8b3f18d892b3cf6a2b34f3b3dd8acd3cdcf6e2b34a5f3d18a5d3cccf422974f2f3ce8a5d3bdcf3e29749df3cb89dd36ccf362774da73cc89dd238cef623840b736c80b5004cda60044d973658011363cd8e00464d32da847f104847d213ca3a2a5884d933c2ee0f6636f2a8a36d932ca4e917637710aa3758adc0768ad630b108a3098a8c4228a8626b109a26989dc42a89d628f1b7a28d88ac42a88a6223109a22111cc41e11c446f107846d219c82621948732098871329c97e329427b2608279119c41e119446b1078469118c41e118449b1088499127c42212745331098531125c42212544931088491123c42212349bf25d89bd26cc97626c49bb25d89b923bc82e23b486b2098869931c15687f486f209886d223c82a2234543109854114dc42614d453b1098539251ca9e2514d872a88d8535dcaa235d4d7f2a88d7d19dc42a19d467b10a867919cc42a19c466b10a866919bc42a19b620710aa205885c2f688543e32a983e10f5caa60f543db2a983d90f7caa60f74d7b2a88d79360caa236063d3341a3d1930cd463508c6292fd6ea4528d25747c98a74743e72a983e592ec7ce88764b72218a1992cccba8f064af0eaa4ab295892d929c2e2928ca320cd943b50ea335927cbde348649b01f81258dbcd0e8db51ab2df8bed469ca3e46991aa5f8a49733e8d2a34ca48332d96e991fceb238a64770d5835e0aca3e98e9caa68e948b722d8a1991bc3061cf62bb1d582e28e157bf33e8d315e5d7de5f697965ef4ed330ca2ba3b457972918a2246991aa5f88cfa91ea4765e5a47e91b57bf5f697de38497ce92089e227b8a4e5ef946d924c3761ea83995efc0ea0a38a2646991aa5f897be0dd87aa91aa37a1d6875632a8d265e597ae2ed8bca5baa3d61988ca5920e4825f6648f32ba46d922cf263f6638b32a8d2588dc87e88d88a68e28efd920d7ce92097dd921c2f60d6648346991aa5f88cfa91da47a5e587b2289a43e91fc3765ef647b33e8d2a34c8cba5ba647732a8d2991cc1fa07f804d91bc7b290f646b8da8325919c2c28fd621f0b783ad5c0c41e5c04fc303aa21d3bacfc23ba4e233b28e2139fcfbe39f64631d69795917cd0234c645b18da45711e9fbd8c9caa61fba325914cf063b8499325c8991913c18a0e7644b0a3a385911ca4e34a644310786f990fc29a5bb643b33e8d2990dc29a0e6642b1bea42a1bf4d9f0048f4a36764332cd8b0590bc27e0e6642b0268469909c7de8824f273d88f25377ceca3774f073f78f058e6c07e06f433b109a3990c9c33a2728325908c0ea746641f348a3d25ba641b296839908cc8d608c8dd63768fde3ea8f063d6892e2718aa9213c976213423306282318cbc9768cb641721f88a9904c9f22858d29837e0ba7b08616837640f2a88cfa35e56ff28a96fd901c2ee2a983ea0f5835e0d581fa901622783584f2889640b11e863683464070aba3e939acfaa39a64030a3839926dc97626d63ff0a2a3ae8fecdfe0cb473b0dd879a0a283991cdc73628587398fdc2f629083558fcc93e08363ef046a24d8fac10e040804d8f9ca4a)) (q (ReplayFast.packedGroup 6 0x9a185de180a0c59a1e162176a0e97cae6869a2a08e1af9f299a2c6ba1ad9f719a1e1a27d986c681f66832d3846594dcb8a94d667f18c9fd199ecd7e3608d0e8f543031fa830199dc09699cc152070666f05681c199ac93e322666702689bd998c09a02889b12bfcae20088afe0b18cd626b665f1ed839d91ce37e91c89ad996cdfe924665719b8ca23278d79994c9ae8df827691cc09e0b1632f28ea32d0c0c2fa0c0626387b889e879430391c82fa0f883de0c0a261993e3de36041070448106013657b024a579992c15208266472e98f3e3934a1327c8a1223463931e7a3910bec3820be83d9990c6425a9657395c88418b1c04e0e0a2c598fcb1a8ba663b2e980f298dcdbe3e2629718e8b268a58e718fec28a8fe873998cc07e070662f2a28d7d98ac2e20b7966d989c296504465f0c0865d988c9ee27ca3b5987c7ea35e64a721fa4a5986c36a88763870a5a385985c1f6979e5e60ee661332b9f953c9cf261b2612b84aa616984a11a1629e2d985c54a15d857278e6613156855e797612b84aa0667838566812612b84a9e0a15fa051983c54a15e8572853660b1568562863612b154854e7845e778659e76159a129981c09a97fcb5611c65f31f787d25aa65ef027a2ad2e0c0e29284b7f2e08b7e28665e328c951995ecb4e16f84717f0c5da7f05f0f2a98aa2200499320d8991773c1de7c34f273c98e8d1b2c79e1b24e07381832d5f9c3761ea839d4dbddce73f822a7a953133f193124db97e5930c7528ff57e7930966295e98061f8947e340a39e5f996f23d4a35660291b646e93725f0873a5e7657b601980a5eca57a46d91ba1fa97c234f87d22aa8f4e3aba3da4dc979d930e57a93097b260191b646e980a1f99372975c7ca20365bb0a2a5e1930e5d65f0636b8da83290b5ce1e3ae42cf0b5801e0b364bf03585198e1c2e232ba3854dbe57a4c48fc64db94865209052413946a0dda48e51893721fa941e94c87e696e94654dcccfa35ea4c2360536f95e93123f1936e4dca57a0a3a4be88fa5ed92fcd021f98d7a3608d463508c620a3880e1f2a5fe92f536f4c4a57a4db93730a3a5fe5f1536f3f1931295e936e0fe828e4dc919646697ba33e87ea5ea8d7a0dd87aa35096ee5baa3894dcc28e0b8a5f297b97ca385a3560dd87aa3808f1e3d496ee5bf832a26496f232a875603588325fb937238465f333e87ea3608d7a3188c5a350880e0b8828e1e587ca92f837692496ee3858caa3808d265bf8be297c64bf468919e92f66035ba8d255f6cb86127536f0a3821a0fc936e5f6965e97fe23e92457db0a3a602465919a5ee97da97f66030a3a5fe32a8d56349a54e2f88e163848e021d596fd97fc36a0a389968de8f161e5821292ee4ba20357db33e8caa3558d265bd8bb62f297d997ec01a04a4f032898f0196de5b638365f702481bd3dac1663da65f31d58e1197be4925f265eb1ea87d65bd65e793789358e1c7528e165e31d4832d976c15a14e65778f08d75562c82e2a4531395e8fc64fb9312567959a1f98d1236090a24278d7a350a3c256596ea3498cc695d8aa94c4e57a566959e55f8cfa976931254a87ea3608c5631a95920798aaa8e78f4e562a5df3c18ce5976d582975e53294165d33d38aa9973c1f60ea65cb1f3880d971c0e608d65c333ea39d96fc2123d396f12f5cbd634965bb941946996dc21294165b3340a43a1f98d3235e8d82331a5af2dea3d596acd7a360a43a34c8d46350a5a72de8b3a2c165a31f781de0ed659f8f58d75966c37a965c7da0ec4bdb02484712f1cbc62f68b05964cb46963cc062c16503078a50224c658b2fa8d31961c1e208b658307883a995fc7e68f58d794c4d3120fc95294dbc2e20b7936e0fc965995eca2228c947d95dcf5255e8bb293c65733b78e4d31cc0de8a14c6f31c8c6e2c1656f2d2886d38dcd7635e8c561f38e3624d656b0da83ad959c88e2864f1334f8ec538dcf1238d83b1958ce0e0848f06942e50a0ea655f2ba8cd5956cb5221965570bc812d954c15206f654f0da8399042c10a0bca30d952cc6a35d65472358ec5950c09621a57e3293a53e5f7ca160d54fcb2d488713f1cfc65f797e233ea53e3f2492b21f892994fca4e94ecbe234c6537032849d94cce262aa652f045835194accfa35d48e3045835d004c8e200465272f58b05948cb5a8ab651f048a251946ca160d765170bb835d943e50e2656513264a50f2ec8f522aa650b275892d941c7d60dea209940ca560ea57db8f587ce35e558703085093f1cfc65f751a728389453f1cfc646997d951bc7ee0f64fc7561946e0a38a328cd8f522ec89963f18caa5f7a4ff2f88d255f5d7d626564fb0a597d693c64f73ba88a593cc29632b8995453c306344914d93bc17a2494e773678e7593ac0ba04a64e700b82c5938cd7a35d87ce31583b624ca4df3c38e2d936c91a07157af5eb88d1935cd0a1988ca5057c15e07164a72778eee22a647700e82c53c6caea33448af22b8f1a263427b0bf8279) (ReplayFast.packedGroup 6 0x3282426b485da6b6573f248a71e07b8a9e2a9973e17285c62988152656821666080ca1769979298ca9e2a89bc67018a6268d85da68b4a631788a616f1dbda1789a75681c4fe673c8ce04b595b2a78aa60549bc55cfc9229c7973e16c9a0e6568a9e2a88aa670199de17b99ce0599a055cfc9229c78ff207b854619f85d6056973e38f8e6e97b99c26a49a7617b9b962a78aa618e81de0799646991c4fe32265ef056a2218b4cd5a6e35a932a78aa6681c0ba085573f10d9a062c99c8d248cff29c7973e2489a91681c40e10e843210da2d201c8b1a2c99a05248c5b219f89221518a9e2a985fe69b820e8c6c21a18e5a6f69b8d5a6935be32fda3196a4e71e6a4973d6f1c23e9cc5b2b2c68b6699184356afcb662e95a932a78aa617985f217f9a136d49a36682c0ca0548215248c40e1518e72390843a10c843601780722c28b1a2cb8b2668185b21799bc66a49be224889aa97b5a076af9ccd5cfe71e3fc854619f973e9cf59d317c85fe677a70e673573f674843238f8e6e5cf59d32cb9a122c69a0a2cc9a0601780726569b2a674573f2a78aa65cf673f19f8a9e2a9843638f8e6e5cfc63a17f821a5cf672f6d4861668b672b2a88aa61fe671f07b8a9e2a999ea9c785ca6e98c7e706861668e815208580ca1829b599c8c0c2013671f67a85b27048d5a6fe5cbb88c85096afd9ba6af9ce672e9b2b26a88c56b2c7fa6ca4ff307ba71e6c399da2a78aa66b28ff29c8820e68985e26c4672328289e60fd825a0d75acb2a9a72a6b24ff32a98ff26b2671f07b99da16c9b3e16a8d5a6c962332a78aa26f4cc1a6f45aff2a78aa23068b7a31d41ef11181ee168a71e2a88a9e5e18aa659481f667381669c3a22267785f268359f3059a2215cfc20e67341ef07b973e6799afe2a999f20fe824a67a85e267359f31119afe07b973e67ca2320fd85d22a78a062a88c4a25aa39e5e462332a999ed67cd73e6bf8aa61ef99ef09884015cfdafe2828aa6279973e1ef86e608b573f07b84465cf9a1235599f95cfd9fa65699e628289e61b786f20d699f267b99d20c78776511422f0d683fd07bc5be88c85b607b9afe111822e9c89bfa6fa87765cf825e4d567237049bfa1b78d5e707422f16d81ee6bf84469c8a72e2a8822e5d267373d3a74188cdafe88ca7231118aa2097936988ce72207b85b6111a73608ba73d709cd3234a8bb6452422f0de8aa228289e688c97369d18f4e3d9821237783b20ea822e1dc877a0b780d6709945e1b683599d1caa29d0978e2aa8a325e4945e9a3ccca9a362332a88a0a279a50638b82123768f4e08b80d69d0978e2aa8a3288c945d9d0ca222aa673f111a73b2a897499cdc4469cb67279c9a72f2a98aa259467272a78aa207897855cfca9e2a9963a078973d9c8c5e207b5bd32e28c754cdc2264da4ff3097840139dd5621ea973907bc5b616f9afe9c8a72e07b9bb66f48a0a279a7260d641ef9cb844611685462a78aa6095834607b81ae39da73268d4e77256812e0308a6317b9b5107bc256070a67200a813e68d812e2a99a922818a62279a6ee8e79bc626c882201da73607993364c38ff218e936207b8e759cdca9e5e04e770a18e759ccc0ba081672f2a9a72b09783f99c9c6f23579be19c8dba69c7c5a267a5aff11199d61689ada6b785e66bf9ade17885da6879ad29c6cb8a8a8671701a84319c3ca9e2a9a70d9c4ca9e2a985de17d9bda69da70f05980ca08549db2769c5a6fc84d66c766132938d31276c9da70284de6c449db13384ea6cd46136ff9ba61849c191c9c29a98447231c989da1c8670b2918a4e04c67070598539066c06e210a27e0666703017a2019bdcb269bda6ff7728c319becb662c6a6469bdc06a88066f38a2886e02285199bbc8c28a24aaf2ab8aba30c66eb3b78dc19b9cd3e1f5836a8828e2a8d58eb23f4839e1e2856e35843d32858d7635e8b8a1cb849d0f0c3d20f0881599cc07e08fa671231c8c62cf808a21c668f29382c28e5a68e26e416309c816201366e327189d62aa8e260eb66df797a066164a18d9b6c536150815a17562c3324a2c19a3cd020bd8d2e0d6a1330228b3e231886d831c5a202481cd82fe0be1d3875251660bf52987565c65d5f82fa09a81184c275760bf82f84aa1369d7582fddae12ba0f5759c426108842a831a13282f85ea8445d53008803e06f5d4f75484d612f84ee7535d5375484e212c9d65754e68e75462e78b981c19b5cc1a97666d331a89699b3c27619e66cb005802e0b266c70d181259b0c03200da3dd9afcb4e11a66bb48c92629419139943ca2294366ab9aa918d9adcdde3d966b30fb83d99abca2294c643f1e6a43d9aad196190919d9a9cb5611966a35e886425f1669f088a5320ea669b8d583a19a5e23a0e76643148a6419a4cc1a14d668f132a0359a2c74e9a1c47a7f1664318ba0498fed5b65788642572616759fa6425a361370b8a08b28ca3f9813e04e84da166152a08984dc556158a05d813e136844857a81360c7))) (q (q (ReplayFast.packedGroup 6 0x667da561779a355e1cbf630c427b09e978666785f61789bbd667dbfe1839ba5660c4ea13b999529ec4a26ff9c4e12d84e613a8a7a6de57873a789da07b4a632e18a61276c9da660999e5e19bf1660c9da12899ba6c4427b07b84a209e9982276999e66edb1e12d84e66c19a0a65c599f12884a613384d26d99a0a665598309e9bf26c481ee5e1c4aa13684a22769b5a68299893fcc0c21254a7b124848e2e180c266c4a73030848d09ec1ee09e852f7129bfa66784b66dc427b3a7852e5e185be09e9ba61859c1909ec27a17f9c6909ece9e29e81d629c817611681ee12884b613984ea3fc827a9cb9b9509ec0c209e4ff317f99c109ec41e29e848e1258aee2e1804e3fc86f209e578707b8a0628296461b79f0e5e187413a7c1ee16999823a7999e5e1c6fa5e184a213984ea66e80c21258b863569ccd66ecd5a66e599f1289bfa71284e613a999e7219a0b03099e72e18495591d6467258d5272359836609bfa12d9c49660c6fa12d97873569c61591cd5a3559ce53fcdc863559cd53a7e2d26dc45ab3a785ca6bfa23216a4e9f2a78aa231e9c0616ac5aa3a79b061359b853a7c4be1299b3516adb1270284b26d6452f07b852e3568c7e1289c1271884e613a84b666e9cce6e380c22de849514bc4a26fe9c4a12d84e66dc99d266741ef07b852e6799a0a16a978666045ab16a852e20681ee14b99e66829a0e684824a3fc81ee14b99e66829a0e1519bfa667863a39c96463a79a19591d9e65915a1b712867e28189e634a876e1bc831e6aa4ff36798ff267987aa9ce5a132a89369683ca9e2a9821a9c9820e660da4e68386f26609a19683da4e3559a7d682c52e07b817a17585c689a852e07b817a17599e6151867e68297872a78aa22a9965207d9785682da269c58e4e3cf8c866998c7e6b29a75679c52e07b817a151867e11185d617199e66839a129c58e4e3cf9a0a69d9aca3219a656b2cb1a6a6cb662e85a0b684a71638f8e6e6829a6f0888639697c0aa03c5a0b684a7163928dce6fe9a0a050806a2a78aa22a99a5e06581de07996d9697caa60e49ade6a6834609883f9684db126d185fe6895a0f9c381666a48505682cc8614659ff08780aa03b59830e48ff1591caa25e4461307981de591460318086127019b593fccaa255d4a031c495591becd5a70445ab16a86fa280852e07b817a2a78aa617585c667f8ff20ff9982679811600d80420128506085a26624859ff6b78aa22a987fa89a9aee17d9a1d660cc0e10a8aa63fc83fe04585061468b362e18b0619881d215049232489981679cc7a72e492324885fa5cf49232489bfd660da7672a85f670646fb2a8852e28099321bd86fa09f8caa332a50e64b4ff32a98401298c49600d8b0514bc7be280852e1ef8aa22a99aca14b9b1217785fa17a9b0e6d1a2326c14a0311185ab2a8976114bca0214b854607b842e1ef817a17385aa2988ff116ac0d619fa71638e8e0a2828aa62799ba616a998208b9add280c52e19f854607ba71638e8e521ef8a0267959ef1f598d9679ca9e2a88aa61fe9bfe97c973e7068c1a31da2322d8995a6d6573f188861a68ea70e6d64a0314b867e15181ee9c58e3e39b822a18e492317f85f2695a70e6de452f07b842e1ef817a2488c2a28085ce5cf852e04f81422a88aa61fe9a928889a5617e9a755cfd73e9ca99a617ea222670573f2a88aa605999621fe85f6669452f07b817a10b892230a87be01a867e151a7163928dce1738a022a88aa65cf81661fe99e623c88fa67b85f672688c22a98aa21ef87fa17d9c9a84c852d67bc166697a132230852d679caa6067821a0888402687573f19fa7163928dce01a8a9e2a9973e067821a08884029cc9a1d5cfc67e9c58e3e39b88fa23c973e22488ce2309cb29bea222730573f2a7a31a25a4a0307b87be01a867e151a7163928dce2488a9e2808a0628289e666299e65cf88f223e9c02230896a0989add14bca9e2a8801a14b886e2b48c76322573f2a9973e06759e704f81426a49a39677c17a14785cd674c0c22e28495248c9221ef8aa666299ee6b7598319f86ee1b49bf27079bea1de870e32486515cfc21a1009add248c1ee10b87be05e8a623fc85ce2489cde2a88aa61fea23272885ea6e349232a88aa617e89213fccaa22a985ae3fc9bda17e87fa6ef4ff32a78aa22a987fa7019bbe17a9b51298c1ee29885de05e842e14785ce1798a9e2a89caa1769c066de4a631efa729248c7fa72845ab9ca9bfd07bc92267a892207b87be2a78aa616a9ba69ca9bfe183860268e9a0a6d6492307b87be2488a622a78aa22a987fa3fc85de17d85ea6844ff32a78aa66ef85e21769a566829b79298ca022818aa22828aa627999e617787fa67f492316a89226749a0d248caa22a9a2321fe99de17a9a0107bc1ee2488a621758c7e6834a6307ba71e248973e2988a9e2a985b23fc821a089820e69b595b02b847d3fcc5469c7973e19f8ff2017a29a10c4a6317285c62a78aa62988152085820e) (ReplayFast.packedGroup 6 0x30888ed9d6c9fa35d675737582359d4cd1235d674f2359c4d6d9c7062d19b659d2dbf62a44e8f14785c5381ce063a367472b58c4615085cd9cfcc462d585cd9cec0928a6655f2b4a55d9cccade2be8cd5222c49e2228b8a251672f141a30a146672b054a72702e82019c7d45603992fd9c4c8c222f851a9c3c0a294866f7303854121ac86a219a28a0228b3e14666d331f8d75742c63674266c7026846d1e4c41610687919afc1520804adb2b58ada35266b309d8675982c48e12480ce8ca660705c854197cc41e10985c51a5e16e1a5a1591e3c63e1e365ef11185d577fc8be77f65bb2d3846d968c9ee27c873d949cc9635265132b58af233564fb02e812593cc7e68a464df2b58af233464a31ca86798dec7361d182fe19d631b2d480968ab63173448d81279c9e62a462db3269cc18b4cb4e11c62c305681c58a6cb5611b626732a863e1bf623b18b9ff9120c48201355875618519831c7da6625f371f9880d757ceae1e25d4f6758446561d58604a5ce79b48c89737cc2e0638905735c0c204b5ccf31e9b0d730cb563355cbb10786f572cc5221e25cab005801a0805ca323581e20eaa4de24b5c9f2ee8bce8f55c9b81c9bc68495c9714e8ad611c5c8720a897a28641ab06a81b20135c7b2b58ae62fb57df27b97dd71cc42a108874171ac9fa25f86761d05c63861a1962629f5d716c0ba01f812d713c9723bd5c1f43790e201340ff42d90b201340fb03e800203f4f130de8f11706c2f62385c131c186f63268679702d10a443804d298c4222985b2b1359b29701c5929bd5c0328aa4f96ffc2e296e5bf3020a6c56fac7be2035bdb1a3a2c16f1c54a9825bbf0b9a5a16d4caa26d447832d487816e9c2ee9ac43d303383d16e7c15a831546f0c1946d6e5ca2a93c443b10384393d8c06e3d85b8f288a5116e1c6f298149433438d068f5a3c235f416b2a4816a2505b7b0bd81223b25b671c186f63268cd16d6c3ea0bb835e8e9a3e96d4c97a20a8a4e33e8a196d1e1c679e88fa86f5b3f1ef88196cdccfa9845b1f2098afa2b78a4226ca37e0b08cd56c4df2a7de86867cd5b0f7539d5d6c1c82620a8a4a2345aff284a24d6bdcbe21455af3037a4a16bbe6da1725aeb0a59f796b7caa225e882a69dcd1269d5adb8619ad37be85e28515acb9a5a7416aac3762825a9328f89b169fca4e25e882a3409a770bd8a19699c79a0dd8399695e33688e873968ec2960a290e1683e6ae0eb5a030c18745676c7e68d459d71118519669ca469625983293a439296c74e11ea0e11e0c9aa21c477f1e08a5a1df56472f0a525282ca2a8de4a072de8c122c148770598c1a14e46fb0988519156c0962d2887508bc1ee3f1822e66986fa6fe9b12156858e6e9853e70446fb07b8fc608b99a61be9b2615385826c3853e6cf46fb07b8fc608b99a615c854a683853e6ed422f68e99d61be998208b46fb1b6964607b8fc62818a0a676a72a1cf86fa71e9a026ef56471bc81ee5919a473038535675c1ee3f19ade6ba99d615385826b6853e6bd59db07b8fc69ca8a06282873e1be9bfe6769c7968ec1ee3f19a3a11a8092026808608b99d76b79aea15f99d568ecb4e2d59645680c5666805a373d4a74168bcc262c15a278c58659687c0c20495a1b2b98539684c42614e8af60135a0f7239bfa15e9b2567ec0929af59db160854e67659ef056853167acb420248469676dca214f9bbd670c50638459bb2e1849166ccc9219659a766999ea67e857267659a76699b1215f9b25669c5761629bf9665c6ee34a598b0dea21d660caa610081160ff597b2d0997908bca0a2a989e608b597b1409973021846909ec4fe09e59633928dbe03b573f019a2d93b0cec25cf9b1213699895cfc4e613399713b0dbf26c784d26654e9f2e1849929ecaa24aa49230789a1d1becaa22a986fa1dcd9ee5ae46fb2a8989509ecb86030849907bc1ee2a88aa609e87be1fe86fa2818a0a2768a7a1b3873d1becaa22a996ba1f698d9180cb8a124452f3738ec109ec27a14b81ed16ac0ca123427b09e81ee180877216a9a2e12d9a4516acaa62a7820e16a86fa1dc81ee09e85aa180997a07b827a1808a062a88a0a2a9880e35589221b78742200492371c84b66e7477307b827a16a86026d6877266284c26fc47732a98a9e09e9a3a08386fb0928819180c4a22a78aa61809a3a083a2a22e19c0a6fc84f2662824a6b7460312886021be9a662e184960309a4613999611bec4ea69146031288a9e2a9820e8a88b86180824a6bc84ea6b946031dc998266c45ab07b84a266e89229ca85aa1be8e9e180a2a22e18b8a093973e17ea7115cfd9a613b9c9d3a7c5ea1769bbd1dcc4ee1399c59180db521809b791bec5aa24881ee9c381666a48e9e65e46031dc8aa263645ab9ca9bfe2a78aa21be85aa1809ba516ac1ee3a7973e16a9c1965ed97a12984ba65c597b65e84d26c1492309ea72a24859bb07b827a2a98a9e0839a3a2a8999f18d93c1248da3a695999e17a892288c9a2d)) (q (ReplayFast.packedGroup 6 0x29493721fa8f764d15387a3683e14cad3964f693ba4e9a97a4d187e24caa9764bf9a564e1697b4f6939634093864e987da1e7a97a4bf82f6293a446984a53e2ed8bca3388c9a1d08496005802e03082d20d6697ba239329a5dcd020bda446984a53e1d1873e2ed849600ba2754e5d3da4e593ba4d893dd4e5d3964bf93864e9932a822c2e21d4a08972cc3761e89cb1a5ccd3e1e99cb1a5bcd3e1ea83761e1696b17486e617369670348495a58d6ea350a5294d8ca4e408901e6cd99822ce93624e5a5b295f8aea33853631c29b366608b3a4e98a4e408901e33e8aa23eaa86a5ba8bb64e1a88a4d88fba326a8a5a57c9fe2788359a56cc422c164f728b887e93d8aa99c7cb36349602333e8d817abd1be471a67a6035a272ac8ac2689844168bc5da17985e27f1a0229c69ead5dacb868a854f725e897e29f8a8268b53c753d976a03a80de4f154f79c794f5a55cb3e21c695322f8865366c98a366a2e12adce5e3908e7e2ad694f0bd8a4a345694b2ff85293eecfba12680ce286694711e9e9da50e94217f861e7ef69437a985f27a7693f06f81560f5693b00a801a04b693700a801a049693301da7fda4bc26a0a8692b3248655a49cb2e1b1807210f692300a8495a47cb1a10f68e31c4a8e1a46c4aa10f4d870c18d86a45ca8e0f9691307d82e60ed690f31aa3de967690b2cf8beda41c0ba9925b5b0bb835e6d6a90309383830e083d5942cf06084836a94265570d5a5560d468ff16d99e99ffc2a29ff88490a7c26a0a762071b8a20523ac8ea25168fb00b803a08268f70fd8815a3cc41e1088505a3bd0be42d87d642458b762d98fa8e49865a3ac16615068e7146850a807c0c21275fab8079fa9a38ce52382995a2af86559bacb1622780fa9ba8841a37e5ba17484618edc3ee0bb8cfa8ed68d78ed89eea3568db293a8d70d7835602e808205868d3021a8cf2d0846da32c3ee20568c70598531a30c47a18ba0c9a2fc98225d82d1a2ec3eea2c68b7326866da2cc7e220543bb0de82e61f583b9a2bc18a88f97e59b1c6f29b1682702a805608780f19b7c22a74e60b702e812a0068209823e6dea0949b727289d622a46ab29089b51a4c692823a1ae1aaa1a11a4c69282d868687346931a0869282768ab190874e83868a71d3847a190a0e196ac7e63448a3e96a68a3254a8a118ac47a18a68a333e97eda1dcce26a48cd5725c6ce167a87619d803a725689f0198392065689b23ea897050819d826c0c213d81317ece06282684be80e5fab7e89faa13a9fb17cbdf2e1a9a09d9b7e8969b7857215d9e8d9b7e89679b858a9b76897163859215e9e5da09e896a099e0e165a6dda09c582a09689781c9e1a15fa0ad807e89613584ce807689780184de7fe68938caa56514dcc1e14d688f0a296f5a22c97625f8ce1a21e5326ef4d873448d85a20cd121508c1e35d687f92a8936a1ecf4ea156877007801a167853a2bc8675a1cc0562c388faa1bc89e210643f0dda43d901e4060e09b59a1accfa94f68670fd9c19a18e22a35e685f0c2873da16c28e5bd52134848bd30bd8d0271c4bbf2f48bbe8f568570eda8532728aa99fdcf06084a7f5a13c02a150493738ba5323c389c624d650307882123c1a4aa1f38d82315a501a12c03200f82013f7ccc228f8fdda11ca222656607288898d264ca262645c5b08f9c598b7cc2298141d31ca81d28b7854139ec06e39e4aff0118afd9b9c7b69b964c30b8a4c122bca2622b657f344a57d5f5ca2a5f551a74698d816bcc75a6bc68432438c89239c8e6309683f2fa88d1a0ec6dea0dcc9a338673792aa735a0ccbca34b682f0a5a50d92bc1e228b96f221f8f4e94c8f0692b682b04a8515a09c586784576b4d880e25da485797f885611c682320b8826249681f260897e19c681b2ed8b05591d64614643370378335a05ca3e8e5628703aa2850cdc7560cd68132f28d2592acf0608481e20ed83b2275a4a9284c1222928a120d6680f5fe84465df680b18d823592dc446048a4b5a01cc2e241558b25e9589a00c3461455cbb10a9cb99ffcdee3b5485b21689b19fecece3df67f7078a50394089d624d65970dea5959fcc0e622a67ef03882359facd121f98d81942c8d6078a509965c1de96567e71f7836a88267e31e5a54d9f7e3d28f0651b27ba5199f6c28e26567d763487d662367d300880460b167cf1e8a7819f2c9ae26f8a3a8a267c72508d799f0c05e2c9843d9efc09a0b467bb06a82651e0c09e1e067b7164a0099eccb5a21c67af10a84221d267ab15c9b299e9cc6e36167a309fa4919e7cc4a17548a721f88a59e6cb4a2d1a37d9e5c08e0b267931fc8d799e3c7e6205678b91f8789757dd5e3d3678702e804d950c9129506783064839d8a0c19e8a08c319dfccce215c85626f677b32f8ca59ddcf323ae4ab71968ab611067734fb84464fa676f061839d9dac0ca08064f793d8f558c0c9b28c089ad958c1e2235a5620e764b72f98519345cd1692d6767168a2c19d8c2f6947675f) (ReplayFast.packedGroup 6 0x15a9ffd215c0762c89fd63668eda2af8f8a2e744672c8806213ca7fa30b8841118dfda3b79fe22c88856224a9fe7e78c2a151891e8029ff237d8d36118846602680862d09f1674a9afe7f986be13c831e50f600b151a9ea2d58d3611a8092a76491f37da9fe7e78ede7f88b22215889234d84a230a8546802a9ce024a9d27fc8bda2d09fe62eb8f7e3b39fd67c5891e74a811e048a9d621382cd7f5c0768b84d3734d86e601d9f153b7c856224a9fe7e785462d680a289c8472128867e7f68ede74a997a13d9fe67f49fba2c38b6a1608ba67f78f7aa7486ce3948e0a7fc9fd6324a25d3b7dfdaa7f9f9e02885462d6a27212888562248c2a3b79fba13ea00a7f49fe6a7385827f78bae8ac8f8a7c58dbe016831ea7b4edfa7f9f9e02885462d6847219fa272128885622480ae3b79f16016831e03d8db65139fd61b38df5513c26aa384edfa7f9f9e1518b5a8ac8df77f785827f44dc33b3891d34dc6e61ba9f167fca2e21ba9ff226286ce7f58f967f64857a819d2aa7f9f9e30a85468029fd2a7385820249fde215a8fe89c84627f99fe21b9889e13b9f167f683520c7944d215c546a7f9f9e30aa00aa7380927f485827f7a9d27fc8b1ea819d2a12888568ac86e62d08b5a7f99fe2227a7fa247c0622278846a1b898623c82d200ea31d215c546a7f9f9e30aa00aa7380927f485827f7a9d27fc8b1ea819d2a7c5805a3709fe28a2a7b22478986215867e1b39fd67f6826a324831e0a88df634d8cb1370c05a1288546a7f9f9e30aa00aa7380927f485827f7a9d27fc8b1e262aa0e3b78dc27f6831e3e5a9ee7f5889e1b39fe62d08bd9a83c546a7f9f9e30aa00aa7380927f485827f7a9d27fc8c2e8ad6a07a7f9f9e30a8546021997a7f98b0e8029fd2a7385827f7aa0613d9fba17b9ea2a82c23e9546a071518086a749ff2802a9ce89c84627f886ce1b99fd67c59fda262aa033e5a2b623c825aa7569ff15e85627f469fb00a81bda7dc70a19e69f323c81c966cc26a66c69ef03d80fa02a821a9549ea1a7ac5462d58bda802a9cda76e9da77e9df215a9e01a79c98a3e58f61a78c08a95b69df23e898a540600f80381860639611a76e9da7fa856680a69db165856e7f7600fa7993cd3d0cf4277c854a77b4f4315d85527e74ed7a76a9d61519fd277d85661579ffe7e88b4e8ac9f1a0198c52301a00ea77a0123b5a28a89c80a294888922f984a28b48986801867e1b38b122d99ff62e98c923df8f4232c4ed715185667ff855e7e88b4e8ac9f1a0198c52a77a0122b9a002262a9e24078186063a2b63b58deea7a98561af9ff9a7ac67e1b382a609a9ff5a78e0128008b2a1579fa21599ffe1518b4e8ac9f1a262806626e8a3a28fa9e28b486ce7fd9ffa3e5a2b6063a9e7064932da78cb2a2d3a2b27c6898a0219d2e1f286ce1149ff67fe8bee3e5a006227a2e1a77caf21baa6a6a74a51233884a202880862f889868009d2e8018b1622788469fee7fa2eb69db15181c9a75c54680281caa7369d31baa5fd802e00a161856e7f4600b7fa855280269cf77d9e021559df1a72e27226e57af29197ad962ca46340a589a71dfbe7e884ae74b69bba6e8991999c0a299969c33448745a6fca8294a641f33ea41d6d5dbee6f987126d5423b18c8239a6ecf163c1892998bccca26b51a798b91a5961c18a9428dd696169b7332a815202c7be20269b300a81c10e5c28e0e569af084a569a6aca4e901690333286a98fac2ee0faa3a6a40a3e9958c36a062a561a69e5968d197e5997c18699769a31619dbd08ec18608e647f91fa97192eca4634c60f30daa4b9825e09683c84a685c6677244a6759b1cb569b1699f10a84221cd686f2c5a86da0dc00e00187121958abe11f48631b586ce1b489be2148b3e2189585975cd02293a4ca34a8b3aa0d624f048a24d18ac63618a42af0ba82ae8ee56636d492a9329e5d643f90fa59a966633e965e91e93720dd87aa28f87ce598828e282a49232a8e0e3498eaea5896eaa5b8d6e18f8ca5975cfc6595a5d628c966a1f9965e5968376930699b087832984fdeee84f860683c699705581c1a64c03200f8209a63d67ea62ccae5b7698777d821e74b67a78f5a7a569dcaa269d56fb0bc96f9066c8fa066697fa5f9fa1a60c56e812697f7f4855e77d697b64a8cae60f48b322c80c6223697731aa529a36cd0294f60af340a33d36cce2236c605314da69235d5bc7814a60e6f1a119814e06682b855681468d704d9d351b0c6c281f469b1a68691820e8d61a386ba82068d782486a286668631f98d12a18a351985e6122ce99814f7cc82a5853db0168b12227898a211a7fa2ea53bb340873d4e9e3aa88580820b453972b48b863388d2d4d8c7b69e04e8f0dd87aa5f9878a05e8e8d4d1d7e61e2817a14785d14cac87e98552ff1f6a0c691f9cb1408c7ea0fb82ee6e9a8d60f8501f4f793ba40793624f6501f4f7932a408901e4bfa47a4f652ff27b92fe8e793d94bfd2fe4f7932a4e993ba408901e)))) (q (q (q (ReplayFast.packedGroup 6 0x8ce90fd507c7e2203537774d8a727f151bf19d873d46cc3f22054ca7329941d46bc3f6206519f7728439465c816a3d931143fd31220550fb1d4a015428c36a94ca425413c3be35a48e3018a86d218c3f623846ab04584010f0c3c25f183c21aa91c646f94822188f7659949431f9a316318a57d218cfc61fa881620393120fc937641388624288d0e2508bcea3984561f250a31fa880e9878d821f28d427278c628f08456a394863344a3260c1873e8c587ca29b8d42218a3c1413ce1231c97b6344a3260c187468c58a8e9c683e53edc7e64dc43c33f18cfa1aa83c234c8a3e4c4a62220688161f387e641390a251a947e3ed837a68350a31e590a25f0a85a56050a366290530848f4e8cd504f5078ca654a43c33f18cfa1aa90a2347904e46590520f090fe00c8422008842643ea39e2f887ea46b81329088e1143fcb3a3479dfe1fa965e5968be291e96ea384965632689310f0ccfa2a88036010802643f9c8614ca39e2f887ea0f091b204c8e1203a9d05465cb3a3478fc633e87e6a678d7a77f881629b804a00988264c4918f26c8cca0b150531aa90a20e98d1e33e8aa24148cca32d866e2f88e1242796ea467919624c918d427c036012830e72150531aa904e3f1931220688161f3909d413d05241393dd428cfc633e86aa8cea43a4c48a4698888161f387e64289052413946a5078fb651ca9620de8c5631a932a51e50a33f186aa33ea33a4c488161f9a43a988881a1f38be266e8e1242790a2596509f2f899ba384909e5ec90a31d5a685427c796a168be238490a2427957ea5887569a49ffa68b9fd93c9ccae0a59b961d48f255e8c7e61d151b728f8d312efccfa2918bbe34c51a328f91935ba8d3132fe0f6135a0c924cc70a11e874e190946e83846ab3f186c647191be40896661aa97a224c9376a3d87e65eda3925f149331b186aa5e891be3f191c640896665f187da34f837a965879e8e48e2a5ed8eb21f9878618fa3511aaccbe3f186c646f91c640896661aa98069d08f4e08489325ff81f696697c524cc2125f1a59625593751aacfc629086aa0b0a39626e959a29b97f624c97fe31a89529528d7e8a297de201870524cc36a3f181f62359192315893224d8f06466c3aa3d3a851464cd765f197de1ea83f6958937532fcfc61b191be4719022599919233382c232fa3c27ab97c61f387e634f837a5eda20a38a82123d38aaa2708a2e3bd97ea8cb89525fd88d65ff51931b191be47198065f18fc640896661f6837a683a7420b98f4e5ed82121f9a3160ec8c6a07d97fd296c3f69e346c73f18cfa911a3b61b19f1646790faa1a87da0de8e124648a5a3329a0e46d4a5b011842210aa862463a6aa2969195464c2da0b99c7246546c73f18cfa8eda44629380362bb9ade6d490fe46887da127919a0b6a86a0de8e1211e86c63329a0e46e46c746691a246487ca1b15f174f79b3577fccfa808a5ae35e5d8733ea9629845bff8339aff7b78606846557b20da23551bcaa2180a9be98246c7190879e839866e8dd9d863269f4280f86c68434d3711e946d247cd362479579697ca326ff43370b883353a4c7b2a2347233a487215e7e35e94155970f883de2858a8e987546f1f4a0e94f6c042012838a5624fb751982e65074edf2ce8cd22ba8bed3b5c0de91a4d370a28d3537dc28a0dd879a91a43338e08331370c3f251b4d9b28c80de18d81e608d8dda3d68aa934dc28e5e74cb30da82de8ff4b1f32da3c1247c2960a29595215c0aa22780f298d8bad118c68ea4a40a3a7f846215580a27e844672449dfd028c4661188556800891e118856e15585462d680a28ac8472a7486ce77d9ffa8049f1a7fd8b1e32480a21518b5a11c867e89c84a2244a28a948a6ee3b588922619d2e0868cb20c780fa36f8fb5119c462155a9fe7e8846611885568018856247846215b855630aa9ce1518b428ac80622c880922f6a9d219f86ce7fe9f1a8049ff60c7898a09a8c2e9ff48571198462155885674b854665ea005215e9fe11885567e844672478832118856e155a9fe1518466224889e2159fa20269b861b99df674b825a07281be245802a00e812a0b4834a8df485711885567c68462155a9fe7e88466227891e2c8846215b855630a8856a7aa01277d9d2e8a9825a12884f6a759fbe23c8b6a8ad8eda3e28ba1215c91e11885561baa01211885567fe891e1b388552eacf96a7c8849215c98a119889e2c8846215b855630a9df674baa027fd4467247846215b8556a7f85461199fa277d80928a9a9d219f86e680488567c64b9f0bda3e5119c462a7f8466018856e1559fa274b84f634d86067ef44671188556a7f8b9e2da9fa27ef84f67fe846674b4b9f128891e2c8846215b8556a7f85462e79fa277d8d360249d2ea74a0124f68baa7c68f7e1b98dc12e7cb2211886062e78f7e3e28ece36f884223c84a21188556a7f9fa27ef8ed613d821a6979d2d2e7c4a22e74d371519fa277d9ea6021aa092e7cb222e9491f1188556) (ReplayFast.packedGroup 6 0x8ed912608581f6a5140b726186460fd881a0358b9a1f380260129e6202d8ee20b68eae6d4a3ba43b82d21ef83b634f9cb1191c3f6009804a9848d2620697de1bb82d102dc87e1c28aee00d811612680d628889720fd881e798a4a63b88ee63bc8cea2eca44632a881aa1188ae1e5807620f8d3e3ab8cf233b8ec61e4878a1e188da23786461c5871e3cea0ca17880b529eca4e340a3aa3298df68f34863293a53e2858861263c37a0dd9091257c98e4a0895e49e8a2e4338efa4478a7a94c8aaa9418f52485a3569e8a3a9263d28a2638a7b0fa8aaa4478f4e084a5064858a7a69f528b28b896649e498f2638f134478efb0bb9661263c8d62aa8f4e0848f12941995669f921523fc97220d8a263c48efa3c588fe354898d496c2ee6d4522b1909f69463c826009804a28f8a96463a37d47cca3e33289b90ebc3ae4a251333328be941dc7be97b4beb29097e90ebc3ae4b346c77ca9b121a2869e82743af0eb86c6009804a0b486c60eb8ade2be8ce22fa922a3409132911907545ec502a3451332fa922a0eb8ade2be86c633891f24b28cae0a59f7a1d6917a8bb92ae6e58bb2436cf525bc501b338a4112fadfe20ebd0da4968bea44c83ae1ea86c64b292d22a89a7e41d87daa1643af2fa9132496922a1f590da1b182e60dd83ae0848f4e7e74beb436925a0dd86c64b280262be804a2b7a0064069c8648a867a1eaa07e41d82ca0a382e2282a49232a8e1634986fe1c08e021ef846a5e98bea4ab607f8ed92d1721caa649686c64b290da3409a7e7219076291828e4aba0135bca00b3d4a356924600746c87ea4b460030fca8b17fcc0ea74846c728f86c6332a43a4b446c749686c64b45fe73409c851b1c04a2be867647c879e1b19f3648a86427f991321fa87d28695fe78e492291b1ca3e7f8922a3409c861b191317f8d25a47c9fe24b4a3b68e491317f8d0da47c90761d4a1364965c872a9830672146c749686c63dd90751b1d25a4b48aa22be804a6608a4ea1a9a7e32a917a48a867a24c91f21ef86c69b990d97e7e7424b24a772a08a762865e6328ba41578fde3e15d855e8475e3f798854a78f5f1b303a7057c5c7a29db5eaf9ada7ed772c7be0ed5d57998a8cd751c25e0725cdf063a7426b28f522958efe7375d33311a25974acb56a0e5cef203881a0929ccf0f2a7255eee3563a349932358ec65ee433328983322645ca373385c96b9c22273b5a2f74a9d321dd9d39229ca2621f883623588a6914892d603dd463549d49602cd268d88c89600c3f220657ff910a4294ddc74e4dd57db14197da14657fb12aa175057ca92242815d5fbcc2a93b57eb0b089b95f1c2c2a6d57c33f581955eecefa24157b3340a5395e9ca368cc566b1fba31551cc8d6942818a9588efa51c5667108841e142565f0f2820d596c3d2595e2aaa24559f062a9a554acc8294a54873208d3151ccd5a241537b0da8a094dde07e129a159473c29a943413b0da8139472c4fe68250ff20088153e9e03a1a7a0e137dc2f68bf874136acc9a8814ca70bd8ff20d749b7078a5be92aa87921eccfe2ed8d310f0c6ea9a943b70f08ca660391ce4728df621ea53e93f8be23408cfe33d97ba0ed8c8a2d18b0630d89b65fb8fa65bc49b7285a2120488daa89443b70f0980e329887a94f8d0233f8be293f83b626acb56a3943b731583c247391ca21e980e329a53e33f8cf637d966a34097ba0b98b0631798021f781f624d83b521ec3c237d966a3f18ca66038a4e38489aa932a3ce2e68caa8e897ee28b8aaa3d38f560848eea21e83f6567937a0da80e626d81de0ea487b28b8d020bd8a4e8eaa21609f80d6943a41622a980a600887a25d8a9e28649ab0f097ba43f959e4dd827e0f08df659a836a32a82e63f1980e329a50e6028cca26a97a61eca54e383a3560848f520eb8aaa1f38a2e20597ee0d18bde5eb53770f08df659a82e66038fa60daa7422aa980a2718a2e5fba39e8cba8a25fe89666009ca24de4fa70f08fa659a50ff0f0980e3498bde5fb8a2e5ee8df659a8aaa3e9cf4e084a5065f24df70f091ca4738fc6329980e29382ee0fb97ca8ee835e0208fa65ee8df63848a7211e90fe9118cf69b3a8aa5e9a9aa4de86367ef50ff09f97ca32aa2fea2a97a60b0959e60283761ea8a225bb4df794fa4fe2f88cfe6e1a8e5329c3c26038df652197a64dd8d028e897ee51c8e1203aa33e602959e28c828e9438caa35590fe32982de953947b37f832951ccd023f1a4fe8cf8caa5679312602881a5f287966aa53773f197ba0b8959e4dd8756384a4fe2f88caa3329312602881a0a386ea92f97d54ddd59e5ee82e24dd8e1293f8caa332a44a60253775ee94724c4937551cccca3498bde8a197ed4ddd7ba11e84a26b993766b89fc603aa60a29197ed37dc3c2521980e51c8e1251e875a8e897ee03a959e37d97c951ec75a5ee959e84d97c951ccbe25218a3256794720dd97c951ce48e930980a5ee8a3e917546b7629d6a1299d5543fcfc634087e2)) (q (ReplayFast.packedGroup 6 0x1fa830d0cbe5c208142170dda33606187a29a5420702d820503fc0b603f820742290ee8cd9a563d492068d5a492209827e0a391f24b840ff08180b6009804a0108036126870e0859036438832e03f82e226c898e424a8ee683432f081821602d9036126a0023dd9091085c0b6081870e2be804a0cb821619d8921085c2060eb80b6126870e0cb87e68008376009804a0b2804200d821620387961ef919625789b61f6823244e49b72bd80421508f7644e828e1489f51257caf6010854240f88df1f681f61489ed91c3c02601286c68d082c50cbc37602d8206126832e41f89b2417903e0b987d6683432f02d8206126832e0a389b2414a6b90cbc0b6081849a237802601282ca28c8afa19e83760cb9f1e0fc87aa0e68e0e0848ca633aa6b90cbc0b6081849a009804a0b28a32257a49248c82e23838e160848e029ae832e1fa83f21c39f25257c0b6081849a237802601282ca28c8af601089b61508cee47587d20b8895e04e91061fa83f27c9495f1dd895d33bc04a2be867a0dd87aa33ac0262b796ee32a870234986fe1ef8be211a4ca7475a5ea44149b72bb803612749b31fa91b1257df3a1c49f4d237c0b608188de19f804a2be867600982c61b189222bd80422bb8036417907e40d86420a685421279f567d285da7cf48df081867e0128afa19d80b600982c61b1892268e9a56237492333e8afa2b787e6406873d237c04a2be867e19d8026010803603f88af1d486427d946c733e8aa22098a3e26c8a6e35ea61e1f9909d126ccfa20980260128fe23f98a320dd86c69878a6e1268ffe0b1a48e6a4901d126e342126901d207e3563d4a3351b1cfe23dd8fed191c6c67ca868e1a89f2d081c0b641b90ce20986468cd9a5628f8f52479a3563328205191d292126c28e802a33508cc28e8d6a741081e7a226e40b702d8646081a3b640b864608183ee8ed804a2be82321c2867a02d83ae2bd80422bb8036150849e0828c76079849a7a8860a7a7449b7b99ef21c49ecd081c232081849a191870a1e4c802203420702d849a26380360108206191823229383ae6cd8cfa6d482daa1a8bde203881a1f3833e1e48fee42490f61ea81e618d9edd1e4e5061e4881e405886328b90a1207c826078a4ae683a6e238d88ae4ac479396f90d1126c0b600987922079b36218849a1f286ee293a86a2f7a555126c0261e48862a7480b601081be2079b521919b3600d820608c88060d0a02231e8af6010853a0128afa1c2867a00d97da1f48499218c81e6d48cfa191879229388262be8ade1ef8ce221888060cf8d7a22bca6e26c4863191803602d804208182320eb87be0128afa1c2867a2188fee44186420799ea9218c0362bb870a127a5068e48ffe078a94224d481f1e4864608c870a02d83ae20790fd20fcbde04b481f2be8af63528d3e2078796010804a0e2898e1c2867a2b7880620f87be33892061909c2e1e19c2a5628eba3cc8a968d788d6941912920fc0262bd804214e81bea7483b678fa06a81585527854793191a41234980b620f88061e4483f191998234f82322078796263804a2be870a19e883e1ef92061908786867a1ba3ae86be387a35e0e6a506424483f66080420128d2608c881e00d80b60818afa1c2867a0098af614e81be2f88c86126c70a2bb803612680262b7846a84f83b681380262b7846a1c28aee00d849a1c483b678fa0411b0c69220f86c2820483f1a486b2820481f1f591451e4ca4e00980362f88bde04b835d191c3ae08c80b64048f12293882620a87d626d927a2f7895a234928243380d6961423302d8a4e0eb804200d8232404921669f9fe64478206100892108cc232a36a86a48f423302d8a4e0098afa012803608c879219182f6340a3a28f3873e04b86761b88359191caee00d916212686451e4c04200d83ee0bb820a0f8464740183ae009804a01080360819c0a1f681e27bb9eca92a84c212da75508cc0b60eb8026012804200d87ce191900608c8a160bba39e70289b6487423302d864640191621f383ae009804a01080361e4812e2569222079863608c80fd1e4ca4e009804a01080360d783ee70289b64878bde6c1464729380262bb80360bd8d028e8a3ce04b849637d835902dc3ae25780b6218a8f61f383f6009804a0108aee00d896629e921e03f8a2e19182da0bb9c0a1c7e53295a46476d4923d02dc3ae25783f620583ae25783f62098026012804200d80b625988621919b3e44c91ba4b89c1e660a3b632aa6e644e46470098ade11b864648190ae47ba3b628b90a2441464720687961c28aee00d849a0128afa19e8642191918a4dda8a9191c6421f3804a2be870a19e8a4e8ed9b520b686461c78932426471f04e9fa61ada015191c04a2be870a19e893243d40b70eb895e02d8376263a3b643b40b71f383ae25783f629380b6945835e0d482da09f864643b91461ea8139191c986009804a0fd83520b499821bb881902dc3ae257870a0fd80422bb8036045811a12680b645d92ba) (ReplayFast.packedGroup 5 0xe389010ecc95e3fd43af0da83b102dc9060eb80b649c89b2491411b046a2510ebc0b644583ae02d898e3c489063ce92462599272808a7ea49387ce4838a2e94ca9113cec96602d83ae3158f393f8c28a9f8a0f13ced2524938d8728b892a3c1a5d1241c98e02d83ae3ce8906445927233ea5023d3a3365bc90664938bde98449072638f1224180b649149070eb8f3a02d925242f8d860fb906628ca3363d4a3563bf8bb224192621c39271361c0b63619271241c8d6062828e9f6890635783a13cec0b64034f133c4898d3cccbe28e24f1325880b60eb895a49390be40396f23d58eea3d48fd28d58a2e21f882620b8f124198f3232a8f3a09fa50e49891322a591de1eca41a0e897ee3584f3b5bc8f563ba8a2e3cea4162e69b3649c4f3b29380d6039835a45a8a1694f4f33349a4fe2e6a7f245a4f135bc8f563ba8a2e0c480e2463a4164988b9a0a3a38a9434efb1f3a5693bccf520a3a6993b9ca966a44ceb0b7836a973498f02d9269081c36a07889369fd919902dc0b643a82063b98cea421898e40a92e626c8f76450498f209882e28c82168cda8ae4718f524b18c4a8d58a96263892533acee602d90ea1ea837634f82060eb8026010803633a92c64b98ef240a81c2082a44e06281e6672a5463834ef325989b24ad914228b8ef13b9c0b643a87aa0dd82060eb92da28892e63b98ef245083ee1faa8f63614ef32aa8f4e084a50648d8a5a344a50240a4ee74b690ea08c908523fc8d623f4ee31fa8815361c04200d8d8537dc7ea6e94d871fa820a5654cf311e862e82e4cef2929a75257c95e4124ceb2a59b1d26dc97a20a8a4269d498f05e97e50cbc7ee361420702d929903fc7ee8c98306a4540b70098af6010803602d80fe086820633e832e41b898e150820a3dd911e26d8cea96287ee04a9d0533acaee00d849e33a49b703889b6291927933acbe2086802600da39ea0a49b7209882a03580e2a0f9279263d06e0eba3363d98dde45c80de126c1e6a02432f0eb80fe08680b6009804200d832e04a898e41c849a41280e608281e6742449b12680fe08680b600980360cb812a26d8205263c0b603f82060cb849a263821a009803604a89b72bb89b6329c49e6bd49b733e8afa01287e61cf867620386d693f498f33e821a009803604a83ae010895e0828aee00d84962be804a5e8867a0799d127409d0e1c48d9a458449b02d820633e89f25218499257c0e20379175248e5de3d3449b01280369fa8d82))) (ReplayFast.packedGroup 1 0x9079cc82c626f4903209802601282c69cc89b90e3c92a3c28efe2358836a6e9c4e)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(4,256661320673644413977103364),(40,22859012653),(45,105667),(62,9293627408785417),(63,34273574542),(65,3500750621911618697),(66,17133872687239),(70,13833189533841),(77,13766483845257),(78,2185558406474772),(87,1182643179877823745694340),(88,3500503850672786564),(90,2310156276534588028047),(102,1007151529888315349514),(106,3500891359399975558),(114,27425579149),(116,25682597543),(123,58550957),(129,7569753782801),(131,27690344591),(132,211743),(133,4060496540177),(139,29980981429),(140,5849216201753),(142,18697745080840),(158,31320526473),(167,4973807084423358980),(171,17135485137555),(179,28501422229),(181,161565),(190,25543392915),(192,2355461464446692303492),(201,19248976242696),(203,17555458440846),(204,785376304128700459016),(205,9857678891561489),(206,31854777994),(212,21515020424),(216,5660817893912503325),(224,11016496293518),(227,2201632750865519133),(229,9998206727893516),(235,19662099986958),(236,3609752219764674569),(237,88108),(238,19661703626254),(240,16861684125861),(244,34291142295),(245,11016497343630),(246,13078217176214),(247,13078217176206),(248,13078217174158),(249,13078081645710),(268,10277415978813956),(269,10280715588489253),(270,20075359784997),(271,10280715587439108),(272,10280715588487684),(280,10774465702553106),(281,31324445316),(282,15691170269828),(283,15692244011652),(284,15692245060228),(287,10351222039006726),(288,1792636767733878953092),(291,24471752326),(292,30917873831),(293,30914203270),(294,18702311629320),(295,30917873286),(330,10492234943190538),(331,162573),(332,45176458),(333,65886379),(334,31452124810),(335,62215821),(336,61429386),(342,31865277069),(362,24471752335),(384,32125833383),(388,7259546739286543),(394,5444222898793619982),(401,16791486146613),(403,10770410850248213),(404,10774259678341171),(405,10774259140945426),(406,10774259677816338),(407,6836922120737924),(410,24474904210),(411,32528492723),(412,16654588274322),(413,32527967890),(414,32528492178),(420,8597929985108021),(421,6626901549670421),(422,4402140152360888883),(426,6767034683175561),(432,8597929985075762),(433,4602447192039698580),(434,5552520190062520852),(446,15965644472977),(451,8989154671952536),(455,6055643593238),(456,576701642920025920130074),(457,4402208448917826077),(461,25549431974),(462,19524264147481),(476,17480558345783),(479,11052161512006698),(480,32935873173),(483,5662827526425957402),(484,17480700488862),(514,13288407915168),(519,145945),(527,4493794751793138820),(528,11406618723912196),(529,11406619797654020),(530,11406619798702596),(531,32805067465),(533,1893942316100227588),(534,7755433908709509),(536,9812327965),(537,15696548434117),(538,14595962014377),(539,15695473642116),(540,15696547383940),(541,32123213455),(542,65392344),(546,7297070828166278),(547,15833181032070),(553,2996110820121608),(555,3211774283601949204),(556,30924181129),(557,2273154701721233337481),(561,31328406153),(567,3428726828841064991),(568,22279223282185),(569,8812479994763946),(570,16386830994574),(571,16108059989642),(575,2996110820144671),(576,8740596324591768),(577,1173179873576224009823364),(583,7471479485641237),(584,24272759984654),(586,22967089928777),(588,1206503970153385453972009),(589,38549364238),(592,8987709012274850),(593,16383071587470),(612,2201562175962887180),(613,23380214458900),(618,8636145010568361),(619,16797136956052),(620,34276195985),(621,17552106155673),(623,16797136160916),(630,58542121),(631,14926294496611350),(633,8811240487490714),(640,3284535427102428700),(641,4530145099213014178),(642,4087236378506265),(644,8176613290488468),(662,17549418640017),(663,29703210046490),(664,8530729735639207),(668,24471752329),(669,17281662946454),(670,8776738735734937),(683,25028546304044),(685,2758834907231085143044),(691,7011619336587609122),(694,66713317),(703,4475326264253695640),(711,2356454091252603126946),(735,8213862748890262),(736,5024044559377),(743,13837218689684),(746,416551805327631706063398404),(747,48345944104),(748,213845),(751,8989296944317602),(753,4367733621030212258),(756,33468270233),(757,33484294825),(758,15692245060237),(762,16796192172697),(795,4602202692574348450),(796,7392735761),(809,8776738601767046),(812,3100080156195353),(815,8174189284707365),(822,33350330548),(825,22967089926670),(826,19664381688345),(827,8986473002528409),(828,5992758082032681),(837,4169151857939541654),(841,65399016),(845,3429009950399816745),(858,1206236493492571726492822),(861,34291182830),(862,34291182782),(863,34291178686),(864,34290130110),(865,14784698953),(866,7009925527627107332),(867,7154040715702963204),(868,203559),(869,7172055114212445188),(870,10613961233),(871,7298155903778819076),(872,207637),(873,15102216357055510),(874,32931145365),(875,221977),(876,10035666776263702),(878,203529),(879,207625),(880,8985302345266321),(881,201485),(883,207629),(886,217873),(887,221969),(889,201493),(890,203541),(891,204565),(892,28506688165),(893,17549412349081),(894,147225),(895,146201),(896,215833),(897,10878025812159508),(898,199475),(900,23129511976),(903,219933),(904,221981),(905,181023),(908,8777913827689634),(909,2356472129819114222606),(911,201509),(912,203557),(916,199463),(917,26488164517),(918,199467),(921,217901),(922,217903),(925,25813875240),(926,574137977293266399830223373),(927,203571),(928,204595),(931,1485445906084637892441629),(932,4267729238553),(935,16036109831814),(936,204601),(939,211771),(940,213819),(943,222011),(944,29973614633),(945,28397539988506),(946,14661582138504),(947,201541),(948,11442425605167148),(949,554412573083434231825),(950,207685),(951,8742591878238376),(952,34276196511),(953,17139791923348),(954,215881),(955,217929),(956,12425932563558924),(957,28672417895450),(958,19679414073878),(959,213837),(960,3805763695317524),(961,211791),(963,217935),(966,17075374246100),(967,215893),(968,19657938711054),(969,5849088813593),(971,201581),(972,65360501),(973,1053377639825344581666),(975,208745),(976,5992634760847917),(977,10281334063778325),(978,16448427742887),(983,220001),(984,22279762250253),(986,12530075127439),(987,24472539303),(988,7155734524663464994),(989,15482393),(992,203625),(995,3698283340912677),(997,11442974551470643),(1000,208749),(1001,3212414817978829845),(1002,8989152118129817),(1003,1968078748044876128906),(1004,603204246493442935081223322),(1005,4602445886098598562),(1006,2273100658525699920039),(1007,6838365632402564),(1008,5173233621013901846),(1009,50419756),(1010,16864778488452),(1012,213885),(1013,4848197706489269252),(1015,17141943347917),(1016,5162123605365766681),(1020,30914203273),(1031,28491950096),(1032,8985372407709337),(1043,617593084668196723966164630),(1044,146969),(1053,8316799010820748),(1064,11825593885),(1078,213065),(1086,6273820743984153),(1100,17139789556377),(1106,4494221511301360290),(1107,34273584287),(1118,31320001161),(1123,17139791922840),(1124,4602449466096714914),(1127,25091881586725),(1128,4602449466095928482),(1129,17555464748174),(1130,8742729321386152),(1131,25953383057),(1132,25953910417),(1133,33484820693),(1135,4440069732687752338),(1138,61165193),(1139,15591565853),(1156,17136962318902),(1162,1737205717281556687380),(1174,17556937981593),(1215,4296553891904025),(1220,14591656800300),(1226,1984368426289476630),(1229,4581578098111159817),(1233,389400958416755203558737721882),(1240,19526677969434),(1243,5639276526051854),(1244,8989152120498850),(1246,4087236379032089),(1249,1177662016856293062292118),(1253,2301059709731463063719),(1257,4493056915609301650),(1262,17136699139222),(1265,3826100923738925065),(1270,17209723291294),(1271,17556947960994),(1287,25953398431),(1294,143897),(1299,3588920376148969138697),(1306,5851894029242888),(1307,8989155071185063),(1308,5439181568529),(1310,10033596720490504),(1341,4295746193206367394),(1354,34291184361),(1364,12426138184068116),(1374,1588263179654535176),(1377,4186388964260782212),(1381,8985303285055118),(1383,5299326695953),(1419,17144361864838),(1425,2300987368113506960520),(1429,2272956331818542517910),(1430,1206513735508808806535335),(1431,14181890072719),(1433,60904099),(1434,34288004767),(1466,8989158574228642),(1468,180297),(1469,2185558406476308),(1470,4439367835569164935),(1471,9857472864203286),(1472,16035842445477),(1487,4830008420404043277),(1498,31316856463),(1505,12814753958238252),(1509,2254617815286635663509),(1511,57594899999),(1512,8988945826008214),(1515,17142341011592),(1516,33476931241),(1518,1972126354981316992726557),(1519,34290913496),(1520,159786306414064146735172612),(1521,17139791915673),(1523,2273153327120027823253),(1524,16930540704391),(1525,4087231679047688),(1526,12529670623366),(1527,33193800340),(1528,17133874524820),(1529,38133316108),(1534,8169927603408421),(1535,4403548216751642792),(1536,25953386129),(1538,13387204548162620),(1539,16799269720072),(1581,8739904965090335),(1622,10351222039006729),(1624,5279627789579062276),(1628,15691170269833),(1630,31317904009),(1632,34290919577),(1634,19662107328025),(1637,8777842682063509),(1639,17480554668585),(1641,33484804777),(1644,10774465836246549),(1646,31320527015),(1648,6063141479798824),(1651,8209522932124804),(1652,32122162825),(1653,15967257449096),(1654,17549418652825),(1655,16241059190285),(1657,31316856454),(1658,16034767653517),(1659,45176461),(1660,62740111),(1662,16309645560461),(1663,4757210232670917124),(1664,16930540702879),(1665,8209454212648068),(1666,31316856457),(1667,5849485161494),(1668,6063482661833860),(1670,31049471626),(1671,5922471102452356),(1673,987947476154968187908),(1675,3392981441835988488),(1677,213077),(1681,62216363),(1685,7932754457),(1687,19248849369625),(1689,19524264147476),(1691,10699422285438477),(1693,8986886527348377),(1695,17140997254809),(1700,17140733544596),(1702,24753937369128),(1706,4087236386372121),(1711,12674015933009960),(1714,5849216201740),(1716,3537448471198988337),(1718,6909079045310524),(1719,17552508808857),(1721,2887238926039522824),(1722,4400728506265266713),(1723,16249252829860),(1724,3647641758737),(1725,33464601736),(1727,6626363338416167),(1731,15965241806889),(1738,2003297548416342053),(1741,34290913433),(1743,25951558304),(1745,4258307123239483448),(1748,17556937978518),(1749,14523743890992),(1750,3897947000305169041),(1753,4475924120346118292),(1758,7508108479124121),(1761,32928516757),(1763,22317076),(1765,45656336921),(1767,27425327757),(1775,38400704017),(1777,8316453934626861),(1780,17486879217319),(1782,10774465837557287),(1784,12814753951930405),(1786,25953921709),(1788,5922058382938758),(1791,6626366581143600),(1792,5848275627016),(1793,3842391033268749),(1796,6627193233942674),(1798,7612422760247953),(1801,4494256693794400930),(1814,13766481484425),(1816,4402422312391178288),(1818,7436502377770130),(1820,33065617046),(1822,17074032578728),(1829,16655527532197),(1830,4258024414541537325),(1831,8989294794986146),(1832,2207778722329079648297),(1834,21244223109),(1836,11056284949043741),(1838,25280464532),(1840,17075377105061),(1843,6731298269631625),(1845,7048441742037636),(1847,2995971092134417),(1849,8988263871254672),(1851,13288129500297),(1862,13079561179144),(1863,2670924105612812296),(1866,32939009701),(1868,8530935482505890),(1873,27425587853),(1875,2143431572534744653956),(1876,23128252557),(1877,4205110286611468453),(1879,6363379435918087194),(1880,16380781465608),(1881,49890866),(1884,4474620094713980937),(1888,8739768849697293),(1889,8989158027117721),(1895,4439367835577029255),(1906,25953659436),(1907,4402208040761703953),(1919,4602448570858699938),(1944,22553967759880),(1949,4402139599398264877),(1963,12425106318172686),(1987,58556086),(1989,9996422169768977),(1990,31854777999),(1997,34276210871),(2026,31181586473),(2028,8174203784155684),(2032,6274247152919083),(2037,11407790176242197),(2044,2670921078056170004),(2048,25952075409),(2051,17069848418829),(2052,9813375508),(2055,30917873289),(2056,34290916542),(2068,34290096299),(2080,6626916061968437),(2082,4061845010969),(2083,16243072505901),(2085,6696460158005289),(2086,7048372756222596),(2091,33476144821),(2093,7261744984563337),(2095,8738116372296247),(2097,38401752601),(2103,8385585185579046),(2108,10076018517490201),(2122,12942121703469),(2124,31326309001),(2137,8738255423432222),(2175,14038809516682),(2176,10280714513697284),(2179,4476101559684524084),(2181,17135753573000),(2182,16999530720926),(2183,19662099985433),(2184,62740106),(2185,4185190413478416934),(2186,33735927442),(2187,6697972274329608),(2188,32136582823),(2190,21489539625),(2191,146008),(2192,6051213092876),(2193,7118946850904203),(2194,181077),(2195,13835339641494),(2196,13833189533832),(2197,8425243860378778),(2199,2827652094680976352807),(2200,2180902050222632630281),(2201,12943593892403),(2202,62215823),(2203,1958458704430852222997),(2204,26486067365),(2205,32930621074),(2206,203589),(2207,166669),(2208,515717428185586969351172),(2209,9812333081),(2210,27432946341),(2211,16860746438821),(2212,34291154103),(2213,1965296500801282052),(2214,16860475116164),(2215,156429),(2216,30914203279),(2218,4439367835572841607),(2219,15696548432516),(2220,15693453019797),(2221,22280833894933),(2222,4087235710562836),(2223,4241209726855632538),(2224,7189454645172868),(2225,1792546448899089960068),(2226,16862759955090),(2227,4829585862192536068),(2228,16310720350852),(2229,17142337858227),(2230,17075360851621),(2231,104107),(2233,7188488948357770),(2234,1803166914215944196),(2236,13219822912143),(2237,20142471276584),(2238,26145242802236),(2239,64317077),(2240,4476100595728869524),(2241,6561083451713542157),(2242,31320526479),(2243,17131724417160),(2244,4511425704497862283),(2245,34288008375),(2246,16864779537037),(2247,14041897835146),(2248,24754742676520),(2249,34291150495),(2250,8142874722520726),(2251,28642218644),(2253,180249),(2254,33484826837),(2255,33484810933),(2256,34290903733),(2257,147229),(2258,19730550502420),(2259,17549015999638),(2260,17549015999641),(2261,213789),(2263,219935),(2265,14868010840724),(2266,812738625290647382024),(2267,34291176167),(2268,17137095488148),(2269,24474904213),(2270,8672011196655782),(2271,16797136956100),(2273,11422951961),(2275,1478266332063900906001),(2276,7933291039),(2277,16796599294612),(2278,11839114384521),(2279,65400009),(2280,65376951),(2281,11016496292491),(2282,17135753573012),(2283,19523452548121),(2284,20148926335016),(2285,17556937457305),(2287,4602202693385159842),(2288,8988677133927586),(2289,8386807884437007),(2290,1755833661009097944629),(2291,33484288183),(2292,34289608370),(2293,8989294401258658),(2294,5660817893913029149),(2295,8989020060222626),(2296,11970669802986057),(2298,6836922121265801),(2299,13834129845393),(2300,32119529615),(2301,14661852410516),(2302,17066905069084),(2304,9998210889430041),(2305,3897948306243662481),(2306,6696446465954321),(2307,34291184318),(2308,65398935),(2311,4602449325162325154),(2313,38400704026),(2315,19536345578010),(2316,4367839247170372770),(2317,9998210895723034),(2318,34290919640),(2319,4087445900257821),(2321,33484826777),(2323,9997661133616145),(2325,11428922417193),(2326,11428922413585),(2327,33481142455),(2328,14595962014345),(2329,14661857919129),(2331,16930540709023),(2332,4403268670215762066),(2333,12389946037892),(2334,8989155074337442),(2335,19730826811930),(2336,4602449396168492194),(2337,14868009003144),(2338,195413),(2339,6058736368154),(2340,38133316116),(2341,8989155079324834),(2342,5921439235773062),(2343,17144231342281),(2344,16655795965586),(2347,5438644694033),(2348,2356454091252598139554),(2349,13836953670297),(2350,33484820681),(2352,3100011436192793),(2353,14039616135309),(2354,33481125529),(2355,13078217176217),(2356,10351428197436934),(2357,17212682104501),(2358,8350535299437700),(2359,33350342356),(2360,2356472129819651091470),(2361,12389946035844),(2362,7047339143139972),(2364,34291155639),(2365,10622371848),(2366,5921439236297348),(2367,65398953),(2369,38401764895),(2371,30452244),(2372,33350342324),(2373,14864923570824),(2374,33193800328),(2375,13835337804948),(2377,34157226730),(2378,34291184366),(2379,11635106588817),(2381,32125832847),(2383,33484788377),(2384,28506688141),(2385,14539540475451930),(2386,34291182799),(2387,19524392598036),(2388,11839114910340),(2389,1995857161652729356420),(2390,16864779538629),(2391,33350340276),(2392,2784864855931409),(2393,1163827537165161588665478),(2394,19662099986966),(2395,16313948932740),(2396,10315903189158404),(2397,4602484650471949474),(2398,31856872077),(2399,4601779719627959970),(2400,10068163423644689),(2402,33472999081),(2403,4367909821669803170),(2404,4422058708693517474),(2405,38401752593),(2406,38401752590),(2407,4602343361617167522),(2408,29175148210),(2409,4422058708291650722),(2410,4602447191905496738),(2412,2356453067808730606242),(2413,38267547167),(2414,16310719302276),(2415,147017),(2417,9575172183171598),(2418,50690111),(2421,8775501788309145),(2422,31452124813),(2424,17070924280404),(2425,1015996528707095768078),(2428,25278367372),(2429,11841933744778),(2430,7047339142091398),(2431,16860476164740),(2432,8989158845023394),(2433,45664479812),(2434,7825802244214951),(2435,8316453904472613),(2436,33484820633),(2437,17556951386777),(2438,19662099986969),(2439,17557085586079),(2440,17552642490527),(2441,8736181060909077),(2442,6415946446025239),(2443,8776055981959828),(2444,14038137640073),(2446,496791068624948602080260),(2447,1893238906763354116),(2448,5992621179949604),(2449,16386955234953),(2450,14175577119366),(2451,4602061611485199522),(2452,4403268670215775896),(2453,17549015738547),(2454,37730662932),(2455,19522378806289),(2457,16797136145029),(2458,31736307343),(2459,14041762306692),(2460,27417975433),(2461,26478714509),(2462,8988400770710690),(2463,11703797699601),(2464,16310720352421),(2466,11428922419753),(2467,17139786148505),(2468,62740651),(2471,1586993236865982989),(2472,8738116883736108),(2475,147029),(2476,32527967893),(2479,10877042236038),(2480,17556679805063),(2481,32927468181),(2482,28494080647),(2484,34291182829),(2485,32123213453),(2486,16249252828836),(2487,3392345773231579661),(2489,4085449005219357),(2490,969825588630150713860),(2491,27432143497),(2492,8178469798251177),(2493,62215818),(2494,2003297547340237325),(2495,10316525698324524),(2496,10280714513697289),(2497,31452124815),(2498,8775843361131652),(2499,28507736741),(2500,14595962276521),(2501,10277415978813965),(2502,32122162831),(2503,33484298981),(2504,3500680253165605508),(2505,10877042234505),(2506,10877042236041),(2507,12529670626952),(2509,5851774991889),(2510,16860475116173),(2511,16867053098124),(2512,180309),(2513,15760022902922),(2514,2309849960151266129968),(2515,14680278366460442),(2516,34291178679),(2518,34291178707),(2519,14183645927050),(2520,13837221048980),(2521,7189385120389764),(2522,11497396838026),(2524,3266422002887440408),(2525,21663031268378),(2526,8813030684322482),(2527,8072368135432852),(2528,9997661137811994),(2529,3500503231390880388),(2530,5174429134292276250),(2531,34276208288),(2532,8989227819822238),(2533,14588969297037),(2534,16317309628629),(2535,14112771098764),(2537,1206476770245366554131618),(2538,2003297549625090597),(2539,16930540701334),(2541,8314513383508493),(2542,917737665011197660434566),(2543,14592731589266),(2544,10281334062729737),(2545,8989225404431522),(2546,8600133716494996),(2547,9997661003594266),(2548,24201998485),(2549,7472305472044575),(2550,11970669802961433),(2551,4602273061315110050),(2553,38400704029),(2554,34288009911),(2558,43648323624),(2560,8174410238603925),(2561,22825220463116),(2563,4582847293705705512),(2564,65399013),(2565,17143954774676),(2566,4494115958596666530),(2567,28367743155),(2568,16247378249356),(2569,9293627406424585),(2571,15591565849),(2572,17144231348952),(2573,2827650085528826564107),(2576,32004741829),(2577,45664479764),(2578,21918982287),(2579,61429383),(2580,180247),(2581,24227658350094),(2582,2994940296313369),(2583,16930540708999),(2584,8985302350770834),(2585,7613111836422801),(2586,34290881177),(2588,11407241090701833),(2589,4422057950488651924),(2591,3875718098067982),(2592,17555458446986),(2593,11825593873),(2594,32943220404),(2595,2185561359792665),(2597,4830535838628321796),(2598,2473829706062095981060),(2599,4830008073718340106),(2601,6274233598241321),(2603,6057664199185),(2604,25952075935),(2605,32931145907),(2606,25952075417),(2607,28367202948),(2608,11414963771945),(2609,45176463),(2610,25953910425),(2611,16035841395332),(2613,3608801691962470408),(2615,3393051811661551748),(2617,15973836477092),(2618,61429391),(2620,44385928),(2621,25953907345),(2622,27687461007),(2623,16037049354893),(2624,17140733536921),(2625,14175577119369),(2626,8741766838717096),(2627,4601920599122347170),(2630,5263726725977360900),(2631,10281059184822788),(2632,30914203275),(2633,20081801185813),(2634,10774465299375634),(2635,4974933056136686084),(2636,923853091921182337554),(2637,11565311006345),(2638,13766481745545),(2639,1589307898742986840708),(2642,10492441101620746),(2643,8142873914863257),(2644,16042295400645),(2645,16040144767620),(2646,4367839246761165986),(2647,28360124552),(2648,8989158037357730),(2649,30922330279),(2650,8315973302561420),(2651,21586252686365),(2652,21586252683802),(2653,34291184335),(2654,17070934812789),(2655,5992634760847405),(2656,3068225480511735821),(2657,5639138527158799),(2658,8740314044197406),(2659,8740317007768094),(2660,27691655311),(2661,14039614823044),(2662,2584130318511991168525),(2663,49901219),(2664,2180107296821870860808),(2665,4058617487884),(2666,4492423457056567953),(2667,28389473532438),(2668,14038137638532),(2669,17139791915668),(2672,17549015993494),(2673,5851897271443497),(2674,4403127721062910612),(2676,16861684124292),(2679,1003026004576527825512973),(2680,16313948932745),(2681,1081101620936058874381),(2685,32527688759),(2686,11839114382980)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s34358,get4 s34358 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s34358 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa395550dfc2aa65f86e26a380720c580f66d389766e884ce0df88c609e9bc21c28b3210f8e463a887650dfc6e26e884ce6a380720c59bca0dfa91d21ac6e26a380726e884ce0c59bcaa478e3a03d9b4e0aa997e030842210b840e25e897626091565c58b725659bce15e8e1217381aa01f99ca4d4804e04b9a32555813e254828621a97112dcc9fa2788d2e5c6486b0768d890aac6e26a3831603d9b4e108897e25e897627f89e203584da0c7835a50f94a20aa9bdea49898a3929bc236f8b722e18b3e6e884662c18b76678822a15d80fa518889230f88692dddba210b9bce15e85ce518446702584652dcc9fa2788d2e52942ab0c589e21b889fe035835a6a3831e136943e01c80f66d3842e5659bce9f08e4a36f8b726788b7668c80aa0aa80ed2ddc0d61088a8229f9376309897e25e897614696465214b735659bce10b817a1648b2f17383b51b8c31625d82ce0c489820b4808265f84da0279bc22cc8476678806a10f837f3918ea21db431719f86b61ae86866a39bde6ea83166f284de11d99e2260a2ca1b89bc20df997d11dc08ea2f437f5659bce0c59bca227859241243172cea88903dc47603d867e48899fd03dc4aa25d9b063928dbe03d8b322c98b2e2c69bc26f39bde6f2855a23199e265f806a02b905e03c80ee224831e1e09a8d03dc0f61c49baa25f870a26086790aac2266e840f703d99e26c18e3a39499fa12a837e65f995a2db9bd60c582aa68c431709183168fc437f6e885ee68c92b60c5c3ca6b542ab17b9ba103dc42e12a99fa6c18e3a3948e0a39280f66f0807a0df840e3918dee0aa83166ea897e260a9f612aa2f66c146e325d898202086e20b4431711d897626089fa27f863e1c487420c59a8e0208a370b289df0d19ad50c8c082a2f43171e5898209f839270495a10aadbb26b580d62088eda25f896e260880612b9a8e3698a3619e9bde1c2a2b6262858a06282aa0a983160c8800a11fa4d22dd8b722778eee22a92ad369c47627e89fe1d09baaa0d826a36780b28bc9a3128dc97e26086d619d458b25d898a098901d12bc9762608082668437f6c180f66f0807a3928dbe38e8e0a39499fa1f384aa11d896e25d997e02b905e12b80ee03c9a8e0c48a360c6889616287960b386ee1b49bde6ea87121189bda11f837e2dc8da63ae8d3e1e2458b05e842e6ec858a17199c1065c97606581a6050814e23e8f0268c825240740f73928dbe03d99e26c48e4e3cf84aa25d9b1e65f88c62309bca3f28b6a8c89bdd6c7c06a12a897626080ae41784ae03b9a8e0c482c96c4c08a027997e6a380ae12b905f08a9ba103dce4e3cf8e4a36f84aa25d80966c49bca231a95665f889201780ae03d905e0c499626a35b132da8ba16c1db0612a89762cc8b266f09bce15699e29c585766e85b07a468052017807265f9a8e68ed9b26b559ff19f8686a079ba967edbba17a9ba1672c07e25e8982054a78566cc97626099a30d182c9658c976260a795655daae0c799a15fedaa60c799995fbd9760c79a895fada960c79985279c9e227944af12b805e1ad831e658a9195e9c54e7a356ef5bb97a678b856a79757a7165856e84656ef79ba126159a18d152c54a15d8586154a059152d6ee786854a79256ef155857a782566315d85866ce55972d1a889562c0360108201289ca268f84e27389a5951a6ccae58846931a6a0821a446c300b803a080469b1a686c1521cb3a33747fb1fca7521fe546b88687f140fc43a40fa1e5412c8fa4124f433d0a97d4ddc152091893e03282090c0c3f20c052e7018a6e9412c07a41252db01599fd4b4c7ea56552cf0bda9c14b2cd1281452c733ea615078c1e2a1f52232609221212cb3221246a71a999b14aec24699d52b708fa7294acca2a9f652af2ca9fd54a2c086826527b16f99f905cc1729d74fdf2a58fdd494c95602d524f18c8fc548de2a22b9a70548ce71221a522327f9c69487c1b69e7520f1b9809a0b1484b01e884947ccc826cd51ef7c3849e033a2a9475c4fe3fc51c733f8b8698451bb2b48aea33f8bc2466d1b633851970dea596462c7da91f51773758dda0848f5aa1551470daa65d44ac07e95450ff148862e7f450d352a828e56e509f823908b17583b541cc07e056825a06f505f0c780f50f0c3c2a72504b2cca57210e503f2c9a20140bc57a1619ded32fe9c640b8cbe7e6502f12e84b651a485b2a5885932fc4ce7f144cb1328cbe88984ea1399d7532fc4ca75aa0ca13ba0f5132ccbe13284ba12f9dad132ccbe76284ca85d4cbf12d84c61309d9912cccbe12c9fb212d84c681b4cbf40b8cbe13384de835502f80ea03613aa04512cc4a612c97f9406cb269c050172498969403d00e17c85ee777500f78a85fe774500780da0761879eb93ffcffe7f385e67ee4fff17c85da7fb4ff71a19fa13f9dfca7ff85f280b4f3b045a30d3c4ca4e0fba51534dc2d201382f23eb49bb1e687d6a23498f1248d35257c02600d812a01081c241b928243390128e39279) (ReplayFast.packedGroup 6 0x29b0a65e8e1213a9bc90c6c1966e89bb2678857e051800a6c289fa278844613d85020c69a8e0e484361b78d2e56644376d39bae27e89fe6ea87421c4957d0c6db4e6eb800a6c289fa27f89e21bc86da34b9baa1d087125ed41976e89bb2678857e051800a6c28196068c4460ed4197678997e6e8822a0659bb215f81460029b0a25d898227e89e20c685d21169bae13984361bc81a234b9ad64d983f60b2443765f9ba26eb84e66ec99e215f81460029b0a27f89e26a3835a0e4831e9dc41a36e8800a6c2841e31e81a26f585f26d341a325f897a068431b6e88e121399bad065dba26ec99e215f81460029b0a065845a3f1419725d898206582ca0c6440f092a4f90c6c1966e89bb2678857e051800a6c2841e2a18a7e25e89826a383926eb8fc64ff84460c7956265f9ad612d9b4e030804e049824a05d41976ec99e20659a8e0e49ba215f81460029b0a107897e25e9bae3f185d2111956213a84b66f281db6d381a32e19d31065d9e2277800a6c281466e89bb215f9bae3f1844665f84e639d414725f898219d81a20519bae6789baa6ec800a6c289fa27f86821d0819665f808613da8dd051dbaa6ec800a6c289fa27f80920519bae1d0868207684faa3341db0029b0a024831a07641a306899e26ec800a6c2a57a0c8cd5a6f3431b65f9ba20029b0a95e9bce1609bca02783165e6844ea228d5e6f7431725d89f627888d2244a70d051dba26ec800a6c28092107917a6729a320519bae07684f60a8c5ee6d341db6e89bca13a800a6c2a29a2dc41a325f898219d9baa6ec800a6c2817a068997e021a8de13d9b4e6eb87121a09bb20c89a8e0e495a1068c97e26086766ea9bb205181970359bb20029b0a27f89e26eb81966a3835a0e4831e4fc419725d89829ef41471a09bad03dcb7a076409f25d819501cc98a23e97f1002dbae10b80f66d384220c5800a6ec9ba215c84ce01c8b860278e463a881a268c85fe6f58146076c97e25e8b3696341a32e189768c2a2a21c284fe1d7997e0c4831e6a39ad665885c64c4409f6e884ce0029bb215c831610c84360278b266f340736e8800a6ec857210b8072051c5ca0ed407301c9ad5027c97601e806a6f0855a678407301c997e6e884ce0c5800a6ec85726f28b1a10d8e4e3cf8fa202788c2103409f01c997e6e8800a6ec85726f2842e6f0809e17183b5027c0f66d380c26e884ce0c5800a6ec85722c684363918ea201f825666c9a8e0279ba213383160029bb215c8b1a10d8e4a3b680f66d3842225f897a9ea92ae6f59bde2e2a59101cdbca6e884ce0029bb215c842e25d80d61468e1205185c6227855a6f0400f2279911002dad66e8800a003825601c854615e81ca2469bcd01cc4ae6a3807209580f66d3807e03084ce0c584323938f3e06881da6819bc9076c4ce2eb41a312b9a8e01c831613384323918ea203d9b4e030807e095809f224812a0c4876d003c00a6e8842e25d997e027800e6f2851a0518197224889e9509bc1051c05e0c584ce10c8e4a36f80f66d39b2a0519bd69c69a31027c57a0279bcd051c0aa08980f1003c1da0039a8e1bb9bde0278d526f3400f65f80f66d38b86076842227f89e209f831e0d6800e0899a324dd809e6f394f62ce8d526f7409f170891a751400f09792f21ef8409002dba213381da0c580f66d38976678806a15d843238e8e4a3828dce36f81a21b8997e08a8766224800a6f08b3ea55886602788f26a3819e0c7800603b400b01a831610c8e4a36f8eda3738e4637b8e3a38281da003831e03b8006002819e20d82a1003c79625b9a8e06586ee1b49bde6ea800e3d88c866f3400f225889a20d819e001800e05180eea4a839a0c6871636c476708aa82603e80f268c831e0029a8e1bb86d26f79baaa4a870a8c246e32e19ba26788576108842e25f897a13f8e1274c85cd068d9e201a83166e884ce15d84323918ea2068876d103c08a25da46221c88f22d29bce2ab8ba1068dbca6e884ce076842e25d898227d89fa2788312068997e146831e6a386ee0b28d2e0279bc2234837f227976d068c31267880f66d384222a18a7e25e898203081a20df9bc2022804e05d824a230a4e90dfcb1a678806a0c584ce15d84323938f3e3928eda3d89bce31f840d068c4ae6a383122c6806a0c584ce15d84323938f3e3928dce07680f66d3828e8b39a3209281a20229bc22629bde1b5837e103da9a6f5437f27e89fe94d873e0aac3ca72a41a301a8316133857610c8e4a373a2ce68c80f66d380c2108897a260804e93a813e22481a26ca9bd62308c7e6f088fa6f341db0c580f66d3897627e89e21b89a8e0aa997e0df9ba213387660768d2e61b828e56d41db1b89a8e01c837e6b59ba2133831610b80f66d382aa65f87666f2a91e3928eda38e8b1a21a83120308422103897a25d89825659bce15e8b7601f99ca095804e5619a32247813e22481ae076a31a2119bc1076c28e0a0931625495ae07690aa3624b775658b2d1d9c97613f9716)) (q (ReplayFast.packedGroup 6 0xc788fa717407305e8a6620c8a7e249897666d8072659400b01d883205e8b420008a7e25d8a6615482a2249840e10d99b623e800a11a97f2026898a659400b66d88fa05e8a6620c8a7e24985d2a5a87be002996510dc17a00085522ca897627f89e208a8436174a96a1ef835a12b84e61629aba262831e515458b154806e05288fa2ffa28112bc17a299883229f89267179aa223e800b262800910dc17a299883229f892625d846a384809a1399aa201c9c5d103c002111832315483b50a8c0021548076107897627f89e203d832213e844610382a209f898a0d6947e17697ed0a8c4fa00082a21b99ac21829a890a8c00215485e611184fa00089fa27f9ac27249b925f386da70f87760a8440f719860a6d8432310780f6000843601d800210780f60c8840e1b684771799ac1103c07610780f60008322154840e11d8b2a208814a2d0841e25f897a27e89fe1799c9270f877632484ae2fc8b062e187426e487125c844af179841614a85e239785da69c8f726e48b628a844771078b4225f897a13984b665999760268b8674c8469103c6e616e9aa265984e638443231548caa25d89fe278827e262835a0c885ba3848436139931265a432327889fe09f835a25d86fe0c88392177956e503840e10dc5e6719440f25d84e665584b61d599761ca95c50c8c9e227f835a25d9c4666697fa13994550c6c31210340773218075065c21a088812e02e9a15027ce5e3dc8b6274c407701d997a05e85d101dc50265e883205e8a7e25d8a661b986ce16e87be24980760279c2270e9a9e6d79be623e898a12d9775027c9fa27f80761d0817a299883229f8926140809e2629aa26a59aba23e9a8a12d87125ca409f05e8a6620c8a7e2498976646850225d89fa27f88fa7039c5e01d87426e284b61c4972d01dc502682400b25d9919000c9760029b0a000809e01d997a45e88c616d85ba1ba86e61b39bc26789bce6f79bae6a39baa2caa9e501dc00a6c2800202784366f783220659bc201d831a1b99a8e1629ad501dc00a6c2800210d9bca6eb9ba213a89e227e8d2e01d99e20659bc229f8a662d39bce249858623e977a11397f50c6c00a6c2800202784366f79bae27889fa34b807667881966f0808629f8a6611c85ba6f389260c688fa6ea868e616443725f897627e89e22d586ea11d43230029b0a25f897627e89e20c884366f78b5611dcd3233744370659bc20279ad612b9a8e2628caa0c8897627e89e26eb8d2e10d432302780026e880766789ad612b9a8e0659bc26f28b160029b0a25d89fa27886ea1b39bde6eb8d2e6ea898a13a8f965e2a2b6111818e60140776f281966f08b160029b0a027808600085b6a749bde11d86e61b383226eb9a8e6ea821a26280762ea44770029b0a027808600085b6a749bde0659bc225d89fa27884766a39bae34b898a10dc6be61b43230029b0a027808600085b6a749bde0659bc225d86e66a3898a096901d065c00a6c2809e25d88c237c409f0279bad051c8fa4b9409f65f80020029b0a27f89e20c89a8e0d6831e0519bca0658436678809216d8316027a9d252586be6f744370029b0a25d843615ce70e2568df110ddba265f822a06581466f2800a6c280020c89a8e0c789e227f835a13989f66f088d24b9889e23e94966f386be5659bdd065c14665f800a6c280020c89a8e0c789e227f835a6e884e625d89fa1ba9bde34b951a516898a1119bc2520a70e37c8316678890e1619bcd051d97e0029b0a00083226a3831e27889fe0d69ba2139897605199e206584fa51584361ba9bde2629bc2156c8be37c443767880020029b0a29f8a665c08e5616e9bc22499bce23e94510c8c976260809a1b982d1065db4e02b80566e8822a139831e03b8db6065831a6ea868a513431b25f898219d41976e884e6000800a6c2867e1b3944e6ea41470029b0a2d0997e6e884e6000809216da8fe11ca2b213e867e1b39a8e6d39baa0c7944e1c48e961d740030029b0a05180021bc81950a8c7125ea41db23ca70d000c00a6c2814600086de065dbde3559bb1016c7b60ed40036a3831a0009bae0659ba20029b0a107831e65f99ca13d82a268c40030c684a20769a8e6ea826a6eb814619f805a6d387121d78e963a68e523828de6195829e2af800211f405b0c684a20769baa6a39bae051867e0029b0a13d997e016829e3688ea61db431b6ec800a6c2831a06541db0659bb20029b0a076831b49e8321076c00a6c281461119a8e6ec9baa6eb819627f89e20ed87a207687126d384f613e997e0d69bca0c5831e02794c5076c1461289bae19f864e3828e961d841970c6800a6c281966e89bb2678857e107897e25e9bae10d85d2156857212d81d915cc19625d855a2319bc26eb831a67881466ec800a6c289fa27f86e26a3839255b898a6f786de15c9ba91b8c00a6c281960219a3915cd1ca6d38742280455b0029b0a065808625d898228d9ba26eb9bca13a831a6789bb227e89e26a3839234c957110ddba2) (ReplayFast.packedGroup 6 0x4fc00a00081da1ef813e0c8897e306842625e84161428b7a1934417076800a00085ae1ef813e1c08322306842625f897a2e284162c186522d78a8225d89fa35e8c762539231194cc1a109897a25f8b8a193cbce2c145df2e2858b125852f00aa2210c8c9fa2788d2a5d7413f002800207699f21ef85ae151814a306842619f86d603e813e14284b20c8848368885ee6c0432327e89fe1d0800267c809e3928dce0c88142088819e5c9848217b9b5d120c8f225d87126e288fa6dfa2222d4801a8ab432327e89fe1d09a3e68a87125c9413f00280021098c1a1b581da67c85ae151814a19f897e25e8b8a2c1a2222c28b5200a813e125849e128870a0c8809e38e8e0a1209a3e6859a6a696826a23e86562b09c0514adaba23e9ab1120c2220008c1a109897a25f8b062c2a2e90c8c14a6a19a226ce9b166cb822209a88fa0678dca3748e7e3e886562b08c31076c00a9a4800103ec97e25ea5a5002c17a00281da14784820c8400b00281da1b3855214780f9149c9e227e8d2e13a9571120cc7e174414b01a80666a1414713a9b19002c1466a781da0028552147817a31f840d002c51e052855200280fb05e8c7e2cb400b25d89fa27886ea7089c4203e9c32002898a34b9c3613a978a111980503ec06625da70e37c88f222484820678dca3e08dba149998e139831e03e452722489762319c3613a8bad120c22a230998d11ddc6e2629c51076c1da17985da6e4441725f898292840db2d980d9076c146177897e26085e670fa4a2729414705187760768476051877605e8796147863e0769cba1bf85521058b8a1769a89105c462103c5d20ed41db1e58552052851e05e867e0e4958217184465578636a27852e1ee4147103877a051842e18f86f607685e627e89fe17884161cf8651105c40e1de814610b863e1bd870215481da10885e6147817a10584826be4417178840e1de814610b863e1bd870215481da10885e6147817a1059a72120cb8a2cb846325f897a9644417051842e18f86f62018a820f287fa09483ca8fc41db18f89fa27f874217685e2149414705181da1769b01076c14618f81da1799b41076c422154851e05e81da10580c22cb8c2a3018589105c51a9c685e268841db03d8b2d051c1da179814614a417713d8ff1051c41e103877a18f8552052851e105817a2a18a7e25e8982178864e1c281461ba865a05d9a1669c9a7a019826a2e284623a086a611484811a9da1627f89e21258ff2029835a6578d96139831e411465b18f89fa27f873e2a0865a6be88060f287f9196c552068a719051c41e25f897a25d86fe7249a4a2d58b8a9c68b0612884fa11184f63019c82a57999a5fe9c8a08a81464bc9c7e2598df1193c6521939c9294d9a49194da5294d9ca5193c64e94d84ae6be464f69c81a2180452b103877a18f89fa27f874217685e26db85276dd9a2a6b384af201a2f1076c4ae6c68422103855219f897e25e897617985261789aa27119c66690826a1ba8b8a9c6a53671b845613e844613d870a2c19c56a579992a4a8c062c48e8a71782a23e88c320769c5110dca829d6440f103843612bc5da6d844371038552052867e10d9aa26c6806609a9a262ad852910dc40e6a8842e103863e154814a019826a10d85e61949c6510dc26a0198552052841619f86a6196864e2b28ac214a8e5e36384361118452711a9d271b44371c280a6123440f18f8552052841619f840e10d8e3a02784ae019826a19486a6196864e2b28ac21c2871214a8e5e36380a601d86772e2849d194c4163a18e82398a94a14a8bf22b185da36780a61629b6e6c09b8a16e83b5162c97e25e84222e284962c184561c08b466ce44af19f8552052840e10d8e3a027897e25e9aa66a1841e1ba84ae3a08e62a52852a6ae8bf21768b4e6a28b8a2c144af6b18c9219f9bda1949a8a1c2a5361789a1510dce5a382852a1788ac21768652196870a09a9a1694d9a89103c5e6154814a19f9ac2724826a1039b420278e3a3968e0a14a8ac2196440f154814a25f897a10786ea73a86a63a28e823cf8e62a52852a7368bf22ac8aba1768b4e2c19b922e19cd2036c4ea2e8409f01a84ce10c40776db9b9a1ba9b01002cb4200089fa27f8076002809e13e8446036a2b25f386da6fd9be66d585661dd97a9036dbee25d89fa27f89e20d684366a597ea1b3898a6d5874252d409f0028076000814a2d08416027854611a809a27889fe0d68b2a01b882219f89766619bee10d9a960c786ce26294566f9826a3e5a92e4ab8de20368d89027c00a01d80022d0840e027846a02689e227f835a25d9bee6a597ea89b409f10780f62ca8822052841625f897a16e9bf67058c0210d86da6f98776324809e14a44376fb9bf625d89fe278835a6a597ea2628392503440f01d800a05e8a6620c8a7e249897627f89e2103835a6a59bee70397eaa77440f01d800a103817aa5a440f2d089fe278846a026835a01c9a960a8c17a299883229f892625d898a51f97f2))) (q (q (ReplayFast.packedGroup 6 0x27881461ba89fa34b800a000859e01c8976036a2725e2829e0a8cb4e11a801a0ce429f6ae9ce22629cb5036c1961ba897e0028002725859e0518072027867e0a79cca6ae9cda70e9ce2717826a3248b120368f7a3e28e523828dbea4aa25e1c29b8a3da84f669a99b60c792d90a7c00a000859e691419725d85721618c2a27881461ba89fa34b897e0028002725859e01c809e05e8a7e299892606588fa72f9cae70c9cc62fd8b662c3841a32491c23cd419727889fa34b97f5051c072027800a000817a19f8a7e25f89fe29989e2321841624981961679c961ba997a0d6829e1618e1213e81466b099666ac852a2fd831a149414727e89fe1d082a266a9c3271481466df42a325d88fa5fc947626284760c799c50a7c9e227f835a10589766ae99b672d9c3a7389c5e019898a0c7a92e5158de213e944e6e2419705e8a663218a7e105892601c809e0a7997a15181967229c7e23e8a8227e8d76a0341970a78502321841601c819614a8392120897655b88362339565065d97a1518502021817a2998c8629f8416249807202782a20e49ac26ae9ab26a08b2204f806e3e68f9e89e8dce2108892065935e067824a0509a150a7c17a2998c8629f84162498072027829e15f842e65999aa66d839223e82a110bc57e321841601c822a10b852a0e48462120cd5a72d446325d83b6111956e4c38836259956510bc57e05e8a663218a7e105892601c809e0a883926b09aba0c69ab22c8813d0c6c05608a8f9e37385f20679a8a05084fa2e1a2a268542a355a8446563429f722999a6a99c9271f858608a80562c888fa04f8f9a3e7a27a36e8dce3d8819e06980060a380ed051c31e1c4946501dc5ae0ed407301c84b602785f2719407301c84a2002800225f9a8a051842e0a7854615f858689c9b6e01d9b8a6df9c963038b4e6d78e7a6d8429f051807225d829e37c84166e088c213b99750a7c0720a89b8a051842e6a280660279b92128817a19f8a7e2999b7e2498b2223e813e3e68f9e89e8dea373a2b601d9b9a0e486de8b381a65639b5e68a822a116829e65d831a6b342a3051800a00085a60ed414701c9b021339b6104fcbf68c14073128809e002800219f897604f806601c81465da8b8603d96620a884ce13499922319c5e3d184623929a7272f8dce050822223e819d118c976231867e2c98f462fd8e4e3e88c3223e9c510a8cb8603d9662128976a25d9b4268884623e79b3a2fd84826cb88c60a8448312085272c88c3103dc42625f897a03d44630888142019842625f897a3738eda1189b2e120a2b60679b4a5988b463038b05120c8fa3219b39118cdce0888142109897e25e89762cf8b06303966206788f2a54414701c84620519b31118c4ce1359c55110c1d21bd42a365b84e66c641db6c884ce71140730768176110800a00081da0c884a211882a266699b6671859e161a27201c99a90a8c442118800a00081da0c8813e12889fe27884e6711859e89c9c6e0d69c5e71485860a844631ba999a1399c45110c00a00081da04f84a20278426110a92211899be66484ea66b976a17f995d118c97a26080869c844430c884a213984ee110839215f80661b79c22715841a09a976a1059a421189c51110c44271b446305080aa8b388223f544433579c5d105c9761564323109897e25e8c0e2d38b05076cb8607684e613b9c55076cb8607699ae13a9991076c00a000808625e898210980c201381662e181da69884ea69041db2e1809e07685fe73441db02784ea17f9c6504fc13e2e19ab613a9aa104fc67e002800204f817665984e66a8413f128842625f897a25d814a6a1857613584d26ad99665da8b862319a166ac81420888b321108e4a373819e14a80f7303a431027c0f60279aa103dc00a00099f20c887960e48416120813e002800205e80f617581d903dc42603d87061188b8a6c084d66e0448315f813e052809e19f9a428b38dca390a7166c6441702784150c8c09e0c8841717b9a410c8c1da151813e052809e002800219f897671185ae6c69a426d89c5e05082222e28f468888e4a00a8dce125819e23c88fa48c9c5104fc00a0008426306813e0279c566a8897e25e89820c89c460e4a692111845e1168b062e29b6212f85ee690816601380ba664822a4c382526b84323167a69104fc97e25e8b7a2d08b05027c00a000809e151a691027c09e002800204f859e0ed413f027800a0008c1a109897e25e813e2e28b06117a69104fc09e0028002306842625f897a0c88b06115845e2d0813e38443232de813e027800a00089fa27f99f29a484460c88482193839217b9a6214986de1d08415193c5ee692448317b9a15105d55a1c485ee68f432304f9b6e6a29a2a01983928b3a29e69b413f12d84ea6e040fb71d9aae5cf9a51027c00a0008426306813e1c180fa076817a17584622e28546052867e26099f2704870a120809e3928dce0c885ee8b39b6e0e49a890c8cf8e698413f04f84a212d84e61339b02674996d) (ReplayFast.packedGroup 6 0x21a8cc2348433f0f6833e4fe90be42e8d4211095e10cfc6ca3508a8e1a686fa19b833e37d889a2118cfa29386a642ca53e24c9095226d0b68e49091211d5ca8e495490cfc6ca0f6869a1be93f6504833e80887ea8e493e51eecfce602433f1b2833e1ee46fb1b287e60cf88151a6d5b60f693f242b90a61a9433f35086fa0cf90a642b844256d833f21186fa1b2a3920cf95ca1f98d121be86ca0bd873e88a803a00b88468e4833e29b8d4215c852a33683f62a38df64cb869a0808899234dc9e125433f3508a6e6609b362ce8ce20cf89de2348bd242c49df29b86ca6608d426cd8b3a338833e1f98d6e42c9d85211ca8e1b286fa37d8d42423909211095491bec3da1be93e60f693f250488464fd8642350866e1b287ea808879e40c90365baa3c231887d2867a1a61d387ca4fa8927113a8e5211c97a1b246fb1b283da4fc941233e903240d8d4235183a68e483fa4fd87e69faa37a2e28b0624993ba88a96ea00b8d261258b561be46cb57e83da4ff90ce43186a735084410f7ccfa3508aa219ba5d62119d850f6c6ca0f683de33e86a634c8d2628f8caaa0b95f51a9c6ca0f690ce43186a5027c752027490f549a39255646cb24383da0f789de56fa3865778a3e42f90ba1b249df24390be42e83da0f7a5aa27d95dd243c3da0f78cfa350890e1f9a7ea8de8b8a277897a1f9a99e9fa8cfa3508aa242496ea2118d265518caaa0b49df0de87e6a67879e33e831234e87da8318e2a3ac8bb21e19b9618f89fa4ee89268f5490f0f783da350866e277890e19087521fa87d286749fb1c390e1243c3da1faa022350866e0f790b224389f732ba82d277c9de6e58f160848f268319531277c9f633e831235089de1c391a1243d5c642d8a3e24349f7423a39242c49df551a39257143df56983de3dd952d0f7c3da56a90a642b8bbe33e83123508a8e1faa0228f08c6a0c0897a24995ae4c583e6366a53682d9af65554303350897a19b87ea808a3c23518a8e0fc83020f7a622204a8ea90787ca06ca73d1b2ccfa35091910f6d5fa0f695b5065c7e606543db57883da1d495ca9fa8c6a1b2865125ee7ea31a86cb1f98d122a38dc20c1a46e25e83e50f6c3da1f98d122a386ca37083060f9a7ea31aa46e25ee8fa88a46cb57886533dd95490f6d5e21948a323508a8e29b95ca0b8a39255287ea25e8caa27783da27c86c9277e39255282e228c83f24cb8b825818a3a1b2e30209f8e061b2497b28c831229b897a0fc932e2e0960628ea30209f95528cd497b2a38a6e0f682fa27ca471194cd42336865219b95b6572a3fa1a68752868465356d87e63448cda0c482ce3508d4627790ea57890e6588869a25e879e1d686528de95721f284862f1a57e113851a74c88c22d749df1f98d1233683120b38d428de831229487e63448a822a895e2588869a0a59f961f6a7ea5528c6a0c1965525ed6221a69ae925bc75a7fc465b196a3cd249c9f2196a411243e3c2330a41d234cd428089b364b18a05226c7da773414786aa15e17985fe05148979e68c8a21acb3e2cea37d214cc4632240fb1f580fa8f648472a38a6e28fa33a34c8b7a3ec433f2099b520cf9a911eecd6e205477b2b48a8229ba4728df802e09b885295947777ab96f11d9c01e04b47630fd82f68fb473b1518c311c5e32a47b46e31a98be241046a735096e9196cb3a34c46578efa64d194c9860b39f860a6a625193e4920b5a96d15cc2f6156e6b21cf452b290a301149ccae62f44830dda4361ce94b511dc04a00988260b19a91118ce562d5a875110ca4e10cd6ea5ef442f833841b187a191105c5c684a83b50e4cebe3d943231729bc60ed429f11385c61728c4e07041970c1a34d052c61e18281477b8a8ea84b40fb5e78eb903dca4e8f3409f190a19901dcd3e0dda7761e24073006a745019c3ca0948401002c066051817a01d908a01d867e002800201c8146019814a03d843238f8e6e89a9a6e019814a19f807205180f610c8e4a373809e002800269c85fa03e84420a74077051800a0008076065809e2a089fa35d814632283b61ef831b2f89931065c09e05180f619f8072019814a10c8e4e3e8800a0008e1216b8c8a38f8e6e109819673685f26e2976a17f9a69065c97e25e89762c9831a0658c322fc8d5273a8b3aa068cd1065c97623c88fa0659cbd0c6ce121ef8bf670195620628639065cb3ea5440f7051809e002800203d83b606585ae322419705180660ed809e6d0800a000817a17585fe89a9a2103dc06605180f6027819601c9b3a0ed831a1ef8a8227e8d7625f89762ce8cd22f897610c6cd526d2419705e908903dc066027800a00080f62e19b0217c9b41051c066002800259880db1519a45019c09e00280020368066111814615f81967249f1a17f9a49051c1a2019c09e01c8146036800a000806638485a6322406727d89fa151857e065a2726a99c822d3832271f806611a8b9602192366669a4a08a88550a7c5f217f9a29065c57e1619c89036c196)) (q (ReplayFast.packedGroup 6 0x5287e6a67814a9fa8c622a28a021f98d123508a6e8f0844227c830a19682fe8c08cda15c814a9fa8d428f087e6051880e72788161f28c461138b5e1469232217826223081290bfc14a9fa8d422a28a028f08d1211089f219682fe31a814629b8aa20b3877a0b1886a7308082146814a9fa8d4234484420c28c621f98573125a379156c01693944432a28a0215c844201c87da052a7ea31a8a8a280857211086a61568c561c9896221247270cf8e9205194fa5448d86541455b05287e634481460cf80723508a6e15682ce3368726214c7da3a4472754687da1c9455b28e855a8c046a715c81461a98071212c14a1f98d1235091be344814a1f98d428dea7ea8f08c62051802e0078496234880e561844e1f246a73dd94a5110c44259f4573052a7ea350a3c231887e634481463518a6e065a3a24ee96ea88aa37a349802e0079d2a1259646561826220544630a2875a3b5444301c833e0519a5650c41470528a8e2a28df60518d121f982f69eb8a021a941470cf80720dd8d3a1ea857205284421908d4219b846227f8a8e37d87d21e18eae3f38eba3878a06351884a35b8c8a0518c2a1f28d6216e8caa90b8645212c33e01c837634e87aa15c814a1108642350866e11889fe2a38df61f487863af8a0644f9142351a1a670a87ca2978546214a3c231a8b0a31196d686d88da2358d5230ca1ba3e68cda7308b5289e8986821884a86c4853214a64d281d13e45086420dd8d3a727964e1d387231f4847a1c849ff2a38df63508a8a33e9b36293a53e28096ea14ac93243c44431188a8e37d8d42442910e110968d118ca8e37d87aa0dd8d422a28d3a29b80fa25b8a0211898be14a827e9538e0e08483da966939a07d871725598b5118cd3a03e8d4219b8a6e33e99826cda53e8e784625ba921a27790020fd842633ea53e293946e1c58d6e3ff9ffa3fd9ff5277ce265bc4717808a8f63158c6a400820648945730528a8e37d80720cf85720129106a18871515cc33e01c814a2a38df615c91fa1a9967e1c5c5721ea83763508a6e60687d60b9813a09f852a683986d1a9c14a2a08aa234487e60bda7eaa18894220592ce8d48c6231a802e09d88d2125880e9d887ca595844e0d3851915cca8e37d8d422a28cfa6cda39e28096ea2f4910247a91d21f68a2e0f7c2e61c743db0dda34a965414b1a985720f68cfa0cf80720dd8d423518a6e05292120f7921625b988e0658b062938879052c6a615c83da2938cfa1f0833e01c87aa3508d462a08aa21c2864219b89de0bb89fe35ba1aa1c5814a83949ff0bb8d421c2866e1908a8e808a1a60f9a536839871a86649df01c86a60f685728e48d4233e911a44789dd118e6c611843df2a89a7e0f746a715c86a60f649df5baa6110f7c3de7618d6e8d446a735091e247984410f6c3da15c833e01c83763508d46226906e41a896e27794ea1a98b05277c89a15c8cfa0cf80720dd8a6e25b819653a496f288a48d226c33e69580711a9ca3e21e43db350857233e833e01c87aa0dd8d4629b949247991e208c983a28f83da21e8b051a6e35668d4693006a47515cc33e01c857260f9a5653b45730cf80721a48d4229b852a290a6b215c4693a5e983e64a8a2290f45730cf80721f0929629b8d4260f8d3a1a986923358a6e350852a344857235b88951a4dade0bd8d123508a8229b8aa28df869a8ca86922d6a3d51a9c66e1a987aaa5e8cda86b983e19098911a9c7aa0dd852a09f839a3838eae60f98921f4a3d91a6c2f614aa6b21d0407301c98d601c924635092425ba8cfa608a61234c8d265308a3e32aa82e634419728f83d901cc33e1a687b21a9896e01c8d4229b889a535836a14a827e0aca54ea188e0e6208212909407325b86a601c8a3a638831227f98821f9a7ea205897a3158c6a0fe98fa2588d8663b407325b86a63508a6e8c0833e1a6896e350a6b2277926a499831227f988234487e625081961cf880e5f4881609b87ca0fe82c648381aa01c49ff1a686fa0cf49fb6978e023d58aa9277ca325d1875a32c96a61fa819662082e246c9af24ea496f1a9833e1a687b23508cfa28f89de0c4828a1c391920c48a3e9f48d3200880320c48be22f7916604c896e49249df29b8cfa28f83da3508d462a289fa27789fe6cda53e2989d5628096ea10a8bd2459920a11e874e0b987de3e98139280c82a02d92525628c6a25149ff33e8a3e3509062419919127ecd421faa3b6419a022418a3c1277cd4244591121109429226ca8e5358df65a946a71a6833e1a9889a27d9901226c33e1a686a60a287b227d889a5a882de953813a38387ce084a02233a8c6a63d489b1a6833e25e987e1bed43a69746a71a986cb32b91cd1a9cd4264092624978442534469b60b8cfa4768d4247796ea984948e0cf869a60a828e1a996721fa8302808937e31a9826366970a3cca50d1a9ccfa4768d4247796ea984948e0da82de1a9a0221f39a0d1a9cc5631a982607d893633a469b33e91da35091de46843db) (ReplayFast.packedGroup 6 0x6cda48266046578d1a569191d64e5c697468e4973115bc66ea2d8c9e911445300584525f6452ba5898090eacdd637682123d6a8520ea4527152a072849855e79b4483595874111dc476120a16a1a1a079120c6ba1a3a05d11de17e81886a285644632918cfa927444302e893e093820910ccb2201b8841103c71a1c4a161082c166082433f2c684e2880430b28f8a190bfca2297841971d68cb1052c7d21f6966d051cd42344a37a9fa8b8a125802e0c291bd027e02a354a031022ddc63549dbd01cc09e052808a1fa81460cf80721ea8d4225e866e06582fe103908652e830219087d2869864e86787ca82f86b6113a085103c89a0bfc196052808a25e809e1fa814601c833e46c82fe103827e924a3563d4a336529440f1ea837660694a64e28a321f4a8ae6168c42103986e0a38a0a3549f91103cd423518a8e29ba302253a32e27b89f275c8d820f9a8ea94da0b674642ff027814a02287ea0bf43033508d4619542ff3508d4688391fe318a64d065cd42052808a25e866e02781462b8841e9f48cd6110409f052808a1fa81460cf807225e809e0659a564168642759419729b8cfa052808a1faa0223508c6a02da3c206583025ba809e318897a051833e01c87aa0dd8d3a10382fe8eb8e163c79b964078462822972d103c9aa93f42ff1ea837625b94b61c99455027c14a02287ea8088c6a02d8c5633e81460cf80721ea83763508a6e0279056527a3c20c081964bd94a20799aca9d0818a3d3949a3c1895a3399495027c14a02287ea027880d09be552005a649027c14629b8cfa052808a1faa0223508c6a02d809e8f081960c096ea25e8c620cf80721ea83761f28926180a39e349813632a84ca2829715027c14a02287ea8088c6225e8072108841e474809e4548be2a39409f1f48756825408b051833e01c8d422a282fe022826e280847628f809e120a62a103910210c440f1ea837634e8a6e1f6a56a5bd8e2a09fa3563ac8fd226b839e1e28caa05e851e3588c2a15b840d120ca8a2808d424158431027c26e11d8a3e2a28a020bf81460cf80721ea83761b8826e11d808a35082fe19b833e01c87aa214809e28f8a8a2808d42442843111dc08a35082fe19b81460cf80721ea83760b38476120828a7da8642214885d120c7aa120942e509829a48a44831ea83768e494b6120a48e1f68e0e272a9ad11dc2fe051807214994a29ab8475149ca8a09b8a0233e808a0cf80721ea83763508d3a14987daa1696f688791f638a82125baa3563ac8f4e0e7878aa5c817a147891e1748c463388d222878aa9149ca8a28083763509102191967909bc2fe05180720cf826e0b3852511dd422941948909bc08a0bf814a051833e01c8376350826e11d86a614aa3ae383821283c452b5a386a619b87aa027447759f981a0dd87d69418e2a3aca96ea5ca6a109bc14611d94a611d967e052808a05182fe29b852a11d880e1f3833e01c87aa0dd8d4234e96f6887869209f8e2a335826e26fa3563ac87ba28e8e8e312a66695b4477052808a0bf814601c833e1a9884a9728e91022c2fe05180720cf847602286a6214884b822968d1a9d4328e494b9022ca6e05186a611d852a02294a514ac04a0098826241408b11d82fe1a987ca0cf80721ea8d4229b852a27a89ee28e967e1a48cd61f696f61ee827e16e8c4a26f886e0058022022a3c28f597da1238c862e547bb0dd8d4234e8a6e5bd998a09f8e2a26fa3563ac839e1e2817a14785ce107a7ca395a3c2727a8411a4c7aa1a48c461f6837634e8a6e5bd998a09f8e2a26fa3563ac8b5a1dec39e67787891a4cad23509cc22cea8e612484b25c6452b05184761a987ca01c833e3508d4634e8a6e2a8a3021a4854209b88963598c6a1de8caa73087ba59f426f29b8d428c081462bf8d462a38a8a2a08aa28f78cd68f0a3d691ca37e360801e09b8d6a2df8886a10886d11dc6a61f28d420bf866e05180720cf8d3a29b847628f852a10c80461078426415a47232a91021eec7aa0dd87da6628e2a8d58fd20e78d6205e8c2a173452b1ea837614a88521b8452b33e8d4234c96ea2f8852a44246e31b897bd1a9c7ca35082fe19b81460cf80721ea83762a28d3a0b3852628086a6212886a50b94261b8829a19087d28f69f6e3ab8d6e1ee486b1ea83760a288ae217d68a32b8a09212c8521ea83761b887da1518d421ea8d263388b0a3118b522d58c8a35ba39252d829a0f69f627e39f8a7cc84d601ea2e91b8cd4234e96ea1b8905a1c9c74e19087211a9ca8a280837635086a61f68726415948a5ba8d260b98d423388c463228c5631a949e07da5e627190a11c9c7da2a28a02350837634e998aa168e2a47da3563ac96ea0e7878a05e851e349a73e33846a72a28a020dd8d42440967a50886475ba8d2632a8a09149c52659f87aa529981a61b85731f5a859149cd4219b8cda15c86461ea837626e98be1498a09191d4ba54686420a68cae7dc4573336a98a50c828a8599f71110c64647e42ff)))) (q (q (ReplayFast.packedGroup 6 0x3f14d233ae8f5e5bca39e6434b7f312928e1f4a96e18f8b7e33ae3d29804b7f4a38cc632e96ea8f08c892d2c7d272c46a72d48b2a1a98b4a258995262f951a0b8901e0dd87d234f8b7e0ed9cb20b5a65d2dfc7be2df8ce71fa880d2dfc7aa0bf901e0dd96de0fea9a69a79ffd2d2d8be546a08a61b46a72ca8b52258901e0dd8b4a2df8cfa8e78ce60ed87a2061839e383a3563ab8f525bc86a66264ce76fa9b3e337c7ea0fe4b7f630901e0dd8b7e0ed87a2061839e3838eae1a94b7f54787be2568cde4f181361ea8b7e76a4cdf312895a2f8907606e9d4d2d2c9624078ce63378cfa01ca54a35da61e3158b4a8228a1e0819861339d4b66959815337d51e335e08a61c4cd39879679327ceba324cf5e8cd4b532d495dd313ccaa9114c3f01ca5292d4cb52634865b640865a5a8a3b6641465b19698d130dc7e6293a5b21b8465b30d9902498925e2938d0221e865a95f990530dd90261f87de0b9836a498925e293887a6419b364b18cfa7618bde8f5a54a31598de4ca98f5300cc36a564bc744d913a3ea4bbf25180b52ddc7de62f4b536348b5264092624978b763ed99052ddcb3e6414b536348b762d4925e64192626408bab1fa93712dfc7565e34b7764199022cfcb5e2cf4b7338ca39d2d7c7ea1b84b5361f95de5a894d228c90a12d2d40e50b82065434b3f1b887ce57796a25348e9260a4b3754798c25b8962661c8b2f28c836a9304b2b65198ea2ca96ca64699422cb95026cd92c24af92c677f87e6629a3923ea98552cbcb2a3dd96c92cad94264687ea4b092be2c7d3721b84b131cb87325954b0b49087aa4314aff129a0ed2b8c092a334acb60887aa56a4ac70fda52d2b0c5aa29c82652afc25e7eb4abb005802a0734ab702b8b6a98e4ab309588192a1c9ea27b8b95299e15217f9ed5298dde673d831e79648570188855294e1867998566848458f17ca0c1160c25e206456b0ed9bc6163856a1538582816456b81c856a812458f6f1a60e1639c99271c9c60ed45972948596796858279f4597165857e85e4a5385b9e7a161a1c528dc64243e4a1f5a2967a82296a1281c2de4ac8f1620382123be49ff00880460b29cb9272d51a3dd96dd1abde761ab9e96154a1551abc57e1539e511a5c6961ab9f591a5c6961abc9ca1ab868a85749cb7d786827d549c75bb89c627285525e949cb271a14e15f9e49271c582161855678e49bb17ba0c126ac5260ed497b00880460b4493f2939c1a29e49270289fe9247d9ee15dc91e40b9fb615d9e01247dfa29ed9df5152c07e44aa93d149c54a149459314ca8c605b83d5158c08665ea5fe34945271498562164a981158de0e1589e2d243cb7e2fb49078ca8b7e12c48db88fa781234e39e04d48af0bd93b9226c37a9e2a505225c8366e348872b48f19202c80a1b8486b1f992cd217ccfa92e48430b78a321c747370d582ea704452b9418e2a3aca3561f387be924a96e14a827e899471b1cd8b8a1c647bb9b1917a349471b1248496344a85d051c1468a446e333e807235e410f0fd810e0d446bb2a28d6e25146930fb82ee4e1a4cd0f0c3c21a446a71f4a9711a8cebe3ca469358e952658d8647191941a5938a4e594837643d90f26cd869290e963225ba482592469343d90f23ea46471ea83768229632593965228c8cfa8cf964a88fa4010f0c3c25d186921f5837a0b983c21919a0e5e246471f58d3e0b983a6191a50638a8fd255c87aa5d786a232aa2fa1b846a31ea813a09f837a34f871e28789c228ba3963bd976e5de895223597811a4d7320f0c3c2556916245797220da973633e86a25c1807225ba52a35e972e1f38e921a494411a8d7361ea915e458a3424dc8faa5cb87cea1694410f0c3a61a8836a0f0916a459974a1a9a3425d093723ea87ce511a426a168e2a3558bb24ac46a70da974a33e916645a970a01c896e94a8d7a5d087ce3a494461a4d9824b18b1d0f0c3a61a886920f086a61ae8d3e03e971d1b8c7aa1f58d3e0daa5069b98e2a384a3563ac87be4d146bb1ea87d60da82e604e827e1ae9a0e5e346c7349a4121bf87022f2a30e1ef99711aed132332a9b6349a41284ca30d1a9c7aa1f58d3e0da82e66608caa94180fa9b98e2a384a3563ac8fd25f9878a358817a1478c2a1a987be17446a745686ba683971514acd3e0da87aa1f5878a147a50638aa3563f497e6358817a30a85d10f0c3c21a98e121ea87d634f836a0b9a50603e813a38a827e8d58eb23f4852a50fa342683945514ae96e18f87aa34fa85a1b19716460917e1ef8e8e1bf852a117a4b11b1c6c61aeca3e33ea43a8d08d3232d91525ba43c31ea87d634f82e694180fa04e8e2a5c7827e5178eb2a16a96e5e3863e28f8cca1bf87021ef83c11a9c7d60daa47e94146a355787d61a893ea8e4998a555821255da3423d3a74255b46a3425909a24395563ea95751a4d7261a495625ce82e61f587aa04e827e45c916e5d88cfa9e48faa29b944aa16975a28fa62d1a4d70e5c9a3925ce468f) (ReplayFast.packedGroup 6 0x33f8cf674c4867956a8122194d3b23ea0fd197dbee982a0c90e0c02a127435f3358741040c2f2040835d041c2668918112041865e0e04cd7286a32aa594cd30a690d130dc9526134bab0629ac92ddcad22f3a8e52d7c53a00684692d4cd121fb9a011aec6ba35d4b3f7b7a3c6846442f10b9edd2cdc1125f64b2b00b82ea9594a1f172a73a1744a03100a55515ac5ca15a49d72a88bd269f8fa9272c65a218493320b8a01218cd262ed8bca5baa3d6935469333e83061fba7ae59a8b1e31a80b5196c42a008804610782ca1c0459b04c8cbd154e6da0c8452b8f5a529120c8d607d8e36275a4e10bec2ae64a42d318385990abc2ae12095de0b48c360ab82d235e84810b4c2ae58842bb2f88446a3942af0ab865a12042af0dd848214a83ee2d48b2a15486920aea3723c4827e02082ae407818a8908a2e630993a20682fa2f786ee34942af120a3723c4808229383ee0ab82d2011804a6d642af0fba3723c4808204082ee8e982ae2dd42bb120852a1549951043c2ba0434693120852a1548aa61f8a99e654855f69f8691154e3b637d87ea2a38d7e31a80b64b5902114ac52a498925e1208b522ca99026418cfa761a39e3158c6a6378d8663d452b2d48b2a154901e157818a5f98e0e08496e2654893214a455f154901e2d48b2a06284825f9a3563d496f215796de5af8bde6cd455f2d4959e2ca455312083f61578d3e5b8995229e98c203e855261c455f1209252296855e44d968a5b78a4ea1a8faa51b83c259e856ea29455f34f84820fd92522968b522ca8862a1a8cfa20583c28e787ce15782e603e85521c78a2e612455fa1a8a4e48b989a7618faa3158c6a15b8d8615748631208a5a25998be21899351b1c3f66cf4647005a9b114ad6e294198c1120c52a12095dd14ac9ca14a94d228c926249799063348b3e61f8baa42896a114ac9ca191907e41e951e33486c652d87d234f87aa50b889a8e4852214a94a1191c9ca1918a1e34e8b5e33598c1287ca322d48b2a8cd8f528d58da60ed9b3e0fca8ae4074647272864634e8a1e2cd86e21f3884134ecdb23574647363864634e98c1191cd8e2d48b2a20783b61ef86a61f38db633ea39e34f88425afa3368a18f4e3d486463ab84465ee4db72109689363cb522ca8d8e5b8a3362108f521f3a3566fa8da60ed4d8f2d48b2a36383b6207c81e3694db301ca4f1369c3769f349cb0bf8b522ca9902588a8ae407995264089b22724b5323c8b51368c52222643030c0a7c535ac53694a4b532d4845635a4d8f1f986a535ad5f635a84825888d7b2df962535ad6221208c3758995c643790e26609b36a1a8faaa2d99ba55ba8a656c448343790e212096263349621120d5c6120962243790e258986c71fa8b1d120d40e5519052941445730d84561b1992e1209929248c9225bc4c372d486c611587aa623837664b992aa1a92924a3975a3ea8d3e1c99839120cd120bd8aa22938bd269fa4ca761a43a8e7a47a2f28c6aa22a5d61204bc700685411b1c4562d486c62ca4b774b892de01349338e88d8d1b1cd7a1b189324b5894e02d902124cc6c635e89325b78b761f98a5a6fa901e0ed8186a694b775b7837635a8e2a8d58eb2258901e35983b631287be2dd8d3e1ea934524ccd7a01ca4f21b18d7a5b787aa01c837635a8e2a8d5a54e0e7827e05e89624078d660ed8c4a2f189ee28597de0d6894e30d880624c8d7d30dc80e1758d7245e8c892f1e54a35d8933315820662d46c735ea3b61b18b7e24c8bc52dfca4e2f49ade30d493333ea39e258901e24c89de62649339418e2a8d58d6614ac3b614a9be91b1cd7a8ed8cfaa1a92c66608a4e01c86e2338a52a95287e63268c560f08962407855e0818b7e24c9689157d8b224c9861154e50638a8eb28d587d60dd881a6cf87960ed889a953839e1e18d66157855209f863e4079fa22b186ea1b14d7b35e9951249c3b616485222494d7b35e83ee0bba3723c48a7a09f808234f98c20be8da24079b3e0ed859215281861489df1368c37646b9b3e1e583b60e68d9f0b58b490becd3e09f98720b49a660be8e0e1f38d973aba3d935ed95235ea3a229e83f640796e2363c9de64e4a7b9328be2293887a29e4d7b2008d3e63096e203ea50661c8e2a6fa8eb22d283b535ad8be94196dd359c3767c54d5f695987134ed6e234ac7d62104d230fe88191a9dbea1b844571a98b521158b29300c7ee0c0a32526ac3fa6cf4457115992a340845664b89aa8e79292643896240789de5ac83061fb9c724dc49ab53a82ce01c983a8c9879a0a283fe1f09f21115cd2234a8d3a34487e68c592d635e8c6a3188c5a2a38d4201c80b695f8c023dd96de26c83065e883e68a8a8ea0329bea115a64a26a4d3b6548d2b34a87e68c586e2a678c6a02d937134ae3a264e9a5661c8d2a5b887e246c9bea40782160ed4d2b27789624074d23546907e41e951e334c7e62c74b7f01c8cd11a9cb522ca86a664a988e64b8cfa53aa08a60e929234f8d222d28b7e)) (q (ReplayFast.packedGroup 5 0x3e2e0ce15ea10536fcf8a3ec8dbe3f24b337be9f067c08b325e14fcb833a10a3e7c5fe7b14dbf3e7854636f4ecb354a19536fcb86125846636f8eca0058fb799b83213ecc3225daa0ce84285fa83e9fca3e9c24605683ca8b94f8b03585062f884663e287fb1fe8f9f819a0b23e5c5fe7af47fb1518dbe1fe8ecb086825e3ec9ffd392c2263ec4dbf017a1e68619efa2c98f951fec05e15183222cc85521fe880e0748e4a3e59bfa8639bf63548dbe8654e4b6939a4a7c08d527c28dbf937a5121bda4c62698ed51fec322307854610e8e4a36f8b32017815a3e980aa3e787fa3b280ee3eca16e0c7a1fe7d74fb32cc805e8ba4ecb03582268639ffe0f18d52865a4de3b2a5113e7c05e3e74fa70c88c1e0359ede7c19f0217e8d527bd9f0a7ac87fa937a5120f18ecb3b284093e7c6223e5c2268ba462386486228604f8b2f883220568246032a30a080a88250799313cdc0ba3cd4f5b03084fe3d64f733b488e13dac8be8a24f5b01f825a6734f4701b858623e843289f81a53cdc24e04b4f3358381f65504f1f14893ed3c6c1e6583818e56446bb31a86b93c1cc1ea3a4f034be94de03994493becefa07781f64ed4efb4d081e65ab4ef707781f64c94eef58588365824edb8c485413b5c5ca6bba2de8af4ebf01f95853acc5461f249db2768cd53a9e6de77e4e9b3a5935a03a93b13a5c0e2037974d3a4d3c203797613a3c27e0a3a8160ab4b37005844a2cd4e8b34f9909157c7e2a678aa61574e871fd984262598da1f4a3c93a0c44e2dd46ab29086aa8fd4e7f763821e7b743870e183e539ece5a054a5f61414e633208d75369c17a1478da5370c3ea3704e071a28e05397c6d28dd433f017833d10cc8fa10c4e5b08f91291b7c6de8b64e370ab95f50afca420af4e273188c5a31a80b62c14e172ba9395384c16673b4e0b0fa9b59381c4c25134df74dba9860899ae537ae32e1bb884d175cd069e445c717585c630e8541379c1e65b54de33ae8f5e5bc4ddb32aa6e5375e3de9b4492f235887e185892d373cc463734bbf20a882e2ef4cc333e8cc23328cb633e807295d4da717486ea1734d2f2938cca0b097c644c83525f78d2d309c2621324a6b30988e629a979626b4cc328f8cc2a0c485b3328da50afc2be2164da79048da5373c45e1734dcb452a4fd369ccca3694d2f84c8d2d369d7c60b091328c3a13234942d772c82d63694dc3045a51536dc8fa4f34d8f0da83765a946ab1aaa48535ece327094d5f) (ReplayFast.packedGroup 1 0xdbf3e2a03d2afcdbe3fd8abe0724ff736f8fd60ed857a072825e80a4fd77519ffd3f3dede15e9f01))))
set_option maxRecDepth 524288 in
private def tab1 : List (Nat × Nat) := [(0,55399466),(2,14524141822477),(3,8739493970741769),(22,45120029),(25,25819955855),(28,66975412),(29,1479788589988205597),(34,8601229854799880),(39,16799277072444),(54,62215725),(61,33484271257),(62,4296555239849501),(64,14864921993863),(65,489323741245377395940465804),(67,13287192601221),(79,6561154026616150029),(81,8985303291095208),(82,6415946448926260),(92,27702433451),(93,30913940105),(101,3099872387152409),(104,24337795628),(118,7436843799831081),(120,7569761910289),(130,14179201261190),(155,14179335478925),(167,2115545001960929301636),(168,16309646348453),(170,13147066932869),(171,55673428),(174,8776738604931753),(175,28642194053),(180,2768959386840521252364),(181,4297793131534877),(190,65120340),(191,33341648985),(192,17554119163042),(194,4494255868762229910),(197,8177301155289736),(198,34152480937),(200,16243074091068),(207,20080191621641),(215,2272956331815449743510),(223,4474619263752359945),(224,30917873291),(225,13078080593035),(228,181051),(234,36649579534),(240,24471747624),(246,2115120942819345),(247,6055649885725),(259,6697270428590119),(261,25277581452),(262,8386807884434959),(267,8386822136166448),(268,22279759104525),(269,66968787),(272,32122936969),(276,12531282546821),(277,28476217373),(280,34290919625),(281,61180557),(285,16791486097968),(288,4602484628554792474),(299,13150834999951),(300,31182112809),(306,31182098473),(329,16240656586797),(330,4602448914733434018),(331,62740103),(338,3104116989732395657),(340,16249252825148),(342,24199113351),(343,17137101782681),(344,17135354071689),(346,31724754084),(347,17135624611481),(348,1533338997470542361),(349,16239850231853),(352,25953378957),(354,16454869930151),(355,3392699685384774186),(356,11842743254678),(357,16243066171437),(358,946025819247525794220073),(369,12942524356746),(373,8989227417169054),(375,32122949799),(392,8386962506407951),(401,27418237575),(403,4268539525652),(404,17063652112409),(405,19593380510230),(406,16796054013592),(407,4006808822984237094),(413,32125832838),(419,8989154671674521),(420,34290888351),(421,12943191206448),(422,146005),(424,174907),(425,17556937473197),(426,3843834880349254292),(427,8597928905074733),(430,8988947709001358),(432,21245010063),(433,13287197848209),(434,22309405),(439,33350313637),(440,34290891956),(446,7395883545),(453,8738255420038175),(454,8988464387024040),(456,1126334332140490609178),(457,2199871742327149082),(461,1995641482896413373076),(462,12819014567381068),(472,13838566896273),(473,7048439057683078),(477,5022970814990),(478,389400958278242493419330746906),(494,8773300747840137),(510,41283453120888480891124623762860822537),(514,8989151986277024),(519,5299330365977),(528,8329640473),(529,8738252444690972),(530,2290680448861070703129),(532,4061570808345),(533,3699106086133257),(534,33476143769),(535,34290913481),(536,4602449322206653090),(537,17139657445573),(538,17549418646681),(545,33350340308),(549,11428729364),(550,2199942180328199199),(555,17136699139225),(564,8777836229894281),(566,3101524208400922),(577,4169151857929825321),(579,1173300048544921586585750),(583,8315354557268013),(584,14784696846),(585,8315353079557179),(587,11759218763010603),(588,66946718),(591,8776738733634193),(599,3681987596461879440),(603,11422415386),(606,28501427861),(611,1087900016641920569467945),(618,6803045299597456),(622,3392699678536782863),(625,16243074618508),(626,2356454054208233892504),(629,17556934847129),(630,2272848031429791132713),(631,9813376529),(633,17209454072986),(637,22309401),(638,6054709836313),(639,14593809532568),(640,1021879299393580904292484),(641,3483401557158672921),(647,4421844090102305960),(649,23380213668425),(653,6273821281380889),(660,3537448470930546733),(664,5216926062096908),(665,4294053208595128874),(666,605617366651361624988160170),(670,33468268697),(673,16386434642598),(684,13288130026121),(685,970258039749507813892),(686,27425577607),(687,295201444533129501396476906505),(688,6415123048637068),(689,13285581990033),(690,25817020980),(696,16035841395341),(703,3392551656247022117),(706,50415165),(708,2051487105161052909223),(711,17556937735330),(714,1163827537165161588667027),(715,3786692901401),(716,451186739279677568341611923982),(717,12530208809605),(719,8386822673037360),(722,11056284545341981),(724,34273578143),(727,8248834239844517),(732,8777019662107810),(733,30783656612),(735,17556937469593),(746,2995971087938577),(751,62490254),(753,61429381),(768,8987709009642655),(777,15965241025065),(781,17070260523060),(783,34290916532),(787,33484780149),(804,219673),(807,161305),(815,11429486858281),(816,8989158971638946),(820,8949220439767573),(821,4439367835573112470),(823,8985303419531408),(825,34276210847),(826,8989158832432290),(840,13288133439632),(842,4061839243801),(843,17139785613465),(845,469914741051359855680754820),(846,1811173474249858894861),(855,8777914221419170),(857,19524262050321),(858,17556949260459),(862,4493834069012474530),(867,33327430171),(869,7444243346351745565),(871,10035937754765853),(872,2199942180328200735),(873,8636413297055245),(876,34276208308),(877,4474758352510132237),(879,4258024139651045926),(880,14866131530385),(882,4493834203495223970),(883,15761099019404),(885,4602484030922917026),(886,8624233004678685),(888,161353),(889,8739901704512015),(890,14664815966901),(893,11014211964945),(897,13690644608068105),(898,7613177734705809),(900,13288136842889),(901,4494256487640688807),(905,17556010027170),(909,55617564),(914,1244720560422002185),(918,23123008137),(919,25414952597),(920,34291182825),(926,6063347908812429),(927,3391712454533718541),(928,30783658665),(929,4582425564586009660),(930,66711675),(931,4494184329055056405),(932,8950047236436489),(933,7050091112440329),(934,7050091143639561),(937,3392346058312933905),(940,49637421),(943,2143431149701520497289),(946,16792813860912),(949,2180722752185060116634),(950,4511848055746172075),(955,8950876149680668),(957,14175547701263),(958,14182023503887),(960,3609646666648399881),(961,65885839),(964,17137095488136),(966,3718155528371969549),(967,6062165289875480),(972,7262020649891855),(973,13766481482372),(974,8772542816397457),(976,11704364767277),(977,1966107460551843853),(982,31316581001),(986,31326309029),(988,1007260779500411312137),(997,3392486929884799524),(999,3392557298628977190),(1001,7190760319688333),(1004,295201444533129643725679786022),(1005,2180397363944972683324),(1010,8386822136166438),(1011,4258022476421024270),(1013,7190554290190384),(1015,33480354509),(1017,16380511993916),(1023,16378096074801),(1025,8385310039236644),(1027,8385307085922828),(1029,2180686230258692726924),(1030,10281332988987913),(1039,1381111266239533025348100),(1052,23130348169),(1063,31724750988),(1087,11703801371177),(1105,19522379332113),(1117,36657708558),(1122,19730420481562),(1125,7930658321),(1126,4494257453208291508),(1134,17144093698217),(1137,33480855193),(1141,31333109385),(1147,4439649310555860135),(1148,34290917017),(1159,14112771098769),(1164,28507736745),(1171,25814917649),(1172,99985),(1182,31853726349),(1186,13766353039497),(1196,23380213643801),(1198,51715725),(1202,34273581227),(1204,17549412613774),(1245,32121888397),(1306,33202208414),(1378,26213949583)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : fits4 (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).1 tab1 = true := by rfl
set_option maxRecDepth 524288 in
private def after1 : Store4 := carry4 6 after0 tab1
set_option maxRecDepth 524288 in
private def part2 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x23e90d6a5896152cac05202289828648c8a10780926e7a11a2e5a96257f881a0978b2a0704b97010925207049832608962256894e0148c8a2d0808a86495fa206880e2e58bee2e1a0ce34ed65e12142cb67a85a20b24b9713ea0ce58a87ea0838485260c08a0148c8a3daa186863898257e881a022805286480926e7825e070a11a2cac1521859edd260de5e23e9611121c61e7b742cb182a119022c08a2588c8a014841e25380b60b2a9622ed933257f8be2256881a2038486597900e021997a45e813602f812e22c83460d381ee00b890e346800a286490f91180f61bf8cf619e44873228052107808a25380b60b2a9622d08bb657f880e2068be2258895a0248ae267a81ee06b85a253d85960fe8a4e1218d1a9b18b2a01382f25bea30d121c052322808a25382ca10780b6a5895fe203881a2f899ea168859625883fa03d88010b2c0523228b420228962256894e57e880e1218bee2e182c9165c3ca17e448713e82cb58a87ea083843109ccd468f5a64e12187f1022c08a32240f301580f1069cd323498a3e2d586f2338413f27a89ee2e5a59d034c1669da40bf02f81260d08819022c052022997a45e81ee14080862d0841e034813e0989b3d04fc8ce3cd8bbe04b813620680c602f834e25a88ea2518a7e5be8e3224340d3014808a14080862338f362ef81a5026de2634ea105022c08a16580523e98b42034841e49485d2259a28a374a96258591ae505895605c821a04f880e20683f23fd809aa33846a07b901a2a682ca00e898209c8a923078541406e0ae2004fa32d0a922125801600ba8ce11a838a15081ee3078a92002c00a67d4dd32d08bee71e8b86a3a8431165c0520229252069c41e57ea96257f413f79e859676aa1ca8719b4686f80560698b223748fa204f4ff73fd831e4194ff77e09dea23e9f7d034c05213e808a0348f47206825210cd01a3fda109034cbe257e408b03488be03488920228fa610c90623d184e64c340d3014a28a0228fa6417896a3e985d202290622ed90425da8496034a2de2515063403976a3b4505f8a28b422fb8b863b490434c3904213990793b4d05e77085f275b443373e9dbe770906276d84322fd88fa2c88ed13d1de7a8718f4686f507b83b9b4612e935d022cbe2022506773e9dbe23e9db5022c0523e9808a174505f08a90537a485f2789500f4179cfa0889d15022c4fa0229052111932ea31900d414e512a3a900e4cb49c72668a19022d052022932d174c5d22715063a689cf9417c22608a9dd9403d00e406905708a9dc1414e1fa17ca10d022c08a354822a7a3504b349a52a33e8d42466504704b813629396f93e9cfa60149b9e09185f9410dd6e40fc4b676a5037139a0ed101c3ca101502f51780e25dc4fb70899d3913bc4ee76e84e687044ef13b84ea76a4fa701480929d981c205485f92afe1de354a1d5299dd7e1789d15252deea178a13917eca6617985e27c144d385285e27bf405301484d2819894a17ea0ce12aa16d252cabe1348fb642745fb2af80c217e909e01f84d26fd9bfa01484a20c8815a109812604b8a4a25280b601382ea8ca8ff117ecabe134909e3ed909e17e8abd3e6e18a137a16d2afc4d2819805276384da85b44d3014909e1348fa62afa03e2bfc4b68244abf1338afd134c0521349d5a139a091134c05213484ce76a40532af80527638f9a151909e41c83213edc2567ff4f9b4278abe0149d8e01fa18e8648bf68198322056825a0708e4f2c988f22448c32467a18517ec07e3ed43cf17ea0f9014cabe427805223c89120f3a1f682c902e770a1ea2c983b610e8e4e3e88f3e2ab820a7c180962e8a1f1082d09e0c8894e08243cf4278abe0c883ce1518f9a41c9d593e6c546427832215e907276f43cf42780522458abe0c8815a0ed81b63e69b266c89d5a17ea0a20f39ebe187a03e3e9cf5a32243cf0f3a7253e6c0522af82a537bdbe23e68e4210e85f283f42a723c909e24482a60ed8322322894e3d6901a082c1b602e82090a9ddbe76d919e6f840532af8322427815a0149dc201f825a07040973d685ee84240532af909e014825e0969d39014cabe0c8909e056903615181c2014808e01f80967569dbe7499db640f8b263918e4e37b8fa23cf9be217e9db217c9d6e0749da61a7826a0a988366af9dba3f38fa674e50370eda2c201f9033756857a76f501b17c8f9d3f3cf5a3b5c5fe7454abf0c8909e2af8ed623ca066863a1922fd8f9615199ed3e5cb269bf90193b5ced60ed902e40c8f960ed85fe3f35033a3183213b5cabe427891624488f20c8815a15181b62cca1f682c8b264068e4e3e88c322fc8541392ce4a7c14b330c8909e0568b326c99b2217c85fe17ea03e7af8ed68284b331518322427815a017903e3938fa217c85fe17e8b326f89c8a723a1068758ed79da83cf0f38ed52afcc8a2af909d40be1f615ea0b12afcabe0c88f8a864861e7b7861a8608fa67ff4f8b3e285f23fdc5ee7c14f8b0c885f217aa1da3e9a02d) (ReplayFast.packedGroup 6 0x21e849d1a5c88a1278a8a2e38d750cfcb1a138a3b20cf460775f9dc21859d150c2c9760c2455310d8aa28c58d8227ba609066dc5a254a905026c0926e781c284681521819edd014c19a0269bf66fe83160148b2a24e8ca22ed85521a54bb73188c5a31a80b62068dca93f880e01c8cc2112825e3b685d124ec09a0148d4a24e9576154a18a85b84c613ca0ce4109d8d24ecd4a2ca819a026a18e0c58052206a4fe2038b5624e9e5e1748c1a3cc8c668a28bb65854c67258894e325493b352819a2caa4fe2d5880e206809a6fd9bfa0c58052024825e3258c66317894e24e80420704c974cc965e7b781e6587493b38c8c762c1894e24e8c9632d8a9aa658a912cad5fe1548d4a42c8697026a18a06680523188c5a0c58c6a02d8cfa85b8d269848666330914a9b19d2a2ca869655550b3352809a57f819a0148c62316831631a80b6372a86a93f8cc274a82ce1a595a9421c3fe7ff506342c895231d4f33669895202d8e3139fd0629628ebd183ce7e797419b352819a57e809a8638316014962a31a80b655c89a225086021834f1b31a80b63188c5a8f7a3d6250a61e180820e6ff4b5b86284c685b460f833847a572419b014962a35295fa0269bf68639bfa0c5860e79785d243d819a15689a32d58ec9156cc6a02d8c62316a3d625085428b7a69200e816e111866a2a4a7de2a58cd9066cc6a67c9ede320a18a2c3814225a88921568b5a113a1863c68199156cc6a02d8c623169bf66fea3de8f58942987855a150a6923cc8a9a00e844623e866a86189a29f7460f160907a8468c6a02d8c624218916256890a4359ede6ff860e8609f361fa8d6e43850d70248c6a02da3f295487ea1138301421c09207281c2113802a05489421279bfd1a7c69e7d7450f427825a1434a1f8a68bc62874fbf50580e25824a130d38342286431710784260c841e367c907a40341ab0979b3d026ca1207883160148d4a0268552199409b35281e206a8a12014896625589628a2809a16085d1026d57641e9bd202645533208051026c9625859b4612d809906aca12078831601495fe15481aa199c41e4948c6231a8c5a2a88d265ef90864528cc227885d201c8ed906ac41e4948c6231a8cfa3168aa22f296ea0c0a3d625f81aa32d8ed906ac41e4948c622f2a3d65ba8c5a17490862b899ea9f7a4d619986021fc81aa07f89b93b6c9622a6855932dccb68ce455357f80523168551284c1e20c5895602d8be20148a12206a4fe599825e0988ca21749af62d58c1a2e29bd2250a84e1274cdf174824626e455b05c8ed9078c1e233780521568316203881a1fa91f20fe4cdf4cc863655d455b43581e30c58a12203881a078844ba1a8cdd078c3162f88a12206910e014880e328a4fe4cc86320ed844a11190d207885d23068c76253895299a96168a2900e42484f63ef41e32d587ce2068be2315907a447895a25389122458c765978af226e9adaa1d84f612784d2299855a22783ee58081e254f511f070838243e510f507910793283f943ec09241e81c2309c15226e4a13352841e0c5805257f8c5a31a8c6202d8dcaa1aa4fe32a8cc24ff95aaa0b8e350c5ca120c595fa014962a55c881a7cd86023208c25284c31655c86364cb431757e8d4a01483161748a1258a90f725989c74948c6231a8aa2306841e26c880e2069f3635c8d6e0fd85428b7a69200a803a05b8446113830e223866a389a7de25f8cda2718a91284c05258a8c6a02d8d4a0c585d23068aa257e841e7cd880e20685428b7a69235b87ea0fe803a05b8446113866a389a7de25f8cda2a48a9626989a23208a1225a431757e858235295fa58a881a20387ea0fe805235c9f363188c8243d812229285160c591ed43dc052320881a20387ea31a965e35b9f3641e9ce6245890a26e90e3318907a024841e127802a00ba5f60a7838a279905d437c41e3d2844e41750d755886364c84d4b0148ca30c88bdb30685512b6c5162039cce20646ff352a5262b68ca21bf8bd9434d1ba34950b77f285ee7ac4fbf3ef9f0223e9dd93fdcff66d150b3291887942bd91620d992d42adefa17ba0fd426cb5638c5097427a28a1748c1a648896a99a8c6610792aa3498b562c18cb6645992e4f08836424de860889ef9422cefa7ac5087107914a9ce507f4528a1d41ec5a29b55063351a4ca3af4f4b4b28f49417cc6a02d8c623168aa2389a3de8f5897e59650432e2817526ec9ba7b585da7b1501b72385566ed4fbf08885ee78949bb17889b93eddc8a15580013e9c4ee5d74b7b2de8b422fb4f377af9ee21a79e993afc50a2e2a8e5374cfb67ac4d473af85192edc8fa8614b2b13c84c6763a0ce260c086687490f3ef8741022c8fa3daa185014c08a86480521078c8a2608b2a253896202da9624cc95fe2ed9e5e2f78be26fd9bfa206880e5979ede0879d8e021917a04d812e0d3834600b96fa346890d2edcbb62f899ea168a11a1859ede8a882ca8334b2b014808a260a18e3228f6a861841e2ca9e5e)) (q (ReplayFast.packedGroup 6 0x191895a40b426b17685ea09b833e08a84de41e826a0b29e81137c9ba7f782aa850433f17b85da88b9d7e74582aa09a426f17a86320c884de306826a99a82aa31da22e828a1d22d8833d026e18e8339d8e8628b6a2c38ba23df8f2e15e809a41e9e5e0879ffe7b782aa203409b863a18a2c3a0ce174a11a6ff809a2ffa66a09b88f21ce457b4278322819a6d6151833d137c6120899ebe7bf9f0215e84dd184c5ee74541e302e808e315976231a9756078935a25989625d38d865d441e302e805202382ea5d88c6a5d58c623169172315831608181e658f86925c9973a32887d20df924e07889ba41f8abe0f2809d165dfde019a1410dfdffe7b7806686042eb013808e02e975e5e482ea2598962328a28a165a0fe75b837e840459708684c217b85ea0a988120949ef50a9c7e60a944c38639d8e862a18610fcb0e22780622ad42eb02380ba5e48c6a013975e4d982ea8339d6e840822608a9ec678992ba992a0fe191889e256976d0bacca20ba85da17a82f30bca14288b907a08a9e810bcc7ea8fc81e226e42eb0c5a18e2688c6a02d83023c687ea67c86127b742cb40382ab99a965d09ad9f2374408f322804f320804d017e0ce8418dbe017a03d013c08e83382aa3d180ba023a0ce0b2804e02e808e75b82ca83386b6833a10602ea0ee354a10e1b7a6c68399f421a2831e4d9a6c67d086de839826a089822a7b19e2605492ba024a0fe0708b2223c895aa4c89863b742cb842a106833909e36fa03e1198fca37b88f23ec42ab02e831612e80ba5d7408f320808d0a9c7ea0f041bb3ea83f9023c1ba02e831602382a64948962a58976246b945e3d180528639d8e864861a85b881a188831e0fc9e5e5bd808a59042a702381ba02e82a6013c0ba014831612e880e0aa936a3b4880e206817a02499ea2b885a216583fa21682ae013827e1a683a1013e30e0bc82ea309804e070894e02d42a70c584ba763a192186a1820aa861a860805220682ca0a99e5d0aad3de1fa89310a9d36a087818a0619ede0f2965e72a894ea03a8cd023c1ba02e8316427808e494825ea58881a5d8408f02e81ba0c584ba023881a20382a610f8bbe0aaa9624cd443f42784c23e242ab17c9f050a9d09e0c8815a40c82a60aa81c1023d09e7638486863a0662c98322427a16e10f808e3b244bb45ca9625d841bb06e84ba32086b702e8f465d741bb32084ba02e81ba3b4936506ec4ba06e80ba02499ea168975e203881a26e815207084c3253965d12ec4c206ea18e02e896218884ba79746230919b9e6bf44c306e80ba320a192186a1825d7881a0b29e5e130894e34e44c386384bb022977912dd09e2588f89121e192091848506ec0ba427975e206825e06e405f017a29506ec4ba0c884b62f6909e0c8815a06e81ca14e895a71e42ab17b82aa74544b712e975e427832205681c206f84c212d84c715188f2206880e4278466245894e2cc965e82c8e4a87a44c3427832205681be15181c212e84b60a9dd5a0a99dc106ed09e06e8f8912ec322427a18e763a16e5d7881a3b2a18e8198b26023825e10f44b7306a6d910fc15a07081be23c85463e58bf6888a191023c05e007808e7d7831e1ad843e38e8e463818ea2857875e326a9f5129cd1a34788b641140bb02e84a612d82627f244b7129a0ce40d9d6d129c4ba02e84a612d826280644bf0988819129c2627ff40bb12980ba12f9d6e0219b726dba0ce841a0ee13aa1021308bde4118d1a13144c312980ba12f9d6e83ba0ce13a84c284044c7354a10d130cb420219b726db88ce04d812e46a9fca0318a1112fc0ba40da0cd02ec4a602e84c212e84c612f84b6021881a7119c4a870917a2f78136411885a0d18d1a0ab88c67dda1ce262a1bd131dbf66fe84ba021881a85b84c6862917a2f78136411885a0d18d1a0ab88c671844c302e84a612e84c22bf84b618885d12d6de960889f09188ce1217b9ee9130c4a613084be12da1c267a85a2176a13902ec4a60c5903e12e90b218884be12da1c2021917a2f7813604b8a4e00d80ba79ea47a7ba82224f0462317484ba0c58b5a6fd9bfa0218b422f7812e411803602e8d0233e8e327b78c1a1fd862142cd03e12984ba42c84be12da1c267a8bde1689c5a26e50b32d699ea2f785a27169bfd40fc4a612e903e12f84b687080862d0997a45e88ce07b813604b91aa0319c46284a01940fc4ba2bfcb5a6fd9bfa0218b42233813604b91aa03184cf2849ffd130e16e131a18a32082ca86444bb13084ba40f44c376384c285b44a7129a0ce80f84ce83b44a71298afe81944a712a84a685b40f302b80f1410ccfa6cd8c953c1cb563494df35df847a62b4d8328f8a4637c48d398488d1144c12a1444d4b233a9390e0cb8e0e08531325cd322918135138e1f21859efd137cb6a0cf44db136a0aa75684f282444db13884da1379db9138e1c21389da9319c4921238ad200584692cacf0694a4b1b123849200a9a1914dc53635d493b14d8d7d23aca0e23a488b) (ReplayFast.packedGroup 6 0x25381561748c8a306909e03c8316014804e073881a20380b2143820208881866939f0269283b611390761568c769578d522d642034f88aa231887ea35c85ee22c83fa6928a1102cc5d2128a18e85ba18a7b78b6a2c380b22e88f7a394a4d21c28712857a22200ea69241d8669073c08a133414305585d20228c8a013814206bc4421454143022815642780f2014804e12885169bb814214381ae424818a08881867bf9f020ed8b6a2c390762e8985a3df8ece3d88d5247341af17b81677c08db67be414310484a2863a18a7979ede8618b6a2c380b2050882201b88fa8038ba20ed8f7a3df90763628ece616836e25b8f61029d00e183408b03c880e20681ae597894e05585d206b816603c909e013881a20383ca08080a61b08be614080528a2808a07385f2320905287d8db687a41cf3208ed1022cbe6427a28a1408412128a18e7639e5e861808a01588222c88c828648b6e2fd93ce05f81860ed8c3241d8f923948d8a2b3995a323864a1c2867285741af01380f2055909e2d08502174831606b81ce40393e22a8843217b9a4a15641cf0c5909e2d085021749bfa6fd9d8e7979ede08793e2156841906bc1ae055804e42785024038be62ee8b420c58c8225a8bbe4f89c9ea4388ea95241af7b78c82106415f2f88509055c0f20898ab2089804e12d850a05585a241c415703c804e08984b614281ce05581ae2b681e1055c916256804e2068c8a01f83b6396a5f66ff802a0558fb6406812a057a256a00880e3228d6e1bf44b701f80f201384a214083220568e1298c81be1518c8210c82cb863a0668648bf6393422701385160b2896208984b6130c15a168a5f512dcc8210f85f2121c5da854443f846860a86442cb03c881a09782c90bcca2e1c742cb0899b9e02482f2070420b7278d7505bca9205ba221073db9e99c81e103cc04e12881ce174909e08289660b28be232289628a280f2098824e42d9ffd03cc21a130843e121825221d854618e8e723e0a27a36e84b603ca262184a1e22da8b0e2e84613a1ca02512dddba76d8b6a2c58ba10b2c20a073909e0b28962098824e9bb90b612d42cb01382ca145448710f848642a863a01b8e7239b8dba371861203c889e87ba89a7bf448716185ee7c0443f7a29e8e73e843e7a142cb08289620828c820b282523f942cb073820a259909e8a28c8210c84b5082c1ce42785d20c58052013820a3228c1a1218442186a4fe32a8b560b2894e02d8e3234ca53e28f840a7ff850e18886930889eb1188d2fa407828e94342cb427861a93f8b5632285d21108c1a01483169bb862214382ca38c901206292810b2e39e0b246238639e5e86188fa4a08e327ffa53e102461b32285d21108c56186895a25386224ef850e08899122489925188dede4ef81e6649461b42780529bb84b64ef850e062991d143c5ee77644b78639e5e760a185121c20a133437f4e092fa1be93910b2cc8a7399095082c1ce0138be24278502320820a3b493bd082e192186861e0df41cf08281ce0b285a209181e10b2c20a013850e0828c8212d8485073c2ca08281ce17ac9626e741cf0b2809208282f225881cd0bcc15207842cb0828322258a6d612d8fd5082c20a11f82ca15185a20bc84df078a66aa4142f302482f207881524ae81c223c857a17a85da137457b863a11a862a1862c38bfe3dc42cb082847e02481be95482c9133c516013447f142804d082c3160138bce2f8820a02482ea168833e05481c24a699327278c8210bcd76239a3dd0cfc04e02482ea16881e10bcdd8e1769d7d0bace7a06f82cb05681e1082c322056822601fa63206f8c8208282a67c085ee86342a70138be24a6831664c9c9e1518bce128820a35da3de2fc8432393900509ae15e1a7a065089c50601341a73749ffd02eca16984408f227a7fa238404f01380ba12f81a6023804e41081a6322808e0138316089808609a8c1a418813604ba61200d909a349426b174819a0784227322909e0c8815a98c8c1a256894e04d8c7633fa61102ec1a6322808e01380ba5d88cfa234825a199909d069cc8206941e326e9bfd069c08e01380ba0c584ba12f8bde352813620683ee9c980af10c842d023c08e02e975e0a9880d026c0868a6408f02e9791017dbfa6fd84cd013c08e01380ba0ba809a0868966258822606980ae337a10675ba102017907a8a29e2683f889e23e9765069c66632840af02e804e02382ea026821a259896208981e246b895651785da17b826a8a282ca02b8cde306907a31d8ad22ba8b6233f8b5e069854618e8e72364847e1c28ff637c42cb75f99f2745426b42782460979eb1089e0ce763a18a1308b6a8a28579026c1e202e804e02382ea0c580520899b3631a8ca202d826a02682ca8419d6e840a0fe2278bae3df8ece238a87223c90fa78942cb17685ea0bc826f4d592ee8cd837634f9d5d026e0ce02684c109ace56360a479089c1e202e804e02382ea4da809a09a9d6e08a82267899ec699a820e9928f12))) (q (q (ReplayFast.packedGroup 6 0x38006027881a20380b2034c3ca03440b3427832267b84a202c909e322854604240b33228be2128909e119819e072409f32280065da909e00399e666e80ce0138646151895a027881a340941e0fe8a4e02c810b05084c60b240b327681da6fd409f0c89c7a9b6400f00184220278b8a02c810a2a88c6a31680b60558966258800e3d2817205390de11389e28f58302074816e9f7899a3b6414f056815602c909e0968519003c15a0558962259821a027810a31a80b631680b212880062e284220c885d213d80928a2937606984d20038dca93fa5fe151814e18e8e723e08bae2279ad1003c00e6b641a70699d8d003c4d20038a65069dede86188568624157027810a31a80062e281a667c815603f81e314b849d069c09e0428c6a02d80b20018b8a01484220c885d213d80924dd815603f849e00a804e191829e111895a24289168f5830241789e60ef81a64efa86a0df410b02c815a001809e042895625989626f4832217484f68a2937609799326489ada42b8a3e5ec8d32285a51a1fd83e27ac90861789fdd042c0b2056809e001810a67c99324f081e213d84c202941e339f909d042c0b2056809e001832217484f64dd99324f0a4fe069840a932807a04286f236a8e8502cc15a001809e2e284229c680b231a80b63fc849612485de005802a00b80fe0c885d20558966258825e2ae81e211786663e9908634d8351078cb8a125802a31a8c5a23b802e9c6849203f838a344801602d842211b8b068f5905e19889e69de8a99055c40242240b3001809e9c68b8a02c85d26f48ff2255815502cc0060278b8a02c9bd2125894e255864502cc006027a71a2e2832202480b22558966258a28a1248c762b5846e64c992282b90ae6b641cf861889e86240b3001809e9c68b8a3fc849619180b2053415b320809f00184223228b86027909e13e8b4206b815a25989622fb8f6a12e81b667999ba005a8ce82b992242b9b4641984e686141b713e8b862d08bee09e917a098928a8ea86f203d415b001909e13e976a03c815702993c103cc4fa2338086735409f0018c8a10884663d680f2055925225882466e7815a4f7809e1289c9e9d497da2ae819f1fe8141027c156322800605681ae2ce825e027415b322831a322819e055824609789660018f5a2e184222fb84ba66ea21664594f203a9d8e3b59dc1055c0f205680063228f5a130815606d81cea20a72d073c00632281b603c84c23d68bce2f8815610d84222ef9c9e0c0a7520f48d7627b8a0e8f797da308864651a93be245904e06941b705580063228f5a108976a2ef93de4ef81a610080fe66e41af5da8bbe2e184228f5a75266e4157322831a322800605580b219199e5067cbca64c40b3256976202c93c1055d76a050cf5a7638fce77040f30018c8a3d68b86108832213e80922d0a8ce53d822e03c9252259825e0918beea5884ba645814253c80ea053ca6676341438858a4e9468fb903ccc8a001832213e80922d080f205080b62538b95050cb86108a3d610ba7521918e9d03ccc8a0c8800613e8f5a2e199e68a886464f0895a5d89916039860502cc0e664540979328c95022c0860308982a53812d01fe70a34c407b93291c6127404f005a9f9001c04e128808a841a0ce01e8006840851614280961749e2638485867b1807e69b40971428516025881901ec08a841a0ce01384a201e85d24279e261618006840807e69b863a7b1822a75b9fca11080660f3a10901fcb0e03c407b01e800609680b211f407b13380070018be20134007022a106833804e128807a01f85d24279e2616180068408b0e0508e127b19a6e03cce7239b8f823cb8bae2e8889203c8aad050c08a013807e1458007841a0ce78985864279b6a01484a21409d6e83b822a18e8e7239b8dba371800623e80f222fa0fd001c05606780060dc814e35380ee297831e3888399025c25613081e20548ad901fc07a013807e025825a14280b313084dd025c08a833804e14083223849ec63208f9e025407f013851601e804e141881a097808a83384c28308c82179a10901ec08a833a10601380b201e85d24279e261408c8a1109ec608893be259896203c991d01ec0b2022a106833804e01e825a11f814283ba0c215583b61119fca60f840aa009f421af868a84386de839407b02c807e022a106833804e12885022f38be680f8dbe2c983b6055821a06da2ea21b807a83f4157022804e02c850236f83b60c8815a01fa1060708c820a940b301380b214541436e7896213040b30229d6e841a0ce01380b24279e2608a8be603c991e25893bd03cc8f223ea28a83f40b30138bce0c5850602480b20548c8209184c207082ea253844602d993201c842d02cc08a8339ec60cf85e217aa0c1022c08a03c84be013851603c881a022825232084321069edd022c0f2013808a055909e174831602c80861408d262d5881a443880e1128c8a3068f3220083ee14b812902cc04e6bd808b0228156174804e32281ae0228142) (ReplayFast.packedGroup 6 0x13f84a2a398b622e480ee04883420d3896a2a7894629fa32903bcc0e151813222488c201ba192862a0669be9e5d01bc21e4248b162e98f7e38f80ee10e8241018c1da2ef80a602b806a00184f613f80c2055841601b962e018415703084fe01e8422303815604cc1ae15040ab0c388ca29d40a70768006095800601a81da04c825e02980ae02a93bd097c2564f841432b4814104cc1da001825607680ae1088bbe001806a0298132a5885521f3808e14781b63db84da932826e4c340ab02a808d04cc2564da808e30381b6136a84e67940a7001813201a80ae00180a6076827a4ef93e29fa808e09780ce169851909ec1da0018be2023851a1699a4509ad39a4d293aa34f8da1097cb8613e849e105802a9bd425704780a5090c2227af421f7a282227bf42033118c3a059c42209c8dd5055c0f22dc406394f806101ac00601a8133076811f14f808d01ac1da01a80ae0018962047813205584164b28b19055cb4e3198c52302a75104cc1da01a80ae047855210d80061088bbe2a88c8625589660598c4630ea3de35da3d605584163db85422c4848a00682025d784da04c8a420d29b6601c4203076800602b806a32189622598c3a04784222ef8c468f7815610585420068d768f58f6e1228aa2154895610d8b121cb81d22e48166412830a9c286f6136827e5d4974e2259759055c00607685a602341432b98c51047c16601a8006047815625882021058c0e0509931080c0062d3846a02181cb0149761047c1660768bbe01a80ae108800631299325d89922357a39e055a6120148d324a2a9e228f90ae047a185059c1da01a80ae0018c86059a7ea29c8ac20148201059c06a001880e20687ce32183f20fd8262014945e594884255d411f87884d6829406b01a825a047406b01a83b607680ae001816604784f684a8c0e2588c5203c99324b28b75047c006076806a04741672068262047c962321851a2d38c52303808d01ac1da49484a208680ae10880061518c4630e8c4a05984f613f811ea78825a0988416206806a069a3de35da3d609c85422d8a3a601c89f291e991e644806a20e81ca39c863a7ff41cb3908f822e881c9069cc4a64c992235791b642b406b7a1a0a6878806a861416700181da02b816616c808d059cc4a1518c8614685a6128821a10584fa259a28a069863a39c8f8236e8166181821e0898b162279abea099f05089e1ea179a145087c4e2852406b01aa63d082c0f214a42030fc9f360f041e308fa90502bc0ae076cc7e00141cb82a843a87840ef784843a7a140af03b800689a80ad06dc5a60a841af00aa5f906ac6927ff407f021807d067cbe220f4173111807105bd0567a441677a49e3a1859dd9056c95202d40ef03b815a121a109056c5e6163409302485be054a4d9031c96a04a91a6031a6c21ae41573218005053e3de082414331480f32d1a71d03bc43e83340570908055033c38214d40b309a85fe3cd40ab177a7ea3db409f3a99ffd023c5fa2cf406f2e18b8e47180636698d45015c0ca0f2a6bd014c4ee862a16e13c9d8d003cf9a81940070018422003809e0148056174909e88c85de25989569a49bd2113905e27189e22ed40570038582014c0060278b8a003842202c80f2206880e01485d288c8c1a9a4844e015894e02d9bd22c1844a25f8559015c0b203c8006003809e2038052174a69211380ce2e2842201588269bc923222e895225d9bd22508d7247b4057001800e02780b203c880e01485d29a4854613d80ce20682aa02984a2069863a39b8dc60159cfa7459db6419806ea25405703c84a202c800613d80ce003880e027881a0aa805202985d29a48546069863a39c8dba2e281e2015881a507910e0fe831203b80aa0599dd9015c0620159e85014c00e02c80f2206808e50783fa0c4880e033910e7cd870a130817a0aa84a201493e2042894a134876a3638eaa0e78f3e8d590da2eb410b7b781de5b9408f02c84c2033800e00180f2203809e20682aa13d84a22e2849e013864615188f2244810a1348a660239ad1042c57a76340f3001809e2e280f216285d103cc0ce001809e2e284961918916253804e00b802a12480b205d8092003881a7cd941e4438c760e28ad611b81ee5e4a25613b9bf5033c0b2001809e2e284fa16285d202c800613e99ea2b881ee027800e206880e18091ca1f987e21cc872e1ca83fa033a30e9b1a445033cb7a5e493e229286366fd835d02ccca2027c00e0018c8a2e1809e13e8b4203380b2255896625881b62fb91ae03c85d209981720fc800613e8b422e1a92220399e666e801600b8732a33846a0e285428cf81ee3078a9a9b28fa29d240f367a81aa2b840cf13e976902cc006322809e03c8b4213e800e02c81ae13080a62d084fa2e1881a67999ba033941e0fe810a2fb80f69b1a30d042cbde4f840b30278c8a00184fa17499ea2b881ee2d084222e194f6003881a20399e666e80ce191941e1cc872a0d7895a0fe8a4e2fb409f003909e1608322)) (q (ReplayFast.packedGroup 6 0x5789022552837a0248a5aa3d95ca1f3a9723aea35e0ee81f62559619034c0961e580d2499926a40896a604893aa0fd8a5aa3d98821f382e604e827e94b83525d18a7203b4123499926a40896a6363a65e383a3560848f525bc98e204898820b9a58204cc95263e41232928aa26768d1221a82f693c86d22a0a51e33540d302587be1e5812226c8a5aa3d87ce04c8d3e034413334f8da234f82d625898a9048cd3e0dd811e04881324d2968e367a65d04cc796465939a1f58269048c7e69fa92ca31a820e048934a379852218c9ed1048d19623793d5047c7eaa3240cf3678d65032c52218ba64284584aa82e40af96d9145025c7be0ed80ce02b954a26c932e18c95e214887be1fa809643a90e60c0a11e1f495ca4538b5203f966a1b380ca31aa64a1499e2e310a00d033c0ae0339411042c7daa5c40cf02b95e202fc37a462a0c502bc7be0ed80be02b80ce26c9431033d4d634f87da0b5896254140bf02b8a3203380be20587e61fa988242896a503bc62e91540bf1e583f25a9896263b8c2e02f40cf02b8d3e03388161f387ea21080d30b589625b340cf34f83761e580ae28c83f24bf896223696cd031c2320ab40bf064836a9e08e0e3868212399a61a3c885f60b440af1ef83b602b819202f94d64c0a8ae0dd8d3e30b89c228b899253e895254440bf02b80be20793a902fc1921e5a3363d4a3563bfa44e295a80502bc7be0ed80ae4c080ae1e5818654194d60dda65e8d58f525bc94fa37a9aca11540af1e580ae4f393aa02f87ce1f987ea09a40bf0dd902a4098a320c08aaa3d4a356924a40209f82ae02cca969df40af02b895a02c96f20388f66377823902cc21663840af08598ed02ae39262740a74eaa3924e6409f1c6a7e9025e69224e409357891964cb407f505a386700807e573408f3658f15022cd3e0dd8ec501fd4163ef80de962957501ec27204f40630da82de018406b28a828e51e83a1019ca2a0a38329018ca2a900828e51e405f1dc9895015c28e99696fd014c6621cf400f8e498ad002e48a289400702b800e0018056014800a017824e0668069017e2a22e380ca67985aa9c6808601fa5ba08b993210d824e022400b8a885aa032881a0929bf20238b8e2e48ad249e808665c898296e9cd602f834e01781ee0028d15014c0ae00380569c680ca10880628a885aa6798ad22bb8052136975e5d88b2a3008416091a6bd014c0ae00380569c680ca679a2a22bb8ad216a80621088006042807a1548c021f380525d7a4ca0199086027859501ec0ae003805603299e6072806320380ae0038056206a71a03299e609485aa9fa80d25978052254936a5e4a4ca40b80a5015c0ae003800601584f689a8416078894e99c405701880ae00380ca108800601e8096024a26a105a6be99299324a68c6a59a849e2b4a67a0159fde7ff809f179a02d024c09601e80ae00380ca02780929af409f01e800e01a8005025c07a003800689a82461054093507a72d01ec00e001807a16f8152091a5f501ec0062d3806202b800e032842201e80964ef99324a6809e0c08c7e0f2816609c8ae6024409701e800602b800e04284fa2d38062032881a203965e31f8952253a28a0259f361278ae62e38c5205ca6d1025d3e202980aa073993d01ec0ae0018b4e018800e032809664c929a076896201e8c522b98c0a024e752127407b1088b4e30e84468f780729b4406302b800e0328be201884f601e80c6291809208f8d45024c00602b800e01884f601ae26a105406302c8be202b800e0328006146810a0318d8201881da033809201a40c75ec888901acbe2018a4fe32a80ae00380ca01e80b2101806a03140cf5eb80ae00380ca01ea0226459d624f080e253c406300180ae0038be2146810a03c80b20328422076925225889669bc806203380ee3148a3e2b997b2127410b1699f1903bc0f20338c522b9820a42b9921033c0f22f8844641281a5031c09e188932102ccbe202b800e032881a01e880e0f280960fe40ab05b822a1799e39029dd8e75f85e677040970038252206408f2038e122068056105406b3498a3e332a45e434849d018c226861400f029806a02b80623fc8a722e28b92003809664c808e10da882a4d8ceea4e409702b80a60188ff22e380c26798a7201a8095003c0ae02980623fc8b8a03099e629c806a001a7ea01b97924f8808e18d81b6003406f3fc8b8e03099e601e8c95018c0a601a80ae00181da2ef806202a93be64c808e01b92ca0cb820101bc00614f8c0e10d8aa213f8bbe13d84a20308422a3986962dd8b622e48b8e0c0816614d8546312896a22488ca2308a1a01b83c606a9e5d02ac1da001811e02980ae206880e13f81da13d80c201a80061058c0e02c8aa210d9f361faa8e62dd80ce1508b922e38c4a006803a284a6d202a80c502cc0a602b880e13d84160748006206806213f81da01a93e2691854603b870a507810a08783fa0d1812217f80b27af8f8e7ba41237c182227a440ef31284f6) (ReplayFast.packedGroup 6 0x54891b282b93060ab812f0619ac9048c0f69328d021bb86d68c3874247191d5046c80603d86d622b409f1ef98d9025ccaa3329aaa0ab40933318bd501ecbe201e400b0258092002885a0ab99821ba8b7e8ed87be28889323ea809e44490ba4289209027c14e6cd8b7e33ea53e66ea3b60ed80ca0f04097002879604b89d663595fa04896b602593be10089de0f6991209f8b9d025c00a04b89d663595fa027800a04b89d663581225ad82f63448aa204681521aa80965d74153644992a258991e23f89566494123002812e27581223f1929a0bd8d1271c815104bc156002a86a2938cfa8e7a4461bb812e05b8a024948faa059924105bc0220098fa9059c00a33ea4461bb812e8e7885a49489622558faa49f9286446928e23f927504bccfa8e7a86a29382ee49683560d68faa0fa8032008812d055d89263595fa05596b60b9a5061f58e2a084a3563d395fa5ad83761e5816691396f2647895a64441674ef82f22599911055d8d60488fc6624800a1e582ee1f4809e05581664ef81ae5d7847a18d816e29c84920d68a4222141af0dd8d3e947991228b96f2a2b8f4e3d4991e3aba356312878a369839d055d8921f482ee05581664ef975e18d989211e816e29c8492123835a8948ad20058a42644887264a80e67659d1e768416f62487d27efa0d212b9ec20799926254894e644991e28ba8ad059d29a4a583ea8fa8351055c2ee111a51e1c0991218f813f5bc8392a5b409f09f82c2924869a64a4097919813e100407734f8c4e358400b0028076025815624c816603f87e61b5809d059c07602581568d082ae28887be002816e0ed81664fe942a42894ad059c9328d082ae1e583c205993721f38806072a85a06b95bd072d68606bc75688e4167444920a05990b905bc07602581561ef800a0ed816e02587be1e583c234f81ae3c793f64f987d622641af24ca3421ef814e06b937220190fd06bd03a1968dda416416f02589328d082ae1ef814e1e583c205b93721f3880606980be54c87561489fd9069daaa0a381a505bc65a32a9aaa02f908d055c7be053a34233ea61e1fa89b22a3a02231a80b64dc841ea649d524b483e64c489f21498c7a5ef40ff34488629049c7101dc076344800a1e58156635a39e82b80fe57494c25ce969663481ae632415701d800a1f1815653b906e41a944a072a47a05486ea34783fe7ea415701d800a1e5816e82b80fe0558f7654e4157055a335072e0ae27241573d38f52084a356055a0c65ac416f05b929a4a587c6054807506bc0ea01840ff03f8b51066c97628f8cd503fd66a9c680fd053e69235a40770538cfa002819a52ca3428e794ea288897253793fe1e594c234f83761f481ae538a8ae4be8956539838e235a74e01d8f0a24b41af537944a25892fa5bc80e63d98dde253849a539419b0538cfa002a3428e78a321f1854606695ea43090ca570956238d80ea0b887562e0932225595f225895ee229833255e81f207a82920a097c1066c19a632987a8a19739066c7960dd81ae066988e622a4028d590d9066c2e21d5805606641af0dd87965d691725c9916e1f4828e28281a71938caa18f8ce9066e286643414f00294ee624975e8a1991231c89664ef400b002819a025814e1f98d123498d321b5a5a1053c14e066410b0de8109066c1a606681ae01ee4fe59997be32e8cc624c8e2601e41af06681a6002a2d645341ab0558455069cbe2066c00a048929653b929a6358fc6054816f3dd96b5053cbe2025407b01ea529002c00a1ef80960ed8cfa6698be293f966632e8cc61ba816e389a8e64dc8d6a3228ae62018c522468f41002c00a053a34263494c261e82e22f8a4fe32a86ea574851a0a3817303597d5002c00a1f1416f00d8aee00992521278511002c14e33e8446002816e41b906a2f8a4fe4dca7921428cc635b827105bc4468d08cfa1e5a4fe32a8cba331816e6aa90c64338e262f8a79209c850905bce365aca7d6210400b111814e8d08cfa1e5816e53a8d3e2f8a4fe8e78ebe3228caa5378c2a3128d6200294e105bc4468d08cfa1e5a4fe32a8cba331816e4318e3634f8e262f8a39e32295ea30a8c4a358800a57b416f28c87960dd8a0a4a392921158e26a2b8be294a901e1468c8a2a2825a098824e16b8105053c79653b95fa635816e0be81223f198d634f844657e98921e5814e32a87d205c8c2a35881933248fd905cc37634fa3363d38f523aba3561de416f1a68155053c12257e8fc6635837634f844662482e228c87961f48b760538ebe146850aa398c8a0358b8e312a36a35d827e29b89ae26f8a3aa78414f0dd929a4a58c9e1e1878a18f851e8f4a7de2ee9c9e2f9814e74c8d7627b8a69059c7dea1641570dda401054cb5259a80fe300937667c8dcd04fc2f625d8a420b08cd60d7811a1b586ce2fa8906a4284b104ed6fe37fa401048c54602487c502cc2c202c40931ef80920ed40d30fd87be2b181161b9a72e5f6826600a89628c7409302580d243990ea)))) (q (q (q (ReplayFast.packedGroup 6 0x76c28e0008006355a50d031c0c601a81d30008006061c7aa63540c70618002001806a0318cfa2588192072a33e073c7aa63441cb33e828e225a39e06bc7aa63241931ea98cd031c18601a80c664b8cca82ba4fe5d88966645a28662540c70a3896264888960314187000800601a81831ea94c105fc00201641730009801055c60266e8c8901ac002339817e0008156001805a355941e1ea990a111988693f8be201a82e233299d605c82ad05fc00206087ea05f41830008aa60558182001805a1ea9b3e5d2988664283f20b8875611e93ae2e086366398a46197418300087e205fdbea0164167000814d055c00205394d9016c05a001415332a827e034414f1ea8005051cbc2434413b00097fd04bc0023ac412300089fd046c0027cd4113000880d042c4f626040ef33d8cb5034c0021c140cf00087c9032c0021f040bf0009cb902be3661cd40a3128898d027c3f624f40971f9814501dccfe385406b000827e0a3870633282ad018c002507405f1ed800500ac7a200140130fd8a7a200a8f5002c1366034003002800202798da00280025f2990a002800200496aa579836a00a87962169906017812e4eb405f00a805e00483f6032405f0468a7900ac00200294da0028002642800a00480025aa98da0028796579836a00a988601782ae332a4fe349974a2f7a286639402b82ba3a264198e64de806232a80ea00a4013002800201a94da004809e63697ca0fb8096642406b000800a00493ae000800a1e5809e63697ca64295e6061807662182e201a82ae332a4fe349974a2f787562e098e501ac186737806a63c80e225698e501de3a282b98e66418ef25bc4013002800249b927200494daa6a9909004c00a000990a00298da02783f25f28aa6a2c988600482ae25d8a3e332a4fe5d2a60a03b401300298da0fca8b262195e61e5828e017836600483d627c8a169048d3232a8be28ae9749004c1fa004405f0b88a0a04e8caa1d5802b93f9749004c00a63683f2a2c809e5f2926e49c81fe004a4fe00a86ee1b5a2c5004d8865d285aa1d5a8c1000c00a028993201d8002028800a1e596ba57f80ae4f084020048d2e625805e64b82e6288871d02bc0a200295fe01d96ba00080ae9a3989601789660b982f264540af01d800a02896ba57f800264b8a2202b989601783dd02bc2f6048407700280a21e5800257f8a4e4aa92a290193c200498961f187d21fd887a0ae84929029761004c3764a792a6340a68e64b89722888baa9848b9a2f88bde5d899165bc80e63d38f523d59aca022a3563f48eea05f81820e6807679888aa0a18bfa2208011000c00a0289932000800a02894f228c95fe02b93c2a2b9922312840a1e580be93f8e92603895a04d40af028800a64c800a02894f257f879602b989602fa4fe5d8a286031c96664540bf32a8cca6aa992d02bc00a57fa0ae8e8992e25899160a38896648400300083b5028c002772402b0448451000c5461f1802a000800a0fb83f6031800200a800a216811a0ab83ee0fd8d3e9d08f4e3d482123aba356028954e9659331028c10a359a5064e7400300a800a02f800203380965b9962a4f880ae631409715180960288be22f7997aa4ea39a1518f420ce8575033c02a0bb854616480020028522033a67e4f840cf00a82ee15185920008f128dc854a1b98f41000c0be00288160008801032c8160028801000c02a02f854600282ee16480d200090fe5e4400314880024948aa6293a372a6aa60a1b980ca46140bf00a800a29ea8b202f80c75b991964f840bf00a8a7a34f800a20587ce0549629014cd0a01440a39848d261bb97dd025ca4e94699960d4402b15187c61e5800a00a80ce34f80a20dd80be02580c60538e0e92493623a392fe5b4414f3ab92fe042cb4a5a440bf02f96e5031c0a20dda0ae03140cf002802a505943634f87da04282d63ae950a8d7a59a07d894e54540a302f954d013c95a542402b15187c600a8d3e002814e028804e58a93e203398c5013c522151800a1e58156201804e1bb86d602595ce4cc87d218c9f6285ca11e10387560c79a469a4a0d255da646764404f151a4fe349a4122f799ba01381367468166037902d059d39e33c9369055c522151800a1e581561ba80964cc86321519fd2691891d055e4fe349a41266e85922498c7a3ff9fd1028cd3e00280a258a98c61f481530b5896265240a300283f21518d3e1e588161f38192054815632a86ea3588c2a24780a1055c54693fa41255d859243f41531518d3e002879672c80960b58eba93fa412387859292490fe3a3977d053cd3e00294be50587d22d282d63ae950a3878d662589305013e8c60e1853100ac5461f1830634f800a1f8814e46c81523ae815600a821658a402b1f891b20c1854634093ba1d186d61b3a4fe34999e600a804e14c8c8614941571e593324f88376148878e4ee41530028f5e387815235996f258aa3a2582415300287964cc93e20dd936282b81a9053c79600287e25058376) (ReplayFast.packedGroup 6 0x59b87aa29386e2a1a8006201963205fa459069c10e00e82ae288800a60c9682a2b985e256816f2779851043c0c6000800600e82ae288800a01687aa043836a06981ca05b819f428988105bc00200e821a0028a4e6cd887a24c82ba05b8faa0f099ba00c841e109a84a482863611e819e728a0dd072c03a000805a00187aa002810e0da81a60ab8a2262182e66fa87ce1c741a706987e66fa41a76428d028e881de94f98e65d280e618d83aa08d410f5aa96a644491163ea40c7043803a0ab8a2203181a68cd40c7031810e0ab94aa52381ce52941bb0338059069cf563808f528d58f4e084836a0a382de3c8a99a0e5410f00e821a0ab800a031942259c967e0438069031c03a000800a0868d2100ec2ae00e80c606e81a60da896e60b41a707481ba0ab803a03180721b8a4f20ab81a60da896e072948e1e58d5628141bb0ab803a03181ba4ea800246b80063558a0653541bb07482ae00e80c60028932076900a06e80e1076ccfa8e780020ab91ae0018d562588a06532808e53141d307482ae00e80c60da82ae25b9831074c2ae00e80c64eb800246b80063558a0653640c7002933e5aa80c659c80720a68cae93ca8465a18f2a36b9a5e50a81a65a940c700296a600296aa44591123ea8cfa50aa39e0a3969a22589625a7403b031816600e82ae074807293c8376288896e4289819074c37625b9875031c16600e82ae002a98e031807293c800a59f968e859829a1f4a96e1a8a845031c00a5b9403b05980c60698039023e7428928a2500ec0c6059808e0dd82ae00e896e288938ea3d87ce0f7981d00ec2ae28880f600e8caa90f938d031c16602382ae03181cf1b8807293c837625b87aa072c7ce288a85a4289489031c16602382ae07280c60dd87aa25b94aa15c981d072c37625b938d031e3a20ab81660dd896e33498522258962617408f0ab8166031808e069d1f230f408f031800a28881a6288800a34f934e5a096920a68caea3d89961f3808d069ca7a03d83f632aa43e4ce40c7031810f1b887ce00289320dd87aa25b942244081a5031c376002896e5a040af9b1809a0d44077002967e2129431015c00204383f61b18ac611a80ad00eca4e0fd8102a198bd24e98d028ea803a007804a09d890e01d8495002c00a015802a635400b015802a6369246490800a3ea80c504bc85a64c405700a8166031402b00283ee3b8800a0fb812e00a990a2938f1221ea01e0739832621926e49ca68a5d2805607241cf0fb8002206412f00283ee04b802a0bb81da20587ce07898c6073864289381d2a5b41e300283ee076879a20587ce04b802a293a3723c4856e21e827e8079a66383a3563ab8f5207896f207986421df9fc27fd41e73c4a3720fb923e48e98a20138bde1ee9faa5cd41e3076800a8dc827e6998e0e3ab83ee20587ce04b802a494805634fa3da48e41db00283ee04b802a61d92022938f1221ea01e481981e015938e013a45a5c740578dc83ee0bba3a63eb805504bdb3e04b41d3378993d073c37661d98c65e48e8a1ec8725072cbe2599804d038c0026cf8059015ca4e25e8e09013c2ee0fba24e8dc881a0518be294fa4fe033a8e633d87822d58d5e16d8b063388c8a30589a6317901500ae8ba002c1ca00280e21fa86e201c804e015a4f29878d7e3438d0600a8a3269589fa62041ab4eaa08a4e6402b01ca4f24e28c6a316982e619a20e00a8d9a0ed8e825c6412f0ed802b04b8029064e4fe2f8a8e62d58472158801632940e30138a32015800a01a81aa038819106ada5664240e306689f60ab406b28c987660c938ea2b87aa617895a61480e25bc8f528d5a49206a827e3b9894e20ca4f661a404f002804e1fa86e2535804e002807298789ee1fa86e2073879a00180ce01a89029878d0e1faa4f2995908252e830219080a23a0945901ac2ae0bf8cae90f404f53681ce07681d252f8d3e0138f4e3ab806a8f6404f01593060dd96f253f81e238389525458aaa270a54601341e31e68376699a44e09fa32e54241db0749522066c3061f88aa628f8d025ec819a1d141d353681ce0ab837625b41cf00294aa1fa86e2529405707289b201581cb00280c703280061ec8ac9015e00201580c628c819327e818b6959885031d522015a002002895653680c6545800603380c6001837634f94be1f487268f6945e3ad8be20518f0ea3985ba2598c8a53f8c56258892a542405700294aa61da00225580b660c986a1ea8006033920260c981e01582ae28f80ee21e9d3225998528a1971e2f88c8a2588c56361985d015c7aa0b880566aa875632aa4fe5c7417f982849225d8075031c7b252a406b1f494d9002c06a05f80c6074818a0008006002a342073400b0008006060818a0a381ca0648c4a0028caa943400b0008006060840a93f84623a68009062d93210294f24f081da648a3360628f522ec81e24ac992e332a4fe7819762191a49a0379d49078c0023558005076d4f24f0840a31281da64b8cca93f884e3a58009)) (q (ReplayFast.packedGroup 6 0x1a87aa0da981a1f5a5060b98e2a0bca35602aa44e259938901ad85a8e498a9014c032004800e014805636c994a01a93e251ca8ae6538a2e254993d01ac03a0fd87628fd993e09fa011014c032003805201aa39203e406b00c801200380526068d2a529405300c80120038db25489a5661d4033004836a0038056642982e63b8db21ec98821f782e69f982f238a98e28d5896691393a9004c002053801200c8002003805646b98ee4ea80c651c8a2e01a4013000814e00e803200482c2290a4860bd89762a889b634487e621a9d9e014a32a12581766de80d233380a500cc002053800e00c94d628c819d01ac132638403304680020538013642800f00e800e8d0807293c800a00483761ea8d3e00c806a24c868ea1a9102442872643c4033003803a8d0807228f8cfa1b8801234ca36e06e87ce94a8aa2002806a24ca54a1a3a39e31e8032107842622385ce0c2817a0b686565f9406b00e8976003a34201ca4f233e86e228f80121ea800634ca36e47ba43a201800a1c3a39e3308be200c8022107859a0f0401300e800e28f805600280124449116925401300ea3421b887ce01ca52a33e836a952884247c94ca12094cd003c00e00296aa015800e004806a01b836a60c98f262187b20b9808a4eb947291398fe8d589523d496f2639408b259a8f663987ce0bc406f00298325aa94da2cb988501ac002004800a1e44013003803a28f8976340806a00482f68e897b221e8a7a8f383f600b88ae1d0806e0d78ff2201a6c63b080061ec970900be2fe89d802e0d6401301a800e004803a28f97b2536983202f974901ae0ae00e401300296a9003c37601587aa0018002027806a0038012913a8ae9588e0e28b821294198ba25498a1004c09e01a87aa001800202280ae00280ba8e480124e7408b015809e1ea8006000806a0038a32a2b80b2022938d02cc06a027a392062408b1ea800601a800202789660b79a5660798521f582f101ac7aa001800200e8a3e8f380ee022821a01aa3a229e80b2201801e89d88ad01ac08a086809e1ea8006000a3a204f8069022c03a28f8d0234c8b9a8f38caa0278056038a3a229e83f64f4808a4f240e300e8a3e3408d322e6a3ce32a87aa00180028e897b2038808a61494fe02f9771022cd3e1ea8a2e2aa8f4e3d48f568d58fd23ba97e635888fa23d88a22738089038d85e542977e02fca32065409f1ea80060008d3e0dd805600e800a5b496820279692822943602f934e913a8ae38389c228ba54604e89525b640bf00296825a4a08a0049435027c03a28f800a8e8887a5b18a2ea2b9a564d3809e50d40bb4e3981e1f582e625982f261440af52fa39252a400f003985d015c14a02f807204380ae02e805693c80e1052c10e02b9909043c0ae02e80be015803a002810e01ca52a31582062a58aa201c93da33e814a95292561a3410f00e8a3e02b80ba02f805608698321ec895a00198e65bc8f4e3d482128d58fe253682be25380ee63f80b292b82e662140af02e80be01580ae043807293c895a27780a9043c95a277993d03ec85252e40af1ea80ba02f8056086803a25d800a28f8006256810e0af887a03b80b203e8aa21b88cfa660a86a20191ee41180ae32f83c103ecd3e05b80fa27798a1043c0be01580ba256803a002814a043813f002821a0fe87aa20587cea2389de53f410f02f8056086806b01a94a902ec00a02e96a600280ba445911202f803a5aa868e05240bb02f800a04381ba02e96e601ca4f2256a1665a396c21f4813d02ec03a2908a960028c4a256813a5bc8f523d5a3563ba97e6924817a09fa8222538ee620c80ba5b6912e1a340bb28b887e93d88a20358b9a02e835904ed126448868e5b1410f02f800a04380775b98db201d410f00e800a0529436695968102fc0560008006002803a08680be1ea990a5a9811a038d8822569bbe96f98e102fca9604ea90226a40a72a880be1f98d1269d886a9219d9e2e4a7a622340572588056038803a2a5800a0438aa201ca4f24f6817e1a3938a029934905fc00a3fe8fea400a392402410f015896200e80e20af8a4200293e24e3934e4eb895a1e6a39203b80064e780b30bd8d028f397b229e880622ba37a8bf9cd60d6405700e80e229080025f180b20b0800601587aa4ea40e30388962043938a4c093e236c81a9043c10e038896200e800a052817e4eb414b463807233ea4f2952814905fc7aa4e393061f6a88d038c00a25883fa038413b3f7a0ae332a9b693f813a03b82b619e410f00e8a9600289624d28fea3fb934e3f7a342043414b30f8c6233e8fde2a88a960438032011a7d20c3a32e2238309043cc3e28f8cc2994a7dd02ac0aa61340c7a21988101bca4e8e88d0203d82f65ec835a01b874289d802f00b876500ec2ae1b2810e031803a0ab8a22069807293c817e05290a2604414b00e80c604381a605f800a01ca4f20ab814a9cd81ca62d89de30d41cb01c9b3633e8bde95289de611417f01ca4f22a8800a59c967e) (ReplayFast.packedGroup 6 0x82383b500cd8d26328836633402f00483b601b800e000805a00187a6579400f00483b600380ce001802b1eb87a6569401300a801205c802a000801200b8006355803201ba0ae8e8803a0ab89620134033003802a044880200a80020018d56004802e46ba34233e82ae8e7896200c803e550808e54f403f00f808e3dd95d900fcf765754033500808e501402f00b800e5788652504402f00486c600ac00e00a95ba00a802e4fc801226c952e3dd95a500ac00e00b802a00ca4fe32a803e01597b228f82aea0b9415015c03e00a801200c8be2599814600380ba0fc895620680b6a39859e16e85b63228c763058106093a5366bd403f00a801200c8be2599a4fe003802e26c925201b8cc20ab803e4f980ae54d403f004802a00c8be230f8962599925293f8cc20ab8c6a2178caa003802ea0b93fa502940223f940500cc00e58a801200389b201b80bd00bc012003802a0fd8116946a53e58a802a00483f6045a51a94fa8f22588ac62a889b224c8a5a01c881a35d8e822cd8e5ea2fa7de33689a626782b2040a7ba058816900ac00e00c95ba00c9576004802e01883f220691b21f8803e00c805650595e6573802a3c98081018c03256e8032015941655d875a00b80628e88032015954e5058a320b795e65828fc2831406302e8033004802e30f89b202583c21808c8200c4057004802e0fd8a4e21e800e29e849203e856e00c80e200a403f05585c22b0402f003962a00489b202583c200f879600b95e100fc01226c800602f808a569402f00b954a8fe95ca34f837a1c8402f572874e56d402b57395e6a2995b9007ca260548895004c00e004802a0078002111802e2f8a4fe2068092675850a33280c20ab803e19d8062441403f93f8caa2f8803e3228c4a30e8f32013e7423d48bb23bba605007c012015802e2f8a4fe01383061f8a3a2157819a4eea27674a801e561404f015802e004a4fea2d8be2599802a43b95ba57395e6013879e1909416001875228d880601da19d015c01200b8be200a80565eca4ca28f82ae4cc954e56e94160b7807d015c02a02e402f58a802b004806e00b80026cf9bea33983fa112932e92d954a581a5be00a402f01b802e0e987ea1a9881601595ca57887ea99587d28fe95b61d4a19d00bc07201b801224c802ea1a8be233ea4fe05183fa599a8e69528cc2a2d881a16785b608382ae02a80b237d810a02681de7a99ea21769e9d026d53254b8a364f9402f55295ca578a39256d402b6ef80d1004c00e00b801201b9575004c02e004809a00a802e0f0409b55d95720f080a233940830ab80ee19b403334984ca02684b100bc00e02780820049332029800220195ba00c802e8e883fa505813606680de1d682ae0b38296748403302e83ee00c40a7027808220387ce029941e8e8933218d954e58281de039917608d40a70278032020809e293887a00f80064cc84923568636573847a02980f283640a743ba0ca836874e30e8d7a56e409f004808202780a300088061b8409f004809e33983f9027c08200483ee6609b3600f89325baa9623ea8af231e8a1e6bb408358a801201b80820008806028408301b8012339880e4cb83fa1f38aa2572954a6ef863611e81de38b821239a8f4e18a86265bc8c56147960610d8a4a254a60a597a0dd00bca4e0bd88ae03da3a200b405755283ee5044013004805620587e60039575015c00e0208012015881a000933258a941656e80de1d6a3a2a3540839e3801101bc11a36c4013003806e004957501bc0123b883c1004c01201b800e573406f0048056003933250587560314013004880a1fa8082015800e4fd931a54c80de01b4083004880a0039b3e02740130298ee2015800e00495c9015c05629e8082015800e03ec3c28ed9575020c05629e800e02040bb02e95e5020c0fa0158a4e20680024cc95ba15b887a20584922009f0e0bba3723c48636020a8be1ee84b2129847503ec0566cd881a00080e301c9529015c05620587e60294057003805658a811e55240570e983c2003932e01595c9034e59656f40c718d9ff902fc846578401b000801a11681b2171403f00f8022107842697c81c231285c902ed54e56ea39257340b34fe95be8e195a502ad31e02a92e902bcf2654c40ab4c68f264c540a70039629028d62a01ca65635f8c6257295e28fe80a1027c4a233e8c3e1fa80729528602915820e11e86367a78ef64c240134cb94120049549022c79e56d40771f495e501bc6360779d2e7a9a9369c94057077a45a18d85aa7a9403350595765738c724cc401328c9bbe37e8335003c06a00c8d3e1ea8376004800e015800a5b3967e01b96e601ca4f25a3a1661f487260d8864e5938eba09f8e1e2b1a44e4d2406f01a8032004800e002807501ac16600c4053000800500cc00a004800e5a9401300380560048032014806a01ba392022959e4e6408b00c805200380121f6805601a8d3e0da896602a8a2e0bc8aaa2748f4e951871501bc056003801200c8052))) (q (q (ReplayFast.packedGroup 6 0xb896601d402f017808600b809e01380161ec809900bc02e02a800a026402f0178086025806601aa7423d98dde3d382120078082026a7e602c80f632a808e258802d020c02202981de9714067007a4fe94f8caa285a50e09f97e23ce8063026800a020405f28b801e017806a026800a8cd80aa3d490a22ec80b25eca4fe28f8caa4ac8095017c01e8a180b203aa3363d5805e013a0ae0258e02026800a01982de02a405f38080ea1d683260a28099016c0aa02c805e1f79eb500fc05a2514023018803e0054007001802102cc006625403f001803d02bc00603c40ab00196b9029c00666740a300180dd00cc00600c409f001812d01ec00601e409b00195fd025c00664b40930018b09021c00653c4083001840101bc0060ff40630019321017c0061ff405700187f100ec006034402f001992100ac00657e8186005401f0019931004c00600295fa001800a431803a039801201c8076014a2860154013001802e00180160348b0a004806e068802a0028076015805e8cd8f522ec806233ea33e0078e3501bc1a2370811627b851a01b8e61004c006005800a03481a22c295fa0148be235195860048bc6040406300180ed00ec00600e806203b407f001821a04d840a750406300d87ee018407700195ea06b8015014c05200d4073005800639d406b0019761004c0a6004405f001800a57b4037001802f00d8015004c0ca004402b03280bd003c0ca68b4007032800e001402335085d5005c0ca001401300585d1000c0ca00080062c28081000c02e9038d42004800201f80420388f0600a400300b841e008800200a402f9038d4280880ca00b80ca00180122c28c6201d402f1b8800604480d100ae40e8088c1215a80ce427400f00487b61e995e2032802e2038006206a4fe2f8801242e802a579809232e844a3898962003402f00b95be00490ba55780ca001802a5798cfa014a39e4fea286575405700293fd00fc7aa4e84037013879e1ec95d1005cc1a322400f322800e00580da00d80c200480021058b4e01580a2302805e00f806a01ca52a0019416321826234980b2026407301a800200480061e995e1017c002004a00e94a805e585818e4cc405703080da00084162d380560044017004810a005805730180a1005c05600b801203080da02a8036041801603f84a2203800632180722d9809e02580869bb84f609880ba02d80c619f8b162e88f863a8861e1db83120fe83ca17c9dd5027c01203f80d602b809e1a08d561ab80b2026876e3aa8f3e2eb8892227a28a02d40af00480ae1aba3221ac8f860138ea21b6809a1db40c70479e1d02dca521539e4102ac10e793407379180727a24017042801204180aa02d800203180da03080120058496046810e182811f788854e789410f0439e71046de4e78b85f2787410f1539e91042cb4e041c0da03081030328415036c0da00440c300480ca030881903fde36796854e79e40731539e69013c00e013967600295a9013c00e56a800e61080fe00380720138c3e903983631587ce07d89360eb40ff003983d03ec12200840f304d820e3be9cfe3a68f01011c04634940ef00295f9039c00a57040e300086e1032c05603240df06093fd034c7b61e995d1033c546976401b00683b5004c0120ed40c7151814101dc0760ed40c31519d4502fd21e0ed40bb151a2d102dc5469a040b31519b8502bc5468a340ab1518469029cc3a0ed40a31518c51027c09e795854e78c409f15f8566844409b0268097025857e1539cf1026c09e15f8566026409f298854e78d831e778409b845831e7d1409773d856675e402700980fd022c02614a40830098b1d01fc0260c040770099d3101bc02672740630099371016c02631b40530098fa9012c02691e40470099149010c0265ba403f0fd803700480ce206402b1ed8029008c03600f906a28c91e21078046008842a43182c6002828a44683fe7c49f1e1a18cb100fc03600f803644680364a592120b9841e108815e45b84b22f7927600d92a24a590c60138c3e1b8836a4a18c561f3932900fc00a431403b344842210a87ee0c1874900dc05600d80120ed87ae0014037004805a429402700e80b60098af601280422b780364a68012255894e0718c52684805100ed25200e92aa00f815a00e80b62be8b022b7894e3898bbe8088406257403b004802601081be02d882e2bd882a14e803a5628062251403b2bd8012010853a00981be00e80522bd8012010853a00f80262bb8ade044847201b8be2064a58a561406f00f80b60098aee00d81261259d1a2548c866c383b100ecaee00d87e21278039018cc7e014403b004802601081be00f80b62b78036254894e04a9af611a8af62b780ce3148039014c0120ed80262b785d2149800211c403f00f80120ed80521ed800600f805700480cd014c05200f80120ed87a642f405301480b601390ed00fc03e19f80b64aa804f01ca97500fc0b6209901243391e644c9292288803e253928100fe8ae491403b) (ReplayFast.packedGroup 2 0x33180263898a8694a8a8a015872a122800e00880ae04d807e00f9d3607584ea1dd400f258801a3229faa219a70a06d9d3e0038031009c0363498cc60118c5a022400700d8d1e0108026001401f00280160248051002c02e01d801e026800a02a804e0088062077a3a20168952083404f)) (q (ReplayFast.packedGroup 1 0x2a002801e33ea39e01d80368d08002005803a03e801201b80a2012807a27a807203a80063498cba) (ReplayFast.packedGroup 0 0x0)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check2 : (runProg 6 (evenMask 217) (after1,get4 after1 0) part2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z113:=zl 2 0 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z151:=zu 3 0 [2,19,35] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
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
  have Z247:=m.sepC 5 (by decide)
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
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z283:=zu 5 1 [4,21,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z292:=zu 5 1 [1,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z307:=zu 6 0 [7,2,38] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z316:=zu 6 0 [4,22,38] (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z319:=zu 6 0 [2,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z388:=zu 7 1 [6,15,39] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z394:=zu 7 1 [5,15,39] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z466:=zu 9 0 [8,13,41] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z568:=zu 11 0 [10,9,27] (by decide)
  have Z573:=zu 11 0 [10,3,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z581:=zu 11 0 [9,27,43] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z592:=zu 11 1 [10,9,15] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z676:=zu 13 0 [12,9,5] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z697:=zl 13 0 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z753:=zu 14 1 [15,12,30] (by decide)
  have Z755:=zu 14 1 [15,10,6] (by decide)
  have Z756:=zu 14 1 [15,10,30] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z808:=zu 15 1 [14,11,7] (by decide)
  have Z809:=zu 15 1 [14,11,31] (by decide)
  have Z811:=zu 15 1 [14,7,31] (by decide)
  have Z820:=zu 15 1 [11,7,31] (by decide)
  have Z825:=zl 15 1 [14,13,11,7,47] (by decide)
  have Z826:=zl 15 1 [14,13,11,31,47] (by decide)
  have Z827:=zl 15 1 [14,13,7,31,47] (by decide)
  have Z828:=zl 15 1 [14,11,7,31,47] (by decide)
  have Z829:=zl 15 1 [13,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1057:=zu 20 0 [22,28,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1078:=zu 20 1 [21,4,52] (by decide)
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
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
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
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1169:=zl 22 0 [23,20,18,30,6] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1270:=zu 24 0 [26,8,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1290:=zu 24 1 [25,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1339:=zu 25 1 [24,29,9] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1357:=zl 25 1 [24,27,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1364:=zu 26 0 [27,24,58] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1375:=zu 26 0 [24,18,58] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1438:=zl 27 0 [26,31,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1491:=zl 28 0 [29,24,20,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1529:=zu 29 0 [28,13,61] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1538:=zu 29 0 [25,13,61] (by decide)
  have Z1539:=zu 29 0 [21,13,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1556:=zu 29 1 [31,25,21] (by decide)
  have Z1568:=zl 29 1 [28,31,25,13,61] (by decide)
  have Z1569:=zl 29 1 [28,31,21,13,61] (by decide)
  have Z1570:=zl 29 1 [28,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1654:=zu 31 1 [30,29,15] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1678:=m.sepC 32 (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1743:=zu 33 0 [35,37,49] (by decide)
  have Z1745:=zu 33 0 [35,41,49] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1776:=zu 33 1 [37,49,1] (by decide)
  have Z1777:=zu 33 1 [41,49,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1852:=zu 35 0 [33,43,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1913:=zl 36 0 [37,38,32,52,4] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1953:=zu 37 0 [36,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2193:=zu 41 1 [43,45,57] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2198:=zu 41 1 [45,33,57] (by decide)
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
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2982:=zu 57 1 [56,41,25] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3160:=zu 61 0 [60,63,53] (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3183:=zl 61 0 [60,57,53,45,29] (by decide)
  have Z3248:=zu 62 1 [60,58,54] (by decide)
  have Z3250:=zu 62 1 [60,58,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3323:=zb 0 3 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3327:=zb 0 5 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3349:=zb 2 5 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3380:=zb 5 5 (by decide)
  have Z3392:=zb 7 0 (by decide)
  have Z3395:=zb 7 3 (by decide)
  have Z3399:=zb 7 5 (by decide)
  have Z3412:=zb 9 0 (by decide)
  have Z3413:=zb 9 1 (by decide)
  have Z3415:=zb 9 2 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3418:=zb 9 4 (by decide)
  have Z3420:=zb 9 5 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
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
  have Z3501:=zb 18 2 (by decide)
  have Z3517:=zb 20 0 (by decide)
  have Z3521:=zb 20 2 (by decide)
  have Z3522:=zb 20 3 (by decide)
  have Z3531:=zb 21 3 (by decide)
  have Z3540:=zb 22 3 (by decide)
  have Z3546:=zb 23 1 (by decide)
  have Z3547:=zb 23 2 (by decide)
  have Z3550:=zb 23 4 (by decide)
  have Z3553:=zb 24 0 (by decide)
  have Z3557:=zb 24 2 (by decide)
  have Z3559:=zb 24 3 (by decide)
  have Z3560:=zb 24 4 (by decide)
  have Z3561:=zb 24 5 (by decide)
  have Z3569:=zb 25 4 (by decide)
  have Z3574:=zb 26 1 (by decide)
  have Z3581:=zb 27 0 (by decide)
  have Z3582:=zb 27 1 (by decide)
  have Z3583:=zb 27 2 (by decide)
  have Z3585:=zb 27 3 (by decide)
  have Z3586:=zb 27 4 (by decide)
  have Z3587:=zb 27 5 (by decide)
  have Z3589:=zb 28 0 (by decide)
  have Z3591:=zb 28 1 (by decide)
  have Z3594:=zb 28 3 (by decide)
  have Z3595:=zb 28 4 (by decide)
  have Z3596:=zb 28 5 (by decide)
  have Z3603:=zb 29 4 (by decide)
  have Z3613:=m.conC 5 (by decide)
  have Z3620:=m.conC 11 (by decide)
  have Z3633:=zb 33 1 (by decide)
  have Z3635:=zb 33 2 (by decide)
  have Z3637:=zb 33 3 (by decide)
  have Z3639:=zb 33 4 (by decide)
  have Z3641:=zb 33 5 (by decide)
  have Z3652:=zb 35 0 (by decide)
  have Z3653:=zb 35 1 (by decide)
  have Z3654:=zb 35 2 (by decide)
  have Z3656:=zb 35 3 (by decide)
  have Z3660:=zb 35 5 (by decide)
  have Z3670:=zb 36 5 (by decide)
  have Z3671:=zb 37 0 (by decide)
  have Z3672:=zb 37 1 (by decide)
  have Z3675:=zb 37 3 (by decide)
  have Z3680:=zb 38 0 (by decide)
  have Z3682:=zb 38 1 (by decide)
  have Z3684:=zb 38 3 (by decide)
  have Z3688:=zb 38 5 (by decide)
  have Z3707:=zb 41 0 (by decide)
  have Z3708:=zb 41 1 (by decide)
  have Z3710:=zb 41 2 (by decide)
  have Z3712:=zb 41 3 (by decide)
  have Z3713:=zb 41 4 (by decide)
  have Z3715:=zb 41 5 (by decide)
  have Z3721:=zb 42 3 (by decide)
  have Z3722:=zb 42 4 (by decide)
  have Z3724:=zb 42 5 (by decide)
  have Z3733:=zb 44 0 (by decide)
  have Z3735:=zb 44 1 (by decide)
  have Z3739:=zb 44 4 (by decide)
  have Z3741:=zb 44 5 (by decide)
  have Z3756:=m.conC 4 (by decide)
  have Z3758:=zb 47 0 (by decide)
  have Z3759:=zb 47 1 (by decide)
  have Z3760:=zb 47 2 (by decide)
  have Z3761:=zb 47 3 (by decide)
  have Z3762:=zb 47 4 (by decide)
  have Z3763:=m.conC 10 (by decide)
  have Z3764:=zb 47 5 (by decide)
  have Z3765:=zb 48 0 (by decide)
  have Z3767:=zb 48 1 (by decide)
  have Z3769:=zb 48 2 (by decide)
  have Z3773:=zb 48 4 (by decide)
  have Z3793:=zb 51 0 (by decide)
  have Z3794:=zb 51 1 (by decide)
  have Z3795:=zb 51 2 (by decide)
  have Z3797:=zb 51 3 (by decide)
  have Z3799:=zb 51 4 (by decide)
  have Z3800:=zb 51 5 (by decide)
  have Z3810:=zb 53 0 (by decide)
  have Z3811:=zb 53 1 (by decide)
  have Z3813:=zb 53 2 (by decide)
  have Z3816:=zb 53 4 (by decide)
  have Z3817:=zb 53 5 (by decide)
  have Z3823:=m.conC 3 (by decide)
  have Z3830:=m.conC 9 (by decide)
  have Z3843:=zb 57 1 (by decide)
  have Z3847:=zb 57 3 (by decide)
  have Z3848:=zb 57 4 (by decide)
  have Z3849:=zb 57 5 (by decide)
  have Z3854:=m.conC 2 (by decide)
  have Z3861:=m.conC 8 (by decide)
  have Z3866:=m.conC 0 (by decide)
  have Z3868:=m.conC 1 (by decide)
  have Z3873:=zb 61 0 (by decide)
  have Z3874:=zb 61 1 (by decide)
  have Z3875:=m.conC 7 (by decide)
  have Z3878:=zb 61 4 (by decide)
  have Z3881:=m.conC 6 (by decide)
  have Z3976:=zp true [7,11] [32] 0 1 (by decide)
  have Z3980:=zp true [7,13] [32] 0 1 (by decide)
  have Z3982:=zp true [7,14] [16] 1 0 (by decide)
  have Z3984:=zp true [7,14] [32] 0 1 (by decide)
  have Z3985:=zp true [7,19] [16] 0 0 (by decide)
  have Z3988:=zp true [7,19] [32] 0 1 (by decide)
  have Z3998:=zp true [7,25] [16] 1 0 (by decide)
  have Z4000:=zp true [7,25] [32] 0 1 (by decide)
  intro h16 h23 h48 h62 h64 h78 h87 h88 h92 h93 h104 h112 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u40 := (R u104 (m.sepC 39 (by decide)) 104)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u46 := (R u62 (R u48 (R u45 (zu 45 0 [44,47,61] (by decide)) 45) 48) 62)
  have u47 := (R u48 (R u45 (R u43 (zu 46 0 [47,44,42] (by decide)) 43) 45) 48)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u56 := (R u120 (m.sepC 55 (by decide)) 120)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have u63 := (R u64 (R u62 (R u48 (zu 63 0 [62,61,47] (by decide)) 48) 62) 64)
  have u60 := (R u64 (R u62 (R u48 (zu 63 0 [61,59,47] (by decide)) 48) 62) 64)
  have u32 := (R u64 (R u62 (R u48 (zu 63 0 [61,47,31] (by decide)) 48) 62) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s34358 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zp true [7,26] [16] 1 0 (by decide)),(R (R (zp false [15,23,33] [] 0 0 (by decide)) u16 16) u88 88),bk1.1.1.1.1.2.1⟩,⟨(R (R Z827 u78 78) u112 112),(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),(R (R Z827 u78 78) u112 112),(R (R Z827 u78 78) u112 112)⟩,⟨(R (R Z1624 u87 87) u93 93),(R (zp true [21,38,62] [] 0 0 (by decide)) u63 63),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨bk49.2.2.1.2.1,(R (zp false [23,33] [40] 1 0 (by decide)) u88 88),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z172,(zp true [14,25] [16] 1 0 (by decide)),(zp false [18,29,51] [] 0 0 (by decide)),Z172⟩,⟨Z1031,(zp true [11,37,41] [] 0 0 (by decide)),Z1031,Z1031⟩,⟨(R (R Z1965 u40 40) u46 46),(R (R (zp true [28,41,59] [] 0 0 (by decide)) u60 60) u93 93),(R (R Z1965 u40 40) u46 46),(R (R Z1965 u40 40) u46 46)⟩,⟨bk107.2.2.2.1.2.1,(zp false [3,6,18] [] 0 0 (by decide)),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨(R Z347 u87 87),(R (zp true [25,62] [16] 1 0 (by decide)) u63 63),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u23 Z1159 23),(R (zp true [13,35,38] [] 0 0 (by decide)) u78 78),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨bk107.2.1.1.1.2.2,(zp false [5,30] [46] 0 1 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨Z3434,(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),Z3434,Z3434⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [7,11,59] [] 0 0 (by decide)) u60 60),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R Z1357 u92 92),(R (zp true [19,21,62] [] 0 0 (by decide)) u63 63),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨bk113.1.1.1.1.1,(zp false [17,18] [40] 1 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,⟨Z3675,(zp false [6,29,53] [] 0 0 (by decide)),Z3675,Z3675⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zp true [11,19] [16] 1 0 (by decide)),(zp false [17,18,30] [] 0 0 (by decide)),bk65.1.1.2.2.1.2⟩,⟨Z908,(zp true [11,19,26] [] 0 0 (by decide)),Z908,Z908⟩,⟨Z1754,(R (R (zp true [25,31,62] [] 0 0 (by decide)) u32 32) u63 63),Z1754,Z1754⟩,⟨(R u120 Z2772 120),(zp false [24,57] [40] 1 0 (by decide)),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(R (zp true [14,59] [32] 0 1 (by decide)) u60 60),(zp false [20,29,30] [] 0 0 (by decide)),bk1.2.2.1.2.1.2⟩,⟨(R (R Z1094 u87 87) u93 93),(R (zp true [13,14,37] [] 0 0 (by decide)) u78 78),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z2038,(R (zp true [37,41,59] [] 0 0 (by decide)) u60 60),Z2038,Z2038⟩,⟨bk109.2.2.2.2.2.2,(R (zp false [3,15,51] [] 0 0 (by decide)) u16 16),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨Z381,(R (R (zp true [28,31] [16] 1 0 (by decide)) u32 32) u93 93),Z381,Z381⟩,⟨Z1255,(zp true [14,19,37] [] 0 0 (by decide)),Z1255,Z1255⟩,⟨bk107.2.1.2.1.1,(R (zp false [6,27] [40] 1 0 (by decide)) u92 92),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3491,(zp false [5,20,33] [] 0 0 (by decide)),Z3491,Z3491⟩⟩,⟨⟨Z596,(R (zp true [7,14,31] [] 0 0 (by decide)) u32 32),Z596,Z596⟩,⟨(R Z1410 u92 92),(R (zp true [19,28,41] [] 0 0 (by decide)) u93 93),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk113.1.2.1.2.2.1,(zp false [17,54] [40] 1 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,⟨Z3739,(zp false [9,18,29] [] 0 0 (by decide)),Z3739,Z3739⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(R (zp true [11,59] [16] 1 0 (by decide)) u60 60),(zp false [17,24,29] [] 0 0 (by decide)),bk65.1.2.1.2.2.1⟩,⟨Z970,(R (zp true [11,21,59] [] 0 0 (by decide)) u60 60),Z970,Z970⟩,⟨bk43.1.1.2.2.1.1,(R (R (zp true [26,28,59] [] 0 0 (by decide)) u60 60) u93 93),bk43.1.1.2.2.1.1,bk43.1.1.2.2.1.1⟩,⟨(R u120 (R u104 Z2872 104) 120),(zp false [29,51] [40] 1 0 (by decide)),(R u120 (R u104 Z2872 104) 120),(R u120 (R u104 Z2872 104) 120)⟩⟩,⟨⟨Z258,(zp true [19,41] [32] 0 1 (by decide)),(R (zp false [23,29,30] [] 0 0 (by decide)) u88 88),Z258⟩,⟨Z1110,(R (R (zp true [13,21,28] [] 0 0 (by decide)) u78 78) u93 93),Z1110,Z1110⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [3,20] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨(R Z3262 u128 128),(zp false [3,20,30] [] 0 0 (by decide)),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z463,(R (zp true [31,37] [32] 0 1 (by decide)) u32 32),Z463,Z463⟩,⟨Z1308,(R (zp true [14,25,62] [] 0 0 (by decide)) u63 63),Z1308,Z1308⟩,⟨bk109.1.2.2.1.1,(R (zp false [9,15] [40] 1 0 (by decide)) u16 16),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3559,(zp false [5,29,30] [] 0 0 (by decide)),Z3559,Z3559⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [7,25,31] [] 0 0 (by decide)) u32 32),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1488,(R (zp true [19,38,59] [] 0 0 (by decide)) u60 60),Z1488,Z1488⟩,⟨bk113.2.1.2.1.2.1,(zp false [18,51] [40] 1 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,⟨Z3795,(zp false [9,29,53] [] 0 0 (by decide)),Z3795,Z3795⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(R (R (zp true [13,31] [16] 0 0 (by decide)) u32 32) u78 78),(zp false [18,20,29] [] 0 0 (by decide)),bk65.2.1.2.1.1⟩,⟨Z997,(R (R (zp true [11,28,31] [] 0 0 (by decide)) u32 32) u93 93),Z997,Z997⟩,⟨(R u104 Z1876 104),(R (zp true [26,41,62] [] 0 0 (by decide)) u63 63),(R u104 Z1876 104),(R u104 Z1876 104)⟩,⟨Z2986,(zp false [33,54] [46] 0 1 (by decide)),Z2986,Z2986⟩⟩,⟨⟨(R Z295 u78 78),(R (zp true [21,59] [32] 0 0 (by decide)) u60 60),(R (zp false [27,29,51] [] 0 0 (by decide)) u92 92),(R Z295 u78 78)⟩,⟨Z1141,(R (R (zp true [13,26,31] [] 0 0 (by decide)) u32 32) u78 78),Z1141,Z1141⟩,⟨bk43.1.2.2.2.2.1,(zp false [3,54] [46] 0 1 (by decide)),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,⟨Z3359,(zp false [3,29,54] [] 0 0 (by decide)),Z3359,Z3359⟩⟩,⟨⟨Z501,(zp true [37,41] [32] 0 1 (by decide)),Z501,Z501⟩,⟨Z1325,(R (zp true [14,35,59] [] 0 0 (by decide)) u60 60),Z1325,Z1325⟩,⟨bk49.1.1.2.2.2.2,(zp false [9,54] [40] 1 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨Z3603,(R (zp false [6,18,23] [] 0 0 (by decide)) u88 88),Z3603,Z3603⟩⟩,⟨⟨Z755,(R (R (zp true [7,31,62] [] 0 0 (by decide)) u32 32) u63 63),Z755,Z755⟩,⟨(R (R (R Z1568 u78 78) u93 93) u126 126),(R (zp true [21,28,41] [] 0 0 (by decide)) u93 93),(R (R (R Z1568 u78 78) u93 93) u126 126),(R (R (R Z1568 u78 78) u93 93) u126 126)⟩,⟨Z2663,(zp false [20,33] [40] 1 0 (by decide)),Z2663,Z2663⟩,⟨Z3861,(R (zp false [15,18,24] [] 0 0 (by decide)) u16 16),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (zp true [7,31] [32] 0 1 (by decide)) u32 32),(R (R (zp false [15,23,57] [] 0 0 (by decide)) u16 16) u88 88),(R u1 Z18 1)⟩,⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (zp true [11,13,59] [] 0 0 (by decide)) u60 60) u78 78),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R (R Z1675 u88 88) u128 128),(R (zp true [25,26,28] [] 0 0 (by decide)) u93 93),(R (R Z1675 u88 88) u128 128),(R (R Z1675 u88 88) u128 128)⟩,⟨bk113.2.2.2.1.1,(R (zp false [23,53] [46] 0 1 (by decide)) u88 88),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z179,(R (zp true [14,28] [16] 1 0 (by decide)) u93 93),(R (zp false [20,23,24] [] 0 0 (by decide)) u88 88),Z179⟩,⟨(R Z1039 u92 92),(R (zp true [11,38,59] [] 0 0 (by decide)) u60 60),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u104 Z1982 104),(R (R (zp true [31,35,59] [] 0 0 (by decide)) u32 32) u60 60),(R u104 Z1982 104),(R u104 Z1982 104)⟩,⟨bk107.2.2.2.2.2.1,(R (zp false [3,6,27] [] 0 0 (by decide)) u92 92),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨(R Z351 u87 87),(R (zp true [26,31] [16] 1 0 (by decide)) u32 32),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u23 Z1163 23),(R (R (zp true [13,37,59] [] 0 0 (by decide)) u60 60) u78 78),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨bk107.1.2.1.2.2.1,(zp false [5,57] [46] 0 1 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3452,(zp false [5,17,29] [] 0 0 (by decide)),Z3452,Z3452⟩⟩,⟨⟨Z565,(R (zp true [7,13,21] [] 0 0 (by decide)) u78 78),Z565,Z565⟩,⟨Z1362,(zp true [19,25,38] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨bk49.1.2.2.1.1,(R (zp false [17,23] [46] 0 1 (by decide)) u88 88),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3688,(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z35,(zp true [11,21] [32] 0 1 (by decide)),(zp false [17,20,29] [] 0 0 (by decide)),Z35⟩,⟨Z923,(zp true [11,19,37] [] 0 0 (by decide)),Z923,Z923⟩,⟨Z1771,(R (zp true [25,35,62] [] 0 0 (by decide)) u63 63),Z1771,Z1771⟩,⟨(R Z2785 u126 126),(R (zp false [27,33] [40] 1 0 (by decide)) u92 92),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zp true [19,25] [16] 1 0 (by decide)),(zp false [20,29,54] [] 0 0 (by decide)),bk65.2.2.1.2.1.2⟩,⟨Z1098,(R (zp true [13,19,21] [] 0 0 (by decide)) u78 78),Z1098,Z1098⟩,⟨(R u120 (R u104 Z2081 104) 120),(R (R (zp true [41,59,62] [] 0 0 (by decide)) u60 60) u63 63),(R u120 (R u104 Z2081 104) 120),(R u120 (R u104 Z2081 104) 120)⟩,⟨(R u64 (R u62 Z3169 62) 64),(R (zp false [3,17,23] [] 0 0 (by decide)) u88 88),(R u64 (R u62 Z3169 62) 64),(R u64 (R u62 Z3169 62) 64)⟩⟩,⟨⟨(R u104 Z388 104),(R (zp true [28,37] [32] 0 1 (by decide)) u93 93),(R u104 Z388 104),(R u104 Z388 104)⟩,⟨Z1276,(R (zp true [14,19,62] [] 0 0 (by decide)) u63 63),Z1276,Z1276⟩,⟨(R Z2294 u112 112),(zp false [6,30] [40] 1 0 (by decide)),(R Z2294 u112 112),(R Z2294 u112 112)⟩,⟨Z3498,(zp false [5,20,57] [] 0 0 (by decide)),Z3498,Z3498⟩⟩,⟨⟨(R Z612 u92 92),(zp true [7,19,25] [] 0 0 (by decide)),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1416,(R (zp true [19,31,37] [] 0 0 (by decide)) u32 32),Z1416,Z1416⟩,⟨bk113.2.1.1.1.1,(zp false [18,20] [46] 0 1 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,⟨Z3759,(zp false [9,20,30] [] 0 0 (by decide)),Z3759,Z3759⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),(R (zp false [17,27,29] [] 0 0 (by decide)) u92 92),bk65.1.2.1.2.2.2⟩,⟨(R Z984 u87 87),(R (zp true [11,25,31] [] 0 0 (by decide)) u32 32),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1837,(R (R (zp true [26,31,59] [] 0 0 (by decide)) u32 32) u60 60),Z1837,Z1837⟩,⟨bk49.2.2.2.1.1,(zp false [29,54] [40] 1 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z267,(zp true [21,25] [32] 0 1 (by decide)),(R (zp false [23,29,54] [] 0 0 (by decide)) u88 88),Z267⟩,⟨Z1114,(R (zp true [13,21,38] [] 0 0 (by decide)) u78 78),Z1114,Z1114⟩,⟨(R Z2177 u46 46),(R (zp false [3,27] [40] 1 0 (by decide)) u92 92),(R Z2177 u46 46),(R Z2177 u46 46)⟩,⟨Z3322,(R (zp false [3,23,30] [] 0 0 (by decide)) u88 88),Z3322,Z3322⟩⟩,⟨⟨Z474,(R (zp true [31,41] [32] 0 1 (by decide)) u32 32),Z474,Z474⟩,⟨Z1312,(R (zp true [14,26,62] [] 0 0 (by decide)) u63 63),Z1312,Z1312⟩,⟨(R u109 Z2328 109),(zp false [9,20] [46] 0 1 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3574,(zp false [5,29,54] [] 0 0 (by decide)),Z3574,Z3574⟩⟩,⟨⟨Z688,(R (zp true [7,26,31] [] 0 0 (by decide)) u32 32),Z688,Z688⟩,⟨Z1492,(R (R (zp true [19,59,62] [] 0 0 (by decide)) u60 60) u63 63),Z1492,Z1492⟩,⟨bk113.2.1.1.1.2.1,(zp false [18,54] [40] 1 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,⟨Z3810,(zp false [9,30,53] [] 0 0 (by decide)),Z3810,Z3810⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(R (zp true [13,35] [32] 0 1 (by decide)) u78 78),(R (zp false [18,23,30] [] 0 0 (by decide)) u88 88),bk65.2.1.1.1.2.2⟩,⟨Z1001,(R (zp true [11,28,41] [] 0 0 (by decide)) u93 93),Z1001,Z1001⟩,⟨Z1887,(R (R (zp true [28,31,41] [] 0 0 (by decide)) u32 32) u93 93),Z1887,Z1887⟩,⟨(R Z2993 u126 126),(zp false [51,54] [40] 1 0 (by decide)),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R Z299 u78 78),(zp true [25,26] [16] 1 0 (by decide)),(zp false [29,30,51] [] 0 0 (by decide)),(R Z299 u78 78)⟩,⟨(R Z1145 u88 88),(R (R (R (zp true [13,28,31] [] 0 0 (by decide)) u32 32) u78 78) u93 93),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨bk43.1.2.2.1.1,(zp false [5,9] [46] 0 1 (by decide)),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,⟨Z3380,(zp false [5,6,18] [] 0 0 (by decide)),Z3380,Z3380⟩⟩,⟨⟨(R Z510 u78 78),(R (zp true [38,62] [32] 0 1 (by decide)) u63 63),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1339,(R (zp true [14,37,62] [] 0 0 (by decide)) u63 63),Z1339,Z1339⟩,⟨bk113.1.1.1.2.1,(R (zp false [15,18] [46] 0 1 (by decide)) u16 16),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3635,(R (zp false [6,20,23] [] 0 0 (by decide)) u88 88),Z3635,Z3635⟩⟩,⟨⟨Z767,(R (zp true [7,37,62] [] 0 0 (by decide)) u63 63),Z767,Z767⟩,⟨(R u23 Z1583 23),(R (zp true [21,31,37] [] 0 0 (by decide)) u32 32),(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨Z2668,(zp false [20,53] [46] 0 1 (by decide)),Z2668,Z2668⟩,⟨Z3874,(R (R (zp false [15,20,23] [] 0 0 (by decide)) u16 16) u88 88),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zp true [7,41] [32] 0 1 (by decide)),(R (R (zp false [15,27,54] [] 0 0 (by decide)) u16 16) u92 92),bk65.1.1.1.1.1⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [11,14,25] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (R (zp true [25,28,31] [] 0 0 (by decide)) u32 32) u93 93),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [24,27] [40] 1 0 (by decide)) u92 92),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z187,(zp true [14,35] [16] 1 0 (by decide)),(R (zp false [20,23,33] [] 0 0 (by decide)) u88 88),Z187⟩,⟨(R u23 Z1044 23),(R (R (zp true [11,59,62] [] 0 0 (by decide)) u60 60) u63 63),(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1988,(R (R (zp true [31,37,62] [] 0 0 (by decide)) u32 32) u63 63),Z1988,Z1988⟩,⟨(R Z3099 u128 128),(R (zp false [3,9,27] [] 0 0 (by decide)) u92 92),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z356,(zp true [26,37] [32] 0 1 (by decide)),Z356,Z356⟩,⟨(R u23 Z1168 23),(R (R (zp true [13,41,59] [] 0 0 (by decide)) u60 60) u78 78),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R u48 bk43.2.1.2.1.2.2 48),(zp false [6,17] [40] 1 0 (by decide)),(R u48 bk43.2.1.2.1.2.2 48),(R u48 bk43.2.1.2.1.2.2 48)⟩,⟨Z3458,(R (zp false [5,18,23] [] 0 0 (by decide)) u88 88),Z3458,Z3458⟩⟩,⟨⟨Z581,(R (R (zp true [7,13,31] [] 0 0 (by decide)) u32 32) u78 78),Z581,Z581⟩,⟨Z1381,(R (zp true [19,26,28] [] 0 0 (by decide)) u93 93),Z1381,Z1381⟩,⟨bk49.1.2.2.1.2.2,(zp false [17,29] [40] 1 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨Z3712,(R (zp false [9,15,29] [] 0 0 (by decide)) u16 16),Z3712,Z3712⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(R (zp true [11,28] [16] 1 0 (by decide)) u93 93),(R (R (zp false [17,23,27] [] 0 0 (by decide)) u88 88) u92 92),bk1.1.2.1.2.1.1⟩,⟨Z930,(zp true [11,21,25] [] 0 0 (by decide)),Z930,Z930⟩,⟨Z1777,(zp true [25,38,41] [] 0 0 (by decide)),Z1777,Z1777⟩,⟨(R u120 Z2818 120),(R (zp false [27,53] [46] 0 1 (by decide)) u92 92),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zp true [19,26] [32] 0 1 (by decide)),(R (zp false [23,24,30] [] 0 0 (by decide)) u88 88),bk65.2.2.1.2.2.1⟩,⟨Z1102,(R (R (zp true [13,19,31] [] 0 0 (by decide)) u32 32) u78 78),Z1102,Z1102⟩,⟨(R u120 (R u104 Z2091 104) 120),(zp false [3,6] [46] 0 1 (by decide)),(R u120 (R u104 Z2091 104) 120),(R u120 (R u104 Z2091 104) 120)⟩,⟨(R u62 (R Z3183 u46 46) 62),(zp false [3,18,20] [] 0 0 (by decide)),(R u62 (R Z3183 u46 46) 62),(R u62 (R Z3183 u46 46) 62)⟩⟩,⟨⟨(R u104 Z397 104),(R (zp true [28,41] [32] 0 1 (by decide)) u93 93),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1284,(zp true [14,21,41] [] 0 0 (by decide)),Z1284,Z1284⟩,⟨bk109.1.2.2.2.2.2,(zp false [6,51] [40] 1 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨Z3522,(R (zp false [5,23,30] [] 0 0 (by decide)) u88 88),Z3522,Z3522⟩⟩,⟨⟨(R Z617 u92 92),(zp true [7,19,41] [] 0 0 (by decide)),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R (R Z1435 u32 32) u60 60),(R (R (zp true [19,31,62] [] 0 0 (by decide)) u32 32) u63 63),(R (R Z1435 u32 32) u60 60),(R (R Z1435 u32 32) u60 60)⟩,⟨Z2575,(R (zp false [18,27] [40] 1 0 (by decide)) u92 92),Z2575,Z2575⟩,⟨Z3763,(R (zp false [9,23,30] [] 0 0 (by decide)) u88 88),Z3763,Z3763⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(R (zp true [13,21] [32] 0 1 (by decide)) u78 78),(zp false [17,29,30] [] 0 0 (by decide)),bk65.1.2.1.1.2.1⟩,⟨Z989,(zp true [11,25,41] [] 0 0 (by decide)),Z989,Z989⟩,⟨(R Z1858 u40 40),(R (zp true [26,35,62] [] 0 0 (by decide)) u63 63),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨bk113.2.2.2.2.2.2,(zp false [30,53] [46] 0 1 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨Z272,(R (zp true [21,28] [32] 0 1 (by decide)) u93 93),(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),Z272⟩,⟨Z1127,(R (zp true [13,25,26] [] 0 0 (by decide)) u78 78),Z1127,Z1127⟩,⟨Z2198,(zp false [3,30] [40] 1 0 (by decide)),Z2198,Z2198⟩,⟨Z3326,(R (zp false [3,23,57] [] 0 0 (by decide)) u88 88),Z3326,Z3326⟩⟩,⟨⟨Z483,(R (R (zp true [31,62] [16] 1 0 (by decide)) u32 32) u63 63),Z483,Z483⟩,⟨Z1316,(R (zp true [14,28,41] [] 0 0 (by decide)) u93 93),Z1316,Z1316⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (zp false [9,27] [40] 1 0 (by decide)) u92 92),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3585,(R (zp false [6,15,20] [] 0 0 (by decide)) u16 16),Z3585,Z3585⟩⟩,⟨⟨(R (R Z697 u16 16) u46 46),(R (R (zp true [7,28,31] [] 0 0 (by decide)) u32 32) u93 93),(R (R Z697 u16 16) u46 46),(R (R Z697 u16 16) u46 46)⟩,⟨Z1527,(R (zp true [21,25,59] [] 0 0 (by decide)) u60 60),Z1527,Z1527⟩,⟨(R (R Z2650 u56 56) u60 60),(R (zp false [20,23] [40] 1 0 (by decide)) u88 88),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩,⟨Z3817,(R (R (zp false [15,17,23] [] 0 0 (by decide)) u16 16) u88 88),Z3817,Z3817⟩⟩⟩,⟨⟨⟨Z159,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),(R (zp false [18,24,27] [] 0 0 (by decide)) u92 92),Z159⟩,⟨Z1005,(R (zp true [11,31,37] [] 0 0 (by decide)) u32 32),Z1005,Z1005⟩,⟨Z1913,(R (R (zp true [28,35,59] [] 0 0 (by decide)) u60 60) u93 93),Z1913,Z1913⟩,⟨(R Z2997 u126 126),(zp false [53,57] [40] 1 0 (by decide)),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z309,(R (zp true [25,31] [16] 1 0 (by decide)) u32 32),(zp false [29,33,51] [] 0 0 (by decide)),Z309⟩,⟨(R u23 Z1151 23),(R (R (R (zp true [13,28,59] [] 0 0 (by decide)) u60 60) u78 78) u93 93),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨bk107.1.2.2.2.2.1,(zp false [5,20] [40] 1 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z3412,(zp false [5,9,20] [] 0 0 (by decide)),Z3412,Z3412⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [41,62] [32] 0 1 (by decide)) u63 63),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1343,(R (zp true [14,41,62] [] 0 0 (by decide)) u63 63),Z1343,Z1343⟩,⟨bk113.1.1.1.1.2.1,(R (R (zp false [15,27] [40] 1 0 (by decide)) u16 16) u92 92),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3652,(zp false [6,24,29] [] 0 0 (by decide)),Z3652,Z3652⟩⟩,⟨⟨Z775,(R (R (zp true [7,59,62] [] 0 0 (by decide)) u60 60) u63 63),Z775,Z775⟩,⟨Z1604,(R (R (zp true [21,31,62] [] 0 0 (by decide)) u32 32) u63 63),Z1604,Z1604⟩,⟨(R u120 Z2672 120),(zp false [20,57] [46] 0 1 (by decide)),(R u120 Z2672 120),(R u120 Z2672 120)⟩,⟨Z3976,(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),Z3976,Z3976⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(R (zp true [11,13] [16] 1 0 (by decide)) u78 78),(R (zp false [15,29,57] [] 0 0 (by decide)) u16 16),bk65.1.1.1.2.2.2⟩,⟨Z904,(R (zp true [11,14,59] [] 0 0 (by decide)) u60 60),Z904,Z904⟩,⟨Z1731,(R (R (zp true [25,28,62] [] 0 0 (by decide)) u63 63) u93 93),Z1731,Z1731⟩,⟨(R Z2757 u56 56),(zp false [24,33] [40] 1 0 (by decide)),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z191,(zp true [14,38] [32] 0 1 (by decide)),(zp false [20,24,30] [] 0 0 (by decide)),Z191⟩,⟨(R (R Z1089 u87 87) u93 93),(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨(R (R Z2020 u40 40) u47 47),(R (R (R (zp true [31,59,62] [] 0 0 (by decide)) u32 32) u60 60) u63 63),(R (R Z2020 u40 40) u47 47),(R (R Z2020 u40 40) u47 47)⟩,⟨(R (R Z3103 u92 92) u128 128),(R (zp false [3,15,24] [] 0 0 (by decide)) u16 16),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),(zp true [26,41] [32] 0 1 (by decide)),(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨(R u23 Z1204 23),(zp true [14,19,25] [] 0 0 (by decide)),(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨(R u48 bk43.2.1.2.2.1.2 48),(zp false [6,20] [40] 1 0 (by decide)),(R u48 bk43.2.1.2.2.1.2 48),(R u48 bk43.2.1.2.2.1.2 48)⟩,⟨Z3465,(zp false [5,20,24] [] 0 0 (by decide)),Z3465,Z3465⟩⟩,⟨⟨Z589,(R (R (zp true [7,13,62] [] 0 0 (by decide)) u63 63) u78 78),Z589,Z589⟩,⟨Z1404,(R (zp true [19,26,59] [] 0 0 (by decide)) u60 60),Z1404,Z1404⟩,⟨bk49.1.2.1.1.2.2,(zp false [17,51] [40] 1 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨Z3722,(zp false [9,17,30] [] 0 0 (by decide)),Z3722,Z3722⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zp true [11,35] [32] 0 1 (by decide)),(R (zp false [17,23,53] [] 0 0 (by decide)) u88 88),bk1.1.2.2.1.2.2⟩,⟨Z934,(zp true [11,21,35] [] 0 0 (by decide)),Z934,Z934⟩,⟨Z1781,(R (zp true [25,41,62] [] 0 0 (by decide)) u63 63),Z1781,Z1781⟩,⟨Z2830,(R (zp false [27,57] [46] 0 1 (by decide)) u92 92),Z2830,Z2830⟩⟩,⟨⟨bk65.2.2.1.1.1,(R (zp true [19,31] [32] 0 1 (by decide)) u32 32),(R (R (zp false [23,27,30] [] 0 0 (by decide)) u88 88) u92 92),bk65.2.2.1.1.1⟩,⟨Z1106,(R (R (zp true [13,19,59] [] 0 0 (by decide)) u60 60) u78 78),Z1106,Z1106⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [3,17] [46] 0 1 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z3255,(zp false [3,18,30] [] 0 0 (by decide)),Z3255,Z3255⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(R (R (zp true [28,62] [32] 0 1 (by decide)) u63 63) u93 93),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1304,(R (zp true [14,25,28] [] 0 0 (by decide)) u93 93),Z1304,Z1304⟩,⟨bk109.2.1.1.2.1,(zp false [6,54] [40] 1 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨Z3547,(R (zp false [5,23,54] [] 0 0 (by decide)) u88 88),Z3547,Z3547⟩⟩,⟨⟨bk45.1.1.1.1.2.2,(R (zp true [7,21,31] [] 0 0 (by decide)) u32 32),bk45.1.1.1.1.2.2,bk45.1.1.1.1.2.2⟩,⟨Z1468,(R (zp true [19,35,62] [] 0 0 (by decide)) u63 63),Z1468,Z1468⟩,⟨bk49.2.1.1.2.2.1,(zp false [18,29] [46] 0 1 (by decide)),bk49.2.1.1.2.2.1,bk49.2.1.1.2.2.1⟩,⟨Z3769,(zp false [9,24,57] [] 0 0 (by decide)),Z3769,Z3769⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(R (zp true [13,26] [16] 1 0 (by decide)) u78 78),(zp false [17,29,54] [] 0 0 (by decide)),bk1.2.1.1.2.1.2⟩,⟨Z993,(R (zp true [11,26,31] [] 0 0 (by decide)) u32 32),Z993,Z993⟩,⟨(R u104 Z1870 104),(zp true [26,38,41] [] 0 0 (by decide)),(R u104 Z1870 104),(R u104 Z1870 104)⟩,⟨(R Z2970 u60 60),(zp false [33,51] [46] 0 1 (by decide)),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z285,(zp true [21,35] [32] 0 1 (by decide)),(zp false [24,30,33] [] 0 0 (by decide)),Z285⟩,⟨Z1131,(R (zp true [13,25,41] [] 0 0 (by decide)) u78 78),Z1131,Z1131⟩,⟨Z2203,(zp false [3,51] [46] 0 1 (by decide)),Z2203,Z2203⟩,⟨Z3349,(zp false [3,29,30] [] 0 0 (by decide)),Z3349,Z3349⟩⟩,⟨⟨Z489,(zp true [35,41] [32] 0 1 (by decide)),Z489,Z489⟩,⟨Z1320,(R (zp true [14,31,41] [] 0 0 (by decide)) u32 32),Z1320,Z1320⟩,⟨bk49.1.1.1.2.1,(zp false [9,33] [40] 1 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨Z3591,(R (zp false [6,15,29] [] 0 0 (by decide)) u16 16),Z3591,Z3591⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R (zp true [7,31,35] [] 0 0 (by decide)) u32 32),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R u62 Z1538 62),(zp true [21,26,41] [] 0 0 (by decide)),(R u62 Z1538 62),(R u62 Z1538 62)⟩,⟨(R (R Z2654 u56 56) u60 60),(zp false [20,29] [40] 1 0 (by decide)),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩,⟨Z3847,(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),Z3847,Z3847⟩⟩⟩,⟨⟨⟨Z164,(zp true [14,19] [16] 1 0 (by decide)),(R (zp false [18,27,30] [] 0 0 (by decide)) u92 92),Z164⟩,⟨Z1009,(R (R (zp true [11,31,62] [] 0 0 (by decide)) u32 32) u63 63),Z1009,Z1009⟩,⟨Z1943,(R (R (zp true [28,37,62] [] 0 0 (by decide)) u63 63) u93 93),Z1943,Z1943⟩,⟨bk43.2.2.1.2.2.1,(zp false [3,5,20] [] 0 0 (by decide)),bk43.2.2.1.2.2.1,bk43.2.2.1.2.2.1⟩⟩,⟨⟨(R u23 Z319 23),(zp true [25,38] [32] 0 1 (by decide)),(zp false [29,51,54] [] 0 0 (by decide)),(R u23 Z319 23)⟩,⟨(R u23 Z1155 23),(R (R (zp true [13,31,38] [] 0 0 (by decide)) u32 32) u78 78),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [5,27] [46] 0 1 (by decide)) u92 92),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z3418,(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),Z3418,Z3418⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [7,11,21] [] 0 0 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1353,(R (zp true [19,21,28] [] 0 0 (by decide)) u93 93),Z1353,Z1353⟩,⟨bk113.1.2.1.1.1,(R (zp false [15,51] [46] 0 1 (by decide)) u16 16),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3660,(R (zp false [6,27,54] [] 0 0 (by decide)) u92 92),Z3660,Z3660⟩⟩,⟨⟨Z811,(R (zp true [11,13,25] [] 0 0 (by decide)) u78 78),Z811,Z811⟩,⟨(R (R Z1619 u87 87) u93 93),(zp true [21,37,41] [] 0 0 (by decide)),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨Z2681,(R (R (zp false [23,27] [46] 0 1 (by decide)) u88 88) u92 92),Z2681,Z2681⟩,⟨Z3985,(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),Z3985,Z3985⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zp true [7,26] [32] 0 1 (by decide)),(R (R (zp false [15,23,51] [] 0 0 (by decide)) u16 16) u88 88),bk1.1.1.2.1.2.1⟩,⟨(R Z828 u112 112),(R (zp true [11,13,37] [] 0 0 (by decide)) u78 78),(R Z828 u112 112),(R Z828 u112 112)⟩,⟨Z1654,(R (zp true [21,41,59] [] 0 0 (by decide)) u60 60),Z1654,Z1654⟩,⟨bk113.2.2.1.2.1,(R (zp false [23,33] [46] 0 1 (by decide)) u88 88),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z173,(zp true [14,25] [32] 0 1 (by decide)),(zp false [18,29,53] [] 0 0 (by decide)),Z173⟩,⟨(R (R Z1036 u88 88) u92 92),(R (zp true [11,37,59] [] 0 0 (by decide)) u60 60),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R (R Z1967 u40 40) u46 46),(R (R (zp true [28,41,62] [] 0 0 (by decide)) u63 63) u93 93),(R (R Z1967 u40 40) u46 46),(R (R Z1967 u40 40) u46 46)⟩,⟨bk107.2.2.2.1.1,(zp false [3,6,20] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨Z348,(R (zp true [25,62] [32] 0 1 (by decide)) u63 63),Z348,Z348⟩,⟨(R u23 Z1160 23),(R (R (zp true [13,35,59] [] 0 0 (by decide)) u60 60) u78 78),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨bk107.2.1.1.2.1.1,(zp false [5,33] [46] 0 1 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨Z3437,(R (zp false [5,15,57] [] 0 0 (by decide)) u16 16),Z3437,Z3437⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [7,11,62] [] 0 0 (by decide)) u63 63),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R Z1359 u92 92),(zp true [19,25,26] [] 0 0 (by decide)),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u113 Z2521 113),(zp false [17,18] [46] 0 1 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3680,(zp false [6,29,54] [] 0 0 (by decide)),Z3680,Z3680⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zp true [11,19] [32] 0 0 (by decide)),(zp false [17,18,51] [] 0 0 (by decide)),bk65.1.1.2.2.2.2⟩,⟨Z920,(R (zp true [11,19,28] [] 0 0 (by decide)) u93 93),Z920,Z920⟩,⟨Z1755,(zp true [25,35,38] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨(R u120 Z2773 120),(R (zp false [27,29] [40] 1 0 (by decide)) u92 92),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨bk1.2.2.1.1.2.1,(R (zp true [14,62] [32] 0 1 (by decide)) u63 63),(zp false [20,29,33] [] 0 0 (by decide)),bk1.2.2.1.1.2.1⟩,⟨Z1095,(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),Z1095,Z1095⟩,⟨Z2048,(R (zp true [37,41,62] [] 0 0 (by decide)) u63 63),Z2048,Z2048⟩,⟨bk109.2.2.2.2.2.1,(R (zp false [3,15,53] [] 0 0 (by decide)) u16 16),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨(R u104 Z383 104),(R (R (zp true [28,31] [32] 0 1 (by decide)) u32 32) u93 93),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1266,(zp true [14,19,38] [] 0 0 (by decide)),Z1266,Z1266⟩,⟨bk107.2.1.1.2.2.2,(R (zp false [6,27] [46] 0 1 (by decide)) u92 92),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨Z3493,(zp false [5,20,51] [] 0 0 (by decide)),Z3493,Z3493⟩⟩,⟨⟨Z602,(zp true [7,14,41] [] 0 0 (by decide)),Z602,Z602⟩,⟨(R Z1411 u92 92),(R (R (zp true [19,28,59] [] 0 0 (by decide)) u60 60) u93 93),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk113.1.2.2.2.2.1,(zp false [17,54] [46] 0 1 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,⟨Z3741,(R (zp false [9,20,23] [] 0 0 (by decide)) u88 88),Z3741,Z3741⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(R (zp true [11,59] [32] 0 1 (by decide)) u60 60),(zp false [17,24,30] [] 0 0 (by decide)),bk65.1.2.1.1.2.2⟩,⟨Z971,(R (zp true [11,21,62] [] 0 0 (by decide)) u63 63),Z971,Z971⟩,⟨bk107.1.1.2.2.1.2,(R (R (zp true [26,28,62] [] 0 0 (by decide)) u63 63) u93 93),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨(R u120 (R u104 Z2878 104) 120),(zp false [29,51] [46] 0 1 (by decide)),(R u120 (R u104 Z2878 104) 120),(R u120 (R u104 Z2878 104) 120)⟩⟩,⟨⟨Z261,(R (zp true [19,62] [16] 1 0 (by decide)) u63 63),(R (zp false [23,29,33] [] 0 0 (by decide)) u88 88),Z261⟩,⟨Z1111,(R (R (zp true [13,21,31] [] 0 0 (by decide)) u32 32) u78 78),Z1111,Z1111⟩,⟨Z2155,(R (zp false [3,23] [40] 1 0 (by decide)) u88 88),Z2155,Z2155⟩,⟨Z3263,(zp false [3,20,54] [] 0 0 (by decide)),Z3263,Z3263⟩⟩,⟨⟨Z466,(R (zp true [31,38] [16] 1 0 (by decide)) u32 32),Z466,Z466⟩,⟨Z1309,(R (zp true [14,26,28] [] 0 0 (by decide)) u93 93),Z1309,Z1309⟩,⟨bk109.1.2.1.2.2.1,(zp false [9,17] [40] 1 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3560,(zp false [5,29,33] [] 0 0 (by decide)),Z3560,Z3560⟩⟩,⟨⟨bk109.1.1.1.1.2,(zp true [7,25,41] [] 0 0 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1489,(R (zp true [19,38,62] [] 0 0 (by decide)) u63 63),Z1489,Z1489⟩,⟨bk113.2.1.2.1.1,(zp false [18,51] [46] 0 1 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,⟨Z3797,(zp false [9,29,57] [] 0 0 (by decide)),Z3797,Z3797⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(R (R (zp true [13,31] [16] 1 0 (by decide)) u32 32) u78 78),(R (zp false [18,23,24] [] 0 0 (by decide)) u88 88),bk65.2.1.2.1.2.1⟩,⟨Z998,(R (zp true [11,28,35] [] 0 0 (by decide)) u93 93),Z998,Z998⟩,⟨Z1879,(R (R (zp true [26,59,62] [] 0 0 (by decide)) u60 60) u63 63),Z1879,Z1879⟩,⟨Z2987,(zp false [33,57] [40] 1 0 (by decide)),Z2987,Z2987⟩⟩,⟨⟨Z296,(R (zp true [21,59] [32] 0 1 (by decide)) u60 60),(R (zp false [27,29,53] [] 0 0 (by decide)) u92 92),Z296⟩,⟨(R Z1142 u88 88),(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨bk43.1.2.2.2.1.2,(zp false [3,57] [40] 1 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z3373,(zp false [3,29,57] [] 0 0 (by decide)),Z3373,Z3373⟩⟩,⟨⟨(R Z506 u78 78),(R (zp true [37,59] [32] 0 1 (by decide)) u60 60),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1327,(R (zp true [14,35,62] [] 0 0 (by decide)) u63 63),Z1327,Z1327⟩,⟨bk49.1.1.2.2.2.1,(zp false [9,57] [40] 1 0 (by decide)),bk49.1.1.2.2.2.1,bk49.1.1.2.2.2.1⟩,⟨Z3613,(zp false [6,18,29] [] 0 0 (by decide)),Z3613,Z3613⟩⟩,⟨⟨Z756,(zp true [7,35,41] [] 0 0 (by decide)),Z756,Z756⟩,⟨(R (R (R Z1569 u78 78) u93 93) u126 126),(R (R (zp true [21,28,59] [] 0 0 (by decide)) u60 60) u93 93),(R (R (R Z1569 u78 78) u93 93) u126 126),(R (R (R Z1569 u78 78) u93 93) u126 126)⟩,⟨Z2664,(zp false [20,33] [46] 0 1 (by decide)),Z2664,Z2664⟩,⟨Z3866,(R (R (zp false [15,18,27] [] 0 0 (by decide)) u16 16) u92 92),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zp true [7,35] [32] 0 1 (by decide)),(R (R (zp false [15,24,27] [] 0 0 (by decide)) u16 16) u92 92),bk65.1.1.1.1.2.1⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (zp true [11,13,62] [] 0 0 (by decide)) u63 63) u78 78),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R (R (R Z1676 u88 88) u92 92) u128 128),(zp true [25,26,41] [] 0 0 (by decide)),(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R (R Z1676 u88 88) u92 92) u128 128)⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [23,54] [40] 1 0 (by decide)) u88 88),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z184,(R (zp true [14,28] [32] 0 1 (by decide)) u93 93),(R (R (zp false [20,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z184⟩,⟨(R (R Z1040 u88 88) u92 92),(R (zp true [11,38,62] [] 0 0 (by decide)) u63 63),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R u104 Z1984 104),(R (R (zp true [31,35,62] [] 0 0 (by decide)) u32 32) u63 63),(R u104 Z1984 104),(R u104 Z1984 104)⟩,⟨bk107.2.2.1.2.2.1,(zp false [3,6,29] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨(R Z352 u87 87),(R (zp true [26,31] [32] 0 1 (by decide)) u32 32),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u23 Z1164 23),(R (R (zp true [13,37,62] [] 0 0 (by decide)) u63 63) u78 78),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨bk107.2.1.1.2.1.2,(zp false [6,9] [40] 1 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3454,(zp false [5,17,30] [] 0 0 (by decide)),Z3454,Z3454⟩⟩,⟨⟨Z568,(R (zp true [7,13,25] [] 0 0 (by decide)) u78 78),Z568,Z568⟩,⟨Z1364,(zp true [19,25,41] [] 0 0 (by decide)),Z1364,Z1364⟩,⟨bk49.1.2.1.2.2.1,(zp false [17,24] [40] 1 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3707,(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),Z3707,Z3707⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zp true [11,25] [16] 1 0 (by decide)),(zp false [17,20,30] [] 0 0 (by decide)),bk1.1.2.1.2.1.2⟩,⟨Z924,(zp true [11,19,41] [] 0 0 (by decide)),Z924,Z924⟩,⟨Z1774,(zp true [25,37,41] [] 0 0 (by decide)),Z1774,Z1774⟩,⟨Z2787,(R (zp false [27,51] [40] 1 0 (by decide)) u92 92),Z2787,Z2787⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zp true [19,25] [32] 0 0 (by decide)),(zp false [20,29,57] [] 0 0 (by decide)),bk65.2.2.1.1.2.1⟩,⟨Z1099,(R (zp true [13,19,25] [] 0 0 (by decide)) u78 78),Z1099,Z1099⟩,⟨(R u120 (R u104 Z2085 104) 120),(R (zp false [15] [40,46] 0 1 (by decide)) u16 16),(R u120 (R u104 Z2085 104) 120),(R u120 (R u104 Z2085 104) 120)⟩,⟨(R u64 (R u62 Z3171 62) 64),(R (zp false [3,17,27] [] 0 0 (by decide)) u92 92),(R u64 (R u62 Z3171 62) 64),(R u64 (R u62 Z3171 62) 64)⟩⟩,⟨⟨Z390,(R (zp true [28,38] [16] 1 0 (by decide)) u93 93),Z390,Z390⟩,⟨Z1278,(zp true [14,21,25] [] 0 0 (by decide)),Z1278,Z1278⟩,⟨bk45.1.2.1.2.1,(zp false [6,30] [46] 0 1 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z3501,(R (zp false [5,23,24] [] 0 0 (by decide)) u88 88),Z3501,Z3501⟩⟩,⟨⟨(R Z614 u92 92),(R (zp true [7,19,28] [] 0 0 (by decide)) u93 93),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1421,(R (zp true [19,31,38] [] 0 0 (by decide)) u32 32),Z1421,Z1421⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [18,23] [40] 1 0 (by decide)) u88 88),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,⟨Z3760,(R (zp false [9,23,24] [] 0 0 (by decide)) u88 88),Z3760,Z3760⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(R (zp true [13,19] [16] 1 0 (by decide)) u78 78),(R (zp false [17,27,30] [] 0 0 (by decide)) u92 92),bk65.1.2.2.1.1⟩,⟨(R Z985 u87 87),(zp true [11,25,35] [] 0 0 (by decide)),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1841,(R (R (zp true [26,31,62] [] 0 0 (by decide)) u32 32) u63 63),Z1841,Z1841⟩,⟨bk113.2.2.2.2.1.1,(zp false [29,57] [46] 0 1 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨Z268,(zp true [21,26] [16] 1 0 (by decide)),(R (zp false [23,29,57] [] 0 0 (by decide)) u88 88),Z268⟩,⟨Z1115,(R (zp true [13,21,41] [] 0 0 (by decide)) u78 78),Z1115,Z1115⟩,⟨(R Z2178 u46 46),(R (zp false [3,27] [46] 0 1 (by decide)) u92 92),(R Z2178 u46 46),(R Z2178 u46 46)⟩,⟨Z3323,(R (zp false [3,23,33] [] 0 0 (by decide)) u88 88),Z3323,Z3323⟩⟩,⟨⟨Z475,(R (R (zp true [31,59] [16] 1 0 (by decide)) u32 32) u60 60),Z475,Z475⟩,⟨Z1313,(R (R (zp true [14,28,31] [] 0 0 (by decide)) u32 32) u93 93),Z1313,Z1313⟩,⟨bk109.2.1.2.2.1,(R (zp false [9,23] [40] 1 0 (by decide)) u88 88),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨Z3581,(zp false [5,29,57] [] 0 0 (by decide)),Z3581,Z3581⟩⟩,⟨⟨(R (R Z693 u16 16) u46 46),(zp true [7,26,41] [] 0 0 (by decide)),(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨Z1519,(R (zp true [21,25,31] [] 0 0 (by decide)) u32 32),Z1519,Z1519⟩,⟨Z2626,(zp false [18,54] [46] 0 1 (by decide)),Z2626,Z2626⟩,⟨Z3811,(zp false [9,30,57] [] 0 0 (by decide)),Z3811,Z3811⟩⟩⟩,⟨⟨⟨Z141,(R (zp true [13,37] [32] 0 1 (by decide)) u78 78),(R (zp false [18,23,51] [] 0 0 (by decide)) u88 88),Z141⟩,⟨Z1002,(R (R (zp true [11,28,59] [] 0 0 (by decide)) u60 60) u93 93),Z1002,Z1002⟩,⟨bk45.1.1.2.2.1,(R (R (R (zp true [28,31,59] [] 0 0 (by decide)) u32 32) u60 60) u93 93),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R Z2994 u126 126),(zp false [51,57] [46] 0 1 (by decide)),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨Z300,(zp true [25,26] [32] 0 1 (by decide)),(zp false [29,30,53] [] 0 0 (by decide)),Z300⟩,⟨(R Z1147 u88 88),(R (R (zp true [13,28,35] [] 0 0 (by decide)) u78 78) u93 93),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨bk43.1.2.1.2.2.1,(R (zp false [5,15] [46] 0 1 (by decide)) u16 16),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨Z3392,(R (zp false [5,6,23] [] 0 0 (by decide)) u88 88),Z3392,Z3392⟩⟩,⟨⟨(R Z511 u78 78),(R (zp true [41,59] [16] 1 0 (by decide)) u60 60),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1340,(R (zp true [14,38,59] [] 0 0 (by decide)) u60 60),Z1340,Z1340⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3637,(zp false [6,20,29] [] 0 0 (by decide)),Z3637,Z3637⟩⟩,⟨⟨Z772,(R (zp true [7,38,59] [] 0 0 (by decide)) u60 60),Z772,Z772⟩,⟨Z1584,(R (zp true [21,31,38] [] 0 0 (by decide)) u32 32),Z1584,Z1584⟩,⟨Z2669,(zp false [20,54] [40] 1 0 (by decide)),Z2669,Z2669⟩,⟨Z3875,(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(R (zp true [7,59] [16] 1 0 (by decide)) u60 60),(R (zp false [15,29,51] [] 0 0 (by decide)) u16 16),bk65.1.1.1.1.2.2⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [11,14,26] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [25,28,38] [] 0 0 (by decide)) u93 93),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨Z2731,(zp false [24,29] [46] 0 1 (by decide)),Z2731,Z2731⟩⟩,⟨⟨Z188,(zp true [14,35] [32] 0 1 (by decide)),(R (zp false [20,23,53] [] 0 0 (by decide)) u88 88),Z188⟩,⟨(R u23 Z1057 23),(R (zp true [13,14,19] [] 0 0 (by decide)) u78 78),(R u23 Z1057 23),(R u23 Z1057 23)⟩,⟨Z1994,(R (R (zp true [31,38,59] [] 0 0 (by decide)) u32 32) u60 60),Z1994,Z1994⟩,⟨(R (R Z3100 u92 92) u128 128),(zp false [3,9,29] [] 0 0 (by decide)),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨Z359,(zp true [26,38] [16] 1 0 (by decide)),Z359,Z359⟩,⟨(R u23 Z1169 23),(R (R (zp true [13,41,62] [] 0 0 (by decide)) u63 63) u78 78),(R u23 Z1169 23),(R u23 Z1169 23)⟩,⟨bk43.2.1.2.1.2.1,(zp false [6,17] [46] 0 1 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3460,(zp false [5,18,29] [] 0 0 (by decide)),Z3460,Z3460⟩⟩,⟨⟨(R Z586 u16 16),(R (zp true [7,13,38] [] 0 0 (by decide)) u78 78),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1382,(R (zp true [19,26,31] [] 0 0 (by decide)) u32 32),Z1382,Z1382⟩,⟨bk49.1.2.2.1.2.1,(zp false [17,29] [46] 0 1 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨Z3713,(R (zp false [9,15,30] [] 0 0 (by decide)) u16 16),Z3713,Z3713⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(R (zp true [11,28] [32] 0 1 (by decide)) u93 93),(R (zp false [17,23,29] [] 0 0 (by decide)) u88 88),bk1.1.2.2.1.2.1⟩,⟨Z931,(zp true [11,21,26] [] 0 0 (by decide)),Z931,Z931⟩,⟨Z1778,(R (zp true [25,38,59] [] 0 0 (by decide)) u60 60),Z1778,Z1778⟩,⟨(R u120 Z2819 120),(R (zp false [27,54] [40] 1 0 (by decide)) u92 92),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(R (zp true [19,28] [16] 1 0 (by decide)) u93 93),(R (zp false [23,24,53] [] 0 0 (by decide)) u88 88),bk65.2.2.1.2.2.2⟩,⟨Z1103,(R (zp true [13,19,35] [] 0 0 (by decide)) u78 78),Z1103,Z1103⟩,⟨(R u120 (R u104 Z2094 104) 120),(zp false [3,9] [40] 1 0 (by decide)),(R u120 (R u104 Z2094 104) 120),(R u120 (R u104 Z2094 104) 120)⟩,⟨Z3248,(R (zp false [3,18,23] [] 0 0 (by decide)) u88 88),Z3248,Z3248⟩⟩,⟨⟨(R Z400 u88 88),(R (R (zp true [28,59] [16] 1 0 (by decide)) u60 60) u93 93),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1290,(R (zp true [14,21,59] [] 0 0 (by decide)) u60 60),Z1290,Z1290⟩,⟨bk109.1.2.2.2.2.1,(zp false [6,51] [46] 0 1 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z3531,(R (zp false [5,23,33] [] 0 0 (by decide)) u88 88),Z3531,Z3531⟩⟩,⟨⟨Z618,(R (zp true [7,19,59] [] 0 0 (by decide)) u60 60),Z618,Z618⟩,⟨(R Z1437 u60 60),(zp true [19,35,37] [] 0 0 (by decide)),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [18,27] [46] 0 1 (by decide)) u92 92),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,⟨Z3764,(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z88,(R (zp true [13,25] [16] 1 0 (by decide)) u78 78),(zp false [17,29,33] [] 0 0 (by decide)),Z88⟩,⟨Z990,(R (zp true [11,25,59] [] 0 0 (by decide)) u60 60),Z990,Z990⟩,⟨(R Z1859 u40 40),(zp true [26,37,41] [] 0 0 (by decide)),(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨Z2942,(zp false [30,54] [40] 1 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨Z273,(R (zp true [21,31] [16] 1 0 (by decide)) u32 32),(zp false [24,29,30] [] 0 0 (by decide)),Z273⟩,⟨Z1128,(R (R (zp true [13,25,28] [] 0 0 (by decide)) u78 78) u93 93),Z1128,Z1128⟩,⟨Z2200,(zp false [3,30] [46] 0 1 (by decide)),Z2200,Z2200⟩,⟨Z3327,(zp false [3,24,29] [] 0 0 (by decide)),Z3327,Z3327⟩⟩,⟨⟨Z484,(R (R (zp true [31,62] [32] 0 0 (by decide)) u32 32) u63 63),Z484,Z484⟩,⟨Z1317,(R (R (zp true [14,28,59] [] 0 0 (by decide)) u60 60) u93 93),Z1317,Z1317⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [9,29] [40] 1 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3586,(R (R (zp false [6,15,23] [] 0 0 (by decide)) u16 16) u88 88),Z3586,Z3586⟩⟩,⟨⟨Z724,(R (zp true [7,28,41] [] 0 0 (by decide)) u93 93),Z724,Z724⟩,⟨(R u62 Z1528 62),(R (zp true [21,25,62] [] 0 0 (by decide)) u63 63),(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨(R Z2651 u56 56),(R (zp false [20,23] [46] 0 1 (by decide)) u88 88),(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3823,(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z160,(R (R (zp true [13,59] [16] 1 0 (by decide)) u60 60) u78 78),(zp false [18,24,29] [] 0 0 (by decide)),Z160⟩,⟨Z1006,(R (zp true [11,31,38] [] 0 0 (by decide)) u32 32),Z1006,Z1006⟩,⟨bk109.1.1.2.2.1,(R (R (zp true [28,35,62] [] 0 0 (by decide)) u63 63) u93 93),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨(R Z2998 u126 126),(zp false [53,57] [46] 0 1 (by decide)),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨(R u23 Z310 23),(R (zp true [25,31] [32] 0 1 (by decide)) u32 32),(zp false [29,33,53] [] 0 0 (by decide)),(R u23 Z310 23)⟩,⟨(R u23 Z1152 23),(R (R (R (zp true [13,28,62] [] 0 0 (by decide)) u63 63) u78 78) u93 93),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨bk107.1.2.2.2.2.2,(zp false [5,20] [46] 0 1 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨Z3413,(R (zp false [5,9,23] [] 0 0 (by decide)) u88 88),Z3413,Z3413⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (zp true [59,62] [32] 0 1 (by decide)) u60 60) u63 63),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1350,(R (R (zp true [14,59,62] [] 0 0 (by decide)) u60 60) u63 63),Z1350,Z1350⟩,⟨bk113.1.1.2.1.2.2,(R (R (zp false [15,27] [46] 0 1 (by decide)) u16 16) u92 92),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3653,(zp false [6,24,54] [] 0 0 (by decide)),Z3653,Z3653⟩⟩,⟨⟨Z776,(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),Z776,Z776⟩,⟨Z1605,(zp true [21,35,41] [] 0 0 (by decide)),Z1605,Z1605⟩,⟨(R u120 Z2673 120),(R (zp false [23,24] [40] 1 0 (by decide)) u88 88),(R u120 Z2673 120),(R u120 Z2673 120)⟩,⟨(R Z3980 u78 78),(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),(R Z3980 u78 78),(R Z3980 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),(R (zp false [17,18,23] [] 0 0 (by decide)) u88 88),bk65.1.1.2.1.1⟩,⟨Z905,(R (zp true [11,14,62] [] 0 0 (by decide)) u63 63),Z905,Z905⟩,⟨Z1742,(R (zp true [25,31,38] [] 0 0 (by decide)) u32 32),Z1742,Z1742⟩,⟨(R u120 Z2763 120),(zp false [24,51] [40] 1 0 (by decide)),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z192,(zp true [14,41] [16] 1 0 (by decide)),(zp false [20,24,53] [] 0 0 (by decide)),Z192⟩,⟨(R (R Z1090 u87 87) u93 93),(R (R (zp true [13,14,28] [] 0 0 (by decide)) u78 78) u93 93),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨(R (R Z2021 u40 40) u47 47),(R (zp true [35,41,59] [] 0 0 (by decide)) u60 60),(R (R Z2021 u40 40) u47 47),(R (R Z2021 u40 40) u47 47)⟩,⟨(R (R Z3104 u92 92) u128 128),(R (R (zp false [3,15,27] [] 0 0 (by decide)) u16 16) u92 92),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),(R (zp true [26,59] [32] 0 1 (by decide)) u60 60),(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨(R u23 Z1207 23),(zp true [14,19,26] [] 0 0 (by decide)),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨bk43.2.1.1.2.2.1,(zp false [6,20] [46] 0 1 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3467,(R (zp false [5,20,27] [] 0 0 (by decide)) u92 92),Z3467,Z3467⟩⟩,⟨⟨(R Z590 u16 16),(zp true [7,14,19] [] 0 0 (by decide)),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1407 u92 92),(R (zp true [19,26,62] [] 0 0 (by decide)) u63 63),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨bk113.1.2.2.1.1,(zp false [17,51] [46] 0 1 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨Z3724,(zp false [9,17,57] [] 0 0 (by decide)),Z3724,Z3724⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zp true [11,38] [32] 0 1 (by decide)),(R (zp false [17,23,54] [] 0 0 (by decide)) u88 88),bk1.1.2.2.2.1.1⟩,⟨Z936,(zp true [11,21,37] [] 0 0 (by decide)),Z936,Z936⟩,⟨Z1782,(R (R (zp true [25,59,62] [] 0 0 (by decide)) u60 60) u63 63),Z1782,Z1782⟩,⟨(R Z2839 u87 87),(zp false [29,30] [40] 1 0 (by decide)),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z244,(zp true [19,35] [32] 0 1 (by decide)),(R (R (zp false [23,27,51] [] 0 0 (by decide)) u88 88) u92 92),Z244⟩,⟨Z1107,(R (R (zp true [13,19,62] [] 0 0 (by decide)) u63 63) u78 78),Z1107,Z1107⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [3,18] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨(R Z3258 u128 128),(zp false [3,18,51] [] 0 0 (by decide)),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [31,35] [16] 1 0 (by decide)) u32 32),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R Z1305 u93 93),(R (zp true [14,25,31] [] 0 0 (by decide)) u32 32),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨bk109.2.1.1.2.2.2,(zp false [6,54] [46] 0 1 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3550,(R (zp false [5,23,57] [] 0 0 (by decide)) u88 88),Z3550,Z3550⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(R (zp true [7,21,59] [] 0 0 (by decide)) u60 60),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨Z1471,(zp true [19,37,41] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨bk49.2.1.1.1.1,(zp false [18,30] [40] 1 0 (by decide)),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩,⟨Z3773,(R (zp false [9,27,29] [] 0 0 (by decide)) u92 92),Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z113,(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),(zp false [17,29,57] [] 0 0 (by decide)),Z113⟩,⟨Z994,(zp true [11,26,41] [] 0 0 (by decide)),Z994,Z994⟩,⟨Z1873,(R (zp true [26,38,59] [] 0 0 (by decide)) u60 60),Z1873,Z1873⟩,⟨Z2975,(zp false [33,53] [40] 1 0 (by decide)),Z2975,Z2975⟩⟩,⟨⟨Z289,(zp true [21,41] [16] 1 0 (by decide)),(zp false [24,30,53] [] 0 0 (by decide)),Z289⟩,⟨Z1138,(R (R (zp true [13,25,59] [] 0 0 (by decide)) u60 60) u78 78),Z1138,Z1138⟩,⟨Z2204,(zp false [3,53] [40] 1 0 (by decide)),Z2204,Z2204⟩,⟨Z3351,(zp false [3,29,33] [] 0 0 (by decide)),Z3351,Z3351⟩⟩,⟨⟨Z495,(R (zp true [35,59] [32] 0 1 (by decide)) u60 60),Z495,Z495⟩,⟨Z1321,(R (R (zp true [14,31,59] [] 0 0 (by decide)) u32 32) u60 60),Z1321,Z1321⟩,⟨bk49.1.1.1.2.2.1,(zp false [9,51] [40] 1 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,⟨Z3594,(R (zp false [6,15,30] [] 0 0 (by decide)) u16 16),Z3594,Z3594⟩⟩,⟨⟨(R (R Z749 u16 16) u47 47),(R (zp true [7,31,38] [] 0 0 (by decide)) u32 32),(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨(R u62 Z1539 62),(R (zp true [21,26,59] [] 0 0 (by decide)) u60 60),(R u62 Z1539 62),(R u62 Z1539 62)⟩,⟨(R u120 Z2659 120),(zp false [20,29] [46] 0 1 (by decide)),(R u120 Z2659 120),(R u120 Z2659 120)⟩,⟨Z3848,(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),Z3848,Z3848⟩⟩⟩,⟨⟨⟨Z165,(zp true [14,19] [32] 0 1 (by decide)),(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),Z165⟩,⟨Z1018,(zp true [11,35,41] [] 0 0 (by decide)),Z1018,Z1018⟩,⟨Z1953,(R (zp true [28,38,41] [] 0 0 (by decide)) u93 93),Z1953,Z1953⟩,⟨bk107.2.2.2.2.1.1,(R (zp false [3,5,23] [] 0 0 (by decide)) u88 88),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨(R u23 Z320 23),(zp true [25,41] [16] 1 0 (by decide)),(zp false [29,53,54] [] 0 0 (by decide)),(R u23 Z320 23)⟩,⟨(R u23 Z1156 23),(R (R (zp true [13,31,41] [] 0 0 (by decide)) u32 32) u78 78),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨bk107.1.2.2.1.2.1,(zp false [5,29] [40] 1 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z3420,(R (R (zp false [5,15,23] [] 0 0 (by decide)) u16 16) u88 88),Z3420,Z3420⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [7,11,25] [] 0 0 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R Z1354 u92 92),(R (zp true [19,21,31] [] 0 0 (by decide)) u32 32),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [15,53] [46] 0 1 (by decide)) u16 16),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3670,(zp false [6,29,30] [] 0 0 (by decide)),Z3670,Z3670⟩⟩,⟨⟨Z820,(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),Z820,Z820⟩,⟨(R (R Z1620 u87 87) u93 93),(R (zp true [21,37,59] [] 0 0 (by decide)) u60 60),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [23,29] [40] 1 0 (by decide)) u88 88),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩,⟨Z3988,(R (R (zp false [15,23,24] [] 0 0 (by decide)) u16 16) u88 88),Z3988,Z3988⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(R (zp true [7,28] [16] 1 0 (by decide)) u93 93),(R (R (zp false [15,23,53] [] 0 0 (by decide)) u16 16) u88 88),bk1.1.1.2.1.2.2⟩,⟨(R (R Z829 u78 78) u112 112),(R (zp true [11,13,38] [] 0 0 (by decide)) u78 78),(R (R Z829 u78 78) u112 112),(R (R Z829 u78 78) u112 112)⟩,⟨(R (R Z1672 u88 88) u92 92),(R (zp true [21,41,62] [] 0 0 (by decide)) u63 63),(R (R Z1672 u88 88) u92 92),(R (R Z1672 u88 88) u92 92)⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [23,51] [46] 0 1 (by decide)) u88 88),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z175,(zp true [14,26] [16] 1 0 (by decide)),(zp false [18,29,54] [] 0 0 (by decide)),Z175⟩,⟨(R (R Z1037 u88 88) u92 92),(R (zp true [11,37,62] [] 0 0 (by decide)) u63 63),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u104 Z1973 104),(R (R (R (zp true [28,59,62] [] 0 0 (by decide)) u60 60) u63 63) u93 93),(R u104 Z1973 104),(R u104 Z1973 104)⟩,⟨bk107.2.2.1.2.2.2,(R (zp false [3,6,23] [] 0 0 (by decide)) u88 88),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨(R Z349 u87 87),(R (zp true [26,28] [16] 1 0 (by decide)) u93 93),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u23 Z1161 23),(R (R (zp true [13,35,62] [] 0 0 (by decide)) u63 63) u78 78),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨bk107.2.1.1.1.2.1,(zp false [5,51] [46] 0 1 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨Z3439,(zp false [5,17,20] [] 0 0 (by decide)),Z3439,Z3439⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1360,(R (zp true [19,25,28] [] 0 0 (by decide)) u93 93),Z1360,Z1360⟩,⟨Z2522,(zp false [17,20] [40] 1 0 (by decide)),Z2522,Z2522⟩,⟨Z3682,(zp false [6,29,57] [] 0 0 (by decide)),Z3682,Z3682⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zp true [11,19] [32] 0 1 (by decide)),(R (zp false [17,20,23] [] 0 0 (by decide)) u88 88),bk65.1.2.1.1.1⟩,⟨Z921,(R (zp true [11,19,31] [] 0 0 (by decide)) u32 32),Z921,Z921⟩,⟨Z1756,(zp true [25,35,41] [] 0 0 (by decide)),Z1756,Z1756⟩,⟨(R u120 Z2776 120),(R (zp false [27,29] [46] 0 1 (by decide)) u92 92),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zp true [19,21] [16] 1 0 (by decide)),(zp false [20,29,51] [] 0 0 (by decide)),bk1.2.2.1.1.2.2⟩,⟨Z1096,(R (R (zp true [13,14,59] [] 0 0 (by decide)) u60 60) u78 78),Z1096,Z1096⟩,⟨(R u104 Z2076 104),(R (R (zp true [37,59,62] [] 0 0 (by decide)) u60 60) u63 63),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R (R Z3153 u93 93) u126 126),(R (zp false [3,15,57] [] 0 0 (by decide)) u16 16),(R (R Z3153 u93 93) u126 126),(R (R Z3153 u93 93) u126 126)⟩⟩,⟨⟨Z384,(R (zp true [28,35] [16] 1 0 (by decide)) u93 93),Z384,Z384⟩,⟨Z1270,(zp true [14,19,41] [] 0 0 (by decide)),Z1270,Z1270⟩,⟨bk107.2.1.1.2.2.1,(zp false [6,29] [40] 1 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3495,(zp false [5,20,53] [] 0 0 (by decide)),Z3495,Z3495⟩⟩,⟨⟨Z606,(R (zp true [7,14,59] [] 0 0 (by decide)) u60 60),Z606,Z606⟩,⟨Z1412,(R (R (zp true [19,28,62] [] 0 0 (by decide)) u63 63) u93 93),Z1412,Z1412⟩,⟨bk113.1.2.2.2.1,(zp false [17,57] [40] 1 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,⟨Z3756,(zp false [9,20,24] [] 0 0 (by decide)),Z3756,Z3756⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(R (zp true [11,62] [32] 0 1 (by decide)) u63 63),(zp false [17,24,53] [] 0 0 (by decide)),bk65.1.2.1.2.1.1⟩,⟨Z982,(zp true [11,25,26] [] 0 0 (by decide)),Z982,Z982⟩,⟨bk107.1.1.2.2.2.2,(R (zp true [26,31,35] [] 0 0 (by decide)) u32 32),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),(zp false [29,53] [40] 1 0 (by decide)),(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨Z262,(R (zp true [19,62] [32] 0 1 (by decide)) u63 63),(R (zp false [23,29,51] [] 0 0 (by decide)) u88 88),Z262⟩,⟨Z1112,(R (zp true [13,21,35] [] 0 0 (by decide)) u78 78),Z1112,Z1112⟩,⟨Z2175,(R (zp false [3,23] [46] 0 1 (by decide)) u88 88),Z2175,Z2175⟩,⟨Z3317,(R (R (zp false [3,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z3317,Z3317⟩⟩,⟨⟨Z471,(R (zp true [31,38] [32] 0 1 (by decide)) u32 32),Z471,Z471⟩,⟨Z1310,(zp true [14,26,41] [] 0 0 (by decide)),Z1310,Z1310⟩,⟨bk109.1.2.1.2.1,(zp false [9,18] [40] 1 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3561,(zp false [5,29,51] [] 0 0 (by decide)),Z3561,Z3561⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (zp true [7,25,59] [] 0 0 (by decide)) u60 60),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1490,(R (zp true [19,41,59] [] 0 0 (by decide)) u60 60),Z1490,Z1490⟩,⟨bk113.2.1.1.1.2.2,(zp false [18,53] [40] 1 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,⟨Z3799,(zp false [9,30,33] [] 0 0 (by decide)),Z3799,Z3799⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(R (R (zp true [13,31] [32] 0 0 (by decide)) u32 32) u78 78),(R (R (zp false [18,23,27] [] 0 0 (by decide)) u88 88) u92 92),bk65.2.1.1.2.1.2⟩,⟨Z999,(R (zp true [11,28,37] [] 0 0 (by decide)) u93 93),Z999,Z999⟩,⟨(R u104 Z1881 104),(R (R (zp true [28,31,35] [] 0 0 (by decide)) u32 32) u93 93),(R u104 Z1881 104),(R u104 Z1881 104)⟩,⟨Z2988,(zp false [51,53] [40] 1 0 (by decide)),Z2988,Z2988⟩⟩,⟨⟨(R Z297 u78 78),(R (zp true [21,62] [16] 1 0 (by decide)) u63 63),(R (zp false [27,29,54] [] 0 0 (by decide)) u92 92),(R Z297 u78 78)⟩,⟨(R Z1143 u88 88),(R (R (zp true [13,26,59] [] 0 0 (by decide)) u60 60) u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨bk43.1.2.2.2.1.1,(zp false [5,6] [40] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z3375,(zp false [3,30,54] [] 0 0 (by decide)),Z3375,Z3375⟩⟩,⟨⟨(R Z507 u78 78),(zp true [38,41] [32] 0 1 (by decide)),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1330,(zp true [14,37,41] [] 0 0 (by decide)),Z1330,Z1330⟩,⟨bk49.1.2.1.1.2.1,(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),bk49.1.2.1.1.2.1,bk49.1.2.1.1.2.1⟩,⟨Z3620,(zp false [6,18,30] [] 0 0 (by decide)),Z3620,Z3620⟩⟩,⟨⟨Z758,(R (zp true [7,35,62] [] 0 0 (by decide)) u63 63),Z758,Z758⟩,⟨(R (R (R Z1570 u78 78) u93 93) u126 126),(R (R (zp true [21,28,62] [] 0 0 (by decide)) u63 63) u93 93),(R (R (R Z1570 u78 78) u93 93) u126 126),(R (R (R Z1570 u78 78) u93 93) u126 126)⟩,⟨(R u120 Z2665 120),(zp false [20,51] [40] 1 0 (by decide)),(R u120 Z2665 120),(R u120 Z2665 120)⟩,⟨Z3868,(R (zp false [15,18,29] [] 0 0 (by decide)) u16 16),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zp true [7,38] [32] 0 1 (by decide)),(R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u92 92),bk65.1.1.1.2.1⟩,⟨(R u49 bk1.2.1.1.1.1 49),(zp true [11,14,19] [] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R (R (R Z1677 u88 88) u92 92) u128 128),(R (zp true [25,26,59] [] 0 0 (by decide)) u60 60),(R (R (R Z1677 u88 88) u92 92) u128 128),(R (R (R Z1677 u88 88) u92 92) u128 128)⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [23,54] [46] 0 1 (by decide)) u88 88),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z185,(R (zp true [14,31] [16] 1 0 (by decide)) u32 32),(R (zp false [20,23,29] [] 0 0 (by decide)) u88 88),Z185⟩,⟨(R (R Z1041 u88 88) u92 92),(R (zp true [11,41,59] [] 0 0 (by decide)) u60 60),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u104 Z1985 104),(R (zp true [31,37,41] [] 0 0 (by decide)) u32 32),(R u104 Z1985 104),(R u104 Z1985 104)⟩,⟨Z3080,(zp false [3,6,30] [] 0 0 (by decide)),Z3080,Z3080⟩⟩,⟨⟨Z353,(zp true [26,35] [16] 1 0 (by decide)),Z353,Z353⟩,⟨(R u23 Z1166 23),(R (R (zp true [13,38,59] [] 0 0 (by decide)) u60 60) u78 78),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R u107 Z2241 107),(zp false [6,9] [46] 0 1 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3455,(zp false [5,17,53] [] 0 0 (by decide)),Z3455,Z3455⟩⟩,⟨⟨Z573,(R (zp true [7,13,26] [] 0 0 (by decide)) u78 78),Z573,Z573⟩,⟨Z1365,(R (zp true [19,25,59] [] 0 0 (by decide)) u60 60),Z1365,Z1365⟩,⟨bk49.1.2.1.2.1,(R (zp false [17,27] [40] 1 0 (by decide)) u92 92),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3708,(R (R (zp false [9,15,23] [] 0 0 (by decide)) u16 16) u88 88),Z3708,Z3708⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zp true [11,26] [16] 1 0 (by decide)),(zp false [17,20,53] [] 0 0 (by decide)),bk1.1.2.1.2.2.1⟩,⟨Z926,(R (zp true [11,19,59] [] 0 0 (by decide)) u60 60),Z926,Z926⟩,⟨Z1775,(R (zp true [25,37,59] [] 0 0 (by decide)) u60 60),Z1775,Z1775⟩,⟨(R u120 Z2815 120),(R (zp false [27,51] [46] 0 1 (by decide)) u92 92),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zp true [19,25] [32] 0 1 (by decide)),(R (R (zp false [23,24,27] [] 0 0 (by decide)) u88 88) u92 92),bk65.2.2.1.1.2.2⟩,⟨Z1100,(R (zp true [13,19,26] [] 0 0 (by decide)) u78 78),Z1100,Z1100⟩,⟨(R u120 (R u104 Z2087 104) 120),(zp false [3,5] [46] 0 1 (by decide)),(R u120 (R u104 Z2087 104) 120),(R u120 (R u104 Z2087 104) 120)⟩,⟨(R u64 (R u62 Z3173 62) 64),(zp false [3,17,29] [] 0 0 (by decide)),(R u64 (R u62 Z3173 62) 64),(R u64 (R u62 Z3173 62) 64)⟩⟩,⟨⟨(R u104 Z392 104),(R (zp true [28,38] [32] 0 1 (by decide)) u93 93),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1279,(zp true [14,21,26] [] 0 0 (by decide)),Z1279,Z1279⟩,⟨bk45.2.1.1.2.2.2,(zp false [6,33] [40] 1 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z3517,(R (R (zp false [5,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z3517,Z3517⟩⟩,⟨⟨(R Z615 u92 92),(R (zp true [7,19,31] [] 0 0 (by decide)) u32 32),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1427,(R (zp true [19,31,41] [] 0 0 (by decide)) u32 32),Z1427,Z1427⟩,⟨bk113.1.2.1.2.1,(R (zp false [18,23] [46] 0 1 (by decide)) u88 88),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,⟨Z3761,(R (R (zp false [9,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z3761,Z3761⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(R (zp true [13,19] [32] 0 1 (by decide)) u78 78),(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),bk65.1.2.2.1.2.2⟩,⟨Z986,(zp true [11,25,37] [] 0 0 (by decide)),Z986,Z986⟩,⟨Z1852,(zp true [26,35,41] [] 0 0 (by decide)),Z1852,Z1852⟩,⟨bk113.2.2.2.1.2.1,(zp false [30,33] [46] 0 1 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z269,(zp true [21,26] [32] 0 1 (by decide)),(R (zp false [24,27,29] [] 0 0 (by decide)) u92 92),Z269⟩,⟨Z1119,(R (R (zp true [13,21,59] [] 0 0 (by decide)) u60 60) u78 78),Z1119,Z1119⟩,⟨Z2193,(zp false [3,29] [40] 1 0 (by decide)),Z2193,Z2193⟩,⟨Z3324,(R (zp false [3,23,51] [] 0 0 (by decide)) u88 88),Z3324,Z3324⟩⟩,⟨⟨Z478,(R (R (zp true [31,59] [32] 0 1 (by decide)) u32 32) u60 60),Z478,Z478⟩,⟨Z1314,(R (zp true [14,28,35] [] 0 0 (by decide)) u93 93),Z1314,Z1314⟩,⟨(R (R (R Z2381 u78 78) u112 112) u126 126),(R (zp false [9,23] [46] 0 1 (by decide)) u88 88),(R (R (R Z2381 u78 78) u112 112) u126 126),(R (R (R Z2381 u78 78) u112 112) u126 126)⟩,⟨Z3582,(zp false [6,9,29] [] 0 0 (by decide)),Z3582,Z3582⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),(R (zp true [7,26,59] [] 0 0 (by decide)) u60 60),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨Z1525,(zp true [21,25,35] [] 0 0 (by decide)),Z1525,Z1525⟩,⟨Z2628,(zp false [18,57] [40] 1 0 (by decide)),Z2628,Z2628⟩,⟨Z3813,(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z151,(R (zp true [13,38] [32] 0 1 (by decide)) u78 78),(R (zp false [18,23,53] [] 0 0 (by decide)) u88 88),Z151⟩,⟨Z1003,(R (R (zp true [11,28,62] [] 0 0 (by decide)) u63 63) u93 93),Z1003,Z1003⟩,⟨bk45.1.2.1.1.2.1,(R (R (R (zp true [28,31,62] [] 0 0 (by decide)) u32 32) u63 63) u93 93),bk45.1.2.1.1.2.1,bk45.1.2.1.1.2.1⟩,⟨(R Z2995 u126 126),(zp false [53,54] [40] 1 0 (by decide)),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨Z307,(R (zp true [25,28] [16] 1 0 (by decide)) u93 93),(zp false [29,30,54] [] 0 0 (by decide)),Z307⟩,⟨(R u23 Z1149 23),(R (R (zp true [13,28,37] [] 0 0 (by decide)) u78 78) u93 93),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨bk43.2.1.1.2.1.2,(zp false [5,17] [46] 0 1 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z3395,(zp false [5,6,29] [] 0 0 (by decide)),Z3395,Z3395⟩⟩,⟨⟨Z512,(R (zp true [41,59] [32] 0 1 (by decide)) u60 60),Z512,Z512⟩,⟨Z1341,(R (zp true [14,38,62] [] 0 0 (by decide)) u63 63),Z1341,Z1341⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3639,(zp false [6,20,30] [] 0 0 (by decide)),Z3639,Z3639⟩⟩,⟨⟨Z773,(R (zp true [7,41,59] [] 0 0 (by decide)) u60 60),Z773,Z773⟩,⟨(R u23 Z1586 23),(R (zp true [21,31,41] [] 0 0 (by decide)) u32 32),(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨Z2670,(zp false [20,54] [46] 0 1 (by decide)),Z2670,Z2670⟩,⟨Z3878,(R (R (zp false [15,20,27] [] 0 0 (by decide)) u16 16) u92 92),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(R (zp true [7,59] [32] 0 1 (by decide)) u60 60),(R (zp false [15,29,53] [] 0 0 (by decide)) u16 16),bk65.1.1.2.1.2.1⟩,⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [11,14,28] [] 0 0 (by decide)) u93 93),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [25,28,41] [] 0 0 (by decide)) u93 93),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨Z2734,(zp false [24,30] [40] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨Z189,(zp true [14,37] [32] 0 1 (by decide)),(R (zp false [20,23,57] [] 0 0 (by decide)) u88 88),Z189⟩,⟨Z1067,(R (zp true [13,14,21] [] 0 0 (by decide)) u78 78),Z1067,Z1067⟩,⟨(R (R Z2017 u40 40) u47 47),(R (R (zp true [31,41,59] [] 0 0 (by decide)) u32 32) u60 60),(R (R Z2017 u40 40) u47 47),(R (R Z2017 u40 40) u47 47)⟩,⟨(R (R Z3101 u92 92) u128 128),(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z365,(zp true [26,38] [32] 0 1 (by decide)),Z365,Z365⟩,⟨(R u23 Z1173 23),(R (R (R (zp true [13,59,62] [] 0 0 (by decide)) u60 60) u63 63) u78 78),(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨bk43.2.1.2.1.1,(zp false [6,18] [40] 1 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3462,(zp false [5,18,54] [] 0 0 (by decide)),Z3462,Z3462⟩⟩,⟨⟨(R Z587 u16 16),(R (zp true [7,13,41] [] 0 0 (by decide)) u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1397,(zp true [19,26,37] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨bk49.1.2.2.2.2.2,(zp false [17,30] [46] 0 1 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,⟨Z3715,(zp false [9,17,24] [] 0 0 (by decide)),Z3715,Z3715⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(R (zp true [11,31] [16] 1 0 (by decide)) u32 32),(R (zp false [17,23,30] [] 0 0 (by decide)) u88 88),bk1.1.2.1.2.2.2⟩,⟨Z932,(R (zp true [11,21,28] [] 0 0 (by decide)) u93 93),Z932,Z932⟩,⟨Z1779,(R (zp true [25,38,62] [] 0 0 (by decide)) u63 63),Z1779,Z1779⟩,⟨(R u120 Z2821 120),(R (zp false [27,54] [46] 0 1 (by decide)) u92 92),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨bk65.2.2.2.1.1,(R (zp true [19,28] [32] 0 1 (by decide)) u93 93),(R (zp false [23,24,57] [] 0 0 (by decide)) u88 88),bk65.2.2.2.1.1⟩,⟨Z1104,(R (zp true [13,19,37] [] 0 0 (by decide)) u78 78),Z1104,Z1104⟩,⟨(R (R u104 Z2097 104) u112 112),(R (zp false [3,15] [40] 1 0 (by decide)) u16 16),(R (R u104 Z2097 104) u112 112),(R (R u104 Z2097 104) u112 112)⟩,⟨Z3250,(R (zp false [3,18,27] [] 0 0 (by decide)) u92 92),Z3250,Z3250⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (R (zp true [28,59] [32] 0 1 (by decide)) u60 60) u93 93),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R Z1301 u93 93),(R (zp true [14,21,62] [] 0 0 (by decide)) u63 63),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨bk109.1.2.2.2.1,(zp false [6,53] [40] 1 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3540,(R (zp false [5,23,51] [] 0 0 (by decide)) u88 88),Z3540,Z3540⟩⟩,⟨⟨bk45.1.1.1.1.1,(R (zp true [7,19,62] [] 0 0 (by decide)) u63 63),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨(R (R Z1438 u32 32) u60 60),(zp true [19,35,41] [] 0 0 (by decide)),(R (R Z1438 u32 32) u60 60),(R (R Z1438 u32 32) u60 60)⟩,⟨bk49.2.1.1.2.2.2,(zp false [18,29] [40] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,⟨Z3765,(zp false [9,24,29] [] 0 0 (by decide)),Z3765,Z3765⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(R (zp true [13,25] [32] 0 0 (by decide)) u78 78),(zp false [17,29,51] [] 0 0 (by decide)),bk1.2.1.2.1.2.2⟩,⟨Z991,(R (zp true [11,25,62] [] 0 0 (by decide)) u63 63),Z991,Z991⟩,⟨(R Z1862 u40 40),(R (zp true [26,37,59] [] 0 0 (by decide)) u60 60),(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨Z2946,(zp false [30,54] [46] 0 1 (by decide)),Z2946,Z2946⟩⟩,⟨⟨Z276,(R (zp true [21,31] [32] 0 1 (by decide)) u32 32),(zp false [24,29,54] [] 0 0 (by decide)),Z276⟩,⟨Z1129,(R (R (zp true [13,25,31] [] 0 0 (by decide)) u32 32) u78 78),Z1129,Z1129⟩,⟨Z2201,(zp false [3,33] [40] 1 0 (by decide)),Z2201,Z2201⟩,⟨Z3328,(R (zp false [3,27,29] [] 0 0 (by decide)) u92 92),Z3328,Z3328⟩⟩,⟨⟨Z485,(R (R (zp true [31,62] [32] 0 1 (by decide)) u32 32) u63 63),Z485,Z485⟩,⟨Z1318,(R (R (zp true [14,28,62] [] 0 0 (by decide)) u63 63) u93 93),Z1318,Z1318⟩,⟨(R u48 (R (R (R (R Z2457 u16 16) u40 40) u46 46) u47 47) 48),(zp false [9,29] [46] 0 1 (by decide)),(R u48 (R (R (R (R Z2457 u16 16) u40 40) u46 46) u47 47) 48),(R u48 (R (R (R (R Z2457 u16 16) u40 40) u46 46) u47 47) 48)⟩,⟨Z3587,(R (zp false [6,15,24] [] 0 0 (by decide)) u16 16),Z3587,Z3587⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R (R (zp true [7,28,59] [] 0 0 (by decide)) u60 60) u93 93),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R u62 Z1529 62),(R (zp true [21,26,28] [] 0 0 (by decide)) u93 93),(R u62 Z1529 62),(R u62 Z1529 62)⟩,⟨(R Z2652 u60 60),(zp false [20,24] [40] 1 0 (by decide)),(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3830,(R (R (zp false [15,17,27] [] 0 0 (by decide)) u16 16) u92 92),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z161,(R (R (zp true [13,59] [32] 0 1 (by decide)) u60 60) u78 78),(zp false [18,24,30] [] 0 0 (by decide)),Z161⟩,⟨Z1007,(R (zp true [11,31,41] [] 0 0 (by decide)) u32 32),Z1007,Z1007⟩,⟨bk109.1.1.2.2.2.2,(R (zp true [28,37,41] [] 0 0 (by decide)) u93 93),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2999,(zp false [54,57] [40] 1 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨(R u23 Z316 23),(zp true [25,35] [16] 1 0 (by decide)),(zp false [29,33,54] [] 0 0 (by decide)),(R u23 Z316 23)⟩,⟨(R u23 Z1153 23),(R (R (zp true [13,31,35] [] 0 0 (by decide)) u32 32) u78 78),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [5,23] [46] 0 1 (by decide)) u88 88),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z3415,(zp false [5,9,29] [] 0 0 (by decide)),Z3415,Z3415⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1351,(zp true [19,21,25] [] 0 0 (by decide)),Z1351,Z1351⟩,⟨bk113.1.1.2.2.1,(R (zp false [15,29] [46] 0 1 (by decide)) u16 16),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3654,(R (zp false [6,27,29] [] 0 0 (by decide)) u92 92),Z3654,Z3654⟩⟩,⟨⟨Z808,(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),Z808,Z808⟩,⟨Z1608,(R (zp true [21,35,59] [] 0 0 (by decide)) u60 60),Z1608,Z1608⟩,⟨Z2674,(R (zp false [23,24] [46] 0 1 (by decide)) u88 88),Z2674,Z2674⟩,⟨Z3982,(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),Z3982,Z3982⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zp true [11,14] [16] 1 0 (by decide)),(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),bk65.1.1.2.2.2.1⟩,⟨Z906,(zp true [11,19,21] [] 0 0 (by decide)),Z906,Z906⟩,⟨Z1743,(R (zp true [25,31,41] [] 0 0 (by decide)) u32 32),Z1743,Z1743⟩,⟨(R u120 Z2764 120),(zp false [24,53] [40] 1 0 (by decide)),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z193,(zp true [14,41] [32] 0 1 (by decide)),(R (zp false [20,27,29] [] 0 0 (by decide)) u92 92),Z193⟩,⟨(R Z1091 u87 87),(R (R (zp true [13,14,31] [] 0 0 (by decide)) u32 32) u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u104 Z2025 104),(R (zp true [35,41,62] [] 0 0 (by decide)) u63 63),(R u104 Z2025 104),(R u104 Z2025 104)⟩,⟨Z3105,(R (zp false [3,15,29] [] 0 0 (by decide)) u16 16),Z3105,Z3105⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),(R (zp true [26,62] [16] 1 0 (by decide)) u63 63),(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨(R (R Z1227 u32 32) u56 56),(R (zp true [14,19,28] [] 0 0 (by decide)) u93 93),(R (R Z1227 u32 32) u56 56),(R (R Z1227 u32 32) u56 56)⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [6,23] [46] 0 1 (by decide)) u88 88),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3488,(zp false [5,20,29] [] 0 0 (by decide)),Z3488,Z3488⟩⟩,⟨⟨(R Z591 u16 16),(zp true [7,14,25] [] 0 0 (by decide)),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R Z1408 u92 92),(R (R (zp true [19,28,31] [] 0 0 (by decide)) u32 32) u93 93),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨bk113.1.2.2.1.2.1,(zp false [17,53] [40] 1 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨Z3733,(zp false [9,18,20] [] 0 0 (by decide)),Z3733,Z3733⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zp true [11,41] [16] 1 0 (by decide)),(R (zp false [17,23,57] [] 0 0 (by decide)) u88 88),bk1.1.2.1.1.2.1⟩,⟨(R u23 Z941 23),(zp true [11,21,38] [] 0 0 (by decide)),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1784,(R (R (zp true [26,28,31] [] 0 0 (by decide)) u32 32) u93 93),Z1784,Z1784⟩,⟨(R u120 Z2867 120),(zp false [29,30] [46] 0 1 (by decide)),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z247,(zp true [19,38] [32] 0 1 (by decide)),(R (R (zp false [23,27,53] [] 0 0 (by decide)) u88 88) u92 92),Z247⟩,⟨Z1108,(R (zp true [13,21,25] [] 0 0 (by decide)) u78 78),Z1108,Z1108⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [3,18] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨(R Z3260 u128 128),(R (zp false [3,20,23] [] 0 0 (by decide)) u88 88),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z455,(R (zp true [31,35] [32] 0 1 (by decide)) u32 32),Z455,Z455⟩,⟨(R Z1306 u93 93),(zp true [14,25,41] [] 0 0 (by decide)),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨bk109.2.1.1.1.2,(zp false [6,57] [40] 1 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3553,(R (zp false [5,27,29] [] 0 0 (by decide)) u92 92),Z3553,Z3553⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [7,21,62] [] 0 0 (by decide)) u63 63),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1477,(R (zp true [19,37,59] [] 0 0 (by decide)) u60 60),Z1477,Z1477⟩,⟨bk113.2.1.2.1.2.2,(zp false [18,30] [46] 0 1 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,⟨Z3793,(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),Z3793,Z3793⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(R (R (zp true [13,28] [16] 1 0 (by decide)) u78 78) u93 93),(R (zp false [18,20,23] [] 0 0 (by decide)) u88 88),bk65.2.1.2.1.2.2⟩,⟨Z995,(R (zp true [11,26,59] [] 0 0 (by decide)) u60 60),Z995,Z995⟩,⟨(R u104 Z1874 104),(R (zp true [26,38,62] [] 0 0 (by decide)) u63 63),(R u104 Z1874 104),(R u104 Z1874 104)⟩,⟨Z2976,(zp false [33,53] [46] 0 1 (by decide)),Z2976,Z2976⟩⟩,⟨⟨Z292,(zp true [21,41] [32] 0 1 (by decide)),(zp false [24,30,57] [] 0 0 (by decide)),Z292⟩,⟨Z1139,(R (R (zp true [13,25,62] [] 0 0 (by decide)) u63 63) u78 78),Z1139,Z1139⟩,⟨Z2205,(zp false [3,53] [46] 0 1 (by decide)),Z2205,Z2205⟩,⟨Z3353,(zp false [3,29,51] [] 0 0 (by decide)),Z3353,Z3353⟩⟩,⟨⟨Z499,(R (zp true [35,62] [32] 0 1 (by decide)) u63 63),Z499,Z499⟩,⟨Z1322,(R (R (zp true [14,31,62] [] 0 0 (by decide)) u32 32) u63 63),Z1322,Z1322⟩,⟨bk49.1.1.2.1.2.1,(zp false [9,53] [40] 1 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3595,(R (zp false [6,17,23] [] 0 0 (by decide)) u88 88),Z3595,Z3595⟩⟩,⟨⟨(R Z750 u47 47),(R (zp true [7,31,41] [] 0 0 (by decide)) u32 32),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R Z1540 u32 32),(R (zp true [21,26,62] [] 0 0 (by decide)) u63 63),(R Z1540 u32 32),(R Z1540 u32 32)⟩,⟨(R u120 Z2661 120),(zp false [20,30] [40] 1 0 (by decide)),(R u120 Z2661 120),(R u120 Z2661 120)⟩,⟨Z3849,(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),Z3849,Z3849⟩⟩⟩,⟨⟨⟨Z166,(zp true [14,21] [16] 1 0 (by decide)),(zp false [18,29,30] [] 0 0 (by decide)),Z166⟩,⟨Z1019,(R (zp true [11,35,59] [] 0 0 (by decide)) u60 60),Z1019,Z1019⟩,⟨Z1962,(R (R (zp true [28,38,59] [] 0 0 (by decide)) u60 60) u93 93),Z1962,Z1962⟩,⟨bk107.2.2.2.2.1.2,(zp false [3,5,29] [] 0 0 (by decide)),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨Z328,(R (zp true [25,59] [16] 1 0 (by decide)) u60 60),(zp false [29,54,57] [] 0 0 (by decide)),Z328⟩,⟨(R u23 Z1157 23),(R (R (R (zp true [13,31,59] [] 0 0 (by decide)) u32 32) u60 60) u78 78),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨bk107.1.2.2.1.2.2,(zp false [5,29] [46] 0 1 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z3432,(R (zp false [5,15,29] [] 0 0 (by decide)) u16 16),Z3432,Z3432⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [7,11,31] [] 0 0 (by decide)) u32 32),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R Z1355 u92 92),(zp true [19,21,41] [] 0 0 (by decide)),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [15,54] [40] 1 0 (by decide)) u16 16),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3671,(zp false [6,29,33] [] 0 0 (by decide)),Z3671,Z3671⟩⟩,⟨⟨(R (R Z825 u78 78) u112 112),(R (R (zp true [11,13,28] [] 0 0 (by decide)) u78 78) u93 93),(R (R Z825 u78 78) u112 112),(R (R Z825 u78 78) u112 112)⟩,⟨(R (R Z1622 u87 87) u93 93),(R (zp true [21,37,62] [] 0 0 (by decide)) u63 63),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨bk49.2.2.1.1.1,(R (zp false [23,29] [46] 0 1 (by decide)) u88 88),bk49.2.2.1.1.1,bk49.2.2.1.1.1⟩,⟨Z3998,(R (R (R (zp false [15,23,27] [] 0 0 (by decide)) u16 16) u88 88) u92 92),Z3998,Z3998⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.2.2.1,(R (zp true [7,28] [32] 0 1 (by decide)) u93 93),(R (R (zp false [15,23,54] [] 0 0 (by decide)) u16 16) u88 88),bk1.1.1.2.2.2.1⟩,⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R (zp true [21,59,62] [] 0 0 (by decide)) u60 60) u63 63),(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R (R Z1673 u88 88) u92 92) u128 128)⟩,⟨bk113.2.2.1.1.1,(R (zp false [23,53] [40] 1 0 (by decide)) u88 88),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z178,(zp true [14,26] [32] 0 1 (by decide)),(zp false [18,29,57] [] 0 0 (by decide)),Z178⟩,⟨(R Z1038 u88 88),(zp true [11,38,41] [] 0 0 (by decide)),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u104 Z1981 104),(R (zp true [31,35,41] [] 0 0 (by decide)) u32 32),(R u104 Z1981 104),(R u104 Z1981 104)⟩,⟨bk107.2.2.2.2.2.2,(zp false [3,6,24] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨(R Z350 u87 87),(R (zp true [26,28] [32] 0 1 (by decide)) u93 93),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u23 Z1162 23),(R (zp true [13,37,38] [] 0 0 (by decide)) u78 78),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨bk107.1.2.1.2.2.2,(zp false [5,54] [46] 0 1 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z3451,(R (zp false [5,17,23] [] 0 0 (by decide)) u88 88),Z3451,Z3451⟩⟩,⟨⟨Z559,(R (zp true [7,13,19] [] 0 0 (by decide)) u78 78),Z559,Z559⟩,⟨Z1361,(R (zp true [19,25,31] [] 0 0 (by decide)) u32 32),Z1361,Z1361⟩,⟨bk49.1.2.1.2.2.2,(zp false [17,20] [46] 0 1 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3684,(zp false [6,30,57] [] 0 0 (by decide)),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zp true [11,21] [16] 1 0 (by decide)),(zp false [17,20,24] [] 0 0 (by decide)),(R u65 Z34 65)⟩,⟨Z922,(zp true [11,19,35] [] 0 0 (by decide)),Z922,Z922⟩,⟨Z1768,(R (zp true [25,35,59] [] 0 0 (by decide)) u60 60),Z1768,Z1768⟩,⟨Z2779,(R (zp false [27,30] [46] 0 1 (by decide)) u92 92),Z2779,Z2779⟩⟩,⟨⟨bk1.2.2.1.2.1.1,(zp true [19,21] [32] 0 1 (by decide)),(zp false [20,29,53] [] 0 0 (by decide)),bk1.2.2.1.2.1.1⟩,⟨Z1097,(R (R (zp true [13,14,62] [] 0 0 (by decide)) u63 63) u78 78),Z1097,Z1097⟩,⟨(R u120 (R u104 Z2078 104) 120),(R (R (zp true [38,59,62] [] 0 0 (by decide)) u60 60) u63 63),(R u120 (R u104 Z2078 104) 120),(R u120 (R u104 Z2078 104) 120)⟩,⟨(R u64 (R u62 Z3160 62) 64),(zp false [3,17,18] [] 0 0 (by decide)),(R u64 (R u62 Z3160 62) 64),(R u64 (R u62 Z3160 62) 64)⟩⟩,⟨⟨(R u104 Z386 104),(R (zp true [28,35] [32] 0 1 (by decide)) u93 93),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1275,(R (zp true [14,19,59] [] 0 0 (by decide)) u60 60),Z1275,Z1275⟩,⟨bk107.2.2.1.1.1,(zp false [6,29] [46] 0 1 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨Z3496,(zp false [5,20,54] [] 0 0 (by decide)),Z3496,Z3496⟩⟩,⟨⟨Z609,(R (zp true [7,14,62] [] 0 0 (by decide)) u63 63),Z609,Z609⟩,⟨Z1415,(R (zp true [19,31,35] [] 0 0 (by decide)) u32 32),Z1415,Z1415⟩,⟨bk113.1.2.2.1.2.2,(zp false [18,20] [40] 1 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,⟨Z3758,(R (zp false [9,20,27] [] 0 0 (by decide)) u92 92),Z3758,Z3758⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(R (zp true [13,14] [16] 1 0 (by decide)) u78 78),(zp false [17,24,57] [] 0 0 (by decide)),bk65.1.2.2.1.2.1⟩,⟨(R Z983 u87 87),(R (zp true [11,25,28] [] 0 0 (by decide)) u93 93),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1833,(R (zp true [26,31,41] [] 0 0 (by decide)) u32 32),Z1833,Z1833⟩,⟨Z2893,(zp false [29,53] [46] 0 1 (by decide)),Z2893,Z2893⟩⟩,⟨⟨Z263,(zp true [21,25] [16] 1 0 (by decide)),(R (zp false [23,29,53] [] 0 0 (by decide)) u88 88),Z263⟩,⟨Z1113,(R (zp true [13,21,37] [] 0 0 (by decide)) u78 78),Z1113,Z1113⟩,⟨(R Z2176 u46 46),(zp false [3,24] [40] 1 0 (by decide)),(R Z2176 u46 46),(R Z2176 u46 46)⟩,⟨Z3321,(R (zp false [3,23,29] [] 0 0 (by decide)) u88 88),Z3321,Z3321⟩⟩,⟨⟨Z472,(R (zp true [31,41] [16] 1 0 (by decide)) u32 32),Z472,Z472⟩,⟨Z1311,(R (zp true [14,26,59] [] 0 0 (by decide)) u60 60),Z1311,Z1311⟩,⟨bk109.2.1.2.1.1,(zp false [9,20] [40] 1 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3569,(zp false [5,29,53] [] 0 0 (by decide)),Z3569,Z3569⟩⟩,⟨⟨Z676,(R (zp true [7,25,62] [] 0 0 (by decide)) u63 63),Z676,Z676⟩,⟨Z1491,(R (zp true [19,41,62] [] 0 0 (by decide)) u63 63),Z1491,Z1491⟩,⟨bk113.2.1.1.2.2.2,(zp false [18,53] [46] 0 1 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,⟨Z3800,(zp false [9,30,51] [] 0 0 (by decide)),Z3800,Z3800⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(R (R (zp true [13,31] [32] 0 1 (by decide)) u32 32) u78 78),(R (zp false [18,23,29] [] 0 0 (by decide)) u88 88),bk65.2.1.1.1.2.1⟩,⟨Z1000,(R (zp true [11,28,38] [] 0 0 (by decide)) u93 93),Z1000,Z1000⟩,⟨(R u104 Z1882 104),(R (R (zp true [28,31,37] [] 0 0 (by decide)) u32 32) u93 93),(R u104 Z1882 104),(R u104 Z1882 104)⟩,⟨Z2992,(zp false [51,53] [46] 0 1 (by decide)),Z2992,Z2992⟩⟩,⟨⟨(R Z298 u78 78),(R (zp true [21,62] [32] 0 1 (by decide)) u63 63),(R (zp false [27,29,57] [] 0 0 (by decide)) u92 92),(R Z298 u78 78)⟩,⟨(R Z1144 u88 88),(R (R (zp true [13,26,62] [] 0 0 (by decide)) u63 63) u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨bk43.1.2.2.1.2.1,(zp false [5,6] [46] 0 1 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨Z3378,(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),Z3378,Z3378⟩⟩,⟨⟨(R Z508 u78 78),(R (zp true [38,59] [32] 0 1 (by decide)) u60 60),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1338,(R (zp true [14,37,59] [] 0 0 (by decide)) u60 60),Z1338,Z1338⟩,⟨(R u49 Z2505 49),(R (zp false [15,18] [40] 1 0 (by decide)) u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3633,(zp false [6,18,54] [] 0 0 (by decide)),Z3633,Z3633⟩⟩,⟨⟨Z764,(R (zp true [7,37,59] [] 0 0 (by decide)) u60 60),Z764,Z764⟩,⟨Z1572,(R (zp true [21,31,35] [] 0 0 (by decide)) u32 32),Z1572,Z1572⟩,⟨(R u120 Z2667 120),(zp false [20,53] [40] 1 0 (by decide)),(R u120 Z2667 120),(R u120 Z2667 120)⟩,⟨Z3873,(R (zp false [15,18,54] [] 0 0 (by decide)) u16 16),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zp true [7,41] [16] 1 0 (by decide)),(R (R (zp false [15,27,51] [] 0 0 (by decide)) u16 16) u92 92),bk65.1.1.1.2.2.1⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [11,14,21] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1678,(R (zp true [25,26,62] [] 0 0 (by decide)) u63 63),Z1678,Z1678⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [23,57] [46] 0 1 (by decide)) u88 88),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z186,(R (zp true [14,31] [32] 0 1 (by decide)) u32 32),(R (zp false [20,23,30] [] 0 0 (by decide)) u88 88),Z186⟩,⟨Z1042,(R (zp true [11,41,62] [] 0 0 (by decide)) u63 63),Z1042,Z1042⟩,⟨Z1987,(R (R (zp true [31,37,59] [] 0 0 (by decide)) u32 32) u60 60),Z1987,Z1987⟩,⟨Z3092,(R (zp false [3,9,23] [] 0 0 (by decide)) u88 88),Z3092,Z3092⟩⟩,⟨⟨Z354,(zp true [26,35] [32] 0 1 (by decide)),Z354,Z354⟩,⟨(R u23 Z1167 23),(R (R (zp true [13,38,62] [] 0 0 (by decide)) u63 63) u78 78),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2242,(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),Z2242,Z2242⟩,⟨Z3456,(zp false [5,18,20] [] 0 0 (by decide)),Z3456,Z3456⟩⟩,⟨⟨Z579,(R (R (zp true [7,13,28] [] 0 0 (by decide)) u78 78) u93 93),Z579,Z579⟩,⟨Z1375,(R (zp true [19,25,62] [] 0 0 (by decide)) u63 63),Z1375,Z1375⟩,⟨bk49.1.2.2.2.1,(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,⟨Z3710,(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),Z3710,Z3710⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zp true [11,26] [32] 0 1 (by decide)),(R (zp false [17,23,24] [] 0 0 (by decide)) u88 88),bk1.1.2.1.1.2.2⟩,⟨Z927,(R (zp true [11,19,62] [] 0 0 (by decide)) u63 63),Z927,Z927⟩,⟨Z1776,(R (zp true [25,37,62] [] 0 0 (by decide)) u63 63),Z1776,Z1776⟩,⟨(R u120 Z2816 120),(R (zp false [27,53] [40] 1 0 (by decide)) u92 92),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zp true [19,26] [16] 1 0 (by decide)),(R (zp false [23,24,29] [] 0 0 (by decide)) u88 88),bk65.2.2.1.2.1.1⟩,⟨Z1101,(R (R (zp true [13,19,28] [] 0 0 (by decide)) u78 78) u93 93),Z1101,Z1101⟩,⟨(R u104 Z2088 104),(zp false [3,6] [40] 1 0 (by decide)),(R u104 Z2088 104),(R u104 Z2088 104)⟩,⟨(R u62 Z3176 62),(zp false [3,17,51] [] 0 0 (by decide)),(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨(R u104 Z394 104),(R (zp true [28,41] [16] 1 0 (by decide)) u93 93),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1283,(R (zp true [14,21,28] [] 0 0 (by decide)) u93 93),Z1283,Z1283⟩,⟨(R (R (R u45 Z2312 45) u46 46) u47 47),(zp false [6,33] [46] 0 1 (by decide)),(R (R (R u45 Z2312 45) u46 46) u47 47),(R (R (R u45 Z2312 45) u46 46) u47 47)⟩,⟨Z3521,(R (zp false [5,23,29] [] 0 0 (by decide)) u88 88),Z3521,Z3521⟩⟩,⟨⟨(R Z616 u92 92),(zp true [7,19,37] [] 0 0 (by decide)),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R Z1434 u32 32),(R (R (zp true [19,31,59] [] 0 0 (by decide)) u32 32) u60 60),(R Z1434 u32 32),(R Z1434 u32 32)⟩,⟨Z2574,(zp false [18,24] [40] 1 0 (by decide)),Z2574,Z2574⟩,⟨Z3762,(R (zp false [9,23,29] [] 0 0 (by decide)) u88 88),Z3762,Z3762⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(R (zp true [13,21] [16] 1 0 (by decide)) u78 78),(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),bk65.1.2.2.2.1.1⟩,⟨(R Z988 u87 87),(zp true [11,25,38] [] 0 0 (by decide)),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1853,(R (zp true [26,35,59] [] 0 0 (by decide)) u60 60),Z1853,Z1853⟩,⟨bk113.2.2.2.2.1.2,(zp false [30,51] [46] 0 1 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨Z270,(R (zp true [21,28] [16] 1 0 (by decide)) u93 93),(R (zp false [24,27,30] [] 0 0 (by decide)) u92 92),Z270⟩,⟨Z1126,(R (R (zp true [13,21,62] [] 0 0 (by decide)) u63 63) u78 78),Z1126,Z1126⟩,⟨Z2197,(zp false [3,29] [46] 0 1 (by decide)),Z2197,Z2197⟩,⟨Z3325,(R (zp false [3,23,54] [] 0 0 (by decide)) u88 88),Z3325,Z3325⟩⟩,⟨⟨Z480,(R (R (zp true [31,62] [16] 0 0 (by decide)) u32 32) u63 63),Z480,Z480⟩,⟨Z1315,(R (zp true [14,28,37] [] 0 0 (by decide)) u93 93),Z1315,Z1315⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [9,24] [40] 1 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3583,(R (zp false [6,15,18] [] 0 0 (by decide)) u16 16),Z3583,Z3583⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),(R (zp true [7,26,62] [] 0 0 (by decide)) u63 63),(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u62 Z1526 62),(zp true [21,25,41] [] 0 0 (by decide)),(R u62 Z1526 62),(R u62 Z1526 62)⟩,⟨(R (R Z2649 u56 56) u60 60),(zp false [18,57] [46] 0 1 (by decide)),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,⟨Z3816,(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),Z3816,Z3816⟩⟩⟩,⟨⟨⟨Z158,(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),(R (zp false [18,23,54] [] 0 0 (by decide)) u88 88),Z158⟩,⟨Z1004,(R (zp true [11,31,35] [] 0 0 (by decide)) u32 32),Z1004,Z1004⟩,⟨bk45.1.2.1.1.1,(R (zp true [28,35,41] [] 0 0 (by decide)) u93 93),bk45.1.2.1.1.1,bk45.1.2.1.1.1⟩,⟨Z2996,(zp false [53,54] [46] 0 1 (by decide)),Z2996,Z2996⟩⟩,⟨⟨(R u23 Z308 23),(R (zp true [25,28] [32] 0 1 (by decide)) u93 93),(zp false [29,30,57] [] 0 0 (by decide)),(R u23 Z308 23)⟩,⟨(R u23 Z1150 23),(R (R (zp true [13,28,41] [] 0 0 (by decide)) u78 78) u93 93),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨(R (R u43 Z2225 43) u47 47),(zp false [5,18] [46] 0 1 (by decide)),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨Z3399,(zp false [5,6,54] [] 0 0 (by decide)),Z3399,Z3399⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [41,62] [16] 1 0 (by decide)) u63 63),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1342,(R (zp true [14,41,59] [] 0 0 (by decide)) u60 60),Z1342,Z1342⟩,⟨bk113.1.1.1.1.2.2,(R (R (zp false [15,23] [46] 0 1 (by decide)) u16 16) u88 88),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3641,(R (zp false [6,23,29] [] 0 0 (by decide)) u88 88),Z3641,Z3641⟩⟩,⟨⟨Z774,(R (zp true [7,41,62] [] 0 0 (by decide)) u63 63),Z774,Z774⟩,⟨(R u23 Z1589 23),(R (R (zp true [21,31,59] [] 0 0 (by decide)) u32 32) u60 60),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u120 Z2671 120),(zp false [20,57] [40] 1 0 (by decide)),(R u120 Z2671 120),(R u120 Z2671 120)⟩,⟨Z3881,(R (zp false [15,20,29] [] 0 0 (by decide)) u16 16),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(R (zp true [7,62] [32] 0 1 (by decide)) u63 63),(R (zp false [15,29,54] [] 0 0 (by decide)) u16 16),bk65.1.1.2.1.2.2⟩,⟨Z883,(zp true [11,14,41] [] 0 0 (by decide)),Z883,Z883⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (R (zp true [25,28,59] [] 0 0 (by decide)) u60 60) u93 93),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨(R u62 Z2754 62),(zp false [24,30] [46] 0 1 (by decide)),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z190,(zp true [14,38] [16] 1 0 (by decide)),(zp false [20,24,29] [] 0 0 (by decide)),Z190⟩,⟨Z1078,(R (zp true [13,14,25] [] 0 0 (by decide)) u78 78),Z1078,Z1078⟩,⟨(R (R Z2018 u40 40) u47 47),(R (R (zp true [31,41,62] [] 0 0 (by decide)) u32 32) u63 63),(R (R Z2018 u40 40) u47 47),(R (R Z2018 u40 40) u47 47)⟩,⟨(R Z3102 u92 92),(R (R (zp false [3,15,23] [] 0 0 (by decide)) u16 16) u88 88),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),(zp true [26,41] [16] 1 0 (by decide)),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R u23 Z1202 23),(zp true [14,19,21] [] 0 0 (by decide)),(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨(R u48 bk43.2.1.2.2.2.1 48),(zp false [6,18] [46] 0 1 (by decide)),(R u48 bk43.2.1.2.2.2.1 48),(R u48 bk43.2.1.2.2.2.1 48)⟩,⟨Z3464,(R (zp false [5,20,23] [] 0 0 (by decide)) u88 88),Z3464,Z3464⟩⟩,⟨⟨(R Z588 u16 16),(R (R (zp true [7,13,59] [] 0 0 (by decide)) u60 60) u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1403,(zp true [19,26,41] [] 0 0 (by decide)),Z1403,Z1403⟩,⟨bk49.1.2.2.2.2.1,(zp false [17,33] [40] 1 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,⟨Z3721,(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),Z3721,Z3721⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(R (zp true [11,31] [32] 0 1 (by decide)) u32 32),(R (zp false [17,23,51] [] 0 0 (by decide)) u88 88),bk1.1.2.2.1.1⟩,⟨Z933,(R (zp true [11,21,31] [] 0 0 (by decide)) u32 32),Z933,Z933⟩,⟨Z1780,(R (zp true [25,41,59] [] 0 0 (by decide)) u60 60),Z1780,Z1780⟩,⟨Z2827,(R (zp false [27,57] [40] 1 0 (by decide)) u92 92),Z2827,Z2827⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(R (zp true [19,31] [16] 1 0 (by decide)) u32 32),(R (R (zp false [23,27,29] [] 0 0 (by decide)) u88 88) u92 92),bk65.2.1.2.2.2.2⟩,⟨Z1105,(R (zp true [13,19,41] [] 0 0 (by decide)) u78 78),Z1105,Z1105⟩,⟨Z2102,(zp false [3,17] [40] 1 0 (by decide)),Z2102,Z2102⟩,⟨Z3252,(zp false [3,18,29] [] 0 0 (by decide)),Z3252,Z3252⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (R (zp true [28,62] [16] 1 0 (by decide)) u63 63) u93 93),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R Z1302 u93 93),(zp true [14,25,26] [] 0 0 (by decide)),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨bk109.2.1.1.1.1,(zp false [6,53] [46] 0 1 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3546,(R (zp false [5,23,53] [] 0 0 (by decide)) u88 88),Z3546,Z3546⟩⟩,⟨⟨bk45.1.1.1.2.1,(zp true [7,21,26] [] 0 0 (by decide)),bk45.1.1.1.2.1,bk45.1.1.1.2.1⟩,⟨(R (R Z1439 u32 32) u60 60),(R (zp true [19,35,59] [] 0 0 (by decide)) u60 60),(R (R Z1439 u32 32) u60 60),(R (R Z1439 u32 32) u60 60)⟩,⟨bk49.2.1.1.1.2.1,(zp false [18,29] [40] 1 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,⟨Z3767,(zp false [9,24,30] [] 0 0 (by decide)),Z3767,Z3767⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(R (zp true [13,25] [32] 0 1 (by decide)) u78 78),(zp false [17,29,53] [] 0 0 (by decide)),bk1.2.1.2.1.1⟩,⟨Z992,(R (zp true [11,26,28] [] 0 0 (by decide)) u93 93),Z992,Z992⟩,⟨(R Z1863 u40 40),(R (zp true [26,37,62] [] 0 0 (by decide)) u63 63),(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨(R u62 Z2965 62),(zp false [33,51] [40] 1 0 (by decide)),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z283,(zp true [21,35] [16] 1 0 (by decide)),(zp false [24,29,57] [] 0 0 (by decide)),Z283⟩,⟨Z1130,(R (zp true [13,25,38] [] 0 0 (by decide)) u78 78),Z1130,Z1130⟩,⟨Z2202,(zp false [3,51] [40] 1 0 (by decide)),Z2202,Z2202⟩,⟨Z3339,(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),Z3339,Z3339⟩⟩,⟨⟨Z488,(zp true [35,38] [32] 0 1 (by decide)),Z488,Z488⟩,⟨Z1319,(R (zp true [14,31,38] [] 0 0 (by decide)) u32 32),Z1319,Z1319⟩,⟨bk49.1.1.1.1.2.2,(zp false [9,30] [40] 1 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3589,(R (R (zp false [6,15,27] [] 0 0 (by decide)) u16 16) u92 92),Z3589,Z3589⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R (R (zp true [7,28,62] [] 0 0 (by decide)) u63 63) u93 93),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R u62 Z1537 62),(R (zp true [21,26,31] [] 0 0 (by decide)) u32 32),(R u62 Z1537 62),(R u62 Z1537 62)⟩,⟨(R (R Z2653 u56 56) u60 60),(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩,⟨Z3843,(R (zp false [15,17,29] [] 0 0 (by decide)) u16 16),Z3843,Z3843⟩⟩⟩,⟨⟨⟨Z162,(R (R (zp true [13,62] [32] 0 1 (by decide)) u63 63) u78 78),(R (zp false [18,27,29] [] 0 0 (by decide)) u92 92),Z162⟩,⟨Z1008,(R (R (zp true [11,31,59] [] 0 0 (by decide)) u32 32) u60 60),Z1008,Z1008⟩,⟨Z1939,(R (R (zp true [28,37,59] [] 0 0 (by decide)) u60 60) u93 93),Z1939,Z1939⟩,⟨bk43.2.2.1.2.2.2,(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),bk43.2.2.1.2.2.2,bk43.2.2.1.2.2.2⟩⟩,⟨⟨Z318,(zp true [25,35] [32] 0 1 (by decide)),(zp false [29,51,53] [] 0 0 (by decide)),Z318⟩,⟨(R u23 Z1154 23),(R (R (zp true [13,31,37] [] 0 0 (by decide)) u32 32) u78 78),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨bk107.2.1.1.1.1,(zp false [5,24] [46] 0 1 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z3417,(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),Z3417,Z3417⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [7,11,19] [] 0 0 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1352,(zp true [19,21,26] [] 0 0 (by decide)),Z1352,Z1352⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [15,30] [46] 0 1 (by decide)) u16 16),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3656,(R (zp false [6,27,30] [] 0 0 (by decide)) u92 92),Z3656,Z3656⟩⟩,⟨⟨Z809,(R (zp true [11,13,21] [] 0 0 (by decide)) u78 78),Z809,Z809⟩,⟨Z1617,(R (zp true [21,35,62] [] 0 0 (by decide)) u63 63),Z1617,Z1617⟩,⟨Z2678,(R (R (zp false [23,27] [40] 1 0 (by decide)) u88 88) u92 92),Z2678,Z2678⟩,⟨Z3984,(R (zp false [15,20,54] [] 0 0 (by decide)) u16 16),Z3984,Z3984⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zp true [11,14] [32] 0 1 (by decide)),(zp false [17,18,29] [] 0 0 (by decide)),bk65.1.1.2.2.1.1⟩,⟨Z907,(zp true [11,19,25] [] 0 0 (by decide)),Z907,Z907⟩,⟨Z1745,(R (R (zp true [25,31,59] [] 0 0 (by decide)) u32 32) u60 60),Z1745,Z1745⟩,⟨Z2770,(zp false [24,54] [40] 1 0 (by decide)),Z2770,Z2770⟩⟩,⟨⟨Z194,(R (zp true [14,59] [16] 1 0 (by decide)) u60 60),(R (zp false [20,27,30] [] 0 0 (by decide)) u92 92),Z194⟩,⟨(R Z1093 u93 93),(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R u104 Z2032 104),(R (R (zp true [35,59,62] [] 0 0 (by decide)) u60 60) u63 63),(R u104 Z2032 104),(R u104 Z2032 104)⟩,⟨(R u62 bk45.2.2.2.1.1 62),(R (zp false [3,15,33] [] 0 0 (by decide)) u16 16),(R u62 bk45.2.2.2.1.1 62),(R u62 bk45.2.2.2.1.1 62)⟩⟩,⟨⟨Z380,(R (zp true [26,62] [32] 0 1 (by decide)) u63 63),Z380,Z380⟩,⟨Z1254,(R (zp true [14,19,31] [] 0 0 (by decide)) u32 32),Z1254,Z1254⟩,⟨bk107.2.1.2.2.1.1,(zp false [6,24] [40] 1 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨Z3489,(zp false [5,20,30] [] 0 0 (by decide)),Z3489,Z3489⟩⟩,⟨⟨Z592,(R (zp true [7,14,28] [] 0 0 (by decide)) u93 93),Z592,Z592⟩,⟨(R Z1409 u92 92),(R (zp true [19,28,38] [] 0 0 (by decide)) u93 93),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk113.1.2.1.2.2.2,(zp false [17,53] [46] 0 1 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨Z3735,(zp false [9,18,24] [] 0 0 (by decide)),Z3735,Z3735⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zp true [11,41] [32] 0 1 (by decide)),(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),bk65.1.2.1.2.1.2⟩,⟨Z960,(zp true [11,21,41] [] 0 0 (by decide)),Z960,Z960⟩,⟨bk43.1.1.2.1.2.2,(R (zp true [26,28,41] [] 0 0 (by decide)) u93 93),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨(R u120 (R u104 Z2869 104) 120),(zp false [29,33] [40] 1 0 (by decide)),(R u120 (R u104 Z2869 104) 120),(R u120 (R u104 Z2869 104) 120)⟩⟩,⟨⟨Z249,(zp true [19,41] [16] 1 0 (by decide)),(R (R (zp false [23,27,57] [] 0 0 (by decide)) u88 88) u92 92),Z249⟩,⟨Z1109,(R (zp true [13,21,26] [] 0 0 (by decide)) u78 78),Z1109,Z1109⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [3,20] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨(R Z3261 u128 128),(zp false [3,20,29] [] 0 0 (by decide)),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z459,(R (zp true [31,37] [16] 1 0 (by decide)) u32 32),Z459,Z459⟩,⟨Z1307,(R (zp true [14,25,59] [] 0 0 (by decide)) u60 60),Z1307,Z1307⟩,⟨bk109.1.2.1.2.2.2,(zp false [6,57] [46] 0 1 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3557,(R (zp false [5,27,53] [] 0 0 (by decide)) u92 92),Z3557,Z3557⟩⟩,⟨⟨bk45.1.1.2.1.2.2,(R (zp true [7,25,28] [] 0 0 (by decide)) u93 93),bk45.1.1.2.1.2.2,bk45.1.1.2.1.2.2⟩,⟨Z1487,(R (zp true [19,37,62] [] 0 0 (by decide)) u63 63),Z1487,Z1487⟩,⟨bk113.2.1.2.2.1,(zp false [18,33] [40] 1 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,⟨Z3794,(zp false [9,29,33] [] 0 0 (by decide)),Z3794,Z3794⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(R (R (zp true [13,28] [32] 0 1 (by decide)) u78 78) u93 93),(zp false [18,20,24] [] 0 0 (by decide)),bk65.2.1.1.2.2.2⟩,⟨Z996,(R (zp true [11,26,62] [] 0 0 (by decide)) u63 63),Z996,Z996⟩,⟨(R u104 Z1875 104),(R (zp true [26,41,59] [] 0 0 (by decide)) u60 60),(R u104 Z1875 104),(R u104 Z1875 104)⟩,⟨Z2982,(zp false [33,54] [40] 1 0 (by decide)),Z2982,Z2982⟩⟩,⟨⟨(R Z294 u78 78),(R (zp true [21,59] [16] 1 0 (by decide)) u60 60),(R (zp false [27,29,33] [] 0 0 (by decide)) u92 92),(R Z294 u78 78)⟩,⟨Z1140,(R (R (zp true [13,26,28] [] 0 0 (by decide)) u78 78) u93 93),Z1140,Z1140⟩,⟨Z2206,(zp false [3,54] [40] 1 0 (by decide)),Z2206,Z2206⟩,⟨Z3357,(zp false [3,29,53] [] 0 0 (by decide)),Z3357,Z3357⟩⟩,⟨⟨Z500,(zp true [37,41] [16] 1 0 (by decide)),Z500,Z500⟩,⟨Z1323,(zp true [14,35,41] [] 0 0 (by decide)),Z1323,Z1323⟩,⟨bk49.1.1.2.1.2.2,(zp false [9,53] [46] 0 1 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3596,(zp false [6,17,29] [] 0 0 (by decide)),Z3596,Z3596⟩⟩,⟨⟨Z753,(R (R (zp true [7,31,59] [] 0 0 (by decide)) u32 32) u60 60),Z753,Z753⟩,⟨Z1556,(R (R (zp true [21,28,31] [] 0 0 (by decide)) u32 32) u93 93),Z1556,Z1556⟩,⟨Z2662,(zp false [20,30] [46] 0 1 (by decide)),Z2662,Z2662⟩,⟨Z3854,(R (R (zp false [15,18,23] [] 0 0 (by decide)) u16 16) u88 88),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z167,(zp true [14,21] [32] 0 1 (by decide)),(zp false [18,29,33] [] 0 0 (by decide)),Z167⟩,⟨Z1025,(R (zp true [11,35,62] [] 0 0 (by decide)) u63 63),Z1025,Z1025⟩,⟨(R (R Z1964 u40 40) u46 46),(R (R (zp true [28,38,62] [] 0 0 (by decide)) u63 63) u93 93),(R (R Z1964 u40 40) u46 46),(R (R Z1964 u40 40) u46 46)⟩,⟨bk107.2.2.2.1.2.2,(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨Z331,(R (zp true [25,59] [32] 0 1 (by decide)) u60 60),Z331,Z331⟩,⟨(R u23 Z1158 23),(R (R (R (zp true [13,31,62] [] 0 0 (by decide)) u32 32) u63 63) u78 78),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨bk107.1.2.2.1.1,(zp false [5,30] [40] 1 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z3433,(R (zp false [5,15,51] [] 0 0 (by decide)) u16 16),Z3433,Z3433⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [7,11,41] [] 0 0 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R Z1356 u92 92),(R (zp true [19,21,59] [] 0 0 (by decide)) u60 60),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨bk113.1.2.1.1.2.1,(R (zp false [15,54] [46] 0 1 (by decide)) u16 16),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,⟨Z3672,(zp false [6,29,51] [] 0 0 (by decide)),Z3672,Z3672⟩⟩,⟨⟨(R (R Z826 u78 78) u112 112),(R (R (zp true [11,13,31] [] 0 0 (by decide)) u32 32) u78 78),(R (R Z826 u78 78) u112 112),(R (R Z826 u78 78) u112 112)⟩,⟨(R Z1623 u87 87),(R (zp true [21,38,59] [] 0 0 (by decide)) u60 60),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [23,30] [46] 0 1 (by decide)) u88 88),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩,⟨Z4000,(R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u88 88),Z4000,Z4000⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part1) (a:=tab1) (depth:=6) (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) check1) part2 check2)
