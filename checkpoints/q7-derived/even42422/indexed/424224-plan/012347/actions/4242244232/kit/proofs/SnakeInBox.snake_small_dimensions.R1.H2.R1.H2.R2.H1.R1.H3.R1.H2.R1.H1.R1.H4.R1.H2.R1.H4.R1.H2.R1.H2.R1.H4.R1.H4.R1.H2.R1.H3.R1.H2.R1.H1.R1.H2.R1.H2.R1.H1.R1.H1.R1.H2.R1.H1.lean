import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s35167 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 219445) (lf 3589) (lf 3589)) (node (lf 10069198377856014) (lf 27688737816) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 25819441324) (lf 25276497446) (lf 25819441324) (lf 25819441324)) (node (lf 6381115388755739682) (lf 22053679140) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 4758337232222555140) (lf 202089) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 6587436553) (lf 8739901728136222) (lf 6587436553) (lf 6587436553)) (node (lf 8036632260609156) (lf 10188748761096) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 33481411273) (lf 16789594464292) (lf 33481411273) (lf 33481411273))) (node (node (lf 10611335695) (lf 13422887981086) (lf 10611335695) (lf 10611335695)) (node (lf 16540203) (lf 47739958) (lf 16540203) (lf 16540203)) (node (lf 16245364197516) (lf 16239308101644) (lf 16245364197516) (lf 16245364197516)) (node (lf 32943483573) (lf 25277538346) (lf 32943483573) (lf 32943483573))) (node (node (lf 28635900549) (lf 21244165136) (lf 28635900549) (lf 28635900549)) (node (lf 32932981427) (lf 29972568076) (lf 32932981427) (lf 32932981427)) (node (lf 108183) (lf 16374323245070) (lf 108183) (lf 108183)) (lf 62017))) (node (node (node (lf 99979) (lf 209815) (lf 99979) (lf 99979)) (node (lf 21650550928) (lf 45111324) (lf 21650550928) (lf 21650550928)) (node (lf 16545335) (lf 15971283161130) (lf 16545335) (lf 16545335)) (node (lf 30724709) (lf 16240655521834) (lf 30724709) (lf 30724709))) (node (node (lf 7047339141565572) (lf 217465) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 22726658697) (lf 6767928951204904) (lf 22726658697) (lf 22726658697)) (node (lf 14114132549) (lf 12941309003784) (lf 14114132549) (lf 14114132549)) (node (lf 65918635) (lf 16380511444004) (lf 65918635) (lf 65918635))) (node (node (lf 14177456166022) (lf 44123688) (lf 14177456166022) (lf 14177456166022)) (node (lf 29130255) (lf 52465722) (lf 29130255) (lf 29130255)) (node (lf 16385086164110) (lf 13075507339276) (lf 16385086164110) (lf 16385086164110)) (node (lf 64874167) (lf 31703724080) (lf 64874167) (lf 64874167))) (node (node (lf 48049811) (lf 8739762410133520) (lf 48049811) (lf 48049811)) (node (lf 15986880051) (lf 11701391741966) (lf 15986880051) (lf 15986880051)) (node (lf 65385173) (lf 25274951700) (lf 65385173) (lf 65385173)) (lf 199949))) (node (node (node (lf 39129733) (lf 203083) (lf 39129733) (lf 39129733)) (node (lf 5263725831013024772) (lf 17069842143260) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 17480567057566) (lf 32002333744) (lf 17480567057566) (lf 17480567057566)) (node (lf 64342725) (lf 25543343160) (lf 64342725) (lf 64342725))) (node (node (lf 44899979) (lf 13421542128656) (lf 44899979) (lf 44899979)) (node (lf 16103487915146) (lf 7190004517333036) (lf 16103487915146) (lf 16103487915146)) (node (lf 8177644761352328) (lf 16373517934600) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 62772943) (lf 12943195923494) (lf 62772943) (lf 62772943))) (node (node (lf 19499129481) (lf 83514) (lf 19499129481) (lf 19499129481)) (node (lf 91699) (lf 28506630216) (lf 91699) (lf 91699)) (node (lf 15725791765) (lf 11428945218574) (lf 15725791765) (lf 15725791765)) (node (lf 33484826840) (lf 13080607617074) (lf 33484826840) (lf 33484826840))) (node (node (lf 21649239701) (lf 7469964983286808) (lf 21649239701) (lf 21649239701)) (node (lf 8668436843023510) (lf 29979912212) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 113363) (lf 12942117458964) (lf 113363) (lf 113363)) (lf 212253))) (node (node (node (lf 43848327) (lf 221525) (lf 43848327) (lf 43848327)) (node (lf 14438951) (lf 8738115021727774) (lf 14438951) (lf 14438951)) (node (lf 101059) (lf 29981974596) (lf 101059) (lf 101059)) (node (lf 119401) (lf 12941584780324) (lf 119401) (lf 119401))) (node (node (lf 23257750155) (lf 26213891100) (lf 23257750155) (lf 23257750155)) (node (lf 25412589221) (lf 24474840116) (lf 25412589221) (lf 25412589221)) (node (lf 14649955909) (lf 16785836384264) (lf 14649955909) (lf 14649955909)) (node (lf 64874163) (lf 22831718442) (lf 64874163) (lf 64874163))) (node (node (lf 11415071251) (lf 65095288) (lf 11415071251) (lf 11415071251)) (node (lf 92725) (lf 15343537888264) (lf 92725) (lf 92725)) (node (lf 45591) (lf 6696457205206030) (lf 45591) (lf 45591)) (node (lf 130687) (lf 32798468152) (lf 130687) (lf 130687))) (node (node (lf 15481371) (lf 6767789364766744) (lf 15481371) (lf 15481371)) (node (lf 8739115545) (lf 14522669618212) (lf 8739115545) (lf 8739115545)) (node (lf 24422941) (lf 13081972341780) (lf 24422941) (lf 24422941)) (lf 208165)))) (node (node (node (node (lf 4650039322884967428) (lf 214327) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 25677872783) (lf 34131213336) (lf 25677872783) (lf 25677872783)) (node (lf 25819441324) (lf 28364529706) (lf 25819441324) (lf 25819441324)) (node (lf 117443) (lf 11704633152550) (lf 117443) (lf 117443))) (node (node (lf 20573393543) (lf 200045) (lf 20573393543) (lf 20573393543)) (node (lf 14103629321) (lf 34132786206) (lf 14103629321) (lf 14103629321)) (node (lf 27038279) (lf 8313700577454088) (lf 27038279) (lf 27038279)) (node (lf 65393321) (lf 8315765919867940) (lf 65393321) (lf 65393321))) (node (node (lf 20725263) (lf 13216058474526) (lf 20725263) (lf 20725263)) (node (lf 12865039) (lf 7472305472045110) (lf 12865039) (lf 12865039)) (node (lf 106063) (lf 12941310052364) (lf 106063) (lf 106063)) (node (lf 8742593090398388) (lf 16792829880362) (lf 8742593090398388) (lf 8742593090398388))) (node (node (lf 14592727393412) (lf 22586347536) (lf 14592727393412) (lf 14592727393412)) (node (lf 32932981413) (lf 15347297047564) (lf 32932981413) (lf 32932981413)) (node (lf 126663) (lf 15968188813326) (lf 126663) (lf 126663)) (lf 203659))) (node (node (node (lf 68101) (lf 219457) (lf 68101) (lf 68101)) (node (lf 25812086928) (lf 17066620905500) (lf 25812086928) (lf 25812086928)) (node (lf 33324603) (lf 16795916888106) (lf 33324603) (lf 33324603)) (node (lf 28625477) (lf 41971760) (lf 28625477) (lf 28625477))) (node (node (lf 7048439728771716) (lf 212349) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 22726396040) (lf 17477328729128) (lf 22726396040) (lf 22726396040)) (node (lf 5912387943877872708) (lf 12941577440264) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 28613165) (lf 8601226628356132) (lf 28613165) (lf 28613165))) (node (node (lf 10876100109) (lf 26217575468) (lf 10876100109) (lf 10876100109)) (node (lf 10633247845796878) (lf 17070915889210) (lf 10633247845796878) (lf 10633247845796878)) (node (lf 10892382737) (lf 15961736376332) (lf 10892382737) (lf 10892382737)) (node (lf 8953906156129462) (lf 49324080) (lf 8953906156129462) (lf 8953906156129462))) (node (node (lf 6414433838244998) (lf 33323806736) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 5588619561984091174) (lf 28357189646) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 65385113) (lf 6274108103346196) (lf 65385113) (lf 65385113)) (lf 213265))) (node (node (node (lf 43326085) (lf 210255) (lf 43326085) (lf 43326085)) (node (lf 30781297317) (lf 17070915889180) (lf 30781297317) (lf 30781297317)) (node (lf 98881) (lf 55408696) (lf 98881) (lf 98881)) (node (lf 29151847) (lf 32791128120) (lf 29151847) (lf 29151847))) (node (node (lf 7118946179815563) (lf 13421544225816) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 6588487205) (lf 8738254339730476) (lf 6588487205) (lf 6588487205)) (node (lf 20748875) (lf 18274611208) (lf 20748875) (lf 20748875)) (node (lf 17486886587598) (lf 15965226037286) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 11014615144584) (lf 50415168) (lf 11014615144584) (lf 11014615144584)) (node (lf 5514450355327091730) (lf 28507678796) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 32941388501) (lf 21512089614) (lf 32941388501) (lf 32941388501)) (node (lf 128635) (lf 15968198250546) (lf 128635) (lf 128635))) (node (node (lf 29167530645) (lf 6415121007530008) (lf 29167530645) (lf 29167530645)) (node (lf 16255315509) (lf 28364587050) (lf 16255315509) (lf 16255315509)) (node (lf 114379) (lf 19878928404) (lf 114379) (lf 114379)) (lf 220445))) (node (node (node (lf 52240007) (lf 218455) (lf 52240007) (lf 52240007)) (node (lf 31052354215) (lf 8738252460682270) (lf 31052354215) (lf 31052354215)) (node (lf 11428729413) (lf 5216926054750216) (lf 11428729413) (lf 11428729413)) (node (lf 12673603213496360) (lf 6274522567693348) (lf 12673603213496360) (lf 12673603213496360))) (node (node (lf 27552717445) (lf 24176781340) (lf 27552717445) (lf 27552717445)) (node (lf 31859235499) (lf 7472305203609652) (lf 31859235499) (lf 31859235499)) (node (lf 14649952781) (lf 9776977157132) (lf 14649952781) (lf 14649952781)) (node (lf 31779413) (lf 16240641859626) (lf 31779413) (lf 31779413))) (node (node (lf 11415071237) (lf 66684542) (lf 11415071237) (lf 11415071237)) (node (lf 7126927893) (lf 15347295998984) (lf 7126927893) (lf 7126927893)) (node (lf 61023) (lf 12942115886094) (lf 61023) (lf 61023)) (node (lf 34291445487) (lf 16248963387448) (lf 34291445487) (lf 34291445487))) (node (node (lf 41760395) (lf 8738114216421400) (lf 41760395) (lf 41760395)) (node (lf 5622748059043647512) (lf 29979920420) (lf 5622748059043647512) (lf 5622748059043647512)) (node (lf 58043085) (lf 16380507249684) (lf 58043085) (lf 58043085)) (lf 210223)))) (node (node (node (node (lf 83589) (lf 205113) (lf 83589) (lf 83589)) (node (lf 7824008820896918) (lf 41434140) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 8740697631) (lf 28364533802) (lf 8740697631) (lf 8740697631)) (node (lf 118467) (lf 16377557605414) (lf 118467) (lf 118467))) (node (node (lf 20573393541) (lf 218023) (lf 20573393541) (lf 20573393541)) (node (lf 7661177353) (lf 6767791512250408) (lf 7661177353) (lf 7661177353)) (node (lf 52792967) (lf 21510516744) (lf 52792967) (lf 52792967)) (node (lf 120427) (lf 15964957601828) (lf 120427) (lf 120427))) (node (node (lf 27821153927) (lf 14594742986782) (lf 27821153927) (lf 27821153927)) (node (lf 29123087) (lf 27428165686) (lf 29123087) (lf 29123087)) (node (lf 6020121941324106766) (lf 12941578488844) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 33354359) (lf 23905461296) (lf 33354359) (lf 33354359))) (node (node (lf 14430743) (lf 24465402896) (lf 14430743) (lf 14430743)) (node (lf 16792832795812) (lf 15349981412364) (lf 16792832795812) (lf 16792832795812)) (node (lf 111193) (lf 8175850111400974) (lf 111193) (lf 111193)) (lf 208131))) (node (node (node (lf 18092549) (lf 200005) (lf 18092549) (lf 18092549)) (node (lf 26147) (lf 17479207775260) (lf 26147) (lf 26147)) (node (lf 17062194719) (lf 55408688) (lf 17062194719) (lf 17062194719)) (node (lf 26511909) (lf 31180509232) (lf 26511909) (lf 26511909))) (node (node (lf 11278859) (lf 221565) (lf 11278859) (lf 11278859)) (node (lf 31182900360) (lf 27424495656) (lf 31182900360) (lf 31182900360)) (node (lf 31325523653) (lf 12942114313224) (lf 31325523653) (lf 31325523653)) (node (lf 31871310509) (lf 12254360133670) (lf 31871310509) (lf 31871310509))) (node (node (lf 6581131785) (lf 14592731031604) (lf 6581131785) (lf 6581131785)) (node (lf 17064489) (lf 27430787136) (lf 17064489) (lf 17064489)) (node (lf 23100635779088) (lf 25269673996) (lf 23100635779088) (lf 23100635779088)) (node (lf 31779385) (lf 32798468144) (lf 31779385) (lf 31779385))) (node (node (lf 7656974857) (lf 12527360030744) (lf 7656974857) (lf 7656974857)) (node (lf 25683650215) (lf 28369296398) (lf 25683650215) (lf 25683650215)) (node (lf 48667) (lf 8314801699702804) (lf 48667) (lf 48667)) (lf 208149))) (node (node (node (lf 51726981) (lf 221519) (lf 51726981) (lf 51726981)) (node (lf 30783396517) (lf 22590017566) (lf 30783396517) (lf 30783396517)) (node (lf 21998972989488) (lf 29980457022) (lf 21998972989488) (lf 21998972989488)) (node (lf 64869095) (lf 31187877992) (lf 64869095) (lf 64869095))) (node (node (lf 6047408653) (lf 12528862129176) (lf 6047408653) (lf 6047408653)) (node (lf 14641550885) (lf 26888671276) (lf 14641550885) (lf 14641550885)) (node (lf 61709003) (lf 25268625416) (lf 61709003) (lf 61709003)) (node (lf 62511336) (lf 13494293923878) (lf 62511336) (lf 62511336))) (node (node (lf 21512920200) (lf 52512328) (lf 21512920200) (lf 21512920200)) (node (lf 32662973107) (lf 33340059726) (lf 32662973107) (lf 32662973107)) (node (lf 32941386389) (lf 16376747580430) (lf 32941386389) (lf 32941386389)) (node (lf 32302651) (lf 8386961177345074) (lf 32302651) (lf 32302651))) (node (node (lf 7610840062175368) (lf 7189177199251480) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 16255315497) (lf 58540080) (lf 16255315497) (lf 16255315497)) (node (lf 128723) (lf 16237689069588) (lf 128723) (lf 128723)) (lf 217375))) (node (node (node (lf 70153) (lf 218459) (lf 70153) (lf 70153)) (node (lf 8104935117636742) (lf 41448478) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 5840189336935760900) (lf 9639001331720) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 65393383) (lf 8315216164049956) (lf 65393383) (lf 65393383))) (node (node (lf 7189451020506244) (lf 28505319452) (lf 7189451020506244) (lf 7189451020506244)) (node (lf 31855037069) (lf 7473129837336628) (lf 31855037069) (lf 31855037069)) (node (lf 31863445189) (lf 11703822603276) (lf 31863445189) (lf 31863445189)) (node (lf 30714421) (lf 6697285597029418) (lf 30714421) (lf 30714421))) (node (node (lf 4974933052512019460) (lf 11564209944592) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 15718443557) (lf 13074975980552) (lf 15718443557) (lf 15718443557)) (node (lf 6165082517612825622) (lf 19073622030) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 17557085609182) (lf 15969274613828) (lf 17557085609182) (lf 17557085609182))) (node (node (lf 19528687039508) (lf 8738251655375896) (lf 19528687039508) (lf 19528687039508)) (node (lf 5624718865319612440) (lf 16385209064484) (lf 5624718865319612440) (lf 5624718865319612440)) (node (lf 48671) (lf 8598063384919060) (lf 48671) (lf 48671)) (lf 201009)))) (node (node (node (node (lf 83591) (lf 215355) (lf 83591) (lf 83591)) (node (lf 21650813585) (lf 14178781253660) (lf 21650813585) (lf 21650813585)) (node (lf 17062723127) (lf 14525355555882) (lf 17062723127) (lf 17062723127)) (node (lf 124579) (lf 25277579306) (lf 124579) (lf 124579))) (node (node (lf 27017945737) (lf 209269) (lf 27017945737) (lf 27017945737)) (node (lf 14107828777) (lf 7471478959269928) (lf 14107828777) (lf 14107828777)) (node (lf 102985) (lf 16789062871048) (lf 102985) (lf 102985)) (node (lf 62248619) (lf 13494293399588) (lf 62248619) (lf 62248619))) (node (node (lf 7258857692533894) (lf 12392097146920) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 16537103) (lf 33333768246) (lf 16537103) (lf 16537103)) (node (lf 32132402831) (lf 8315212942824460) (lf 32132402831) (lf 32132402831)) (node (lf 66974455) (lf 16791473513520) (lf 66974455) (lf 66974455))) (node (node (lf 41759383) (lf 25807585296) (lf 41759383) (lf 41759383)) (node (lf 93751) (lf 16385202773004) (lf 93751) (lf 93751)) (node (lf 31765065) (lf 8600948797657102) (lf 31765065) (lf 31765065)) (lf 198921))) (node (node (node (lf 9710085) (lf 209221) (lf 9710085) (lf 9710085)) (node (lf 91811) (lf 14594320924700) (lf 91811) (lf 91811)) (node (lf 34276212383) (lf 29981968432) (lf 34276212383) (lf 34276212383)) (node (lf 61196965) (lf 23932727346) (lf 61196965) (lf 61196965))) (node (node (lf 40704651) (lf 215423) (lf 40704651) (lf 40704651)) (node (lf 15488523) (lf 28498241576) (lf 15488523) (lf 15488523)) (node (lf 31329718921) (lf 13074970468360) (lf 31329718921) (lf 31329718921)) (node (lf 16317982808236) (lf 15965226033190) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 9575649051678728) (lf 26220196918) (lf 9575649051678728) (lf 9575649051678728)) (node (lf 6588486161) (lf 33336389696) (lf 6588486161) (lf 6588486161)) (node (lf 108227) (lf 8600948529221644) (lf 108227) (lf 108227)) (node (lf 33485089513) (lf 26327681072) (lf 33485089513) (lf 33485089513))) (node (node (lf 9857679021583380) (lf 6344065068055576) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 16930540709030) (lf 15972886433806) (lf 16930540709030) (lf 16930540709030)) (node (lf 38427) (lf 11427312061460) (lf 38427) (lf 38427)) (lf 217369))) (node (node (node (lf 10231303) (lf 212309) (lf 10231303) (lf 10231303)) (node (lf 8033879178167428) (lf 6415946446563358) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 25953925280) (lf 32804534388) (lf 25953925280) (lf 25953925280)) (node (lf 62770855) (lf 16380778830910) (lf 62770855) (lf 62770855))) (node (node (lf 4829408839209325572) (lf 39880216) (lf 4829408839209325572) (lf 4829408839209325572)) (node (lf 14642600461) (lf 28499290156) (lf 14642600461) (lf 14642600461)) (node (lf 8247326714725514) (lf 13487292057608) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 30729779) (lf 16380511968294) (lf 30729779) (lf 30729779))) (node (node (lf 40708755) (lf 54101582) (lf 40708755) (lf 40708755)) (node (lf 16654588274338) (lf 34156379256) (lf 16654588274338) (lf 16654588274338)) (node (lf 8600134121530516) (lf 5992769758186510) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 63093) (lf 49324088) (lf 63093) (lf 63093))) (node (node (lf 14864921995400) (lf 6345027140737048) (lf 14864921995400) (lf 14864921995400)) (node (lf 16257413685) (lf 49365087) (lf 16257413685) (lf 16257413685)) (node (lf 128667) (lf 8597238751192084) (lf 128667) (lf 128667)) (lf 199973))) (node (node (node (lf 9808650761) (lf 202083) (lf 9808650761) (lf 9808650761)) (node (lf 7661178405) (lf 8950045889560606) (lf 7661178405) (lf 7661178405)) (node (lf 30791797381) (lf 12938356202504) (lf 30791797381) (lf 30791797381)) (node (lf 33481412265) (lf 25275949092) (lf 33481412265) (lf 33481412265))) (node (node (lf 73231) (lf 99868) (lf 73231) (lf 73231)) (node (lf 16241060825228) (lf 28501387316) (lf 16241060825228) (lf 16241060825228)) (node (lf 31863442061) (lf 25274947596) (lf 31863442061) (lf 31863442061)) (node (lf 32947153589) (lf 15965762908202) (lf 32947153589) (lf 32947153589))) (node (node (lf 28635900563) (lf 14038120544272) (lf 28635900563) (lf 28635900563)) (node (lf 10844765592773652) (lf 16385201724424) (lf 10844765592773652) (lf 10844765592773652)) (node (lf 126681) (lf 6697281838933006) (lf 126681) (lf 126681)) (node (lf 8989227831901374) (lf 16799277049964) (lf 8989227831901374) (lf 8989227831901374))) (node (node (lf 81439) (lf 25809682456) (lf 81439) (lf 81439)) (node (lf 11056284949046298) (lf 22301929510) (lf 11056284949046298) (lf 11056284949046298)) (node (lf 52837) (lf 8600949602963476) (lf 52837) (lf 52837)) (lf 199987))))) (node (node (node (node (node (lf 5639) (lf 220469) (lf 5639) (lf 5639)) (node (lf 5155429569463331854) (lf 28494047256) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 50428596) (lf 29979921446) (lf 50428596) (lf 50428596)) (node (lf 118501) (lf 25276006436) (lf 118501) (lf 118501))) (node (node (lf 4758337233296296964) (lf 204137) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 14105727527) (lf 28495620126) (lf 14105727527) (lf 14105727527)) (node (lf 8036632797480068) (lf 10188750858248) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 33481411241) (lf 12254093272100) (lf 33481411241) (lf 33481411241))) (node (node (lf 20718095) (lf 12391424747550) (lf 20718095) (lf 20718095)) (node (lf 12867087) (lf 17066889344054) (lf 12867087) (lf 12867087)) (node (lf 16247378252940) (lf 16789063919628) (lf 16247378252940) (lf 16247378252940)) (node (lf 17075377129684) (lf 15968196153386) (lf 17075377129684) (lf 17075377129684))) (node (node (lf 12389946041476) (lf 8736601314180112) (lf 12389946041476) (lf 12389946041476)) (node (lf 32930883237) (lf 15346491738124) (lf 32930883237) (lf 32930883237)) (node (lf 114375) (lf 13081970768910) (lf 114375) (lf 114375)) (lf 197891))) (node (node (node (lf 83603) (lf 211265) (lf 83603) (lf 83603)) (node (lf 25812090008) (lf 24174422044) (lf 25812090008) (lf 25812090008)) (node (lf 8471211551) (lf 16246161070122) (lf 8471211551) (lf 8471211551)) (node (lf 27576901) (lf 16378094476330) (lf 27576901) (lf 27576901))) (node (node (lf 7048438653193348) (lf 199555) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 31317118629) (lf 24471694376) (lf 31317118629) (lf 31317118629)) (node (lf 10890807817) (lf 8174062599686152) (lf 10890807817) (lf 10890807817)) (node (lf 61707947) (lf 16792828307492) (lf 61707947) (lf 61707947))) (node (node (lf 74257) (lf 51204136) (lf 74257) (lf 74257)) (node (lf 10629947431865358) (lf 53516346) (lf 10629947431865358) (lf 10629947431865358)) (node (lf 8389164117101710) (lf 16236615327756) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 66973415) (lf 32779563056) (lf 66973415) (lf 66973415))) (node (node (lf 41758343) (lf 27686640656) (lf 41758343) (lf 41758343)) (node (lf 8470687271) (lf 14522663851022) (lf 8470687271) (lf 8470687271)) (node (lf 56994457) (lf 5851895635134484) (lf 56994457) (lf 56994457)) (lf 203021))) (node (node (node (lf 43324037) (lf 211277) (lf 43324037) (lf 43324037)) (node (lf 5263726380768838660) (lf 54041628) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 34141732510) (lf 32807643184) (lf 34141732510) (lf 34141732510)) (node (lf 64342693) (lf 41984056) (lf 64342693) (lf 64342693))) (node (node (lf 53288587) (lf 42803216) (lf 53288587) (lf 53288587)) (node (lf 16103487915146) (lf 7471479496140844) (lf 16103487915146) (lf 16103487915146)) (node (lf 15971962424456) (lf 16785836367880) (lf 15971962424456) (lf 15971962424456)) (node (lf 66969319) (lf 6697285060158502) (lf 66969319) (lf 66969319))) (node (node (lf 21647138445) (lf 99898) (lf 21647138445) (lf 21647138445)) (node (lf 7933291059) (lf 33338486856) (lf 7933291059) (lf 7933291059)) (node (lf 6128983214411523140) (lf 11703823127566) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 17144231350488) (lf 16379155083314) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 20574972553) (lf 21246262296) (lf 20574972553) (lf 20574972553)) (node (lf 8739122741) (lf 14526155098132) (lf 8739122741) (lf 8739122741)) (node (lf 113355) (lf 6696732888421396) (lf 113355) (lf 113355)) (lf 215325))) (node (node (node (lf 52236935) (lf 210263) (lf 52236935) (lf 52236935)) (node (lf 14437895) (lf 12528166399006) (lf 14437895) (lf 14437895)) (node (lf 102083) (lf 31197024336) (lf 102083) (lf 102083)) (node (lf 16267907625) (lf 6696460157996068) (lf 16267907625) (lf 16267907625))) (node (node (lf 27552717451) (lf 22591328284) (lf 27552717451) (lf 27552717451)) (node (lf 23264578189) (lf 8738255413472308) (lf 23264578189) (lf 23264578189)) (node (lf 14651005509) (lf 11014211902476) (lf 14651005509) (lf 14651005509)) (node (lf 65922739) (lf 25277521962) (lf 65922739) (lf 65922739))) (node (node (lf 11416119827) (lf 65073219) (lf 11416119827) (lf 11416119827)) (node (lf 7664330277) (lf 15346490689544) (lf 7664330277) (lf 7664330277)) (node (lf 42567) (lf 8385307078052878) (lf 42567) (lf 42567)) (node (lf 33353327) (lf 16380765699128) (lf 33353327) (lf 33353327))) (node (node (lf 15482395) (lf 7049264343574552) (lf 15482395) (lf 15482395)) (node (lf 16257413673) (lf 15347303339044) (lf 16257413673) (lf 16257413673)) (node (lf 47693) (lf 13494289205268) (lf 47693) (lf 47693)) (lf 197927)))) (node (node (node (node (lf 69253) (lf 219447) (lf 69253) (lf 69253)) (node (lf 25677346447) (lf 11566088993820) (lf 25677346447) (lf 25677346447)) (node (lf 97855) (lf 29975142442) (lf 97855) (lf 97855)) (node (lf 117411) (lf 22322110502) (lf 117411) (lf 117411))) (node (node (lf 22720877191) (lf 203117) (lf 22720877191) (lf 22720877191)) (node (lf 7663276581) (lf 7470929203451944) (lf 7663276581) (lf 7663276581)) (node (lf 19172871) (lf 8384069322156040) (lf 19172871) (lf 19172871)) (node (lf 61182633) (lf 8597240898675748) (lf 61182633) (lf 61182633))) (node (node (lf 21378702987) (lf 13426109218846) (lf 21378702987) (lf 21378702987)) (node (lf 29123111) (lf 25817546806) (lf 29123111) (lf 29123111)) (node (lf 14919441935) (lf 6696319497816076) (lf 14919441935) (lf 14919441935)) (node (lf 16868812368052) (lf 8316591358901290) (lf 16868812368052) (lf 16868812368052))) (node (node (lf 14592728181380) (lf 23123220496) (lf 14592728181380) (lf 14592728181380)) (node (lf 32932981397) (lf 29967278092) (lf 32932981397) (lf 32932981397)) (node (lf 102039) (lf 16243066722318) (lf 102039) (lf 102039)) (lf 205711))) (node (node (node (lf 3412485) (lf 220481) (lf 3412485) (lf 3412485)) (node (lf 18979) (lf 24442858524) (lf 18979) (lf 18979)) (node (lf 17062196767) (lf 29977240624) (lf 17062196767) (lf 17062196767)) (node (lf 28625445) (lf 49365040) (lf 28625445) (lf 28625445))) (node (node (lf 71179) (lf 213919) (lf 71179) (lf 71179)) (node (lf 31182900388) (lf 25813876776) (lf 31182900388) (lf 31182900388)) (node (lf 5911824443228325896) (lf 11425707740168) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 12814616116631596) (lf 11704603792422) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 6581132809) (lf 45172268) (lf 6581132809) (lf 6581132809)) (node (lf 12868137) (lf 65073210) (lf 12868137) (lf 12868137)) (node (lf 10891858449) (lf 16236615331852) (lf 10891858449) (lf 10891858449)) (node (lf 127609) (lf 31187849264) (lf 127609) (lf 127609))) (node (node (lf 78361) (lf 34129116176) (lf 78361) (lf 78361)) (node (lf 5588619561984091158) (lf 29967802382) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 17071611154584) (lf 11289873106964) (lf 17071611154584) (lf 17071611154584)) (lf 216337))) (node (node (node (lf 51714693) (lf 213327) (lf 51714693) (lf 51714693)) (node (lf 24337795717) (lf 65073180) (lf 24337795717) (lf 24337795717)) (node (lf 8740696625) (lf 58554424) (lf 8740696625) (lf 8740696625)) (node (lf 27577895) (lf 25550733374) (lf 27577895) (lf 27577895))) (node (node (lf 72205) (lf 11566789447704) (lf 72205) (lf 72205)) (node (lf 6588487181) (lf 45118508) (lf 6588487181) (lf 6588487181)) (node (lf 28089931) (lf 15961199505416) (lf 28089931) (lf 28089931)) (node (lf 62773993) (lf 16240104992806) (lf 62773993) (lf 62773993))) (node (node (lf 11014615144584) (lf 50366016) (lf 11014615144584) (lf 11014615144584)) (node (lf 5516420955310679586) (lf 33339535436) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 32940337861) (lf 25274948622) (lf 32940337861) (lf 32940337861)) (node (lf 65147) (lf 16380515114034) (lf 65147) (lf 65147))) (node (node (lf 29165431433) (lf 11565288411160) (lf 29165431433) (lf 29165431433)) (node (lf 8739122729) (lf 29975199786) (lf 8739122729) (lf 8739122729)) (node (lf 128735) (lf 25271754772) (lf 128735) (lf 128735)) (lf 210207))) (node (node (node (lf 43855495) (lf 221527) (lf 43855495) (lf 43855495)) (node (lf 12529537205382) (lf 8949358694788126) (lf 12529537205382) (lf 12529537205382)) (node (lf 13578310213) (lf 11013942417416) (lf 13578310213) (lf 13578310213)) (node (lf 6489412817325690920) (lf 11704337454116) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 27560059533) (lf 24470383644) (lf 27560059533) (lf 27560059533)) (node (lf 31855040141) (lf 25817022516) (lf 31855040141) (lf 31855040141)) (node (lf 5984586550283113540) (lf 11015017211916) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 31779381) (lf 16378081337386) (lf 31779381) (lf 31779381))) (node (node (lf 11422413333) (lf 10464695169040) (lf 11422413333) (lf 11422413333)) (node (lf 15717393957) (lf 29966229512) (lf 15717393957) (lf 15717393957)) (node (lf 48663) (lf 6696732083115022) (lf 48663) (lf 48663)) (node (lf 34291445439) (lf 16798721298488) (lf 34291445439) (lf 34291445439))) (node (node (lf 21247108234) (lf 8949220450527256) (lf 21247108234) (lf 21247108234)) (node (lf 5624718865320142888) (lf 15349987703844) (lf 5624718865320142888) (lf 5624718865320142888)) (node (lf 58042572) (lf 16792824113172) (lf 58042572) (lf 58042572)) (lf 213295)))) (node (node (node (node (lf 99973) (lf 207161) (lf 99973) (lf 99973)) (node (lf 7824008820896910) (lf 17063668104220) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 17062723131) (lf 22841946154) (lf 17062723131) (lf 17062723131)) (node (lf 124651) (lf 22858981418) (lf 124651) (lf 124651))) (node (node (lf 22720877189) (lf 199029) (lf 22720877189) (lf 22720877189)) (node (lf 14107824677) (lf 7049266491058216) (lf 14107824677) (lf 14107824677)) (node (lf 60661447) (lf 25274945544) (lf 60661447) (lf 60661447)) (node (lf 28628523) (lf 16239836557348) (lf 28628523) (lf 28628523))) (node (node (lf 27824824975) (lf 42810398) (lf 27824824975) (lf 27824824975)) (node (lf 16537127) (lf 27696602166) (lf 16537127) (lf 16537127)) (node (lf 6020685853485730830) (lf 11701114131468) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 31780407) (lf 25279620144) (lf 31780407) (lf 31780407))) (node (node (lf 14433815) (lf 8738250581634064) (lf 14433815) (lf 14433815)) (node (lf 16792832795796) (lf 15350786721804) (lf 16792832795796) (lf 16792832795796)) (node (lf 23374409) (lf 8386956345506830) (lf 23374409) (lf 23374409)) (lf 209815))) (node (node (node (lf 5511685) (lf 202053) (lf 5511685) (lf 5511685)) (node (lf 84643) (lf 29724) (lf 84643) (lf 84643)) (node (lf 33324575) (lf 58554416) (lf 33324575) (lf 33324575)) (node (lf 62247653) (lf 31717382192) (lf 62247653) (lf 62247653))) (node (node (lf 19667467) (lf 210303) (lf 19667467) (lf 19667467)) (node (lf 31182899336) (lf 8739765631359016) (lf 31182899336) (lf 31182899336)) (node (lf 31325523593) (lf 11700585649160) (lf 31325523593) (lf 31325523593)) (node (lf 62245581) (lf 22294847526) (lf 62245581) (lf 62245581))) (node (node (lf 10876099081) (lf 47269428) (lf 10876099081) (lf 10876099081)) (node (lf 12866065) (lf 27699223616) (lf 12866065) (lf 12866065)) (node (lf 108115) (lf 15968188289036) (lf 108115) (lf 108115)) (node (lf 16271069753) (lf 16243326221360) (lf 16271069753) (lf 16271069753))) (node (node (lf 11960332821) (lf 20416313368) (lf 11960332821) (lf 11960332821)) (node (lf 25683644055) (lf 29979909134) (lf 25683644055) (lf 25683644055)) (node (lf 42571) (lf 8596276678510612) (lf 42571) (lf 42571)) (lf 211225))) (node (node (node (lf 69127) (lf 201041) (lf 69127) (lf 69127)) (node (lf 30781295237) (lf 8948396622106654) (lf 30781295237) (lf 30781295237)) (node (lf 25954187937) (lf 28371417156) (lf 25954187937) (lf 25954187937)) (node (lf 61198023) (lf 31724748908) (lf 61198023) (lf 61198023))) (node (node (lf 10342375949) (lf 13424765463576) (lf 10342375949) (lf 10342375949)) (node (lf 14641550861) (lf 27425544236) (lf 14641550861) (lf 14641550861)) (node (lf 53843595) (lf 15968187240456) (lf 53843595) (lf 53843595)) (node (lf 122092) (lf 25276489766) (lf 122092) (lf 122092))) (node (node (lf 21512919176) (lf 52528712) (lf 21512919176) (lf 21512919176)) (node (lf 32662447763) (lf 34145369166) (lf 32662447763) (lf 32662447763)) (node (lf 32939281045) (lf 16789064443918) (lf 32939281045) (lf 32939281045)) (node (lf 66975475) (lf 8598067411450930) (lf 66975475) (lf 66975475))) (node (node (lf 14864921996436) (lf 7470652178059288) (lf 14864921996436) (lf 14864921996436)) (node (lf 16255315481) (lf 41985592) (lf 16255315481) (lf 16255315481)) (node (lf 108187) (lf 12251945788436) (lf 108187) (lf 108187)) (lf 218399))) (node (node (node (lf 9802355207) (lf 221531) (lf 9802355207) (lf 9802355207)) (node (lf 15829951136902) (lf 17063668118558) (lf 15829951136902) (lf 15829951136902)) (node (lf 28642218693) (lf 11014210853896) (lf 28642218693) (lf 28642218693)) (node (lf 61198025) (lf 8596691142857764) (lf 61198025) (lf 61198025))) (node (node (lf 14041896524426) (lf 17948) (lf 14041896524426) (lf 14041896524426)) (node (lf 31859235469) (lf 27427641396) (lf 31859235469) (lf 31859235469)) (node (lf 31863445133) (lf 21511561228) (lf 31863445133) (lf 31863445133)) (node (lf 6705586425683814452) (lf 8315766725174314) (lf 6705586425683814452) (lf 6705586425683814452))) (node (node (lf 4974933053048890372) (lf 12388846811152) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 15718443541) (lf 15349980363784) (lf 15718443541) (lf 15718443541)) (node (lf 111315) (lf 25270181902) (lf 111315) (lf 111315)) (node (lf 17557085600958) (lf 16244152522820) (lf 17557085600958) (lf 17557085600958))) (node (node (lf 19528687039500) (lf 8949357889481752) (lf 19528687039500) (lf 19528687039500)) (node (lf 8471209515) (lf 14522670142502) (lf 8471209515) (lf 8471209515)) (node (lf 114383) (lf 8176263233570836) (lf 114383) (lf 114383)) (lf 203057)))) (node (node (node (node (lf 99975) (lf 217403) (lf 99975) (lf 99975)) (node (lf 25946308249) (lf 44060700) (lf 25946308249) (lf 25946308249)) (node (lf 17071647) (lf 15349989276714) (lf 17071647) (lf 17071647)) (node (lf 8530729332999330) (lf 13491876431914) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 27022140041) (lf 203659) (lf 27022140041) (lf 27022140041)) (node (lf 14105727497) (lf 24203257896) (lf 14105727497) (lf 14105727497)) (node (lf 14112034373) (lf 5851894024521736) (lf 14112034373) (lf 14112034373)) (node (lf 65920747) (lf 25275965476) (lf 65920747) (lf 65920747))) (node (node (lf 14175577117830) (lf 12392071981096) (lf 14175577117830) (lf 14175577117830)) (node (lf 29120015) (lf 34139077686) (lf 29120015) (lf 29120015)) (node (lf 16385086166214) (lf 8596687921632268) (lf 16385086166214) (lf 16385086166214)) (node (lf 65400551) (lf 49311792) (lf 65400551) (lf 65400551))) (node (node (lf 40185479) (lf 7191375148781584) (lf 40185479) (lf 40185479)) (node (lf 8470687283) (lf 29972569102) (lf 8470687283) (lf 8470687283)) (node (lf 23368217) (lf 11703824700436) (lf 23368217) (lf 23368217)) (lf 201993))) (node (node (node (lf 18098693) (lf 211273) (lf 18098693) (lf 18098693)) (node (lf 84517) (lf 50364444) (lf 84517) (lf 84517)) (node (lf 34275683999) (lf 58499120) (lf 34275683999) (lf 34275683999)) (node (lf 64346853) (lf 25279676466) (lf 64346853) (lf 64346853))) (node (node (lf 44898955) (lf 217471) (lf 44898955) (lf 44898955)) (node (lf 28079659) (lf 33330098216) (lf 28079659) (lf 28079659)) (node (lf 15971962424516) (lf 18274607112) (lf 15971962424516) (lf 15971962424516)) (node (lf 122479) (lf 16240104988710) (lf 122479) (lf 122479))) (node (node (lf 9575653213215756) (lf 13218609922102) (lf 9575653213215756) (lf 9575653213215756)) (node (lf 8737020433) (lf 34141699136) (lf 8737020433) (lf 8737020433)) (node (lf 124627) (lf 11015017736206) (lf 124627) (lf 124627)) (node (lf 33484559065) (lf 16798721298480) (lf 33484559065) (lf 33484559065))) (node (node (lf 5047131659050690568) (lf 6414433812757528) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 16930540709014) (lf 16385203297294) (lf 16930540709014) (lf 16930540709014)) (node (lf 63003) (lf 12941580586004) (lf 63003) (lf 63003)) (lf 218393))) (node (node (node (lf 4722237929827078151) (lf 214357) (lf 4722237929827078151) (lf 4722237929827078151)) (node (lf 8034428933981316) (lf 12390727444510) (lf 8034428933981316) (lf 8034428933981316)) (node (lf 50691232) (lf 29980401726) (lf 50691232) (lf 50691232)) (node (lf 64868007) (lf 11429457447972) (lf 64868007) (lf 64868007))) (node (node (lf 4830534739116168196) (lf 51195928) (lf 4830534739116168196) (lf 4830534739116168196)) (node (lf 14641547789) (lf 33331146796) (lf 14641547789) (lf 14641547789)) (node (lf 105037) (lf 15961199517704) (lf 105037) (lf 105037)) (node (lf 64875251) (lf 16792828831782) (lf 64875251) (lf 64875251))) (node (node (lf 47000211) (lf 55658068) (lf 47000211) (lf 47000211)) (node (lf 8527149196461202) (lf 28364553770) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 8599858840176788) (lf 11426504657934) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 63085) (lf 31187849272) (lf 63085) (lf 63085))) (node (node (lf 79387) (lf 6415395885439000) (lf 79387) (lf 79387)) (node (lf 7664325145) (lf 58554528) (lf 7664325145) (lf 7664325145)) (node (lf 8811378329097370) (lf 25271758868) (lf 8811378329097370) (lf 8811378329097370)) (lf 202021))) (node (node (node (lf 9808654857) (lf 207203) (lf 9808654857) (lf 9808654857)) (node (lf 5513169417) (lf 26885001246) (lf 5513169417) (lf 5513169417)) (node (lf 8036632798268098) (lf 6694807132445704) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 65393381) (lf 13078728564772) (lf 65393381) (lf 65393381))) (node (node (lf 4464135) (lf 33328787484) (lf 4464135) (lf 4464135)) (node (lf 16243074880652) (lf 8740316997789748) (lf 16243074880652) (lf 16243074880652)) (node (lf 31867640461) (lf 13490529011724) (lf 31867640461) (lf 31867640461)) (node (lf 33484557013) (lf 16240641863722) (lf 33484557013) (lf 33484557013))) (node (node (lf 24333593221) (lf 14175560022032) (lf 24333593221) (lf 24333593221)) (node (lf 10844765592766484) (lf 15343538936844) (lf 10844765592766484) (lf 10844765592766484)) (node (lf 111255) (lf 8386131711779854) (lf 111255) (lf 111255)) (node (lf 65145) (lf 16793889448004) (lf 65145) (lf 65145))) (node (node (lf 10069194215795726) (lf 8738938850148376) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 11056284949042202) (lf 29974097958) (lf 11056284949042202) (lf 11056284949042202)) (node (lf 54887) (lf 11429486808100) (lf 54887) (lf 54887)) (lf 211253))))) (node (node (node (node (node (lf 9735) (lf 210231) (lf 9735) (lf 9735)) (node (lf 25677872795) (lf 8740313239693336) (lf 25677872795) (lf 25677872795)) (node (lf 50428588) (lf 15349988228134) (lf 50428588) (lf 50428588)) (node (lf 120549) (lf 15964972306468) (lf 120549) (lf 120549))) (node (node (lf 4758337233298133510) (lf 207209) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 7661178377) (lf 8740314044999710) (lf 7661178377) (lf 7661178377)) (node (lf 101959) (lf 12939161511944) (lf 101959) (lf 101959)) (node (lf 31332864681) (lf 12943195399204) (lf 31332864681) (lf 31332864681))) (node (node (lf 20717067) (lf 13424498599966) (lf 20717067) (lf 20717067)) (node (lf 29123115) (lf 17479207777334) (lf 29123115) (lf 29123115)) (node (lf 8318657665534092) (lf 5992632050796556) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 17075377129652) (lf 16243074062378) (lf 17075377129652) (lf 17075377129652))) (node (node (lf 14588969297028) (lf 6344751189086224) (lf 14588969297028) (lf 14588969297028)) (node (lf 32930883221) (lf 15346760174604) (lf 32930883221) (lf 32930883221)) (node (lf 126687) (lf 13494287632398) (lf 126687) (lf 126687)) (lf 199555))) (node (node (node (lf 99987) (lf 213313) (lf 99987) (lf 99987)) (node (lf 25812090000) (lf 14180391872540) (lf 25812090000) (lf 25812090000)) (node (lf 17062196791) (lf 16383600024618) (lf 17062196791) (lf 17062196791)) (node (lf 27576869) (lf 16790411339818) (lf 27576869) (lf 27576869))) (node (node (lf 7048439726935172) (lf 201607) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 31317118601) (lf 13216704918568) (lf 31317118601) (lf 31317118601)) (node (lf 14112033289) (lf 11425699351560) (lf 14112033289) (lf 14112033289)) (node (lf 8812479994762410) (lf 8316590553594916) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 2285640201) (lf 12392634017836) (lf 2285640201) (lf 2285640201)) (node (lf 10633247847371790) (lf 54041658) (lf 10633247847371790) (lf 10633247847371790)) (node (lf 10892384841) (lf 16786373238796) (lf 10892384841) (lf 10892384841)) (node (lf 66973367) (lf 25550683184) (lf 66973367) (lf 66973367))) (node (node (lf 48053911) (lf 8739899849088016) (lf 48053911) (lf 48053911)) (node (lf 15988453943) (lf 15347297571854) (lf 15988453943) (lf 15988453943)) (node (lf 65385161) (lf 5992633124538388) (lf 65385161) (lf 65385161)) (lf 206093))) (node (node (node (lf 51712645) (lf 212301) (lf 51712645) (lf 51712645)) (node (lf 24338846373) (lf 17070110579740) (lf 24338846373) (lf 24338846373)) (node (lf 17480567057566) (lf 13080613125170) (lf 17480567057566) (lf 17480567057566)) (node (lf 60132005) (lf 31180509240) (lf 60132005) (lf 60132005))) (node (node (lf 44906123) (lf 51191824) (lf 44906123) (lf 44906123)) (node (lf 31451858058) (lf 24204306476) (lf 31451858058) (lf 31451858058)) (node (lf 15971962423432) (lf 12250341467144) (lf 15971962423432) (lf 15971962423432)) (node (lf 62770895) (lf 25276477478) (lf 62770895) (lf 62770895))) (node (node (lf 21647138441) (lf 14044996081728) (lf 21647138441) (lf 21647138441)) (node (lf 7933290003) (lf 34143796296) (lf 7933290003) (lf 7933290003)) (node (lf 6128138514200037396) (lf 21512085518) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 33484820696) (lf 16791473516594) (lf 33484820696) (lf 33484820696))) (node (node (lf 21649239689) (lf 8736602387921944) (lf 21649239689) (lf 21649239689)) (node (lf 7664855593) (lf 29973626916) (lf 7664855593) (lf 7664855593)) (node (lf 128733) (lf 8315214016566292) (lf 128733) (lf 128733)) (lf 217373))) (node (node (node (lf 39657095) (lf 213335) (lf 39657095) (lf 39657095)) (node (lf 5299825683971458054) (lf 7471615056047134) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 104131) (lf 32002333776) (lf 104131) (lf 104131)) (node (lf 12674634408839240) (lf 8174203796737060) (lf 12674634408839240) (lf 12674634408839240))) (node (node (lf 27560057483) (lf 26216517660) (lf 27560057483) (lf 27560057483)) (node (lf 31855040165) (lf 8949361647578164) (lf 31855040165) (lf 31855040165)) (node (lf 10891856397) (lf 9776970865676) (lf 10891856397) (lf 10891856397)) (node (lf 8813030826419378) (lf 13079533871146) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 7121154581) (lf 65111672) (lf 7121154581) (lf 7121154581)) (node (lf 7664330261) (lf 15346759126024) (lf 7664330261) (lf 7664330261)) (node (lf 61011) (lf 11701382566926) (lf 61011) (lf 61011)) (node (lf 33349183) (lf 16793084132408) (lf 33349183) (lf 33349183))) (node (node (lf 15480339) (lf 7471476811786264) (lf 15480339) (lf 15480339)) (node (lf 16257413657) (lf 29973569572) (lf 16257413657) (lf 16257413657)) (node (lf 24418845) (lf 25271771156) (lf 24418845) (lf 24418845)) (lf 216361)))) (node (node (node (node (lf 71301) (lf 198969) (lf 71301) (lf 71301)) (node (lf 25677344399) (lf 12390725860380) (lf 25677344399) (lf 25677344399)) (node (lf 8740697655) (lf 14523744937002) (lf 8740697655) (lf 8740697655)) (node (lf 120551) (lf 22322114598) (lf 120551) (lf 120551))) (node (node (lf 22722974343) (lf 207213) (lf 22722974343) (lf 22722974343)) (node (lf 6587435529) (lf 23129511976) (lf 6587435529) (lf 6587435529)) (node (lf 54366919) (lf 11703821554696) (lf 54366919) (lf 54366919)) (node (lf 33481396905) (lf 25275953188) (lf 33481396905) (lf 33481396905))) (node (node (lf 27821153931) (lf 13770109259806) (lf 27821153931) (lf 27821153931)) (node (lf 16540175) (lf 8738942876680246) (lf 16540175) (lf 16540175)) (node (lf 14918915655) (lf 8314800625960972) (lf 14918915655) (lf 14918915655)) (node (lf 17075373451444) (lf 8386960103603242) (lf 17075373451444) (lf 17075373451444))) (node (node (lf 77335) (lf 7190000759236624) (lf 77335) (lf 77335)) (node (lf 32930876053) (lf 29979908108) (lf 32930876053) (lf 32930876053)) (node (lf 126615) (lf 16380505676814) (lf 126615) (lf 126615)) (lf 206083))) (node (node (node (lf 5509637) (lf 222127) (lf 5509637) (lf 5509637)) (node (lf 20003) (lf 47737884) (lf 20003) (lf 20003)) (node (lf 16543263) (lf 55341104) (lf 16543263) (lf 16543263)) (node (lf 30722629) (lf 26348652592) (lf 30722629) (lf 30722629))) (node (node (lf 3938827) (lf 215421) (lf 3938827) (lf 3938827)) (node (lf 15965644998792) (lf 26887622696) (lf 15965644998792) (lf 15965644998792)) (node (lf 5912387943877872648) (lf 8174200038640648) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 62248653) (lf 6274522836128806) (lf 62248653) (lf 62248653))) (node (node (lf 10876100105) (lf 51206188) (lf 10876100105) (lf 10876100105)) (node (lf 17064493) (lf 66649146) (lf 17064493) (lf 17064493)) (node (lf 11827525788405776) (lf 16786373242892) (lf 11827525788405776) (lf 11827525788405776)) (node (lf 16271594041) (lf 31724722224) (lf 16271594041) (lf 16271594041))) (node (node (lf 7656975893) (lf 10878086297624) (lf 7656975893) (lf 7656975893)) (node (lf 5588619561984085014) (lf 29967806478) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 63069) (lf 12941312149524) (lf 63069) (lf 63069)) (lf 198933))) (node (node (node (lf 43330181) (lf 215375) (lf 43330181) (lf 43330181)) (node (lf 30783394469) (lf 66649116) (lf 30783394469) (lf 30783394469)) (node (lf 17071665) (lf 29980392504) (lf 17071665) (lf 17071665)) (node (lf 31247911) (lf 26356039748) (lf 31247911) (lf 31247911))) (node (node (lf 3896777227) (lf 11841667356696) (lf 3896777227) (lf 3896777227)) (node (lf 14642600491) (lf 17065547166764) (lf 14642600491) (lf 14642600491)) (node (lf 5948486421909898250) (lf 16785836371976) (lf 5948486421909898250) (lf 5948486421909898250)) (node (lf 62511336) (lf 16789862903846) (lf 62511336) (lf 62511336))) (node (node (lf 19498866824) (lf 51216448) (lf 19498866824) (lf 19498866824)) (node (lf 5516420680164066322) (lf 34144844876) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 32940337813) (lf 13078212672526) (lf 32940337813) (lf 32940337813)) (node (lf 63035) (lf 16792831977522) (lf 63035) (lf 63035))) (node (node (lf 29167530633) (lf 6766964731039768) (lf 29167530633) (lf 29167530633)) (node (lf 8739122713) (lf 41985584) (lf 8739122713) (lf 8739122713)) (node (lf 114331) (lf 13076581081108) (lf 114331) (lf 114331)) (lf 213279))) (node (node (node (lf 52252295) (lf 210267) (lf 52252295) (lf 52252295)) (node (lf 15829951401634) (lf 13215362741278) (lf 15829951401634) (lf 15829951401634)) (node (lf 5840188786643076100) (lf 9638992943112) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 12674634408824872) (lf 12942121653284) (lf 12674634408824872) (lf 12674634408824872))) (node (node (lf 11839114384516) (lf 26220194844) (lf 11839114384516) (lf 11839114384516)) (node (lf 25412586125) (lf 8738942608244788) (lf 25412586125) (lf 25412586125)) (node (lf 5984022775292528652) (lf 12939162560524) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 16271059509) (lf 16790399770666) (lf 16271059509) (lf 16271059509))) (node (node (lf 11416119813) (lf 20438855696) (lf 11416119813) (lf 11416119813)) (node (lf 15717393941) (lf 29966233608) (lf 15717393941) (lf 15717393941)) (node (lf 36375) (lf 8174475721856014) (lf 36375) (lf 36375)) (node (lf 34291441343) (lf 16793103034430) (lf 34291441343) (lf 34291441343))) (node (node (lf 19520230533132) (lf 7471614250740760) (lf 19520230533132) (lf 19520230533132)) (node (lf 5624718865320142872) (lf 29973585956) (lf 5624718865320142872) (lf 5624718865320142872)) (node (lf 48719) (lf 6909213512072212) (lf 48719) (lf 48719)) (lf 215343)))) (node (node (node (node (lf 71303) (lf 210235) (lf 71303) (lf 71303)) (node (lf 7824008820894862) (lf 12392068042780) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 17071671) (lf 28369310762) (lf 17071671) (lf 17071671)) (node (lf 120515) (lf 12254925841450) (lf 120515) (lf 120515))) (node (node (lf 22722974341) (lf 200053) (lf 22722974341) (lf 22722974341)) (node (lf 14103628297) (lf 7190003980462120) (lf 14103628297) (lf 14103628297)) (node (lf 54365831) (lf 21510529032) (lf 54365831) (lf 54365831)) (node (lf 62773995) (lf 16789594468388) (lf 62773995) (lf 62773995))) (node (node (lf 27824823947) (lf 51199006) (lf 27824823947) (lf 27824823947)) (node (lf 11292175) (lf 28501911606) (lf 11292175) (lf 11292175)) (node (lf 6020685853350202382) (lf 12942115361804) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 33353271) (lf 13080607614000) (lf 33353271) (lf 33353271))) (node (node (lf 14429703) (lf 37778448) (lf 14429703) (lf 14429703)) (node (lf 16791892478100) (lf 29967294476) (lf 16791892478100) (lf 16791892478100)) (node (lf 31765077) (lf 8598062579612686) (lf 31765077) (lf 31765077)) (lf 222127))) (node (node (node (lf 9705989) (lf 204101) (lf 9705989) (lf 9705989)) (node (lf 85667) (lf 33317483548) (lf 85667) (lf 85667)) (node (lf 25954184863) (lf 29980392496) (lf 25954184863) (lf 25954184863)) (node (lf 64344805) (lf 31985818672) (lf 64344805) (lf 64344805))) (node (node (lf 19682827) (lf 211867) (lf 19682827) (lf 19682827)) (node (lf 87595) (lf 27692932136) (lf 87595) (lf 87595)) (node (lf 31329718981) (lf 18268315656) (lf 31329718981) (lf 31329718981)) (node (lf 62245549) (lf 25276473382) (lf 62245549) (lf 62245549))) (node (node (lf 10884489741) (lf 51210292) (lf 10884489741) (lf 10884489741)) (node (lf 17064465) (lf 28504533056) (lf 17064465) (lf 17064465)) (node (lf 43603) (lf 16243066198028) (lf 43603) (lf 43603)) (node (lf 31773241) (lf 16380765699120) (lf 31773241) (lf 31773241))) (node (node (lf 9855475836790792) (lf 13214557419544) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 33201942183) (lf 15349981936654) (lf 33201942183) (lf 33201942183)) (node (lf 63059) (lf 11427309964308) (lf 63059) (lf 63059)) (lf 213273))) (node (node (node (lf 3936775) (lf 206161) (lf 3936775) (lf 3936775)) (node (lf 6345029317903492) (lf 23126890526) (lf 6345029317903492) (lf 6345029317903492)) (node (lf 25953925280) (lf 31197067368) (lf 25953925280) (lf 25953925280)) (node (lf 61197991) (lf 31993184366) (lf 61197991) (lf 61197991))) (node (node (lf 10346570253) (lf 13770107686936) (lf 10346570253) (lf 10346570253)) (node (lf 6588484109) (lf 8739766168229932) (lf 6588484109) (lf 6588484109)) (node (lf 61710027) (lf 16243065149448) (lf 61710027) (lf 61710027)) (node (lf 122088) (lf 15968195104806) (lf 122088) (lf 122088))) (node (node (lf 13380115) (lf 53560908) (lf 13380115) (lf 13380115)) (node (lf 32662972051) (lf 33341632596) (lf 32662972051) (lf 32662972051)) (node (lf 8600134121530564) (lf 11289065703438) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 66975467) (lf 25550683192) (lf 66975467) (lf 66975467))) (node (node (lf 14863981684872) (lf 22588444696) (lf 14863981684872) (lf 14863981684872)) (node (lf 8739121705) (lf 49365075) (lf 8739121705) (lf 8739121705)) (node (lf 128715) (lf 12943191204884) (lf 128715) (lf 128715)) (lf 220447))) (node (node (node (lf 5509489161) (lf 207763) (lf 5509489161) (lf 5509489161)) (node (lf 86569) (lf 17475986551838) (lf 86569) (lf 86569)) (node (lf 30791799493) (lf 5991119685426184) (lf 30791799493) (lf 30791799493)) (node (lf 61197993) (lf 12254091698212) (lf 61197993) (lf 61197993))) (node (node (lf 14041895736452) (lf 83484) (lf 14041895736452) (lf 14041895736452)) (node (lf 12942525941900) (lf 8739767241971764) (lf 12942525941900) (lf 12942525941900)) (node (lf 31867640517) (lf 12253578421260) (lf 31867640517) (lf 31867640517)) (node (lf 33484564181) (lf 25277526058) (lf 33484564181) (lf 33484564181))) (node (node (lf 24333593235) (lf 12526286288912) (lf 24333593235) (lf 24333593235)) (node (lf 15717386773) (lf 28355633160) (lf 15717386773) (lf 15717386773)) (node (lf 114393) (lf 13075775774734) (lf 114393) (lf 114393)) (node (lf 17557083503806) (lf 31187849296) (lf 17557083503806) (lf 17557083503806))) (node (node (lf 9998687764228108) (lf 39875608) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 11052161375425562) (lf 15347303863334) (lf 11052161375425562) (lf 11052161375425562)) (node (lf 130783) (lf 8598475701782548) (lf 130783) (lf 130783)) (lf 207153)))) (node (node (node (node (lf 75403) (lf 219451) (lf 75403) (lf 75403)) (node (lf 25946308241) (lf 12392604915740) (lf 25946308241) (lf 25946308241)) (node (lf 33325631) (lf 14526160865322) (lf 33325631) (lf 33325631)) (node (lf 117349) (lf 22858997802) (lf 117349) (lf 117349))) (node (node (lf 27022144137) (lf 214393) (lf 27022144137) (lf 27022144137)) (node (lf 14107824649) (lf 8738116363905064) (lf 14107824649) (lf 14107824649)) (node (lf 9816541705) (lf 11288260397064) (lf 9816541705) (lf 9816541705)) (node (lf 62772939) (lf 15968194580516) (lf 62772939) (lf 62772939))) (node (node (lf 14177456430730) (lf 12529536101416) (lf 14177456430730) (lf 14177456430730)) (node (lf 29130279) (lf 50364474) (lf 29130279) (lf 29130279)) (node (lf 15283559959694) (lf 18805186572) (lf 15283559959694) (lf 15283559959694)) (node (lf 65400503) (lf 25517649968) (lf 65400503) (lf 65400503))) (node (node (lf 48050839) (lf 26881331216) (lf 48050839) (lf 48050839)) (node (lf 7664854567) (lf 15346492262414) (lf 7664854567) (lf 7664854567)) (node (lf 31765017) (lf 21513658388) (lf 31765017) (lf 31765017)) (lf 206089))) (node (node (node (lf 18106885) (lf 213321) (lf 18106885) (lf 18106885)) (node (lf 5262036981152760836) (lf 52465692) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 25819966622) (lf 31197024304) (lf 25819966622) (lf 25819966622)) (node (lf 62245573) (lf 16379168218162) (lf 62245573) (lf 62245573))) (node (node (lf 53287563) (lf 219519) (lf 53287563) (lf 53287563)) (node (lf 23130358922) (lf 34135407656) (lf 23130358922) (lf 23130358922)) (node (lf 14870436743304) (lf 15961199501320) (lf 14870436743304) (lf 14870436743304)) (node (lf 33349199) (lf 16789862899750) (lf 33349199) (lf 33349199))) (node (node (lf 9575653213215752) (lf 47793718) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 8737018385) (lf 27432884296) (lf 8737018385) (lf 8737018385)) (node (lf 108179) (lf 10189554067470) (lf 108179) (lf 108179)) (node (lf 17144231350488) (lf 16799258171440) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 9857679021583368) (lf 7047752515075096) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 16929599868054) (lf 14522665423892) (lf 16929599868054) (lf 16929599868054)) (node (lf 6237280849675981850) (lf 11702187873300) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 220441))) (node (node (node (lf 37556871) (lf 217429) (lf 37556871) (lf 37556871)) (node (lf 8034429470852228) (lf 7471477617092638) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 50690208) (lf 16247776925758) (lf 50690208) (lf 50690208)) (node (lf 60657319) (lf 6274247689784356) (lf 60657319) (lf 60657319))) (node (node (lf 4830535838627795972) (lf 17068642594840) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 10562739784406028) (lf 34136456236) (lf 10562739784406028) (lf 10562739784406028)) (node (lf 10891859525) (lf 16236078473224) (lf 10891859525) (lf 10891859525)) (node (lf 65923827) (lf 8386959566732326) (lf 65923827) (lf 65923827))) (node (node (lf 7400970914441363) (lf 55674452) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 16654319568018) (lf 15343269451784) (lf 16654319568018) (lf 16654319568018)) (node (lf 8600133718083732) (lf 11426506755086) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 60013) (lf 31724722232) (lf 60013) (lf 60013))) (node (node (lf 8141339) (lf 23125317656) (lf 8141339) (lf 8141339)) (node (lf 16255314473) (lf 29980442686) (lf 16255314473) (lf 16255314473)) (node (lf 24422989) (lf 13488899518484) (lf 24422989) (lf 24422989)) (lf 204069))) (node (node (node (lf 4757210232804084740) (lf 199017) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 14103629349) (lf 27421874206) (lf 14103629349) (lf 14103629349)) (node (lf 7473132551373956) (lf 9776440286216) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 61197001) (lf 15964957597732) (lf 61197001) (lf 61197001))) (node (node (lf 10607664647) (lf 33337176092) (lf 10607664647) (lf 10607664647)) (node (lf 16243074877580) (lf 33333243956) (lf 16243074877580) (lf 16243074877580)) (node (lf 16247378252996) (lf 21511577612) (lf 16247378252996) (lf 16247378252996)) (node (lf 33484556981) (lf 13081978108970) (lf 33484556981) (lf 33484556981))) (node (node (lf 28628560517) (lf 37763088) (lf 28628560517) (lf 28628560517)) (node (lf 25414690469) (lf 21511579148) (lf 25414690469) (lf 25414690469)) (node (lf 108231) (lf 25270185998) (lf 108231) (lf 108231)) (lf 65089)) (node (node (lf 10069198377858070) (lf 26883428376) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 11056284544029722) (lf 25276491302) (lf 11056284544029722) (lf 11056284544029722)) (node (lf 58983) (lf 11704364717092) (lf 58983) (lf 58983)) (lf 212277))))) (node (node (node (node (node (lf 9739) (lf 213303) (lf 9739) (lf 9739)) (node (lf 25677872791) (lf 33325903896) (lf 25677872791) (lf 25677872791)) (node (lf 49637548) (lf 16247770634278) (lf 49637548) (lf 49637548)) (node (lf 124645) (lf 16239850215460) (lf 124645) (lf 124645))) (node (node (lf 4758337233298133508) (lf 209257) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 14107824679) (lf 33327476766) (lf 14107824679) (lf 14107824679)) (node (lf 20746823) (lf 10188757149704) (lf 20746823) (lf 20746823)) (node (lf 65393353) (lf 6697284791723044) (lf 65393353) (lf 65393353))) (node (node (lf 20717063) (lf 12528863702046) (lf 20717063) (lf 20717063)) (node (lf 16540199) (lf 7050093003833398) (lf 16540199) (lf 16540199)) (node (lf 16247378249868) (lf 11288797267980) (lf 16247378249868) (lf 16247378249868)) (node (lf 17075377121460) (lf 16380513016874) (lf 17075377121460) (lf 17075377121460))) (node (node (lf 14592728181394) (lf 7048438636105744) (lf 14592728181394) (lf 14592728181394)) (node (lf 25414683285) (lf 14522663326732) (lf 25414683285) (lf 25414683285)) (node (lf 114327) (lf 25270198286) (lf 114327) (lf 114327)) (lf 201987))) (node (node (node (lf 6836920372497540) (lf 215361) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 13215790084240) (lf 47212572) (lf 13215790084240) (lf 13215790084240)) (node (lf 16545311) (lf 16385210637354) (lf 16545311) (lf 16545311)) (node (lf 30726757) (lf 23932724272) (lf 30726757) (lf 30726757))) (node (node (lf 7048439728771718) (lf 211325) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 31317117577) (lf 44069928) (lf 31317117577) (lf 31317117577)) (node (lf 14114132489) (lf 11425701448712) (lf 14114132489) (lf 14114132489)) (node (lf 121453) (lf 8600951750447140) (lf 121453) (lf 121453))) (node (node (lf 6581132813) (lf 23128208428) (lf 6581132813) (lf 6581132813)) (node (lf 10633247847369742) (lf 55617594) (lf 10633247847369742) (lf 10633247847369742)) (node (lf 10892384785) (lf 25269661708) (lf 10892384785) (lf 10892384785)) (node (lf 64868023) (lf 26355992624) (lf 64868023) (lf 64868023))) (node (node (lf 48049799) (lf 28491950096) (lf 48049799) (lf 48049799)) (node (lf 5586648824694721558) (lf 19080699918) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 56988313) (lf 11289871009812) (lf 56988313) (lf 56988313)) (lf 211217))) (node (node (node (lf 39131781) (lf 216397) (lf 39131781) (lf 39131781)) (node (lf 23264053893) (lf 55617564) (lf 23264053893) (lf 23264053893)) (node (lf 34141465758) (lf 15349991373874) (lf 34141465758) (lf 34141465758)) (node (lf 118375) (lf 31985818680) (lf 118375) (lf 118375))) (node (node (lf 53302923) (lf 11222520970264) (lf 53302923) (lf 53302923)) (node (lf 88621) (lf 24472742956) (lf 88621) (lf 88621)) (node (lf 104011) (lf 25268613128) (lf 104011) (lf 104011)) (node (lf 66969295) (lf 13078997004326) (lf 66969295) (lf 66969295))) (node (node (lf 21647137417) (lf 50364451) (lf 21647137417) (lf 21647137417)) (node (lf 15450533427) (lf 27702369356) (lf 15450533427) (lf 15450533427)) (node (lf 6128983214411523092) (lf 12253578945550) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 33484296408) (lf 13081980206130) (lf 33484296408) (lf 33484296408))) (node (node (lf 21649238665) (lf 6344752262828056) (lf 21649238665) (lf 21649238665)) (node (lf 7664855577) (lf 29974151206) (lf 7664855577) (lf 7664855577)) (node (lf 113307) (lf 12251944214548) (lf 113307) (lf 113307)) (lf 218397))) (node (node (node (lf 43851399) (lf 214359) (lf 43851399) (lf 43851399)) (node (lf 24606232199) (lf 24469072926) (lf 24606232199) (lf 24606232199)) (node (lf 100933) (lf 16386969361516) (lf 100933) (lf 100933)) (node (lf 12674634408839208) (lf 11704335356964) (lf 12674634408839208) (lf 12674634408839208))) (node (node (lf 23257750149) (lf 24201947164) (lf 23257750149) (lf 23257750149)) (node (lf 25412589197) (lf 47215668) (lf 25412589197) (lf 25412589197)) (node (lf 14651005453) (lf 12938357251084) (lf 14651005453) (lf 14651005453)) (node (lf 125557) (lf 22838009898) (lf 125557) (lf 125557))) (node (node (lf 11416121877) (lf 66668158) (lf 11416121877) (lf 11416121877)) (node (lf 15718443571) (lf 14522662278152) (lf 15718443571) (lf 15718443571)) (node (lf 42519) (lf 11701384664078) (lf 42519) (lf 42519)) (node (lf 6885977045520137278) (lf 16793889441848) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 41760403) (lf 24199063576) (lf 41760403) (lf 41760403)) (node (lf 16255308313) (lf 29973573668) (lf 16255308313) (lf 16255308313)) (node (lf 47645) (lf 15968190386196) (lf 47645) (lf 47645)) (lf 216365)))) (node (node (node (node (lf 75397) (lf 202041) (lf 75397) (lf 75397)) (node (lf 7821947101064334) (lf 12528165338140) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 17071675) (lf 22838800426) (lf 17071675) (lf 17071675)) (node (lf 124647) (lf 25276530726) (lf 124647) (lf 124647))) (node (node (lf 27017941639) (lf 205711) (lf 27017941639) (lf 27017941639)) (node (lf 14105727525) (lf 8737566608087080) (lf 14105727525) (lf 14105727525)) (node (lf 60658375) (lf 21510512648) (lf 60658375) (lf 60658375)) (node (lf 8741766846058664) (lf 13078728568868) (lf 8741766846058664) (lf 8741766846058664))) (node (node (lf 21378702983) (lf 14044987168798) (lf 21378702983) (lf 21378702983)) (node (lf 29130289) (lf 26891292726) (lf 29130289) (lf 29130289)) (node (lf 6020685853485732934) (lf 11426236222476) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 126583) (lf 8601227433662506) (lf 126583) (lf 126583))) (node (node (lf 8139287) (lf 24196966416) (lf 8139287) (lf 8139287)) (node (lf 12943601780884) (lf 14525347691532) (lf 12943601780884) (lf 12943601780884)) (node (lf 8670640303869078) (lf 16792822540302) (lf 8670640303869078) (lf 8670640303869078)) (lf 207763))) (node (node (node (lf 9703941) (lf 198981) (lf 9703941) (lf 9703941)) (node (lf 22051) (lf 17066889341980) (lf 22051) (lf 22051)) (node (lf 33324599) (lf 58486832) (lf 33324599) (lf 33324599)) (node (lf 30722597) (lf 41984048) (lf 30722597) (lf 30722597))) (node (node (lf 7084555) (lf 219517) (lf 7084555) (lf 7084555)) (node (lf 15965644998792) (lf 8739490753450024) (lf 15965644998792) (lf 15965644998792)) (node (lf 5912387943877871624) (lf 11700577260552) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 62248621) (lf 12942122177574) (lf 62248621) (lf 62248621))) (node (node (lf 10884489743) (lf 12531146714164) (lf 10884489743) (lf 10884489743)) (node (lf 12868113) (lf 26893914176) (lf 12868113) (lf 12868113)) (node (lf 23100636305424) (lf 13494287108108) (lf 23100636305424) (lf 23100636305424)) (node (lf 31779433) (lf 31993158704) (lf 31779433) (lf 31779433))) (node (node (lf 7656975881) (lf 11840162641944) (lf 7656975881) (lf 7656975881)) (node (lf 5588619561848556566) (lf 25270199822) (lf 5588619561848556566) (lf 5588619561848556566)) (node (lf 47643) (lf 6696320571557908) (lf 47643) (lf 47643)) (lf 205077))) (node (node (node (lf 51718789) (lf 216399) (lf 51718789) (lf 51718789)) (node (lf 24338844293) (lf 11566093717534) (lf 24338844293) (lf 24338844293)) (node (lf 17068593) (lf 31197024312) (lf 17068593) (lf 17068593)) (node (lf 62771943) (lf 49365072) (lf 62771943) (lf 62771943))) (node (node (lf 3896777221) (lf 12391423174680) (lf 3896777221) (lf 3896777221)) (node (lf 6051088909) (lf 25814925356) (lf 6051088909) (lf 6051088909)) (node (lf 54368971) (lf 13494286059528) (lf 54368971) (lf 54368971)) (node (lf 62511336) (lf 13081977060390) (lf 62511336) (lf 62511336))) (node (node (lf 21512920204) (lf 17068242825280) (lf 21512920204) (lf 21512920204)) (node (lf 24609384083) (lf 28508203086) (lf 24609384083) (lf 24609384083)) (node (lf 32941386437) (lf 21512101902) (lf 32941386437) (lf 32941386437)) (node (lf 33355323) (lf 13080612338738) (lf 33355323) (lf 33355323))) (node (node (lf 11015690987656) (lf 7048439709847576) (lf 11015690987656) (lf 11015690987656)) (node (lf 7664849433) (lf 41991728) (lf 7664849433) (lf 7664849433)) (node (lf 108235) (lf 13488899514388) (lf 108235) (lf 108235)) (lf 215327))) (node (node (node (lf 6977933276680327) (lf 212315) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 15828072088710) (lf 14589757518878) (lf 15828072088710) (lf 15828072088710)) (node (lf 5840189336398889988) (lf 12938087766024) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 12674634408300584) (lf 6696735035905060) (lf 12674634408300584) (lf 12674634408300584))) (node (node (lf 14038137640068) (lf 42759196) (lf 14038137640068) (lf 14038137640068)) (node (lf 31859235493) (lf 26890768436) (lf 31859235493) (lf 31859235493)) (node (lf 5984586550283113484) (lf 11291505739788) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 30722645) (lf 12943196972074) (lf 30722645) (lf 30722645))) (node (node (lf 11422415381) (lf 10877012555792) (lf 11422415381) (lf 11422415381)) (node (lf 7664323093) (lf 29979906056) (lf 7664323093) (lf 7664323093)) (node (lf 60951) (lf 8385581955961870) (lf 60951) (lf 60951)) (node (lf 34290392767) (lf 26355998788) (lf 34290392767) (lf 34290392767))) (node (node (lf 9998687764228108) (lf 24467500056) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 5624718383880622104) (lf 15972892200996) (lf 5624718383880622104) (lf 5624718383880622104)) (node (lf 65119) (lf 8175850916707348) (lf 65119) (lf 65119)) (lf 216367)))) (node (node (node (node (lf 75399) (lf 212283) (lf 75399) (lf 75399)) (node (lf 7824008685366414) (lf 13216704909340) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 8740695583) (lf 29979923498) (lf 8740695583) (lf 8740695583)) (node (lf 124611) (lf 22858985514) (lf 124611) (lf 124611))) (node (node (lf 22722978441) (lf 205173) (lf 22722978441) (lf 22722978441)) (node (lf 7663276553) (lf 7260372725164072) (lf 7663276553) (lf 7663276553)) (node (lf 8106588688450694) (lf 16239307053064) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 62248651) (lf 13081976536100) (lf 62248651) (lf 62248651))) (node (node (lf 10877042234502) (lf 17480961031198) (lf 10877042234502) (lf 10877042234502)) (node (lf 29120039) (lf 8740317266225206) (lf 29120039) (lf 29120039)) (node (lf 32132404879) (lf 6696731814679564) (lf 32132404879) (lf 32132404879)) (node (lf 65400563) (lf 16241715602480) (lf 65400563) (lf 65400563))) (node (node (lf 40185491) (lf 17061789070352) (lf 40185491) (lf 40185491)) (node (lf 16792832788628) (lf 16247763818508) (lf 16792832788628) (lf 16792832788628)) (node (lf 23374361) (lf 16786641690638) (lf 23374361) (lf 23374361)) (lf 218375))) (node (node (node (lf 18094597) (lf 206149) (lf 18094597) (lf 18094597)) (node (lf 87715) (lf 34124362780) (lf 87715) (lf 87715)) (node (lf 34276212407) (lf 28371355696) (lf 34276212407) (lf 34276212407)) (node (lf 61196997) (lf 32791128112) (lf 61196997) (lf 61196997))) (node (node (lf 37558923) (lf 213375) (lf 37558923) (lf 37558923)) (node (lf 15489579) (lf 8951009304419368) (lf 15489579) (lf 15489579)) (node (lf 31325522569) (lf 25268609032) (lf 31325522569) (lf 31325522569)) (node (lf 62233261) (lf 13078997000230) (lf 62233261) (lf 62233261))) (node (node (lf 10884489737) (lf 17066632212532) (lf 10884489737) (lf 10884489737)) (node (lf 8737020457) (lf 8740318608402496) (lf 8737020457) (lf 8737020457)) (node (lf 109267) (lf 16792822016012) (lf 109267) (lf 109267)) (node (lf 6777679273082794040) (lf 16793084132400) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 9857674860046344) (lf 39860248) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 13081309170838) (lf 29967818766) (lf 13081309170838) (lf 13081309170838)) (node (lf 42523) (lf 6274245542300692) (lf 42523) (lf 42523)) (lf 214297))) (node (node (node (lf 10228231) (lf 211285) (lf 10228231) (lf 10228231)) (node (lf 8034429471640226) (lf 8737565265909790) (lf 8034429471640226) (lf 8034429471640226)) (node (lf 50691260) (lf 32002373742) (lf 50691260) (lf 50691260)) (node (lf 62770887) (lf 32798490740) (lf 62770887) (lf 62770887))) (node (node (lf 10346576397) (lf 42807320) (lf 10346576397) (lf 10346576397)) (node (lf 14642600485) (lf 27693980716) (lf 14642600485) (lf 14642600485)) (node (lf 54367883) (lf 13074975194120) (lf 54367883) (lf 54367883)) (node (lf 121064) (lf 16243073013798) (lf 121064) (lf 121064))) (node (node (lf 39660179) (lf 53577292) (lf 39660179) (lf 39660179)) (node (lf 12531150963858) (lf 34146942036) (lf 12531150963858) (lf 12531150963858)) (node (lf 7755433910044820) (lf 12941310576654) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 34157225194) (lf 26355992632) (lf 34157225194) (lf 34157225194))) (node (node (lf 14864921996424) (lf 8737289582694424) (lf 14864921996424) (lf 14864921996424)) (node (lf 8739121689) (lf 55408800) (lf 8739121689) (lf 8739121689)) (node (lf 104091) (lf 6697282644239380) (lf 104091) (lf 104091)) (lf 198949))) (node (node (node (lf 9804456457) (lf 220075) (lf 9804456457) (lf 9804456457)) (node (lf 6587436581) (lf 25811255326) (lf 6587436581) (lf 6587436581)) (node (lf 30791801541) (lf 9776431897608) (lf 30791801541) (lf 30791801541)) (node (lf 33481412297) (lf 22026412068) (lf 33481412297) (lf 33481412297))) (node (node (lf 14041896524420) (lf 34332) (lf 14041896524420) (lf 14041896524420)) (node (lf 16243074880676) (lf 27696077876) (lf 16243074880676) (lf 16243074880676)) (node (lf 29715958413) (lf 21511565324) (lf 29715958413) (lf 29715958413)) (node (lf 33484564149) (lf 13079533875242) (lf 33484564149) (lf 33484564149))) (node (node (lf 28628560531) (lf 19342571536) (lf 28628560531) (lf 28628560531)) (node (lf 10844765592773668) (lf 15972884860936) (lf 10844765592773668) (lf 10844765592773668)) (node (lf 111303) (lf 12943189632014) (lf 111303) (lf 111303)) (node (lf 17556546632894) (lf 31724722256) (lf 17556546632894) (lf 17556546632894))) (node (node (lf 19528687036428) (lf 7472301445513240) (lf 19528687036428) (lf 19528687036428)) (node (lf 11056284949046314) (lf 29974093862) (lf 11056284949046314) (lf 11056284949046314)) (node (lf 114335) (lf 16375128563732) (lf 114335) (lf 114335)) (lf 197939)))) (node (node (node (node (lf 83595) (lf 220475) (lf 83595) (lf 83595)) (node (lf 25946305169) (lf 14591636559900) (lf 25946305169) (lf 25946305169)) (node (lf 17062723103) (lf 28364546090) (lf 17062723103) (lf 17062723103)) (node (lf 28627557) (lf 15965777612842) (lf 28627557) (lf 28627557))) (node (node (lf 5921439234722948) (lf 215971) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 5335924988247821320) (lf 12529508576296) (lf 5335924988247821320) (lf 5335924988247821320)) (node (lf 10890808841) (lf 11288262494216) (lf 10890808841) (lf 10890808841)) (node (lf 62772907) (lf 16243072489508) (lf 62772907) (lf 62772907))) (node (node (lf 14177456430726) (lf 14044989790248) (lf 14177456430726) (lf 14177456430726)) (node (lf 29117967) (lf 17480549957690) (lf 29117967) (lf 29117967)) (node (lf 16385086166158) (lf 25269657612) (lf 16385086166158) (lf 16385086166158)) (node (lf 66973427) (lf 31165804592) (lf 66973427) (lf 66973427))) (node (node (lf 41758355) (lf 27418204176) (lf 41758355) (lf 41758355)) (node (lf 7664854551) (lf 15346760698894) (lf 7664854551) (lf 7664854551)) (node (lf 56994505) (lf 21513662484) (lf 56994505) (lf 56994505)) (lf 208137))) (node (node (node (lf 37032581) (lf 214345) (lf 37032581) (lf 37032581)) (node (lf 5263726381306497570) (lf 53516316) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 34141732534) (lf 31733897264) (lf 34141732534) (lf 34141732534)) (node (lf 62245541) (lf 49365048) (lf 62245541) (lf 62245541))) (node (node (lf 40705675) (lf 221567) (lf 40705675) (lf 40705675)) (node (lf 31452124834) (lf 6767792049121324) (lf 31452124834) (lf 31452124834)) (node (lf 15969948371080) (lf 16236078456840) (lf 15969948371080) (lf 15969948371080)) (node (lf 66969323) (lf 12254361707558) (lf 66969323) (lf 66969323))) (node (node (lf 9575653213214728) (lf 51211318) (lf 9575653213214728) (lf 9575653213214728)) (node (lf 10700453749739536) (lf 27701320776) (lf 10700453749739536) (lf 10700453749739536)) (node (lf 109141) (lf 12939163084814) (lf 109141) (lf 109141)) (node (lf 33484826856) (lf 25279623218) (lf 33484826856) (lf 33484826856))) (node (node (lf 9857679021582344) (lf 7258858749180952) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 16930540702870) (lf 28369299476) (lf 16930540702870) (lf 16930540702870)) (node (lf 114397) (lf 6274520420209684) (lf 114397) (lf 114397)) (lf 211229))) (node (node (node (lf 39654023) (lf 218453) (lf 39654023) (lf 39654023)) (node (lf 85543) (lf 24200636446) (lf 85543) (lf 85543)) (node (lf 35395) (lf 16385215880254) (lf 35395) (lf 35395)) (node (lf 8671741968485542) (lf 11429459545124) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 4830535840238408708) (lf 21918923804) (lf 4830535840238408708) (lf 4830535840238408708)) (node (lf 10562739380963340) (lf 12531119189044) (lf 10562739380963340) (lf 10562739380963340)) (node (lf 10891859469) (lf 16373517950984) (lf 10891859469) (lf 10891859469)) (node (lf 64349875) (lf 12254897004586) (lf 64349875) (lf 64349875))) (node (node (lf 76309) (lf 65073187) (lf 76309) (lf 76309)) (node (lf 16654588003474) (lf 14518904167432) (lf 16654588003474) (lf 16654588003474)) (node (lf 61017) (lf 12941579013134) (lf 61017) (lf 61017)) (node (lf 26129806186588) (lf 31993158712) (lf 26129806186588) (lf 26129806186588))) (node (node (lf 7616011) (lf 6415945641256984) (lf 7616011) (lf 7616011)) (node (lf 16255314457) (lf 15346766466084) (lf 16255314457) (lf 16255314457)) (node (lf 47701) (lf 16787446984724) (lf 47701) (lf 47701)) (lf 207141))) (node (node (node (lf 4758336132710927364) (lf 201065) (lf 4758336132710927364) (lf 4758336132710927364)) (node (lf 7663276583) (lf 27690310686) (lf 7663276583) (lf 7663276583)) (node (lf 8036082504795268) (lf 11015016163336) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 61196969) (lf 16239836553252) (lf 61196969) (lf 61196969))) (node (node (lf 8135183) (lf 11566791020574) (lf 8135183) (lf 8135183)) (node (lf 12867111) (lf 34138553396) (lf 12867111) (lf 12867111)) (node (lf 15145852569740) (lf 15964430192652) (lf 15145852569740) (lf 15145852569740)) (node (lf 33484548789) (lf 13494294972458) (lf 33484548789) (lf 33484548789))) (node (node (lf 28635902613) (lf 17061789054992) (lf 28635902613) (lf 28635902613)) (node (lf 25414690453) (lf 21511585292) (lf 25414690453) (lf 25414690453)) (node (lf 126675) (lf 13075775778830) (lf 126675) (lf 126675)) (lf 33354305)) (node (node (lf 10069198377858062) (lf 27420301336) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 25953659565) (lf 28369308710) (lf 25953659565) (lf 25953659565)) (node (lf 58987) (lf 22053675044) (lf 58987) (lf 58987)) (lf 214325))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x43a906d27dc1ea279c9e627d8bb5248c922013557f22f8a82237513300a803a1398c1e1af51272de900e45590dd3fbc15a09381b13c9cb3e2c74f0b0278aa60c44e8f3578c3532bc0da138445f1179fd232b44a73c99131117d9a2117999266e996665d860255f99ad117d5822fe8bf232b987215199b666499ba659845e13a84a61be870e1c4998a64399c20aa8e6663e87321a68fee3c290fa4499f6e3364e7f39f8af23a3558366e996665d958218099ad560d9a261c999265d99be66298fa1cc958255fc89e55f558366e996611784a61c3871264399c20aa8db25609f9955fd6ea129992a55f5f9b32b9872664854666d8e6631084ea12990fa4498cd67dbcde624c9f9966fc7627db510344d910163ed87266e996665d8466182860666f98fa32c9fab03384e561cd9ba61c4f434528f413c1cf06004592b229992966edfaa65d846666e818263e862266f8d3e15f59bb7ea9fc166cc45a1ce8695106c41a08b56eb65d96ea31f99ba1669966302858e11985b2638817616156eb668858e65d9f8e64396ea019807663899b27ed99ba1669fc57edc9f27ed56eb16399765ba99ba16c859a6389fc765981767f0c46615e5fbf22488097ecd13644556eb1639f8e64384a611996ea638809212e87121be99c266299927ec9fb626d89f266c8c5a3c59fa57edc09207a817605b996663e860665d5fb329f8a8266c890723089f22415fa722f8c5a2a088e17e3c466026870e12e56eb163997616596ea65949e327a89e22ed56eb34c846615f55833c28fee1a64caf65d846632b858e56084b202498e21659fa6659558332b858e7de99b222f84a665d8c3a31f8c8666e99c216c859a638996666880927ee81761c386fa643998a66481ea2a0807626d8f162384f7b4518fed3cacf2a3de551f2ea8a0532bccae6685517230890544bc0da2c74f4b41a911e44b4caf3d299c265d84665ba95821c3990e6648cae02485da12c9f7a31c99b266d8a8214c8e665459f8e5474caf56099921be998a1c3990e3d299c212998e20199fb27de99b222f8c5a2a08f1623889b632b89d266e8c7e34c8d713c5c2aa36c8462417906a3c28f163fb8f5e44b869a37987a60b855831299fa266c9fb631f99ba7ee98e228089d27ec95817eec46602485da12a5fb711984ae7ecc5c232b4f4b1198c8632b99a21c485c212b4f1f03384dd3c4d14a3f84d2313584da00a8c1a1624caf659997661c860632b80ce63e4caf6599976119987218284de32c99bd129ccae3d2858e12999c27ef8f1d129c6c232b846612984b6026990e0078f4a1b6998a66886ae1709fb1129cf4a7ee8f4a1638cae31f9fc666e8c866708d221298c3a30186c27e899b222f846601b89d235591163c49066238987229f8a82137990e00b83113d2ccae1b0997611984ae12a8c7e02499ba7f08f4932bc6c21199fd26648cae6629f7667086e67ed5fd37ea99a217798727f3c54636b5fcb28c8b1d3f1d1463f15fb7643809a0ad9fb57f1dfaa3d25fc316c98e17efc5de6685fbb63885da6685fa311980a232284b53d2cf1e67086c211984aa0269fa26434d2366e86c21198d2234999667ea84aa00685813c7d9ba1b0846632184ae12d805202480a202698e266c990e3c78d267ee4f1f66e8c5227488be35591164468f123c790663d288e20b781be0589fbb7ea996532bc6c211986ca1b3990e670809a32184b9034c8c60348a3232b892d7edc4ba30386b97ecd96665d9872180876266b5faf0d3877d7eac5c26685fa702498e2006997611985b27e499b97e8c6e66645f771199f757dbc4661be9f6d7e7c8c20288c8a23f5f9b29f8a8266c9f9723080a232289017e4cd321615f8f2d08ab53fcd14a3fc498b118850e1ce898a0028699283c02a1604a032838b8628049a72698a057e2d0ea3d25f873d19f8344d90657dfcdbe1ae5f7b11980a232284b13edd1363ed5f773218dbe1ae801e12e50f33c490f23005f7334f85817dbc6ae1ac801e30384b97dad16a3e5423f2b88f9e44f90cd08ec23a00a823d7cec18234c8589655ccb234a8d9161cd95665d85fe659496b2f99f39258c96a2588b1d61bd87261b8b1d5c7d71e5c88b1d7d9c6be30985897d8df1a10b9f5f0f4804d7d6c91e24884e5262cc96132497f2628aee25f537f07f937d34ecd3a34d8bb57d5cb4e0ea537f081937d7d4cb4e0eb4cdf45590b1336ccde2fc8cd97d3cbc22a29f4b0f79f4742d913e3e149db26489d97d0c46611a855d7cfc2fe0ea5f3b2468a417cdc99e27e5f3337186b97cbd94a65a850e65e5f2b34f85897c9c37a7c8cf9645a8f657c7cb520eb517b3e990ee45e50a73938c350ecc3c21fc439f0ec8af60e74a6325188da298906245290a57c6c33e0f3842d586cbe20ee96197c5c7862069f131a187557c3c13a2605f0b1a186f1586c82e7c153f74fd9f0a586878e57653f74fd93e21e193d17c2c7ae1e695c57c1c3260fe5f032f696a105ec17205e8bb57bfc2b61ad5efb1158481) (ReplayFast.packedGroup 6 0x2abca6e2ab4ab729b8ab526cc8ca26c48fb23088f923fc8c223f4a3b2f98a3924bc8c624b458b11b858915fc46e15f458311b858128fcbe628f4a372f98a35290cbe62904a472f98a453bccbea3bc4ee32fa8ee13bacbea3ba46bb11c86b91afc4721af46b711c86b51abc4721ab46b311c86b17bfc4727bf622b0ce9f1d10acbee10a441f2fb841d108cbee10844272fb84253b9cbea3b94eef2fa8eed821ce3e8215f1b2fb9f19889c32e0e862233aa8ea6361a21f7fca05239f442f2fb842d886c8168724d9b3538d99885c3f62dc8a21884c99e281620f3438e79882c3221d65ff73919ff5881c6e61ba9d19880cdea7fc61ff8368f9987ec3a60eb82ee83c60332fba03187dc9662c761f30d2877587bc79e0c8a00987ace323a25fb335590677ec9065879cbce81a61e3378a175457d0be457508b3738e7d41ec90e276895641e9089877c33a0ea61db38c8e823a28dee7fc495342c8951875c216087804d0c0cb3a2f3830185dcbce85d61d38198369873c2fe84261cb2f8831e0fe61c72f082ce81a60a7119a0a586ecb3603d9f2541fd13e41f602f03d87c286e4fa73e9a02e22861c386188a1414c6622f690513e4d05a3e461bf03da1bb2f082ce0daa06281a61b70cc843204c83a1414c21241461b329295a584ec7160e9600f1e5a13940be00e40b61af38e8e8986ace9e212a0b5869c1a667e61a32fa8d8e3b88eea3928879867c666866c4c27055f6f2fb88767db61972fb8d8e0898ee22c48a4141dd09241d619309d852e09c4a8b29a8a89863c1a60f9618b03c827d861cf82412505341488a1860c90e2564fdf4488fde19360032f0a00185fcb523a0617b3a28ca62c761770b7a00185cce323a0616f0b783e185acf9e40487593c6c01243a8f19859cc6630d616304c82a1857c0ea0de5f072f888627c1615b04c839d855cbe22169f05824c91a8245f932c583a13d4cf823d450bf43b90bd424d16a424437f11b9f910dac37e2b08369854c85e847614f39ea0867fc614b3db904d851cac22af8759850ca6a2ca82de3768bc22a34aab29b8aa97eaca6e7ea613f3318b3203c890e294895984ec66220a88a184dcaf62c68e8184cc17668e612f19984c275960bf2cba0bd84addae2739a21848c3322fb843210783ae0e982168485f2f75c853a7cb61271999d6d848c2ea83c611f1308759846d1223f761170b383e12acca6e2ac60ff2f382ca82ba0620dc430329a82ce83f42f30bc872637c8e0230d42f30c082f201361130f0a0ad843c2ee01347730b78bc2376a0011dbc76e2c68771842c33a841cb460e9610329aa0ff3748a8d83ecbce2ce8dd281360f704c9f5183cc122044804d7edc3ae0e980827ed60ef0f1a0e583ace9a839c756838c7f2837d00e836d15640b60d729a88d22a1500b45a9009834c6867a060cf24390c745a90c62b860cb38f8e4630d50574169055831d176427d12242760c303b837982fc2ce0dc5f1338987927c460bb374a00982dc6860ec4ab30bf8ab182cce3a3a060af0b283e182acada0db60a731c84ad7edcbee21a9fb602e84297edcbee21aa03a7ed83ce01360a31a087753ead05a3ea609f71f9cae1b89c05404d13e4044f6f44f8f6d826ce3638b8c35825cae23d9916a43160933638a35823cbea21c84222ec8ee5822ceaa3a98c35821ca763a98dc9820c636797607f29b8bd22ac607b29b8ab12aac8e62aa50534149fe60ff607706583e581cca6e2aa606f0ad86ad81ac3c20f860670f8a0633e08f69817c3ba0c79fda0fe605b7c88371054c31e805414f05380160545ff333d9ff1815c8761dd605337b8dfa30d604f0b3a00329aa001812cd7e811cd8630d60432d483a580fc78e1d5603b2fb886a0d2842180dcb527fb60330f48216107600b2cb8a6a802602f43b905180ace3a809cb4a3438e89459d16a45960233438dad0f7c24a0f7601f0f18e9a2f883261a188461fc902e4558f9a0fe601b2468985454d15645460172f888220f183f9804c71620350b342c907b45590797fecb527fe50b744f90b5803d15645b600b2a38372801d0b24558f69800ca8e7ffd0b644f8f860f85ffb10d83320e95ff73278ee17fcce322fa8ce230d8eaa35f8ee17fbc33a0e95feb29b8df634e8c357f9d0ee3e94f834558f813e5cf9645a90457f8c33a39287757f7c3ba5869fdb0f89fd73e5916a3df5fd338c9fc737f9fc32d08e817edc3d2108448301e84817eacbd22398aad7dcc1767dc5f9b32e8cb62c75f6f3928ee532bc46a32e8cad66dc46e66d5f673198d71670c08e07a4f7743b8f7566fcc822a98e19258cc6e2588d1d161c46e05d85ce16159bb2d28e8166dcd3205d85d61614f133c48fb166bccaa7ea599339a8ccd662c18a2ed51331c08e7d07bc47244c41e7079801a07b59772d483a9283ccb234f8a0e13959673708e8163ec47263e592b3208e09643c22e0328b1d63ec2b61c29f7d61cc41221e56eb11c87621af9f66307802a139558322f89d2238506f)) (q (ReplayFast.packedGroup 6 0x7cf91124c5843a52a600b0c88de2802524f49393b9494ce323b9a2223bb524f510959e49392520b395b60c0a0bb8f190c1494e36638e82ce496925656e886e3b99252565524f510924e0b38bc256395b60c887a682e524f56794428d982ce2f0925a495958e56e959649383c252aa2d680052530f08ea68009ff2422524f38c88723bb8ee63618d7e3a988ae0c882ce203924e0f0a1e68008f863738f6e39fa0be344a3c9493d252493a21d8f6dff239f63d732a84e5886e21a22b62d738c8dce39f91123388cf68b563d300681410f7c31e0ee8b2e0b38bc282b8a8e42b90c27da8f920f783f58f3e39a3df4013069819a236907200450f302481d9266d0f226663cb1e795198f1cf9287995957cfc3220b38bc20f0a1e64438f863738f6e42da0be0db8a8a1e780e203b88ce5469f3e56863c38a68a25802c78e80263bf1e38371857c7ce85763bb8128ee18edc8ca2ed63b33218e058ebd5ba8eacef656d63a720588ad8e8ce32809639f3638a358e6df6a8b6639738ea17221b8e8a3b98eee37ea393327a0898e3cee63bba1723a28eaa3a9a38b3278c6a30d440321681fe10063878228ee18e0c3c68dfc84e0ff637b02484b98ddcc7634a8c358dccd1a3a2636f08083f58dac86e8228ee58b1c3c68b1636756c8b2e4ee636341c8fc18d7cc7a23f63533b88ee635d88168d48a2508ac3d208a841d7c1c3ba7c1635b0ee83f942ec92e2c749db2ee89da42e8a858d5ce9a43263534288faa0ff634f2338a092b6cada0fd634b7da83fd8d1cc1e382634336e8e098cfc3360515a9f0809a9d8cec16e07663372468a358cce03244a632f3638ee18cac99243263272c683a58c8cc82240631f08083fd8c6c90e81363172d4a3133448e898c3c90231e8a058c2c0ce139625f2508cc2252a25d8c1c12e0e7630338c8ee18bfc12e0eb62fb2bb8b160ea62f73418c358bcc13a0e762ef345897e159809e8bacc8a54562e704e9f558b8cb1a0eb62df0cc83ad2b6cada28862db21183c688d62d782288163b962d303085558b3cb1229162cb21d84218b1c85687262c30c8878e0dd62bf02588fd44dcf6e44d62bb2c684218adcd1239f495b2438202256913582be0ae2a3495b41f895982ac2d682ba2b1257c95e2568a8282a62b32ef82d63788a8d815c34a392a0558abc4d23938cbd8aace4a21d8ef18a9c9de4238f898a8c0ba050629f00b83058a6d09e3e86297022807e280629302381d98a3e0060da628b39086a2372628730da28326aa27f3608a3589ecd8230d627700e830589ccc1e38150b325790b22a1624f0d0a24d44dcf9e426913589bcd3a28b89b189ac91a28e62670c887a60de62632438a21897c45e159625b02288f944fc34e44f62570c783ba0fd60c78318a1d42ed08e42e49532ee88d22548a89894c33e013624f1a782b9892c47e891cfc24108ccd890cdce88fcd4e3af4e1b2678a35383ce1a3038e0d88edefa3c4cf1219f62170cf82b987ecfb67be4c033c68c01868ce4a3b96153345897d82be0060db5faf1339fad817c0a232284b9813c9922875feb33085657d8cb123a25f4f37f8e7d7cfcb4a34689822c48e85560cc6e23d516b1328f45455c34e452c0c62c7514723ba07144fc342013513b37a9fe944dcbda885512b2d1a1f9298c8be29851232d4a1d9447e19686851132f8a05d443cbc28134f171b38f1543dcbee7d850ef29a9f4d43ace2a85450e72f3a0ad438c7867c244833188481348c46e34850df3149581283c46e283505b2d19f3d0ffcbe20ff469b11886991a5c4621a546931188691236c8be23648df22f88dd238c8be238447f115847d288cbda2884a8f29a8a8d2a1ca6a2a144072f884050fdcbe20fd44032f884013b3cbde3b34a2b2f68a29289cbda2894a1f2f68a1d121c456121447b115847940fd05a40f50074169005433d0ee4334f2343b8f2102dd0ee02d4f8f43b8f8d132d1361324f3744d8f35407d13640750db4529129418d14a4184fb34528fb1435d14a444508f448908d3f3d1223f34f574488f553f2d1223f24f2f44f8f2d434d13e44e4fff44f8ffd420d1564204ffb4558ff9432d16a432502b45a90293f4d16a3f45043410910d41cd04241c50ab43a90a93ced0ea3ce502344790213d7d11e3d74f074518f05300d0f63004b7b4398b79433d0e22de50cb4368b79420d0de2de4ae34358ae13cbd0ce2b84f234348ae13c3d0ca2b8499b420899902dcf2e02d40133c88011132cf0e004445b11684c988dc3260fecbe20fe4aab2cf8bd22aa62330cc84217fdcbea7fd622f2d4a1ad86dcb4e86d606f11ca06d7e9c0767e959af11a99ad3c7c46a3c75f7311b9f717cec46e7ce5f7f11c9f7d7ddc7067dd5f5b11a9f597ccc4727cc5f2b11b9f2912ec46612e44b711984b523dc8c223d49032308901372ca7637242bb29e82b912bc46612b44b311984b112ac46612a44e311a84e1139c46a139457b11b8579137c46a13744db11a84d9135c46a1354abb29b8ab9) (ReplayFast.packedGroup 6 0x1198b9a2e48b0e2fb8b7e2ba87fe17786fa1c4870e111844a5cb82ba81e8132044828a24081925ca8a065c9804e271923d962d7022c38bee2baa58a1ff870e8ea658b5ed97198eac3aa11157b717698665ed848a962a58e0f1a59221583fe3e68f828ea65979658e89966c60a3b363ab8ea9435965ce82338a051964cbea55e651b37fa519963c48a553658b122a589961e586962cbee52865872f9820255a57b718197b560bc0ba08c57b7176982d5c0d70217697b5960ccb23c7657f01a847995ecbe62fb818203382416f8c86635e98bd627dbe2627985e14797cd95dcb523a265731b79d456f8dbe261e85265f25be314585325f747530b79be11d3c7522b7874d95bc51e14a996995acb4a2d48149959c18216041b701b88da7e181b5958c05e7be655f03680ce28e655b3248c4a924a55701a9ef92fddf9e23f808a1594bf32fc8bf63556553040a54f41c8f3d837c78e837654b3a688462f383ba88d8f9a3e0a0da45483e61fda5471698ebd950cb1a3b88ee632c8766139653f36f86b5935c07e0a0a4d594ec6de1b29ce994dcd8a2498a3594ccbd22678d6694bc8ee27e652b25b8c6e0228901946cb520bfa07e9468ab50acc2b205f804d949c34a21a843a10a43a33898cc639b42fb2d181220be83a1948da3e73c85b6796651f15f858a05d85f966ccdb266c651b38e833a945ce860ea9de70228c6e25b88fd778ca36090829976fc5c602481e9756dd5a1e2878e4eb5d5b4f4879e54e5d171ee87921ef9391651dd167489cca1429945745dd1613c85226565d1766584f6764594b11b846a11c9d167789d5a1839dbd64ec02200f81d964dd93a147850614d993564ed93a14a84fa652593b7799939944de0674e8592795650f0208149942c01600b8309941c4fa1419cf1940cc7e12c64ff39a9a4d108c43610864fb069827d93dcc8612b5d873769d8593ccd3e161629316c9e1505ec17a8a464ef2caa17593ade2278e87e67705d8785082de401d0c240186f5754c56e7615ce77399d521669d0191cc56e5735e2f34f857d779c51272d5d871959ccd758d4c291c94d1744d5fa595868658c5cd37349d6278b85927445d6316685a273a5cd37799dbe16b9cd1745dd1618086267585d1778a85fe7615b5393aa4ee74586e66d464ef1b886de6ec64eb7a29ba61ba9d051dccb2a1dc64e731f84ad938c08e0c4630b2f281ae0fa4b5f32ca3090fbd59606893290f6c3da2d783ed937ceea3bb8e4682264db21c9f5d935c16e07764d305d81dd933c09a2ae64cb02680a22ab64c7305802230c8306382a0792d9cfa24278f9e2f882022438f2e2d98a21930cb3a0dc64bf81ca4be81e4dc71ac8dc63708ee592fc09e0c164bb3bd95fd825df9a13942730698a5609c56e32f683223898b3a24380ee90f96e28255f1b7c6834610b90f62eb892a28e43472c5834628ea4b726b804d92cca4228f8b162eb842d7eacb3e7ea64af2cf8985875c6061889c45831cd7a24389928318ecd7d7e476875a47610a84260d19f5d92ae0ca3bb64a7049811601363f7024a3f5928cdaa35aa049927c16e08d649b363899e36a8a3633a8cfe2c4a385925cc0e1ac6493334a48f4108fc1922cbaa27e64872bd8b16260648324a822228e647f16b9cdd854c136854647b87f87f191dc3ce0cf842191cc686539646f8d888d991acef652662170f3a2157c4c8460c99f120f1819f4059fe610140130678011919e1420b7a431918cf3a44261fb19f8c5687e8fe5917c07e077643b7c4a43a8b6645b2ea8ee9915c3220c794b1894c346894605b0b38b2e0eea059914c686211a0e27c4644f2bc8af682362bb2e38b8a21ca2ba912c8723b964472bc8ee5833cbda83364430eea1c990fcb3a03ba2657c4c3267c4600b0b5a00990edfe64056437084a3c38f084056f8cde26f85f132119f11816c326816a23542fca8e42f86f13d1cfb63d1643342f9f0990bcdd637495f190acef6596641f907a42e90a9dc590bc59216a9a2990ac59e68f641f73ca41e736642716485ae78264231689e59907c596684641b0ab8351905c09a904cc8612e640f216a40b210885e53a64070c7a05a87264032ca8b3a5014ca33298ca22c763ff2cb8b264fe63fb1a193218fdcc7e17884b98fcc22610763ef2fb8bea22363eb0c883718f9c8d22a263e307f9b298f7ce2238996358f2d6aa3bd96ad802cbbe80249db23489d98f1d1663fd50bf42f9001837c3221a1884a38aa1aa83787558efc3c28eacbce0f959c767198e60989a89257c95e56c62d71e3a0fd89fc2ca8ef4e1b3638e19888cd76367621f0eea0f97cfc3e2493cf8e40e43171ef9bbd0c3c316007830d257d442567924e25793b925dcb4a3438975257e3aa3a582ce2f7a3662f08a6a7cf8e3a809925a49595a256583c2879a1e24438f7e3e1958a3739f6a432907e3db8e7e3a0a2c62638cc23448ce233d8aee2bd94aa546843a21a80f64c5877625786a22948c3689f95ad7cfc2ce2f0958e565884a))) (q (q (ReplayFast.packedGroup 6 0x53acc4a3249991535d75622496c2098867d4b8d23e95f8fb23f888924b894c7093867d527c0aa04052e348fa57e3ef8f3a01a81962fb988218f97ee20c96d609280aa03e83565e8829a110523f5f297e21889739472e57a060a5aa15448331528da91c8d17a3b3463b472a0f24b841ef058972e07b96e6969986507bd5561c896ba05885ce0658be62fb85fa17a88325b2844607b8b0604b8036010804a15482425ba863920cd7a22fa8bee2219f3a5ee861a5cd41ef34c84722fb96ca111812e15485663198caa30d86a207b858918ec63a20c4b07365949d18ecb0618786392c1cb0661a48335dd98be18698811c8c83255588325ae816217381962fa85fa17a8d3211b94c659d87223bd96711c8cbe65998bea59d929a1c8a05233c85561348cb248f9be1531c8322fb94ed20cc1625b4923e6288bee535883e20c882653154d72fa8bee53a960a20894d553acbea2fb881a20b94e95b9c16262856d32c28b0e5cb87755b2cbee112523f2fa8bee2204697137803630d4603625889e61941632c28bea2c38bee1ff8696058848a1be870e555972e1dd860248f882220994a5180cbe62fa8b0e2fb8aea221823a5ee84460a283a9058c1621ff8bea2fb97b605897ca180861e18397c65f897265ef46971a587fe5aec48a5558bea2e6cefa55e488b83c83a91a5c1621ff973a5f28bea2fb861a5ed41632e6816216385ce11d87fe06585f21a596ba5b2469703886c295f8fae3de8b0e2fb8aea605888a1a5a3aa5e84b9b05886c216385ce95f8fae3f187fe2e68be62fa8bee221986a903863a6208d3e3649726323978e5fb463b190863a5d5a57a5fb4b9b05886c216385ce95f8fb23f887fe2fa8bee098888619f883a2c198be7ca9726060980a18497692c1c622185976a95e9809058c5ce11d87fe06581623538b0617c96d22e681560568bea2fb888696a9f2a5da861e5dd56d35b4972e5b9861e7ca96f15b4cbea2fb81825b0888618696e52e6c5ce06584760588d4e1ff806a1b0858e95f8fbe7e285f22c18bea2fb8b9a06088865b489ce5bd861a62d56f7060976d5b4cbee06e8246093844a5cd4b9b1b0a57e3ef9f8a01a8be62fb8b9a06e8246093844a60b97352e6c9b627389d26309de602298c62e6893223f8c0a1624b9b9569f2a6324b0717387fe01a86c2163a57e3ef9f8a05896d62c18b9a27398752e6cbee5b481b92c1c156056a5aa5d5473706585d315a85f1058cb9a61f85ce2e685d205886c2163a57e3ef9f8a01a87fe2c18b0a2c38bee2ba96d65bd81ba26d97a2111844a048813261d89ca8d7986d1a5c6c21c586fe617988661587e61cd8db21a556f72fb96d3091844a5e845d361f85d26054b9b17384761ff81965ae96ca17c8b9a6338bea2fb88865c998ba183980d2e6cbea2fb861e2e656cb2fa8bee17496ca613861e22198355b2cbe62fa8bee221995660d860e5fa56bb17396ba180819611d856a17c860a2f98bea62f85fe65598095aec7fe5cb4b9b22198b9222d72e61a45cf2e697162e6888a1ff8be62fb85ce605972e61a863218997565f597ed2e6c88a1ff8b9a5ae8be62fa8bee22196ca180861a18397dd20ecbea2fb883a20d881e53a56cb2f98bee60d860617f976a5f598095aecb062c28bea2c38bee2ba971218088865c74b9b1738b9a5e297312e6cbea2fb9726221970a1839721222d8665ae8be62fb96d216398665c696ba1b09706017847a3eb8fc63ec8fe22e696ca0388be62fa8bee5bd8d3e5c98d925c08c8e156867e224974a628888a1cc98065e3c0ae116574b2fa8bee20e883652956f75c698ad5b4c24696756cb17b85ea2f98bee5d2816e090823a03382865e385fe5e556bb5c698662e68be62fb96ba17b85ea5d2816e5bd82425b480ce17f96c95d2cbe62faa492655a5a25d285fe5cf65a318186125fa649361386065dd56f72f98bee05ba4915aed71a619a5a217597325ae8be62fa8bee655970a18496f6060a589968d71a6198b9a17e817696865ab2f98bee96265a32f98bee62b96de5c998061849766962c0ba090571b619971a968a589969c89662565a318586225d98be62fb823a0a1a57a5e3659f095a58f08e9765962d8669629719924c28260b447f3128c92924847d962cbe62fb860a18586225f7d7ea5d297d7033816e090578b18586225c2a57a5bd572f2fa8bee221549f5c9855548fcbea2fb949e48f95515c1cb9a5cb978a5c157b722197d55e2d7ca5e297c62fa8bee22186025f5578b1ff97c65f285ee365860a5f857072e6972e5f197062f98bee5ed978a5f7823a96257df2c38aea10f83ae5f282825f7578b5f18bee5e2844a0a1a58b5f297df18197395edd78a2fb97b611097db0a385655edd7de2c18bee2ba978a110828e5f689865b1894e556572f2e6970617397d15c9cbe62fa97255cad7be18497c95c9cd3e32c8d915c0cbe62fa8d3e3278d912e6cb9a17085c65c6553f0609f2948fc86254f4b9b5ed971a96297b65c0848a128849e) (ReplayFast.packedGroup 6 0x39086b996fc1320a965bb08e9a8996dc0a28ba65b334c858996bc8fa23d9f9e0228c6e15958ef19998ed96ac09a12d65a74028759968c16e08b659f0ad86b9964c4d613680d67e6658f0638589961c46611b85e9840e102215884658d6103596886258055cb12285f94f9cb2a84053d74f993d61e995c94f9c7be1e493e595ecc7e12d65732bc8af61dd4dbb36e8ead95bcc0a3098e09956c0ba04f654321ba1a1940cc0a3098e05554ce9a3a595510d0c76e1df83421ae64b73208096545636f0c7a36d924ce4a3bb648731d8c7a2ae59b32f899b1914cb2a2cc9681908e43a553641b34c857d8bbc1368bb641731f84b9903cc0612d63e732184b58eac86621396598d5cdce1a087258c9cbe62468f258c7cc6e36762cb8b285658bdc84e5ae62d321b88ad8b2e2d205049df35481aa27762b307c8a458a6cc863826293119871d89fc1fe0ff626f15b87f5899c016006822d893c99208083f68a68a21889ccea33fa089574cdd637495d1863c8c629c8b1d79ec1c2073804d787cb460bba225739dce679e85ae1649e1d79ede7a1689dd9857cc0a3068d1d82acaf28c9609311c846a1de5f932bf8a761ae87795f7c33a5f783ad7c3c5968a45ef37939e622a09b9577dde4e79489c679657d72bb9f915e8c1325f597a176fc0ba01f81456f8e0da1fc5b6729a8bba420410f47691d6013410b0bfa305000c10a000810d66cc3c68d559930cea2fd651c72e1c78dbe1af59372eb841d633cbba8f9469711a869511fc51e11f43a31e883a1632c3c691458c72f2a18d630cb2e82a58bf0c8a27d62ecb3a857582f2e1982d254cb26254580f2ce980d62dc7fe22b58af149a56d62ac6ce66c58a31b9a571627c592908589b90096a9100c32610058872cea2655fdcbea5fd47ef32087ed108c3321085883035a54161fc17676f587b0d2a2c961dcb2e8ac586f2faa091120c45612050df01b90dd61ac71a905585f2908a3e24aa4b5615ce4638fa08a8128ee93c9ca6e3c9584f7da8be23a6a0160f18ace43258372ed982f061a26d605c72e1c78dbe381580f38987a639b580b10c83320eba03283c57f729c88c62d48e322c757ef7ae9a4e2749ead5facb2e4ae57e37ae86ce7bc57df2bc87795f5cc22304975634757d31ff88b95f3ce3295d57cb2308c2e3048b462aba0720bf8e095f1c3862c757bf6d49bbe1b19b655eecb562c757b764d99455e8c8c22318b4e26057979219f515e2cd1215857835dd9df616b9dc15ddc5921689e415dce51e17b576f2d388c22318d167c3576b2fa8a72231972f392972d5d9c8568c7575b7939b0a1819dfd5d5c8c223181322d389795d2c8ca231a39d25dc8c223189755cfc3c2443573b2d08aad5cccb5229c88c638e972f0ce8b1d5cac33281057270d2877d5c8c86e7f8571f12285655c6cb4a8dc57170b78bc27f757132d4a1715c2c5ae78d49af08689ae28e47ef2a989011fac7ee2dd87e95c1e41a0ab80160c156f733ca2f5443cb2e4434d373278d3630d56f306096ef34f8581241c09631e89055bac01600682415b5c57a15f801a5b556e7030813d5b7c02207a56db024a5015b5cc0a12c56d305d85795b2cc7202484b15b1ccaa1364603180889205888095b0cc6a34756bb0f1a1c958fcc72153960b02184b120ec54a20e54f33ef8f3a03e54db3ce8fbd3eccf023be96b12c3c3c283e4b070aa869920eccaa03084e1058c1622fa8bee2c187fe221883a2c28b0e4728fb21be877520ecbee20e94f2219885253654f32fa8bee53c884e58f556f32c84d953ac2ea89354d713a975a5ce8526148977217396c12c1cb0605854a703384d550cc28a22e541732c8da93ecc4ea61a989a13f852e14c8fb260252e35f4986613b980548fc082051469732a8695472d89e4b8923e472985d4b8d89e13a97ca5f384fe14b97be17396c548fc4ea13b851614697f617396d9472c4f214884ea62797ee17396d5407c0c21374fb313684d632a80c25bb4f1303084d52c1d8966198b0613f98052c1c4ea619989614b85325b798aa173c0c207bccaa137416316386c205881ee2248b061738f1248f97664b89866625867e4728fe61c6901e5e08fb23958dfe1f882ce55c52e32f98bee4b851cb2c28aea47252e3505821250c523f07b816222e81622c18f124c4828a05881ee2c185ce3c4889216398665b7867e3f992e2407923d4b8cb063ec523f62586c22c28aea3958e821f8871a0d89781472ce823ece5923bd95753c4cbe62fb8246961a58d173c162173819617e85ea7ce8162173819617a85fa34c8b0607b889216386c22f98bea472923e4b88f125c09726364972a323a57e3f08fb24108fe2531987a3128ef63334f1322497e2620a57e0938f114b8c58e472923e2f98d7a55a523f2f98bea2fb94a6084956d472c8925ce975695f8fb23f8960a19f4b0707b8162173819616386c212285fa17a8b06472923e95f8fc23ec90423f892e25dd975a5d594ea5dc8616535854a5cf560b09a976d)) (q (ReplayFast.packedGroup 6 0x7ca5f583cc22683c670f185874d96fc0ba92763fb0f3841d8a3c2d68a398758cfc3a68cf839d8bbc5da5b248e30b8a70e23861634caa3fa4c75e1f31a8e7238257df00b803a08d57a310f88b5545d51610f813298d97de8bb839d545d51610f97a2787832e0cd9e7a96f5e1f10fa0f5545d7de10f813298d8c16008951604c8b4e7d48b1625e57df10fa16207c813278792c211a84720e7a7925f782fe489927a4999f124a06817119846a1545e1f5d59e1da03d28649f92ca49aa43a48a54db5368481787c43e04c9e1ea039e7a0cda0f5a04c182162680f10fa5bd856c43e856679f159855603084e5702e79e70244cf19884cd5e3cfc63de978e2fe8699953cc46252800295388d9a02e57a17d84a9a01cb2a57c608f10d833238ca08d9ffe08e2bca7fda00cb529ffc3ae0e980ba02082b19fec0869fdcc7212d67f310d88b59fbc4c254d67eb06085799f9c7a29f8c4c21959d659f7ca7a29b83119f6c4369f467d736f86b19f4c86a22d60f30cca03210782a20f3a0f19f3c3c60c9884610165ab1c6a5a99f2c0aa015824a04067c74308f920f6672f02e81420068235948e5229cb4ab32d18ab19f0de9a75186c67b067bf1a1878a75f67bb1e284c21a19d7d9d8cbbe9d8638f21b8e4a2d0a38d9edc4c219367b3385973a38267af147a5559eac15a06e67a773b9d221419cbd702dbfe700853270267a36d586da74a65239e8a52216a9a699e8c5b616b9a3d9cbdd3e9cba5219e7e79e1478516722679f7188526714679b7e690b9350cd4215f67970b291119e4c33210d9f512b6d0927da8ad99e3ca6e29d8e15847ce261e8a11d286cac628690813bcce4a3bc4b77392858a3508ee12dacb16107423f2dd8b6a08f84059e2c94a23667871d88b5d9e0c5ca905677f1ab86b200b8c1e139677b0f0a175848e1220f398099ddce328c54d4735185819dcc43e66463b38ec87259dbcc6a34d676b7cc8ee59d9c34e1dd67630b391119d7c3c620883fd9d6d2769d5c33a38ea0919d4c7862284d03343a22d33bcd0233ba0899d3c02a162514737d8b4245143a32cc83a160bcbae60b58cf2c998cd76fc28276f658f351a58d18ed1c618e64c7011a4c52d9ca522d960c7292a0c50d1c33e0d162d70c8a2d542ccb2642c636b392a36982bcb2e82b507b2929079298c06229862cf8b38eed9d2ce1e3b3674735d8ecd9d0c7069cfcdbe3855f632bb9f61594cde2594673b33d8e859cdcd6636b673317da57a17a672f16c9a11996e41299684b99cacd1215946b729e8a761ad50eb1e790e99c9d6f6159671f03aa71d9c8cb4281f671f1e783799c6c03601088c608b8a39339ccfa3398c35989c48a04ea625268cd6e28189a296385f58edca728ed6717363a705987df7a322a61e24063b38ec871d997c33a997629311ca2919c4c54e36b670f3d790699c2c0e20ea67072678a3d9c0d06243f66ff7e088dd8dfc3c68df66fb12885f9192c3fe192a11a3e866f7392886e3bb4adb0808ad98dfc1fe8df66f3267986d9bbcd8e61766eb2498a419b9c85a0eea2359b8e08681262e32bca2e19b7c2ce2a366db06582a59b5c02201183059b4e07a2ae8b3e7e766cf6158ee59b2cc7a54555230af83754f0d5224e687ba4f055231ef87ce54866c70178c5612166c323494059afde7a0a447ef02787ed9aec5b671947cb32289011f1c2be82a47b31ec87c61f2938d9adc1f20a866b313787799abc47211a8781805df6a80566ab0afa1e59a9cd6e17e49572438a4a255611f0c9885a84766a331e8c7681c616b0c9885a85584c285a669f02383099a6cb8a9a5c87a3b965ff345a5fd9a4c0e20a9668f0c984059a2c2be8c1668721b88b59a0c12e0a9667f0c79f260fd667b87f87f599dc0ba013667386183e58c3e30e27f666f04b83ae99ac56615483368f566672f281ae0f966630449e7a0a7665f2218775996c8ee2ae665737c8dc9994d0ce40e57670f19765993c1a20f9664b2c48ee1991c1f2065829d8c6ca4a8c653e72ef93e5990c2be842663f90e945998ec8e625f663707582a598cc16e0a963433838baa2e2a34223b8c7627e634b8d2904564acaae64aa07998bc0d22c762a7069a2a6631662b2348b2a2ee8a85989cd16159662331e88f5987c33a8b949b335189b1893c2022648bc62f883c62088e9a0ffa24e3e68ace420661b7b789d269866172bf8ee1248c8c6248624f2f8a24d984ce4a3b8624f2648202293a24e0fd8ac64208f99983cd16368660b2649b6520fc83e20b9635981c72e31d9815133c65a5464117013913e133811608880df24a80dd980c56a17a65ff04d8985813c99242490ca2b1a04d97ee5fa58e883e59665fb208885659d65f73638a3d97ccc1630c8e0997bcc0a35a858a17c65eb35a8c8617c65e7024a3e58d1cc068d165e37469e7e1b49bb5977cc1230b8e09394cc2230b8e5286365db15499ae15965d71e895c1974c01607865cf05ba5c58acc90a8ac65cb90e9629971c0ba08b65c31df876e) (ReplayFast.packedGroup 6 0x34bd0da06881aa5204c433999c2d125dca61699c31019c58ea54a9560b98c423d78c7e0199f8e01480a20218d2e1659b3670d991a098906a7128a824d38ab62cf8b4235c8c1a436931a1258d1e70b93433999c3d4c6d34206b8dd64c6534337592e5436d34206b92fd41acc7e1c4a4f635c84ea309a56e3858e563448a7ea579c3d34be9560b98f5e310806602180a2014a95231f858e67d98d634b9a061c4a4f635c84ea309a56e3858e563448a7ea5799fd34be9560b98f5e3108066028858ea548dce34b880d3d7cf5e67885926774f5f16a85966fe4c4367c859670c4067163a95231f84b213aa4161b0a956a5386fa01999ee68199ea36c8d2e7e7a2ea24c8a7e34599fe3108e663d78cd934bda061be99ea31f858e7e399d667b99f601d8a823168f167e9957e35c9a0667d99d62a08d2a34b906a2ad8aee28d99fa2958a4a4d1506b4d38a5667e4067a54858e9058c7e7e3a94e12c82e61659c4a6cd906a34a9c460198a7e2a0a94941ac58e31f8d71019c2e61659c2e1be9c2aa548c7e1639f8e6cd9c4a1b08db2019906a7e79c363168f167e989ca70e506b13a89323459c3e3108c923998f5e33442e7a55a9521639c26679859e7159bfe31f9f8e6ce806635c8d2a71aa96271b82e67e79f7a028a2ea24c8d1613aa41629f9c621b086fa3108c927139c523348db23998f5f43f90da37942e71639c561679bfe31f9f8e6ce806635ca96271b8c1a7168a82a59934e06881aa7e9906a3d782e657886e671442e71b086fa0b982aa713696771b9c5a316859e6ff9c561638c7e7e39b3a2a080662ad8b3e2d0a96690586fa7139c523c59fa606a81ae39892fda59cc5a31f9f8e6ce8a82021991e20386fa1259c4e7148d1e3c59c62252957da58cc261c4a4f6a53a56e38584ea02880863958d1229f9c5a6479c62a57cc4625288dea56e702336695716381e5a54c58e71981e6a51694f1c4a411a52e2ea70d5c6771985b21699c25719dc421659c65a51d9e6680859a6785f1f04b9f1da50df7a2ad693f0b39bb5a4ee14a22868e720883c6a3963732d28e3a8dc636331888de8d88481a4ddc166ff84f664764cf028a4cda4cd87a2ec9f6d816c82e1e6a059a4bcbc20b3882244462538948b1da4ac90e2948a25a49cba28c049df26489dd853ce328534eff3bf95f9a48c65a228691f0b38a89a46c85289b69172438f0da44cbc29b7645b37fa0798b3e45a8b3690f37fa72122ac7fe22a690b00a81dda41cd1a9e2690335e8ecda3fdf6a8d668fb2d4a121276cb3237489d9862c672862486707f88660ff68f719888a1a3ce37e7f5a3bda3bc56e70c68eb04b83a989fc83689f4f972288f960545e732349e71a39c7ae0b5a405a2dc31e1f0a8b5a38e1fea2268df2148d7a3a78ecd886c3ba886678b2d28985747dd1e76384ee78e65ab321a5a96b6c47211a876d6accc469e2400f00380061ce869a2fe845963ac4ea13c85261489ab26b685ce63a48e72f488e627e48f31c086fa1bf8aba23a8c6e23ca2c99cfce3a2d4a22e3a08c6a9cf5f5304e9f519edc6669ed68db90785ea56768d738e9fc1a34dafe77b862a763560720b882258168cf00c803e08d5ecf2349ecda32ce260c988462cc82020f18b66101550b3758de25425ccf679824a64740ff41c8f3e03f572f2fa972d452c336452566f1699ccd574d5d259b8de257668c70ce833221e68c3363a301a2fce3a8c568bb38e9fc5909cd4278b8ee1627e8ba909989e77168bb73c9d3e1669cd9949c22694968b703a8b2e7c996b9a2cc14e64862076eda2067b05d0ba2c86ce1b89d09a2cdd1a1b59e7d9dac86e392a76a7f868af2fa886e3928b1e2e88ee5342ca5623490b1157cd0a126855d8f0c90e29482028f068ab95d8c6a5c450071eb82d64019875a29c3ba878a16e805cac28058f7d85bcbc285b68a30168c422528a82237a702335689f38e877588ae03688a80820c466030f0a3be1fd8196980689b17da2421c968978ef87f6065856a17d6437243a435a24c84e8bda1fe89b67ff21c84360cc84229ff8429a00e80210a688f2f3a79589bc3c289b688b3a6a26da21ce9a0ec68833738729a1fc5f61c385f1a1ec0da13768777fc8ea68c043730c887a60dc464b0848649a1ccd6630d686f3198e7da1ace323bb68679218aba81e89f22cfa2bda18db4272b86e671f685f31b8901a16c9c625188d93d2ca8255f8f4a379685735b8a01a14d29a3c092c9a13c3ba85a496f25ba0c105cc1da05c841da12c02a0068145751c5ca58f46eb71584ee70746db1ba9b5a75186da74246eb1ba9baa1b59bd51bac6ea1b49e99a11d50e3bd9511a10d4123bd940da0fcef64d5683b00a801a04f68377939d3213b9da1a0ce83201c807a6f168336d6807674c682f36c8699a0acc5e1ba807212154db01894da040682731284855e3c73a5e3682313c84853bcc34a3bca81f2ec842d8fac79a8fa681b363a0ca8e160c331b8d1d248cb36830411f2d38922013811e25e6793)))) (q (q (q (ReplayFast.packedGroup 6 0x567a7fe52a83c63a6884e67e931655f95b69f38f9a3e794423e0a0da404a3be84781a61fd951a569a49a08e9aea6bf85fe0988e6a6b098f61529b21332d2564968c4e567a7fe52a884e67e931655f95b621b958e7c4a7ce5628f9a3e78f828369012847951a33288a6510a1e68efa8860af81a61a095a61c7a49a08e9afa6b98e6a0989b1258f98f1332cc4e5679256496a7fe52a95b655fa7ce3e79012847951a3e68f82389832667e9316510a8f287981a60af95a68bca49a5688cca56b59fb495925a313959e9ff94aa55f95b610f97a221b958e5659f129f3958a3e68f9e3379012847951a8c1810a0af93e656c59f721383c666c83fe67cc98e9e459eb10fa685678ce32a1aa3923b959d738ca87695d59c3216a88d646dd6a6b9862a771507b23490795e5cbea55ba926964578f562959652aa8e656c559b02788f950edf268b150732188e2a0c88e9e41849ef41c89ee50e55930c8a71d1d3e0e21d35587136956e32d8eed55fc1f208495ae363a5f62908baa99254af35c8d9d527c42a1098b1a2eca44950fd032404874d4e7ce26a13534331a8e063078d1d342cbba342533703aa1d141cc2ca41c531b8d288a1442e0060dd50ff0f1a67d43ec43a61e50730b39585418c68683b4ff30ee831e83f4f5b56e93ba563944283795953cfc2be7c24de73799592566a01e52b4de756394aa90e9595335c3ba9014ccb2cc8b65313cf0256d4c432afa0e52fecefa56e49ef0b582ca50f498b86c95a1238c0aa25281029188cd9125c6cea0b42e3675849616682e26ff47cb28e8d91129ce6a33642e731ba2bd0b8c2e6125859a71689ee125859a1638c8a0289f7a7e384baa5384ea1b086fa7149c6e6ce9c4e0aa9c5e1299c6215385466479c160d8805a3d880ae3cc8f5a04182e224c8a7e1f244a70aa8db231384ea39984a664785427058c961ce8cce1a68ff243f44a7399894e0d88cda44190227ef87e10b9c49616699d60b99bfd03fc0aa0188c52251a85a09680fd0b9c2e6125859a71884a627b8496169859a353a9461638c727e3806231480928dea94e1b086fa7149b3a71b9c4e0d88a820aa8d5223844a70b9849616684a6647858e58f9c61129d9d6125859a6ff42e70b98942125859a71742e727b8496169859a675858e0b99bfe67980927eea94e1b0870e71b9b3a7148e6626242e712599d60b98062169859a6ff991e1508c4218a9c150b9c9ee12585a616699d616382e63259bfe6799c160248542a539c5264784a671b42e713a89ee3148496169859a675858e0b99bfe6798c42024991ea539c5271b8e66a288cd66ce90fe1c38de50b9cc52125862a2fe90fe44290623ce88da26d84ea125859a6759bfe70582e61508246527991d2fec4ea2fe4c431639bfe6799a8a02199e92fecc5233449ef125859a715498b01d8c523cf8f4a41b8bfa4428cc9129ce66314806214ea95a35488d9125dc2e2629c3631484a624c99d66fe8d4e16389ee1259c4a70c8c4212a84ae026808631c9b36646979670f86e614e83624e34497163931a3218c4212c809212549ef70c99d66fe898a70d8c52129893231084ea353858e719a946024a94e712a37a31c9c3e3998cda43f90623cf9b3627b991a04d813aa548aaa0c34f3f01d957d310cc421c380766cd498b12989326759bfa1638c8a0289f7a12e84ea1b09c2e3cf991a58f854270f9c1230f8c963349c3243ea94e1be8fc63de9c4a70a8db22624f3f70b99d66fe80a21638f3e712a94e70c4f3f6759bfa028858e3229f7a13a84a624c8d4e3cf9c121519c6670fa9463999c323369f8e4429b363ce805a0d893353cfd9d66fe80a21638c8a12e86c27de84ea129893202b8f3e6cd805a0d881063cc8f6270a86fa70c4f630aa978d3cfd9d66fe858e3229f8e70c4de741889ed310c70e1c49b36712957e1c49c4a2a086fa70a8f1670b44a7678991a6759bfa353858e7199c26a51809270c84a68bb9f7a12a9c3e70d870e25285366cd9c2e0e783624e744a716399d66fe8d4e719a9460249c32a539c4a31399e264684ea1299f8e1c38c723229c3e70d894a27b906e4428c4233649ef018894a2379ab229f89b60c4803a67044a713a858e6759bfa3539c66a51809270ca94e7128c4e678991a6cd805a3cf9c367e787ca27b8a7e99686c21be9c2a70b82aa36c83620b88f5a3d8978e1299c1237985464d04f3f01684ea16399d66fe8d4e719a9460249c32a539c4a3138a8267c90723cf9c2e0d88f164cd9c2a25286fa70f8c728de59f316399d66fe8d4e719a9460249c32a539c4a3549fa5678d9d66fe8d4e163808658f9c3e30f9c66709a94670c99e21509c121849a8667ac2828ce59e31638086a539c4a58f9c3e7de84aa70d86c21be870e70a9b3670b8db201d8e663d2894270e59d716b85a270955e3050948300a81d94cdc10600080aa091a33a6a1531b1638c868de9c66a51449712599f1437ca8201b8f1643750db022a35d41ac0562729ab13d7c9ca0999335) (ReplayFast.packedGroup 6 0x40bc3c27cfa1a93d6ce2a3a7a1aa40b8ecd1d7ce9e2128e2a82da0da45b8ece40e9fe640c90121a183269f3863e1d745cf15285cd2fecf5a157a3ae2fe959e5359c62510843e10d931652a96be563833a38e877a1df868220595968df9eff87fa8855afcf5a1578bfa5679c6210d843e4c596be54694d619984c256e94aa21887322239d6d75fdd9a72f86d675f5c63157a3ae3d69c6285f8e2e82a8b5282ca0127bf958a56396be54694d69ee9595804cf5a157a3ae7188b5282c958e5af951a535925a495a01252aa1228679315804c55e8eb8f5a7188b522fe959e82c83f28015c63157a3ae3d68bfa5679c6280da0420cca00722388b57efcd5a2805f2772f86d275f5f176dc84ee6e45c631578bfa718959d71ccbbe6cd5c5f0ce98fa1de54d753596bf157925a4959c5d535c55e8eb8f5a2d49c6e71c9f165688d0e53555a30ce901e0eb54d7568855e2fe959e3d6a3ae2d49f1638e833a71c8cf65469c6e10f84364c594aa03c84de546801603380c203684b207f94d65af8b1d7c5c55e8eb8f5a79ccb5271b84d971cc55e8eb8f5a2d49c6e88b84d971bce363388e89719c71293d5c6380488b9717e3ae8ad8d123d69c5b8c5993f38d8e2e569cdae8dd8da9548c1fe0fd436f818836d43ac32243a50731e390713ddd96a65384ee64f4f5b15793ba2fea3ae5109c5a39fa2b6343951a5688b363dd958a1ed8ff252a95223d64f774ee855e8eb95ba7168e7e34395a22cda2b654680f65108f7652a95a63d99f6a8b19595569c31e0db837a0b3879e56ca8d65634f77157a3ae56e9c5a39f8d0e8ad94423a58bfa54895960f08f75548d59e38e886a7f095a53ddd3ba5688b3654680f6563832238a879e212a0e61a0951a1e783225b184c243a994e405963e3dd95221ca5c5b37394422f3855e4eea3ae7168dfe8d995b29b782ce82e5c5b5108bce15795ba4ee958a0b29c5a52a91122159595716d58a1578bfa5678f5a2039c4f21a88ad712d00a7c55c474058f766215c3f3078e4e6fec6ba1dd5b6b10e88b56acc8569e5585710f88b9376cdda1e4a465603c89222d97a225755a725788b555fc78e71c4de71e68322332e1c6818a0bd313c0626ac48f310fa2fd200cd7e352475704b8449157d59620095b633293ba49692561d594aa313959e21c88ae22d895e10e88f256387a60c88e265109316203884278e8666379951a3da900e6fea43e621875a61595a203884be1574de721083c23a687a60c88e263e0a0da631a1e656982be7ea95a203b98863d987f617fa5a523cce4a7db834a92488f22ec9b6a1df47572008c4e5678cca4ee9256496957e0c795963a6884e0f184063e68f9e3e0a0da4348f6e404875621b8e4a8b49c2a22d8ee62578b8a1fc86821dd8af62038e02510a6aa81e4757565884e4ee831e0fc95b65638de638987a6847958a1d6875654684be1a09c3e621a4c203882be15887263308dce6035c3f0f1884e1fd85fe78e9c3b2299c5170ac86e9248d868da5c1333ea7356fec87222ba44a3bb880e3a9a226361a04a126a79d23cce4a7db834a1dda4922038b8a3a988f28125b6b960842d56bcaae37f8305262c036012835286348032008e7e344898933bcde20b598761e3a431289c86e1df498b546880285c8b4a39f8e327f08cca4ee925a495a8763638cf63388d9656b898a198959e8da958e55b879e1309d963ae9d99262d3ba568951a03d95b2289963e94a8cee569898a79c4cef54695b24eea29605280c294294420b39b4e6e484f26da4a276618eba65f480333293ba38c88024c58a2603a80ee546971a5684a2733b8d76200931633293ba496925638ca0263618d8e35f95a281495ae2cd958a24382062948a26425909a337907e61da18256c8cc25e3cb423a24cef200931633293ba4969256a1aa30233b95a22cd80ee6fe9c12822958a37d95b20b598764308f2a8b0958e21b88765e3959d6feccca4ee88024c5a86a38c9596495925a8c08cee56888163738ce23a28aee2d095b26fe866a70a94aa21d958e0c8879a70de93a2485c2b22488160fca8b621ea2ae5465bfb56c93ba567887252a83de5104cef38c8b4a33b8e89200c80233890073618da9200d25a4959c1240188025679596562880e6fe5c17764851e7595bfb22ba2d221c958e80794a9200d51a33293ba56287b622486622009e35401ccca4ee925a4959bfa5678d1287a8b4256c900615980e2704958a1eba28d704cdfa37ba08a812a301401cdce496925611d8c86401a08a562a30235fa0516fece3233288923448e8a2d0895e22d88ba21ba79e1c4a412005812613985616cdcb262a34ccb3328e3285fa57631a8b5249692562faa77644899d68099ff2546958a9e38d8e36f95966c8958e0ce877a5cb80da9e65b231cc84c21e286865e59d7d67ec6627594ccb56599fa495925a313959e9ff94aa55f95b62138cca6cd958e0ce8e4a1dfa4923b98cb2363a08a08e9afe39a8e626c88c6a6ca5b3733292564968c4e)) (q (ReplayFast.packedGroup 6 0x480cd7a214843a480886a72c520310e8d7a30b804a30880361af84e649f9c8e71e873a7084a174c5918a6aa8a1610da08e0128c2e63a87321af93164ac8c2a0108c2200d858a139823636482064339a8618b9a81433daf66c0873a6b14a1763a90ce2859aaa1cc888e22b50cf4c58a1600d804208c92b25f3a77634390ce460920208186666b950cf0098036051918a49192a608080f263b4a174c5802628590ce5f3920a48b880e1c58b529dd8d0e8cf522f0098a16482a94e4c5804207690ce5fd9aaa5f3803608c98ea229838aa1a8d9630a8042160804a30b87321af80368968842734520b43397f638c9aaa2858b522308c2e30487fe385920a22983823b98b8a2ab520b6aa80364c5804208c98ea4ac87fe0128c2e1cc86be48b918248286860819a8d48be01e49a50cf285a18e6aa98ea1cc93164ac90ce801521f3438145433cc2e30a8eae3a6922e010804a0f597361cc86be2f68c122299a161ff8e1649a868662387f2622a3b640e90ce2f49fe6264a2da4875a170098c2a0108582076a94e2fe9a2e73d9cde1659a15285daaa84d8e7e4c58a162299c5d285daaa5c48e9a63a922e5cda18e0128c2e1cc86be28587fe49a86861fc9e827a9903a1b98f8e7f983e28b691c1285d712010804a39f98ea48b80364c5823230b87321af92b20098c2a30885820768d121388d922859dba7b19cc61829ded285dea26bc8a167a75cd31cc8c2200d84e20098c1212ca8d22fe9cd2731c02630484b21cc8c2200d84e21ce8bfa68b9cc57b1dd6e1cea4e976eddba1ce9ec548bc846212922d717cb5200980363448d0e05183ad6aac1524a658eb63aa8be49f58eb4c5927e2d4802630880360ce8e3a80aa0b205184de71783a95cace9a89b53174ac81524a6843e0098c2a30b804a0108c22304803622ea24e491a5a61af927e13893161ff858249684b297b87165ca922a090821215b86566aa98ea6b365ef4ac81524a6843e308a24e969804a30b86be49f8036138931622e87fe4968c2a010858249197124b4856e35e86563649dd54c5d2460098c1249a84b64c565a72d48e3a80d95a2717a0b1893cb528c58b1a23c618f2f391f15cdc3c60f091c1275ca4a275508738ca695054e5a648a815222492b22308a7223191b62d497362648efa4b48e325cb927e8938bc646297564a9a6962928b8a27592ba5ce91f20af9fdd275cbc629a88d22c999b242190ae2758eba2a157375cd92ad6a6c2bea205737969922a47c815246d83c620888924ac804200da18e112823246282020ff9a9a5cd9f6a5cc904649f88829dd92461e5867a228618f2d48a72231975697b927e5cba18d97bcbce224802623287328b69fde8078f9a0af926a3e0a90e8ef8efa06592d28c38e329a665a705491b625da18f3be92d17c7c2462f689b62648bca63181a60778f7e5be90c956bc4327c749770cc97f5054c1522fb89760c6832247c83c249f8e3a86392ba4438dce3be92d27db88762eca49210b877e8ada58125dd1f225d8c2e4ac81520d58892009804a4ae8efa2d092d290486be49f95ae37f8306201926a0b2a56f1a19ba956bce322d08bce3a683c22f688c281c8ab639e8b8a2f482be343a3024aba1e64a98d76292a04e3df497747c83c24438cca37387c239f8d12491415348a92b205489764a98a4a56b41534ac81523e8909e3e683c63a6a5a656bd2ae56ba56e4ae55af0d588c2009804a2d08bd256ba071974c66a22865a72f689922f190822b18212288656fa4b91f1863cb4238ea18d93ecb4290464f737fa115572c7fe57261172d1a1157a2c6867a257bf6d497be1b286d274a64cb153a7f9925ce1684d646706883ea918cf7e40aa88990cc43a9f4641338e8bee0d2a18d690cb268784b972e88b962c75a2f68b85aa1679dc968bda421649a2d901cd3295963d720796598ebc7fe2fe639303da1d1753dd4e5ac4ff32ce87be3fc5e7735d8da5753cf0259d5a73932a7f5696da5a3978e6278f9d2216a9a51696de7669c8e6a74a85aa6965a7375385aa69c5e7779d8e6a7914e8f35a8e8d12ac09a1c384a98d9cc869d050a736fa7d67df834201290a564cc8ae22e828a266c41297149132438912266510b2c9910a63358d709398d541dc16e974a49d255c90e2348992255907628850ef0f08b3623481a60b390ed64bd92e3ae99318d2c2fe8415a1f6879a3a13c9a0d8bfce7e8908d9d8bccd6e369490397b89018bae49612d62c36508502730625b154a3d61595f1f0cc9f1d871c22629061b33448dad869cb668b6517b13c9e3d219d17a21961833a7a0c580fc3221a1a03d845c2fe2ad60ff0bfa90d83be70a93e516b45a81b144dca56869495b03b8b320c7895a39a9135838ce2a217a0c582ece3a8c4601321da49144dc202294890e0c7913624849db06989d9566d59a896839d6ccce6a3989b317cfc46a1198555741cbc28455c6329a8ae15afc41208e558f62094d744ba79952ac3ba44353171e286869ef9d0613b9e21) (ReplayFast.packedGroup 5 0x4628a4e29f89920548bda30a8c2e3048bd638189da3a68eae2fba3b60ed9b664258a220818dd26cb4a234ac81f2288890e4a9521b4ac918a293804200d89da460c87208d949d2dfcb7e4ac804200d90830fc82324628a4e6a74b7f3b181524ae97ca2d1922a2e38b7e8ae8e5380e8e51276d1c246089da4864ac70fc92b22f68c2a0108036162824208484063e68fa2420909e2b197425d3860a28a519313086567554ec73b18f024a650cf10c833283d4ef32d3972d3b1c1524b24e530cc8e513b0cbca8a94b67075a855286cbd25f248e735b88e5285c1968ef498b21d8ef11afc8767db834aa0743f71c0a2b5054c6be38ca0263b082461af8e32054929a4ac8a160fd88729128bb2262927e46d8026010803605092a603b8236081884263d498b01080360d2823610b43f746d8e322fa82460098c2200d922a0f182020c783f63e78f6e2868d769bd927e2628b222d284e69c781425e29245286d22a46d831e0f182020fd8fa24278a1aa4aa02a4a94a1b46d922a0c783c649f898a2118b4a8f092a51afca1646d91924ac8ec24b48e9e0918026010a18e47c83c21af84422869f1e2cd97ea4ab92a637f8aa91afc1522858ec24648b661afa41249f4b6746d91f24a68246009804a01080362d08b4a4ae830a05092a60b380ee64298fe1ff895e07681a263446bf3b092d230b804a1cc86be09192b230a804230880360818d7a364823613990cd286ca1646d8ec24ac922a0f188560c79766286927e80a92a68f08ec62d951934ac8a163b092d246d926a47c83c283790e649f8f7e3e19f6a42d976661d922a93e92b93b0cec24b491f22859aaa2ab8c2e012973646486ba48b51936aa92b2285918a2ab973621ba432009804a0c2804200d824222b87fe6039192488884e48a522330a8042162988a48882ce15b9b85622e7624ae519330a804216291925efc84e084856e6b54aaf009804a2ab9fd20c157372859aaa462a18e46d92ba0b3927e210911248a931721c9b6948bce3230b8c1221ba4961dd520b1e386866e94aaf38c8bea2308b422ab8b8a3b9a44a21b8989480d7be6d486ce1b5a7a13b0c1523b09299286ce2a0c788560f18e9e2f6a2c68078f9a3ea926a3e0917e3b38a1a48097ea71892b9480c8c22d08dfe47ca6aa2ad4ec34628ec23088c2a36480424ac8d7a21480364808242482922e6c988a66c6522f30a8042162922e78688a6783522f1819e6a2299e5d482cd7a30a80421629aa28759c69))) (q (q (ReplayFast.packedGroup 4 0x6589da4ab89922b149db23088ca08f455f4c58b8d08fcbd227f42333b182325d592b247c92a62438b322768ada49f8ef64b4922a0c9884638991f23b1843e4ac8bda084a7ce7c4823e3e6926a83697d289b855d2b6d2b23b1823247c89da48a97564a988c230a804230880365e8881621b92d216282423648e9e388821235ea0c66b792ae15b8b6649649db10fa7d210f89da286c87222d49db49f884238997564a988c24b48e9ea37a0c645b92ae8368b6689b8bf908ccec608c804200d918a10d8ada08d8ec610d83324ac8c2a0108c2200d842a1628d9221a82061398b7d08cc9da4ab918a3b181524ac804200d823248a82022864b8f3bd92d1286d22a30b8c122138a1a4ae8e063749b1e6a988a66ca4b7f6a09a8618b9aa12b6c04200d9181276d2b20108036276976e2df83f208c83c6009804226d81de26491f246292460698a4e0808ada3d3a1926724b7f4628b7e2768b4e009804226d81de3b1815230b8c1247c922a0698bee3948b8e5f28e064ae8dd26814e53394842321c84212dfcec610d9229276cec64ac804200d89da10d823248a802601089b6077918a293820267481a647c4a2335da6f5276d2b201080364208ec62df92b248689b6) (ReplayFast.packedGroup 2 0x4ae49db157918a47c823246d92b2009804226d81a629381de2768a4e0698bca26483c22f68e9a8efa2a63df8f86353a04e4328f6e35d8ace36798ba3459245276d18a46d802600d81424a980ee638455f47c83c208c91b63b192b23a68bce83e92ba157922a0c7884e5ae8f9a3e0a3be)) (ReplayFast.packedGroup 1 0x8cc23247c8026010855e27692ae08f81da35b91b60f088c2232a0fa4ae8bd227e423f0f091b623088ca83e823e))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,9293627408785417),(3,2827650085528826564107),(4,242125811912511557938190854),(25,14041632284717),(45,7730642480910569479),(52,32130567823),(55,7294592625479815),(63,3840672102620681),(66,7506732205027985),(67,3283766948358286364),(69,979322498721404693058692),(71,1857435438436982527108),(83,13766483845257),(84,33474315835),(88,58550957),(92,1589307898742986840708),(94,2309849960698873192589),(103,10946604494760974),(109,923708835992394799626),(121,27425579149),(123,31316856454),(138,14246448278667),(140,27700032059),(142,27690344591),(156,4902630611648519176),(172,3500503850672786564),(174,12252775786643),(184,22859012653),(185,16039071025805),(188,566865395950370757179675782),(190,7505286945907333),(192,23380884732441),(195,28501422229),(197,4400728854022599188),(208,8672011196655782),(209,3735817413583510660),(218,19248976242696),(219,10033596720490504),(220,9859951067148820),(223,31854777994),(231,21515020424),(232,13237654550507049),(236,11056284949046301),(246,38125447180),(247,4087232486191633),(251,11839092570637),(253,17136564397737),(254,19662099985430),(255,19662099985422),(256,38400704017),(257,10066995192540174),(262,6730611074864262),(263,11016497343630),(264,17549412349081),(265,13078217176206),(266,13078217174158),(267,13078081645710),(278,10351222039006726),(279,22181617672),(286,10277415978813956),(287,2003297548416342053),(288,20075359784997),(289,10280715587439108),(293,10774465702553106),(297,24753123389992),(298,13011110677141),(299,15692245061797),(300,15691170269828),(301,15692244011652),(302,15692245060228),(306,7154040715702963204),(307,23129522737),(309,24471752326),(310,30917873831),(311,30914203270),(312,15829951401606),(313,30917873286),(350,45176458),(351,61429931),(352,31452124810),(353,31456581261),(354,61429386),(371,61165193),(372,16241059239979),(384,58550849),(398,1552287851583564167184),(402,1984367668499070490),(420,10770410850248210),(421,8530729735639207),(422,10774259140945426),(427,24474904210),(428,32528492723),(429,28367743155),(430,32527967890),(431,34273574542),(438,8597929985124405),(442,12941583733285),(456,10106658568592446),(461,16241059190285),(467,1126370360937509571610),(468,4402208448917826077),(469,6767034683175561),(471,4472477100293661),(475,25549431974),(476,8326479100442),(492,6344752280928825),(497,33193800213),(498,4584082397618343054),(506,21586252686378),(507,32935873173),(512,8989226488927402),(524,31988207241),(526,31320526473),(527,17479191789087),(537,26336613381137),(546,1021823418201088482419338),(554,13288407915168),(566,11406618723912196),(567,11406619797654020),(568,1108698586738673324548),(569,14664816235181),(572,7613109953178769),(573,15696548434117),(574,14595962014340),(575,15695473642116),(576,1958964694746928321668),(577,31865277069),(580,276136581428261460399113226),(584,9856648229432337),(587,15833181032070),(596,1876493624525753364),(597,813190783305485917192),(598,2182562408059122193),(599,7470928281763884),(600,1173420042735280538865814),(602,31998186126),(603,8741766837915785),(605,17556937981593),(607,31191304328),(610,17555458440846),(614,6731298269631625),(616,15145848887948),(617,16247378221195),(619,27835048587),(620,14183645927050),(629,1534008740051973663),(631,5984022775561738769),(632,4511953607518947994),(633,4511953607518925965),(635,7471479485641237),(637,1182781566487173585507460),(640,31729223820),(643,16448427742887),(645,38154827293),(646,34276196511),(647,11759150178276422),(648,34276208239),(649,8988945826008214),(650,11759150042745870),(653,31998186694),(654,27836124302),(655,31998186638),(656,31998184590),(657,16383071587470),(664,3524013705142281),(673,11970670340647492),(674,11969020535539732),(675,11970670340647444),(682,32805067465),(683,8989154671952536),(684,16797136153241),(685,16796599290004),(686,16797136160916),(696,7786378383466204182),(705,10774259140945429),(707,8326480673305),(727,32125832847),(729,27566103185),(730,13696692466830),(733,17555458446986),(734,7786519121491432474),(741,17281662946454),(742,34135376424),(764,25028546304044),(765,8178469798251177),(766,88108),(768,276136600307031751799606276),(784,576950709993818018034710),(787,22279223282185),(808,8213862748890262),(811,26757124263),(818,2994733600485910),(821,1587452352362983956),(822,24755145314344),(823,213845),(825,8530729728574626),(827,5849088813593),(832,33472999065),(834,2093335253306581512),(840,24472539303),(843,8739762410117645),(845,4530145099213014178),(846,8425243860378778),(848,65886379),(849,27291375242),(870,62509165),(878,34157226730),(881,17549015738547),(882,17212950832818),(886,4263158111562269),(889,2995146326817305),(899,33350330548),(902,34279889606),(927,65399016),(931,8530935482505890),(944,1948375090130596881),(947,13449173917031486),(952,34291182830),(953,34291182782),(954,34291178686),(955,34290130110),(956,8986473002528409),(959,17066622747188),(961,7009925527627107332),(962,16862759955090),(963,7498148007314492438),(964,24471752329),(965,2999707120820720249348),(966,7298155903778819076),(967,30914203279),(968,7732335187937758230),(969,8670639898856598),(970,221977),(971,7588219999861902358),(973,203529),(974,207625),(975,5553685191754542645),(976,201485),(977,150285),(978,567765169637493801232900),(980,146193),(981,217873),(982,2291703160174832157),(983,1885175847345810840073),(984,3588920376148969138697),(987,215833),(989,5851894029242888),(990,199475),(992,213789),(995,219933),(996,221981),(997,1173121396163755545),(1001,19731230257200),(1002,221983),(1004,66711617),(1005,203557),(1009,199463),(1010,217897),(1011,217901),(1012,211759),(1015,14960925614296078),(1019,4829585862192536068),(1020,8322178365977),(1022,213813),(1023,215861),(1025,66965735),(1026,211767),(1028,215863),(1031,30914203273),(1032,204601),(1034,211771),(1035,2291069634781395476),(1039,222011),(1040,208745),(1044,1425428734569365018),(1045,222017),(1046,14661582138504),(1048,577218187782886807322134),(1049,187205),(1050,11406962991569417),(1051,207685),(1052,4472477100293657),(1053,7262022546824845),(1054,850138490570293909512),(1055,215881),(1057,8989228222475422),(1058,65392757),(1059,217933),(1060,211791),(1063,217935),(1065,2263949553398381890722),(1066,207697),(1068,1071787896534284404744),(1069,215893),(1070,1163827537165161588665478),(1071,1071571583011455788052),(1073,7444104811786046486),(1074,7444245549811274778),(1075,27019522705),(1076,215929),(1077,201581),(1078,16313948932745),(1079,1081101620936058874381),(1080,5552520602782034452),(1081,19523452548121),(1082,21320097878553),(1083,1533938094405071377),(1084,11841933744778),(1085,1792762621681473227908),(1086,8985302345266321),(1087,1587346799245663240),(1088,203625),(1090,785376304128700459016),(1091,7982875423769),(1092,3241227008094740),(1095,17557075361937),(1096,8989152118129817),(1097,5606776901844112410),(1098,1968078748044876128906),(1099,4439367835572841607),(1100,17142337858227),(1101,5639130614872593),(1102,603204246493442935081223322),(1103,6838365632402564),(1105,17141943347917),(1106,4439367835569164935),(1108,213885),(1109,4439367835577029255),(1111,195413),(1113,211839),(1114,159786306414064146735172612),(1118,8169927603408421),(1124,5992758082032681),(1138,58542121),(1152,16791486146613),(1154,3211774283601949204),(1159,4493794751793138820),(1167,7048439326118534),(1171,161565),(1172,8989152120498850),(1208,15349719844905),(1221,34276195985),(1222,1173121188927124494),(1229,849560478262787057681),(1232,8742591878238376),(1247,7258858735018511),(1255,4261164706184733),(1264,3465109266101469241),(1269,4582073167068590649),(1273,45665790484),(1277,4474338760936452153),(1285,60935847),(1292,13288130027145),(1294,1172955595479802194952),(1295,11087345346176038),(1312,11839114382980),(1319,8985303285055118),(1321,24471752335),(1322,7982875949593),(1323,8389992113084588),(1329,5478632319866641933),(1333,2272956331818542517910),(1334,665327331016819347974),(1338,12599998100115),(1340,5279627789579062276),(1346,8740314044197406),(1349,8739562842305169),(1351,17280321821324),(1352,19657937923089),(1359,62740111),(1364,34135406120),(1371,32125833383),(1375,6273820743984153),(1376,16040145817797),(1377,17549015732391),(1379,1206513735508808806535335),(1380,9857678891561489),(1382,7473132551356569),(1384,4150924079808725145),(1385,8636832474039458),(1387,17133874262673),(1394,8316799010820748),(1396,8740318624148032),(1400,3608941878620525188),(1409,8738247345995295),(1410,15691170269833),(1414,19662508932637),(1423,31317904009),(1428,8740308943926325),(1435,3068225480511735821),(1454,19662107328025),(1455,14181890072719),(1456,8742591882956968),(1457,31320527015),(1458,16034767653517),(1460,45176461),(1461,23130362021),(1462,16309645560461),(1463,14041901505162),(1464,898506192869054740181521),(1465,5922471102452356),(1466,27690344069),(1467,32123213450),(1468,32123213455),(1469,4494115958587740834),(1472,32139230891),(1473,6415946472304277),(1474,12933906061861),(1476,34290919577),(1477,2995145789423133),(1478,33484804777),(1479,15967257449096),(1480,17549418652825),(1481,16930540702879),(1482,21586252683805),(1483,8986886527348377),(1484,17140997254809),(1486,17140733544596),(1487,7982883289625),(1490,66952899),(1494,13494295010372),(1498,17552508808857),(1500,16249252829860),(1501,16225324520997),(1504,16240628226597),(1506,33464601736),(1507,33484820693),(1509,8989155071185063),(1512,25953907345),(1517,15965241806889),(1518,1173419843942752261320854),(1519,3428726828841064991),(1521,2272956331817456446089),(1523,34290913433),(1524,25951558304),(1525,13696690890888),(1526,8174409970164365),(1527,27687461007),(1528,8601229847456307),(1531,8317006100077112),(1533,17556937978518),(1538,3897947000169374865),(1541,4475607460997318804),(1547,8424348892370575),(1549,2310156276534588028047),(1555,14537477813728799),(1557,25953383057),(1559,4294723363639204996),(1562,32928516757),(1563,34279888073),(1564,13219822912143),(1565,45656336921),(1566,17548070436506),(1567,27425327757),(1568,34291142295),(1569,19257708261896),(1574,17070924280404),(1575,16243074091053),(1576,8597928077978133),(1578,10774465837557287),(1579,18281157157),(1581,25953921709),(1582,9859944751049745),(1583,9857678894709273),(1584,5848275627016),(1585,19526673773585),(1586,4300816384813599),(1587,23376050819604),(1589,2887238926039522824),(1598,64317077),(1603,1163753641890538370178698),(1606,12942122228784),(1610,4476100595728869524),(1611,16799269720072),(1612,13288129500297),(1613,13971570371726),(1614,23128252557),(1615,8777915305133218),(1617,6627193233942674),(1618,49890866),(1621,17486887361703),(1625,17143962644659),(1629,17131724417160),(1634,4511425704497862283),(1636,7612422760247953),(1643,31320526479),(1644,14537478889829919),(1645,62215821),(1646,33484826825),(1647,17075365308565),(1648,3786692901401),(1649,5639276526051854),(1653,8989158027117721),(1656,4602448570858699938),(1658,17549418640017),(1660,34279822863),(1661,3814413755446918149663),(1662,11416171991590),(1671,5851894564016652),(1680,5850967325210),(1686,8600951756747309),(1692,4205110286611468453),(1702,12462159096341),(1708,2291069634507192857),(1718,49901219),(1736,1206503970153385453972009),(1740,8600948798943758),(1741,11970670339854868),(1754,25953910417),(1784,14680275274195994),(1790,4440069732687752338),(1794,31181586473),(1796,60136137),(1797,8174189284707365),(1802,8987709012274850),(1805,674479279879324183569),(1806,13288544170032),(1807,8140671262207122),(1809,21388012040712),(1810,7444102815021820438),(1811,25953398431),(1814,4494221369024005273),(1817,16861684125861),(1819,65392344),(1820,23380213666324),(1843,5639138527158799),(1849,8601227446249517),(1857,19527747515417),(1858,12943195433525),(1860,17066905104435),(1861,6415121025102389),(1863,6696460158005289),(1873,16317833628297),(1875,34156413054),(1876,5992621179949604),(1878,4473915582632194615),(1880,4473986776815396382),(1887,4401787484004968998),(1889,4263157708376093),(1903,13766481484425),(1912,1125789916494439043895430),(1913,31326309001),(1917,16244152506928),(1927,17006657655476),(1931,62740651),(1948,17135621459609),(1949,120943),(1950,3500891359399975558),(1954,4401784033938271797),(1971,4402417356131045944),(1980,8598481078889008),(1982,10280714513697284),(1983,19730826814493),(1984,33340059743),(1985,19670830431773),(1986,5552520190062520852),(1987,4258094769580038669),(1989,5850783776262676),(1990,3735819338133609604),(1992,147225),(1993,3212414817978829845),(1994,62740106),(1995,4185190413478416934),(1996,33735927442),(1997,16247378778820),(1998,62215823),(1999,60904099),(2000,31182898824),(2001,174877),(2002,12004196973291532),(2003,33481140917),(2004,13835339641494),(2005,13833189533832),(2006,27030023335),(2007,3501489495608205956),(2008,65392839),(2009,16317984118956),(2010,211743),(2011,34291150495),(2012,32123213453),(2013,32930355365),(2014,26486067365),(2015,32930621074),(2016,203589),(2017,166669),(2018,207629),(2019,15693453019797),(2020,7436502377770130),(2021,28506688165),(2022,8142874722520726),(2023,27432946341),(2024,26488164517),(2025,22280833894933),(2026,28642218644),(2027,16930540704391),(2028,11442425605167148),(2029,1021823977703799686771350),(2030,13012184418957),(2031,31595006092),(2032,33484826837),(2033,33484810933),(2034,2273262788112291802255),(2035,31719771813),(2036,34290903733),(2037,147229),(2038,19734845469716),(2039,3241436388276756),(2040,17549015999641),(2041,219935),(2042,22725857385),(2043,14868010840724),(2044,8989158574228642),(2045,34291176167),(2046,17137095488148),(2047,23445697213460),(2048,4087445892379668),(2049,17480698904734),(2050,11422951961),(2051,42966740521),(2052,34288004767),(2053,19597013317151),(2054,15971963998856),(2055,7933291039),(2056,65394889),(2057,65400009),(2058,65376951),(2059,1533796807164049945),(2060,11016496292491),(2061,17135753573012),(2063,5588619562386745881),(2064,17132664728724),(2065,4602202693385159842),(2066,8988677133927586),(2067,1951464593711159725300250),(2068,4494221511301360290),(2069,34273584287),(2070,2995145783654937),(2071,26488166565),(2072,146201),(2073,19322528609300),(2074,19528694905364),(2075,24474904213),(2076,16797136956100),(2077,19535280224794),(2078,16797136956052),(2079,16796599294612),(2080,16380481000975),(2081,34289608370),(2082,8989294401258658),(2083,17556937457305),(2084,33065617046),(2085,4006810749037784198),(2086,8777913827689634),(2087,16792828330037),(2088,16930540694579),(2089,16035842445477),(2090,33193800340),(2091,2092913033848825864),(2092,33484288183),(2093,5660817893913029149),(2094,33476931241),(2095,9857472864203286),(2096,8741766838717096),(2097,2292129223620727358),(2098,8989020060222626),(2099,7444104398663094806),(2100,3429002803574500917),(2101,6128983214411520585),(2102,213819),(2103,4472477100292633),(2104,4476809654866487),(2105,577218187782886806533142),(2106,1089476872790090462230),(2107,658677090913952324583963153),(2108,3735817413719831185),(2109,13834129845393),(2110,8326472807449),(2111,17139791915673),(2112,34139045407),(2113,14658763566228),(2114,14661852410516),(2115,1968078747563299769476),(2116,9998691797842457),(2117,16796192172697),(2118,217903),(2119,21319292572191),(2120,3897948306243662481),(2121,6696446462282769),(2122,4258024136435341862),(2123,11414963769873),(2124,11769701490700),(2125,65398935),(2126,4421140471510807190),(2127,11548799724179985),(2128,23380884744733),(2129,10913279717174822),(2130,164633),(2131,4602449325162325154),(2132,27029230225),(2133,38400704026),(2134,13838559029393),(2135,17074032578728),(2136,12531141731856),(2137,4367839247170372770),(2138,4155611589918234),(2139,19527753808410),(2140,34290919640),(2141,4087445898672666),(2142,4494256488447059094),(2143,33484826777),(2144,2291985805803289659),(2145,164637),(2146,4902736166918562316),(2149,17557075345041),(2150,11428922417193),(2151,11428922413585),(2152,34291154103),(2153,558052327427864606288913),(2154,11056628142729757),(2155,33481142455),(2156,65394857),(2157,13833995626641),(2158,10102938838250006),(2159,1533796394444536345),(2160,19593791303728),(2161,16383070518929),(2162,19662099985433),(2163,14661857919129),(2164,1659296984070367240),(2166,8989155074337442),(2167,14868009003144),(2168,6058736368154),(2169,38133316116),(2170,34290913496),(2171,2092913037880341012),(2172,16930540709023),(2173,2273154701721233337481),(2174,1006502200585045155844),(2175,161567),(2176,4602449396168492194),(2177,8597928101834805),(2178,5588619561984085017),(2179,17144231342281),(2180,16247378778764),(2181,23932512403),(2182,10076018517490201),(2183,8326473333273),(2184,61984879),(2185,8989294794986146),(2186,4493056915609301650),(2187,33481125529),(2188,13078217176217),(2189,19662106279450),(2190,923491852253352173572),(2191,26145242802268),(2192,26146346693724),(2193,10317281478887464),(2194,1108699751950960316453),(2195,17137098109585),(2196,595841864647958121852769412),(2197,19657938711054),(2198,12529670623366),(2199,11631872741957),(2200,11757088458445326),(2201,21244223109),(2202,27836125838),(2203,11056284949043741),(2204,17075374246100),(2205,12389946037892),(2206,4367909340359525538),(2207,19662502638609),(2208,61710022),(2209,4367592540750840994),(2210,17212682104501),(2211,5848685621768),(2212,25280464532),(2213,31729193605),(2214,17075377105061),(2215,12389946035844),(2216,7047339143139972),(2218,17557083483807),(2219,8389854532038313),(2220,16383071522319),(2221,65398953),(2222,17553179361439),(2223,15695473642125),(2224,3392558813810020900),(2225,19670831480345),(2226,4186388964260782212),(2227,17555464748174),(2228,34276210871),(2229,3100011436192793),(2230,38401764895),(2231,14864923570824),(2232,33193800328),(2233,13835337804948),(2234,6415949295078020),(2235,16037049354893),(2236,62495405),(2237,38401752601),(2238,26749511816),(2239,13387204548162652),(2240,34291184366),(2241,11635106588817),(2242,9997659120350228),(2243,3970640873626081412),(2244,33484812457),(2245,33484788377),(2246,22967089928777),(2247,32005802693),(2248,16864778488452),(2249,16933634019990),(2250,3811453721503374023194),(2251,34291182799),(2252,1968078748045682224273),(2253,31998186697),(2254,11839114910340),(2256,17281938987700),(2257,33350340276),(2258,14661583975062),(2259,8318657665505349),(2260,1206513730503194565161998),(2261,12943593892403),(2262,19662099986966),(2263,16313948932740),(2264,1515747497146862084),(2265,32939009701),(2266,4601779719627959970),(2267,10068163423646225),(2268,33472999081),(2269,4422058708693517474),(2270,15692245060237),(2271,38401752593),(2272,38401752590),(2273,4602343361617167522),(2274,4422058708291650722),(2275,4602447191905496738),(2276,849867251628066222612),(2277,2356453067808730606242),(2278,55447416351),(2279,34279888070),(2280,66974409),(2281,50690111),(2282,66616863),(2283,25953659436),(2284,4476100042206569620),(2286,4602484650471949474),(2287,38133316108),(2289,196405),(2290,34156423252),(2291,38267547167),(2292,7047339142091398),(2293,34124366399),(2294,8989158845023394),(2295,34139075191),(2296,4402208040761703953),(2297,16860475116164),(2298,9857680237408788),(2299,58556086),(2300,7294181519731857),(2301,31856872077),(2302,11016496293518),(2303,26883437141),(2304,28494066265),(2305,31854777999),(2306,17475970035230),(2307,15898402441860),(2309,16310720350852),(2310,62216363),(2311,12942121703469),(2312,5919296963498015),(2313,34290096299),(2314,66646586),(2315,28501406325),(2316,25952075409),(2317,1016014860525030355990),(2318,8322989976095),(2319,9859949053882897),(2320,19662099986969),(2321,34291167934),(2322,17557085586079),(2323,17552642490527),(2324,28506649177),(2325,6415946446025239),(2326,8776055981959828),(2327,14038137640073),(2328,19593387858458),(2329,849669199072456091665),(2330,66646556),(2331,10315903189158404),(2332,24172845611),(2333,25543392915),(2334,10106306902647834),(2335,1755508912484799240746),(2336,27836097159),(2337,16317309627028),(2338,17280321821380),(2339,185125),(2340,34288008375),(2342,8986267379913378),(2343,14175577119366),(2344,4602202555668847266),(2345,3500750621911618697),(2346,4602061611485199522),(2347,15971559771272),(2348,16383068421774),(2349,16864779537037),(2350,34138550836),(2351,4403268670215762066),(2352,9859946764315668),(2353,4475326264253695640),(2354,31320001161),(2355,16797136145029),(2356,14041762306692),(2357,27417975433),(2358,2355461464446692303492),(2359,8988400770710690),(2360,14592727393421),(2361,16310720352421),(2363,4265291904465434),(2364,32127669901),(2365,17139789556377),(2367,12938083881484),(2368,33350342356),(2369,12941300879911),(2370,28494080647),(2371,7048439730082438),(2372,8175716446294061),(2373,1178142606882713872182420),(2374,17139786148505),(2375,16249252828836),(2376,16243072505901),(2377,14250883759761),(2378,31328406153),(2379,8319278156978890),(2380,30791802573),(2381,60661450),(2382,6274095890325525),(2383,16860746704530),(2384,34291155639),(2385,6849771910817142285),(2386,4085449005219357),(2387,969825588630150713860),(2388,5857215541300956164),(2389,10280714513697293),(2390,5921439236297348),(2391,27836108423),(2392,10280714513697289),(2393,31452124815),(2394,8775843361131652),(2395,3392979916430273044),(2396,29175148210),(2397,33484820633),(2398,16310719302276),(2399,10277415978813965),(2400,32122162831),(2401,25278367372),(2402,14177456166025),(2403,104107),(2404,7825802244214951),(2405,4494256693794400930),(2406,6885977045507531307),(2407,32527967893),(2408,10877042236038),(2409,8776738735734937),(2410,32927468181),(2411,14595962014377),(2412,62215818),(2413,28507736741),(2414,7258997010751502),(2415,14175577119369),(2416,6697630563904658),(2417,10877042234505),(2418,3825464366076815903),(2419,10877042236041),(2420,21998972989457),(2421,6415941481293865),(2422,12529670626952),(2423,33350321844),(2424,6626916070092853),(2425,16860475116173),(2426,16867053098124),(2428,33350314147),(2429,34279888014),(2430,34141666847),(2431,14870436729489),(2432,1485445906084637892441629),(2433,4475924120346118292),(2434,7516303142908893722),(2435,32005788329),(2436,34291178679),(2437,34291178707),(2438,6909075010134093),(2439,1958910158901608786052),(2440,16315023724741),(2441,13836953670297),(2442,11971017158466121),(2443,2273262788112289967247),(2444,11014615406216),(2445,14110754415240),(2446,15971560821384),(2447,6411878709607964),(2448,14661852410389),(2449,21512855053),(2451,9998689912501265),(2452,5678834495882040346),(2453,8813030684322482),(2455,4584325795690396825),(2456,917737665011678831778953),(2457,19526677969434),(2458,6415191363628680),(2459,3897525269413573265),(2460,22071307678732),(2461,3500503231390880388),(2462,10106306902643738),(2463,1587239527471389704),(2464,11635106587276),(2465,34276208288),(2466,11635106587157),(2467,10066998415078414),(2468,21512919049),(2469,8989227819822238),(2471,14588969297037),(2472,16317309628629),(2473,14112771098764),(2474,38156924445),(2475,16930540701334),(2476,4439647038512114822),(2477,21512917007),(2478,8314513383508493),(2479,917737665011197660434566),(2480,7469542597233176),(2481,10281334062729737),(2482,16315023723140),(2483,8989225404431522),(2484,8600133716494996),(2485,24201998485),(2486,21512917005),(2488,4602273061315110050),(2489,38400704029),(2490,32004480654),(2491,4600968138300398724),(2492,34279889609),(2493,34288009911),(2494,8319273853606540),(2495,13975078960138756),(2496,185157),(2497,31998188174),(2499,5588373271379469361),(2500,31719770761),(2501,34279889550),(2502,14252094864528),(2504,17143954774676),(2505,2300987368113506960520),(2506,33464600712),(2507,7261744984563337),(2508,3393052018089203844),(2510,17144231348952),(2511,8775501788309145),(2513,13456871170567230),(2514,13457420926377022),(2515,61429383),(2516,11263474170358320),(2517,33468270233),(2518,8774124707282998),(2519,19662509981198),(2520,5849485163033),(2521,16930540708999),(2522,8985302350770834),(2523,4530250859294327970),(2524,7613111836422801),(2525,34290881177),(2526,4087445900257821),(2527,24474904231),(2528,16310720088708),(2529,16449637535375),(2530,17142341012616),(2531,32943220404),(2533,3241229961411097),(2535,15973836477092),(2537,8174203784155684),(2538,4830535838628321796),(2539,5263905602373962253),(2540,4422057950488651924),(2541,5444222898793619982),(2542,6274233598241321),(2544,8597929985108021),(2545,45775857676),(2546,9293627406424585),(2547,19661703626254),(2548,25952075935),(2549,32931145907),(2550,25952075417),(2551,28367202948),(2552,11414963771945),(2553,11423687924265),(2554,45176463),(2555,12392068835367),(2556,25953910425),(2557,16035841395332),(2559,8985372407709337),(2560,1177662016856293062292118),(2561,14592720024116),(2562,3393051811661551748),(2563,17068650490014),(2564,61429391),(2565,44385928),(2566,4601920599122347170),(2568,5263726725977360900),(2569,10281059184822788),(2570,20081801185813),(2571,10774465299375634),(2572,13494293440517),(2573,6909078514206761),(2574,11565311006345),(2575,34129113616),(2576,34156392472),(2577,34156395550),(2578,13766481745545),(2580,65111744),(2582,5840507096467247620),(2583,16040144767620),(2584,16792827275317),(2585,8601302889474189),(2586,34290916542),(2587,33484298981),(2588,4367839246761165986),(2589,8989158037357730),(2590,30922330279),(2591,8315973302561420),(2593,21586252686365),(2594,21586252683802),(2595,4267729238553),(2596,4296553891904025),(2597,760548746907725006950382106),(2598,919673100448897870062482524),(2599,17136699139222),(2601,2995146326294045),(2602,17556951386777),(2603,8986884915424918),(2604,3608801691962470408),(2606,33476144821),(2608,34291184335),(2609,25819951767),(2610,2182526809497419281),(2611,27691655311),(2614,6768341562759232),(2615,26267916738107),(2616,19730826811930),(2618,7611458537466001),(2619,12942120613421),(2620,4058617487884),(2621,21998972989481),(2622,4492423457056567953),(2623,28389473532438),(2624,13449173917015614),(2625,17138179461768),(2626,14038137638532),(2627,17139791915668),(2628,11970669802961433),(2629,3839051779745022513686),(2630,11056636599491101),(2631,6128138514196347417),(2632,21998972989485),(2634,11759150042456590),(2635,2995146320525849),(2636,34273575071),(2637,5851897271443497),(2639,6624843858459161),(2640,4403127721062910612),(2643,16861684124292),(2646,22349963628584)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s35167,get4 s35167 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s35167 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x29e9ac661185ae25e807e6bd828e013a2ca5d189ee055893207281fa92d88de60e41fb0b382c24b9a26a51281fa4748f0525edac60d7493b29b854a54c82ce50a40b304196ce0aa977a01c805200397e629d8a6e604851624e854a94a883a54c983a1cc8c622a084866148fba31a902202c8e1124ec2aa60485165de80720149842a098fba408981222fd8421fbce6a22787e11adc2aa5de807260485160149842a098fae00397e604196ce030846a11d84562e78a7229b8a7a48d95321fb9ac661185ae54685f279e807e6bd930a01381465d1942a055a26a0b186b654b47ef6108afe2b998523a18e6654e46b707e8f05041c2aa5de805200397e611a8a7629c8a6e2c08ae603885220d883aa4e393ca0419852a0a8a823ef983a3ce86b632a8c6e60487de30d87ee5c3826216a80024ec8932358a5ad1fbd81211d984616b85f24ec47df29b8096a1789321c2d83e09b80011add8522bf8ae66108e8639993d1041c0520aa977a0d8852201c800e5f99ac6611a6c63ef906e3ce86b65c3870a5d180aa04180f91c2d84611a8a7229e80ce05b804e025983a634983d1addac6611847606585b60d7c5f22fe42ab0148a6e0c3835629e831202096ce148809e60e8c62183970e01a84863ef8f3a60482621258001014c6c21b786e21b1977a614981a0149842149860e5c38a7a3c282aa60e835e5b3460f023a7dd0d7dac66118052610894a16d9995014cc6a9e3400f12f800e1b0974e1ad400f13c8a6e0148fbe3ce800e3188c563178c4a60e98466149842241a52a5c396ce01a80ae460810203e89320d887ee5de41070959811003c00e5c38052041983a01e8fbe3ce860e13c84be11d835e5b380ae5b3983a1c2981215496ce60e8afa2b9983e25e894609b930d1c2c2460408497251983d0d7d812184974660b84125e4400f014810660e807a3ef8fae3de8fc618384f2115800e0d742ab29b8a7a020870a0c4400f60a800e5e440b339587dd003c8be41b88a60f2977a00384961169851003c4be2bf8b021de981a00382aa3c680b261c9745125ca7629e87021ae445b7e989ca60f43cb29b8a7a0209add0d7c052041983a01e8fbe3ce8fae3de8fc6183881613c96b62998a6e5b380ae46094f203e81025de83562cd835e24e982a0c387161bf9852606873a12598aa11683ca3268f2240e8e9a1fd51830989811041c1065c3806a13c983e460808a02796ce5de80ae09994f1460d83e5c38fc24108fbe3ce8b9e29b8b8246098423258cd224ca30e23e518329ba52aa1796ce24c80ae66441073f090423ef8f3a13c8a6e0259832610a52aa1796ce24c805e02b810646083566b5977960cca6e0258c963348cce24c8e668c89851014c05213c8a6e3188c5660e9846241970e95f85aa6044053a08805201780725b3977a6bc97911adc6c21b186b6606460f60c860e6045af701f8a7229e816e99d5af329b8a7a6b7c38e0c25ad729b8a7a9a754f313d805e1b7836253ca82168ccbd22815a1b7969a3e1699dc5682da0a16a85b21659ce1682da0a686859268c5a0b16685ae6825ac731da78d6aac7c254e5aa700d804208b5aa33958ef67535a9f2c9a0d56a3da8e59c4f5f2518f5d6a3cefa7535a2f5a59a173c09661628e2066289b5a1b89bd5524cde252459df742a7c1674c02e00e822d672c87a9848885665c9d244d5993099810165ecdd298a595b25288dd63fc43a93658f7018a54d44dc07a44d43732ce8371277cbc62774f5b2128f59200ceaa200549f21c949d63bc07a8d858eb2cba91d638ce4a90958d3314a859623ce32a2a588b16aa7ad5d3ca7a5d3582f0a0a5cd603cb2ea4457eb36d9e1d44bc8ca44b56db2e7982d26cc5e25b6418f06389b1351c18e35151472f491455d2d74a05457cb19a865e567576f664a66d004c8be00457672f6a04d5d5c0a2987574f2c09f914f0c1d69a9512f9c681511ecc7b24f040d78fb84e6035912d5d0c54a407573738d8caa95d4c1f3018c1e38d8cf254ad78e38555270f1a37e4acc84ea38525b0eea64d48bc07e8ce522315b8656709521b94885fa2fe51830d8810545edc66a505137318a46e12050c7025890627ca4ae8d750977488e5e74a508b16b85b26774ec7a4d90823b19bf5420c50213f8f753d3d42a549930a44d95293b1c5167064eaf3ab8ec67cb853214b99593b1ceae6539d6614d9d913abceae3b1850214199953b1ceae65a851278f4eaf13f850e1429979394ceae394a7a613f850e73e4eaf3ab9c16145852675c4eaf72f9cb614c9cc9394c4ee13e91790f4e7ea15e83d21094e23315a561277ca4e2774cd70d2a5c1310c94a311a6fe3f94c2f5418dd25434c2b2d484368b74b5b1a188460f183261e3a7963358b5a3104c2308488360ff4b8f1659de92dfce260c890c52cce5de0c18ab92c6d63e1ca4adb0b79be92b1c3ba0ff47232188e2a1c89f05054c1524a1413304c9f55276cd128bf455f344908908ccb1a8c5415305482324b2423f3e3a1e5) (ReplayFast.packedGroup 6 0x79246b7182862277aa8126be469b2d486937fca1e919dc6361fd461f1e0860f960a49117ac5ea9078bf9144c5ee6278bf913ecc7e31d98a112ec7aa19e9e35129d8be2afa03d11fc68611f9e95125c78671f448718f862e6bba812777447f20686867a384126bb862218da7521fa902a411447b65b8512795445b2d4a0b1115c7860f2c68679f43673a683c299487f50d6c4b2006837d0aac46e29d8a7234ca16507eccb206fc4de06cc02a7ca419329d8a728e2415f1558e5254641571d880b1041c5f62fe40b332c84e502aca7629ca375027c54240740731048445016cba2985400329b80025f0982a016807258fa4ca94a85da17787121c386fa60e970e6119852608977a6068c5a437407300097c260a80b2614807260e809e5c3806e6108c46608810602a870e1be977a6068a823c58459041c0025f0982a02c98526109822399981214c8ae62bf8e86027970e01c983a2e78b8231f984628285b2274956612495a902ac0025f0982a01680b261498426088e662b98afe3a1809e5c3807260e80862e78b8212e85de6118a0a02a89d260686ce57a40b329d8a6e2bf8ae632187123a28e11027c09e00097c2016808660a85daa53985201c983a6108a6e2bf8ae6183977a6088e862a086e639995f5027c0025f0805a021982a176a94e614984201c983a31186c21c386fa608977a6068e6601d8db20578f4901cd84200097c2016808660a98121198a6e2bf8b022b99f96322983e02785da6bda37a12ca94e5d186fa15081366148e860978071027ca6e00097c27e5805a60f8c8a96d9842021982a6048b9e2bf8b022e08ae65c38a0609a85de81784b2a5386fa15081366148e8601cd822606877a5f98e661ce9325016d8225b3982a00097c22c08ae6041977a0ea83620169842055809e5c38092176807202ca94e4f186e6614409f01680025f08ae629b8afa02798125b38262055805a61080025f0982a041977a0d88ae62c083aa14b8afa60e898263d894a27493c661186e66b19851055c05a61096ce00097c260a81065de83622b98b020ea8a6e2be8afe1c498523a18e665028a8260e809f2619f95016d6ce00097c260a81065de83622b98b020ea981214b84662e78a7629c8a6e2e08c72016970e027854632a93a630d81561c498522a0983a96d9f7a3588a05055d70e60a80025f08b9e2e0a0a67e885de60e8a0a61189d24e8410729b8a7a026870e0c4409f5f980ae0159812098852e0d880fa3cc809e02a981a1b28f6102aca7629e86b9027d81214b982a00097c21b086fa3d89819016c0025f08c725b3981214b982a2bf8b022b98092176a2ee12e9f8e15186c21be977a0ea97e61de981a01683623d880ae1ce8f3240693b603e86761f440732be8ae62614053022a6c9003cc4a13e8c96334400b6a89a8d000d82260a97926048516014800e5f98a6e000800a03083ca01f828e5de8072027858e16b81e661189b6241983e60e8c621218fbe41b88da24c8942051854a610409f0f2977a01c800e5f985160148a6e11e8fc2410809e02a9842152a52a546983a179913661189c660f40ab14584a5027c3ca5de8072014851611e8fba408800e5f980c201f828e24c8146050854a0d588bd002c002604851601484765b380aa0029842159809e02cc94e60f409f0178052145847a3ef8f3a00397e611f809e612a5825d140ab0178a6e16385ae611890660e983e31889461218fbe41b8f3a236809e26d97460a181e5002d6ce0178516014800e5f9846a29c8a7a11e8fbe3ce800a0279746033816e013808e5de83621c2409f02a8256040400b5b38a6e24c809e5de808ea178009027d6ce0178052145847a3ef8f3a0d887de002c49660e4003604851602c805200397e629b970e01a85aa11e8fae3ef8f7a7e28f3a04181565b382620008932125983a31ba85e23d809e26d977a06e836200180f9000c2629f2800204097460d8800a5de87161bf9852606a82e1cc99ad055ccaa604970e16a846a11d8a7629c854a5468e8e17c41075c3806a014981214585aa11e8fba40898421fb9842604851602c847629b8a7a2be8afe2b9835604196ce15983625de87160c298523a1809e399983a260894a55741075c3800e5f9846a2e98b9e29c8a6e29e80c205581b260e808a01381920a281064d341b35c3851616a98ee057c94260f41570f2977a0d68366312806a014851616a847a3f090423ef9f8a3eb8f7a02c800e5f996b629982ce0b08fee5d1828a055808a60e8a82614870260681b26128c9211f8cce24d88d21e98e5a06f86921a68f220578ea2187903a1fd41b32bf8b022d78776104a265055c06a014851616a847a3ef9f8a00397e6030846a29c8a7a013815606c810709a983d02cc05200397e629b8afe2b982aa5de81065b380b2604851624e984207e98523a18e6657d82ce51441fb0aa977a01c80b25e49812145805211d800e5f981065b3893a610a8263ef906e3eb8c4a1ad8356030846a1158b9e29c8a6e)) (q (ReplayFast.packedGroup 6 0xb59471324e6f63638c6f21b8e4a2ec90fa0d2a1f210b97de7cc47ef2bd87ee84d4c5f3a9a86a5f3988e34d4c5b6748c13213a3e12bfe6a2367898731b8c6a81c48eb1a18e26839470b2ec8b8a2d09fc23a28c9e44e438323097f60e097391b9cc062e88b8a92fa07200b82ae23a90b919dc7be930460f2c48eed125c01e05144573c0845612586e618388922018e922e88bea573944e57095fa9dd83c22d4a59254d84c27678eda21e9db21309d9e8039c1e411841240a86766af460f1158ea61c295ce3c0944e4f3926a49995fa7fc879a0c88e32332860d1c2c45612595c11b9c81e20a95bd1addebe1ad9e35125c4961158f0257e4497125845620795cd125ce4a3a98bea12586e6a1a870a9d5973288ba76e85f470ba1a88922018e4a1158ea62ec89860d2842e9ab953e77e926a3619ff291c8dae3a38bf91b9c4962248eda21d8afe11144971158e4a2248ea62ec987a1258eda2bf93ce49a926652f944e9d89ff2183d78e57c44972019c9511fdf9a03544572248806183849611f84563a986e61ac870a21d84451c2c70a7aa46e72248806183849611f845638c86e6111887687c4b0316285e9299c7de34491951f7cea67fc46e72248806183849611f84563a98b8a1b987de3048026230a7b21b6a2b612d47df2248806183849611f84561b98e323a98b021f784661b68a6654a4b032c08e7e321a5e21e187ae4f74b0331c8a651fbcc6a3a247df2248806183849611f84561f784463a98eaa30d8e322e88beaa1a840e85e8b42385a3d91b9ce323a98eaa2e88b8a2fa830e9b58b421fa9fc237d8c363a28ca2678840e5c1445738c8ea62e88bea2d486e63b68afe1ac87ee0e0a17e95d97f63288c6a822927a11592811fbcea63b68afe1ac8e323aa8b8a5c4a57631aa7b22308a6611987ed299e5e21e187aa7fc8d1248e4983551868655346e72609bc22999eda1b99ea9299cea63aa8ba22fa8b527aa86de1b29d2e7a3846632186b242997320ce9f9a30d49833a9a59e7a39eaa1b386c67b69d2e9dda5a911fc60e22488063a9847e260a59e7a39eaa1b386c67b6a29a74b49833c08982525847e18388922018ea62e289366f082de5aa498311f8f02183889220189826f094960b2940d260c47e22488061838f022608496111834a3928ea624e49834fd9ea9225e04692a447f3c08496183889211f8446595949650388760b29d121f4447f3b68f0212588922018ea6260887622586b211f9655260c4963c094962608eba3738a663b5860e22488063a98ba22e28bea4b2965654392c25aaa01e2d1893658c82be96783821de87d27429f9a5f88c7e82249833a989823828c6a31d8afb3b68d9d260c8922018981299c8922018a7e3788e0e260dec22279e61225c87658c47d3879924ea2144973c08892201860e12587d22258ea62ec987a1ac946a115945d225cea62ec987a1ac8eaa3a48f02225a2323b6965658c9d121e1a0b67a5848650f489722493f671f47d33c08892201860e12587d25438bce3a98e922e28f020eea88e7258eda72a9656a29940e5aa89360af83e23df9f6a40a86768e047d32828497183889220187d212594663a49c963b69caa508a01e0f1945a2bf936e8bd87ae3e69f6a836904626044972248806125860e224880622547d3224880629983f21f48495299c892201860e3a99c963b68afa1f4a8a6a23a01e2998afe46b91b65019ff22d0a1e92bfcbea9d597326754a677258eda2994afb38c8ea64a094e24a1a88e7fca5764fa44972ec987a12596011f4c60e22488061f488972258ea62ec987a1ac9c9671d8eda1a18a6749e93de49f99d51f4c3c22f3860e22488063a49c961f48eda1eba11272a8f7e3e0902a41289831fd860a22847d37258eda4e1922648a99d5183c8922018bb21f48982183987a299881e5384a6720893ea225c7ae71f460f26087d2392881622488063a98eaa2ec860e299834a10ba6ae225a8120d087761349f32967804a82296f611484fa0a1828a17da7267dd8e7d225c8161f48e4a299834a3a9893a20587d23928a660d2a6ae1838ea62e2889664a8aee5d2a2262b9a2ae368a4868224ae73a98b8a812a48636b489722488063838896375881e594461f2ec834a187842d299c8922608445187ce4a187460f26089862058bb21f4834a10b8e4a3a9860e0d049872248445260c7d2392881622488063a98b8a25e898226189363839bd62998a733c096a9299c2de282cf0252548977b0889679849873a988161f48e4a25e833a9ab88922018eaa2e88bea2d497320d09fe20ea9f9a30d898637da73d261c9863a149833a98816392897a0ce8dce2608b523a183aa261e4ca62849833788dd63a98816392897a2e289365aa497b0ce893b967877524dcb4664a49073758de258b48df6639ec266f8e0a8a68c6a31d9eae7469eb67ae894a14a970a63b47d320787d122fc3c285ba1124f647ef5bd9fa11fac04a00988c20c197391f7cea681247d320a96011c2c89e) (ReplayFast.packedGroup 6 0x57ca80690ba0010e1c36a2ec84861088b8a08f94be21395fa0e08bce3a98baa24d95f2a018e0e90b8386187931e8dfa8f25498f9a06581a65628cde5798a8635ba34d187c43e570a3060e795363c487a21309d990e1d4be21b99ea9da931e674a3e108fc4862e28bb2108836a0e08ea608f82be0b783861d18936383861e5aa886e67aa76a3758c5a4d347473a98e325f38b528c587465d29ff211c9b2249043872e28bb21088ea648a9226541869a24d423f1218bb2108836a0e08ea608f922a489869a2e28bb210883c23a9950e0e194ce392886e0ce877696789361dc95050e1cdd63a487927c28ff640a8a1d08fc36a80784860e0836a08f8e4a21b833a1dd868221387d108fc4861d183820da83c22f3963237587e608f8a2258a8b460e186f61ee954621383e23df9f6a8dfa35a4c8831a23c438711d8b8a1d18ea62e88bea2d18936237954615585669e783867e6423f08f9001237c4ea2d18ba22fa84769648e511f9cb8a1d19632375927a2ec8422a038ea688995461ee87e6288962a2d1898638288dd288c3c21dc48df8898ea62e88b8a2fa8b4624d898682296c63288386766908279147e758c95461ee84768a6a7f6761a4ce58a47473a997ce5d29ff21c2e75649e461f5aaa5ca5414487237861e11584869d6870a585448728888de1878b5238c88060da8ea63aa8ba22fa87321a186b21f983321d18eda7a5847e1219d811d1c3323a987321ac86862eca86a7a3842e2d79d821d19e7d1f9c36a288861e23784568078ea638c921248587e51c2cbea5cc87091f9dff295d470b1c299d63b69fe1187c45657584564fc8aa62378e3220183820da83c21158b8a0b290e61f98f8642d98761fb830e5849b4218784fa86c4aaf134877d1f9c3820da83c24398f8642d987611588062a982ca1f98ea63aa88de4a68c362ab8b4271b4aaf0c396126d0a04a80484451f9c47211b92769b59b826d09baa1f9844621d9bc12a9c36a2888ea61cc86b220184560f293f1288c456575497b0b782ca4fb48e7006a275237c38211588de23995d60b293f1239c45623795d659c83822f3836a0f083e23e18f6e3ff88061158bb237593f219d8ff21ef83720c694ee1bd961661e8876804842e11d845254f8286a3648df11583820da88e63a98b8a24d8b4696788dd239d5d2575966a9de8b2a59c48df11583820da8806237929e2e28ea65758e9228888e63828b8a3a98936392897a3b68afd237cbce0f08b8a3a989360af83e25758f924588f7e29f8e922888dd63af92922398e0a8a68aa62618aae34d88de7a44aaf0f08e925ea97b272690ca270a34268548df24d8a7e0e38d3623786c674e48e75da833a3928ea62e88b8a2faa0722399f9a6778c8a8224a231ac8a225748e0e7a695d61a19615288c3c22f389360af83e23df902a5759616287c84282d48e70ce893696787790dac45658e836a38c95ce0e08ea62e292824a19ff295d93ea239960267094e221ca86a812a00a59387ef2d087ed239ce324a18ea64a09ff295d93ea8e38c9259394e237894a90dac3825738aae5958b3a3fc94e24c5836a8b58c92580436b2ab96563fc82ca53888722ea932a0da8d8e8cda2ce8048eee59081f25808b1203b83723868f725918f5609c436b2ab82ca59587be3fc932a5388baa592836a5908c6e58083728028f6a5938f820f683ee06988e6591436b2dc8b6e2d88b3a03b8a52243836a3d990922df8a1e28896012abd6564fa8dd62f38bb210894e20ee8aae93b964d2abcbb21088b8a5388ea624d82be0bba76a58083ba0f88f7e7daa1551fbc98637d8e790e0d4663348ea62ec944e0e086b21fb84223848c5e38c8b522ab91d68c59b224714e13476a01e4704c5f525a63e5084c13453a2fd0e0ccd221b88b65138e12334a01e516886e39287ee334833a1dd9f3200e802e384a01e0e08b8a3a9897a24d8e0e10f8bb21088c5e3758c124be4c5f4bf9492304c22e30443833a98b8a5c497ce31a8e160e08e5a317a7564754e5b2e28cd25c48ea65f38c6a385838221b8eda47599d5384cbb233487ee108942136cc4929e747ef1fb936d34dc38e39a88dd2abcea61a6470b38c8ea62fa86b29cf870a675461f20184563aa8bb2111845221d834a187842e7cc8286a04801ea02a8d91fbc45651d944e3a98e9251987ee1ac8aae3b6887234d43cb1e383c934dc81651694221e386860f19e861fc903278890129c34aaf34da86a1fb8d36513946638c8bea47c91ea516870a33b948d1fbc86e34d8e329bd8ea60d08cb251394661fb8c9250847ef0f1886e6b68e320d58e92213a2f63e6a0da33787f261d86822aba89e1fba0892abcaae4784d633a98c921ac8872a1aa04a3aa8bb210e98fe109a44e22ca812853880e073a5e934dd44e3a98cd234d94965198dd61ef8d6232486b27a29459358cea63828c7631a8dad34dcea634da3463828c6a47c91ea3a995a534dccd25199496508a43a516886e1ef8dd62139ec9334c45651d4c9b))) (q (q (ReplayFast.packedGroup 6 0x40a927a0b2846e11a868682d9b6e1899b7d187d1a21a19949115cb8a38c84860228872a1a8ea6363815281287ee3589ff20418d86324823e0e0836a0f08bce3a4861e11590e63e190b661d934e1d19571187e2b6321a79d115c3c218743cb8ffa1e1041c23e4f38486022887204188ad0abe33a005a49d041c23e2e28e32121808a21ca86a3a98d8e054810681287ee3589ff23248d860e0836a0f0880e36c956e8098e7e0538dce3ab910e54c4107121808a21ca86a3618c920da846a119925e0419232344a79d041c8421e79d1d022c23e0e0836a3a986f202282ae5d284562d083ca1b9a45604192061a441070f08bce3a48b8a213a35a4448f9a0af8f82836915281e83e61fd8dce065856a3af8d4e16981051b9d74a3a9919e1a443cb0ab84562d0974a1bc823e0e0836a0f089060ab84560228ea61bc86b20e0836a28883ca2d0974a3a9920e1a444570228ea61bc86b208f83820da83c20c384561b982ca6ea86862888aa51b9c6e64e093760b7a56d1b9c3c22f3a01e4f688be878884e1adcf7e2b0a8fd187d3de25893a9115c23e4f382ae5d2808a0e0836a0f08bce3a98e92115884e9d8911287292623e69ff23e0a0da0f987f6a22819615a89ee92885f5115d74a0f08ea648188de52e42af1bc823e0da83820ab830e1d442af02286f2121823e0e0836a0f08ea60ab861e11586b64398f7e7daa2191add4ce11586b20f2461f52f95c20f08e92211a2da3e6a0da1fda47256242af08f861e4f3848602286f218788ae3b68eaa0ab94b253087a61ad42af121808a08f86f22e2804a18788ae20583820da83c22f38ea63a4911287287ea0af8f9a38282ae2ae8f8283688e62cfa60235ba4ce8d7461f121808a1bc823e0da838211586e68e9a88d022c6f208f836a0e0861e022845628886e753383c23a486860c8878e5438e26210a0e5115d38680793dd022cb8a08f8456187804a02293cd012c04a00988c22cc408b18786f2115848620383820da8bce3a98baa2e286e62bb8af22cf94be1fa8e0a213911223982bea1985de35b8aba23f80160068022022a04a3bb88a689684d63b19de23d348e70f08ea63a48b8a44496ba0af8f9a2ae8f8283683e61fd819615a85f21199fa2812a22636a47eb2f387ea35a884e0f08e922e291125ae82be3e68aba3e0a0da32283e61cd87f51facc063a9a29a31aa79e1368e5254d46e708f861e1bc8456203836a0e08ea63aa8e922e28bea64a82be239858a0ab8afe3b48d8e1b98dce8a6a1e62618f8652c94c23db83710abcb8a3a9992a08fa4c62e88bea382a04a822a4be0ab8ca236a461f115880e3a986f21ac823e0da83823a48b8a1fa8b421878692011846611b919e92f8dce48189870f08bce21396ba3e68f8245483e63af819635385f1187c3c21878a22241461f38c8ea63a29ff2344861e4834907261a1e9115c80e3a986f21ac823e0e0836a0f08bce1158e920c387525d289062998ae64e0937626182de1a1884282d9bae40a8eda3044ae70f082ca4828aa75328de24434a6728883c2261884e1638ea62f38e7e3858c3a35a8c823218d9e3b6a01e4f682de1f99b9a6f79bda6d7851e01ea239261cea63a49ff229991a2258c78a24ec6861a649075d28ea6241893a4679ff239f919e3a98e1630195a524ec84e5d28ea60f08e925aea7623e692623e0a0da7fc83e61fd819615a8e7e97a8e15241d74a0f08ea648194ba4dc88df7fc8e7e373910d1d4ce0e1d488de52c94ba4dc94c21e98dd20b39bbd237d3ce23c95c657d88469d847533a986b238387524808476237890624e8dd690e91a64f682de7619d1639aa2266fc49070f082ca3fc8b5a58b8906443493b4f8940a1a182de3789bb1237ce0e54288de4e293823769375237c2ca6ec9bbe1ef9d611d4c46648087511bcc48621b9ada1bc4753467926e481a21e49846f3121a6f6361974a21b8e4a3a986f20d38752121a6f63a9a04a21b88ae889880e1e0cd6a36b475313783411bcc48621b8e4a3a9893a1bc474f005a29d1bccea639284869bd974a1d3a04a1bc8d862b98ba22e28bea889896231a8ab91bcc4869bd8d86363974a1d386f223787521e0823e2d54753121886e392823e0e0836a3a98b8a261830e3838752288c84ea234753501884e1d449872cf893a64a48f30f0a0fa57c48df121823e0da88de0e0478321b8e4a2e88beaa2b94d624b878200b9f31237d3ce21b8e4a1dd86822139efe8bd46f31bc94bd1d3c4869bd8ea68128d8621b8e4aa279ff27cc834239f802e31da1b213746f3121823e0e0836a0f0950e21b8e4a4e18dd60b287be4398f863ffa0a21bc47470b287b64cd469b21084c21d3461f6c891fd0e1cd6e0758a0508fcea608f926649a869a08f848657e926a2ec842252f92660e0836a0f08bce2ea884e0e182be1878b460bba76a57087e64c7843e1d1a7ce3e68f9e8369012a22a11e5629536889976e22d88ba1778af91f9c3c27f6a37d1d1c1f2084a5f657b461f57e83c2) (ReplayFast.packedGroup 6 0x2bb83a60af810e2f383ea3df902a49e92824998686a21410f11a80321ab91ce043863a9ee91dd467c22610e829e0a8807e0c1a5261ab91ea49991ae4a082ca4829279460c8ba21f513b1ec93d26aa95d913dc4f665b50434109d3543ec43e8c142935298f120a441eb005802a07a50df0a388b9429daae73c8606736508778386226b448e301888e13dcc8ca3dc50831859d5d410de021649e51406dc0670c90031649c5528dc8c62328a36054459b1668bf93fbe10290294cd3f1c68655f4fc336996f293c829d3efcbba6a74fbb7469dea1649e353ebcda63278dad3dcc8c628e81513d8c022011830a8a44f4f00f96dd3a8cea28ea88525444f4b2f6a6093cede6269b85967844f3378d9b961b29e253c8c29a54f8da5166da1a1668f221659a693c8de0a166c5b21669a293c6c03a00781e9382ce0a6d34f177df87793c2c6127574f072148ed721096352d6c2ca2d64e1300880460c44dcb1da87623728695316ce1231643970e5a7de5f14ed30b78bc27d2a1413a8e3aa5384d636b6a5260549f5d316cc5a73b4c6f31b8d61399c2e271045ab5b48e664229c0e16a9a01399dbfe9ae99e5396c22628f417301f922e05c459f682859d391c57a9fa818a10745b77708e6277645a3215a761167c59e16885b659b45a368385a26894d633589cf5385de425e085b684c8579384d782735859a7494e0b30e859a6d84dc33a783c6215a47a8b14db33e0a075328cca23474c8b0b28c891b7df9a3288e511b1cdb21b19b921b49e211b1c6de1b19b8d36cdcee94e9b4d358de661689dc934dc38e0208305335c33aa274cd30f1a67a8b646cf1b39e39324c6ca78a4c8b1ed9b5531bcc6e75285927854c6f166a47d1b3de6e1b39e2931ae136a274c5f1689ba1316d7767704c3b6e29b7a16b9b49025c096a174b7f301a27122ac8aa2cc4aff8b68f9a8368f8220587fe879a8862bf82be8d54b731db8cb22dc475330e875282798fa2df47531d48c3b71f9c761b186ce1b29cae701a5aa6d04c1396aa4ca39f4b7f71f9c061b79b412dcc4da1378e4a9d947532dca8627df801e1d44b73026a59e30384b52dbc792834408b022a1a12d8e4760d2842a3359c3e3c74b3338c804a3b94afb10f81220e74ae74458d552adc4360cca80288c4a67528954e55183260fc8ab63a683c62119242491943655d8f022998e265558ef655e8b320af8afa4ea96ba9d887a63e695728398f8283691521a0a3be1fd819615a8ae6373a0862d8951a1ffa60217d84a235b8e8e812a6d23918b8a3b84b630f1a8892b9cbce3a68ae52becf025558bce21183c63a683262be4b333c095562f388460f18e9a0c991124ea8afb2bea39a4538ae52bece263a68dce3748e6255ca0e60bf86822d18af92b9e23e2db4ab7551954e0fc94362b98ab62cc88460ee8bce2dca2da3e68f8283683e2a2182be1a08b612dccb5271b92464908dce37ba54a2db8e8e5464b6f2118e9a0eea2da9528f9a5468f8283687fea254b6339fa1361c9872a33d99761ff96092cce01e54d4aff3a683ba21187f615a8bce8b68f9a3e091528ef8ebe0658d4e17d4afb1c9872a1ff91792adc8462f393aa5aea88e9d891123e6953655c82be8368b4237fa90e2ada88639f86823439f9e1ca4ae75518ae650d8bce490924655395567f782be3be957a38ca6964488b8a4eaa92e55c8b429164ae754d9546807954d2a9c04a4214a6754d954690894a1287cd6e2d981d64f085f67e5a58e68c49ef3698dae361896d261c6b29f58dc285f4983068a189241e8768bf459f6829cfe774859e69148f307f820653f48e75358779237e67222848bf870a64d225d606534881a53946e326095351b5c6d61b89e321b19d011b8c6e21b39ce91b5de4673b86d678847ef2d28e3288347eb8ad993e3a247737d198cd1d4c7068f946f3314806e236423706082351b9cc4a14a9ef9106cbd288440cb03284191a4ce0281e461f626a4022cb940d0e0cbaa2e2a52d0daccee53341073e686ca6f8408b3a98e4a0d0a6f632c84de00b834e6fe404b0418486022887208f83820da8ea632486b2187869201286e646e93e218986862109e8e1f49e822039d5a1b7849274346e70128692121808a32481060e0836a0b29d1258c88421f4404b1a48ea6121808a32486b221c823e0e0836a0f087721bc8b3a8b5962a1a4836a0e0848608f808a21c8c923a986b23a486f20b2861e0418b8a01293161898c061b946f34f7868621087927a046e737583c22f3a1e63df8f8640a8ffe4348f6e1b98a1e4f746e72ce83721ef86764c886f62b7874611d8e6e5518cc29e74693121808a324810621c823e0da83826da86920afa1e63e18f6e57e93ce0dc95c11a4d5fa4f38ea62ec8b8a23c992a2bc8af62cf8eee10b8d8e9cb95c257b931e57788425b846273a98eaa225461f3a984860228c921ac810608f8c16115c4669b58e0a4809265041c486022887208f83820da83c23a98e9232486b204184569b5861e4398f7e)) (q (ReplayFast.packedGroup 6 0x85c8e8a327a051289e01e57c4a074ae92b63bd96ae2818a264e2d50621c9c121894a273bd96ae395964e3a694065238ff228995f1281cef65aba402395948e2f3964e3a683c250192ba4ad96822d58a0658aa2d657c8a26541887210e86264d38d6690f8f6a3e0920e8ef8bfa06587fe9be4a2759383f24c2844227b8bf9281cbea392886e9bd8ee63638ba201298b62fe930a541834a5358a25025cdae27e809628153832619b2255c536b4ae92b63a6a6869ff962a5419337211930f15b8cd1189c6269b3530b501a8925234f530f68f5209f529f350a3011cdcd4e1cd524b320a8fa492527721c8295368cbee9d59732a3e4a1f35b8b660758432368a87e35b8b6610ca1b62874c8335b83322d981d610c92551cbd7561cb8c82605526f9cf88e5495e0f6287cda2495495b35b81d62568a1e17d812e983953e0a652632018751368c2a60a7a52a54f8da1497c1d648e82a5495df9617c524b10f880e22e523b35b8b6694a8dad48ddfd68df522b068a8f1303cb529d5976a3034e6715b8e65485d24e44e521388b8d122d49c6e969520f0f0a64d482e1b22809f7a167520762d8b31480c8761899f6d3d8c80a4808f62111887649452032028bfa638a8ed47fc8066d051df21b8295476e0868f64d9b3738dfa37b8ebe7fca04a36651cf1e6a921471cd6e2d981d68088dae7e5a52a460cf2217c513b210a26d43de26e493a64d3eec87222b4eff62d97d2362c87211049ef35b8b6607595ca1ff85f627b8f2118ec7fe18e4d471578ebd34dc04a8c04caf21d8e4a7eb833210b90f62e9812a0bda2fa5cb4c0f21b8b528e58b31290cd5aa1c495b2d99fa24f0492b2918151249cd0e809993e39f491b0c788368d646bb21c925118ecb6635b93c28089f9517ee09a2c744fb826a025109c8722cc440f068867268f43070f1884e91ea2f50a5d2522cc415f34487e9043ca5225640df10c8b69023c2263dc810e0a5842617e80de023840e0c1815e92984fa365856513ec2260a68f729c18a3e61789aa07384fa35c415f11b86da0579f42344a5f10c1c2263dc85fa0378306103c4668fda4a60a643070378226109843a3dc830611aa4a61598d124778efd0c1c552499a4a5037c22617e842610e82960438f7224980de0238306365956e476863a1ae4307089808e10e8f7292c8a421038cae18e830647686bb54d98a2473a53e97843070898f722908cae18e8b122bb8a3e2e7896a2fb8c663288e8294f86ba97887aa473408f0c18d3602382991aed5364709e3674684ee762463b1198d4695e415f0a385e9037c10e0a585fa249822605780de18e8d9654d91da137901e005a57a1ae87c24f346bb7ad98ae746463b0d282260578bee28f896a2908daa2e78aee2c4892a3198ca24718e81057cd8a9ba40df0438296109843a17e8926089834a3dc80de2908a3a3638d962eb842e05791da44e92425698db63c5415f1378762005830695e8f32227a5e1037c10e0a5842617e89260898f7224a834a2c4a092013891a2bb843a47184de3a0877a18e86ba3038c26347858a3518fba628815e34d80dd351e4e602180dd249c10e0a5842617e843a0898bee351959e35a918292c8a3e25a8a4236a840e2e78baa2bb8b1224a8926328a1963a091c6089887e92c51c77dfa6b1460d59e35a82263dc8d8a365918255591da11a84de005830612d9f1a1d893f257587b6978518336591c657591da4739181476ce523ab808695e4d47043829610985fa10e82263dc858e93991da362857a907828e46e8d45476c2269c18a3e36a89aa7d9519b021a731351c58e939837ea368d9613797b654d92424e6942e552804e0b2856e0239b8117ec4260438dae17e8da646682260a691d636097723518bf9475c0929fd519b0a3a4ca48645fb36b842610e829604382263dc91da0a38d36929a4ca94885fa11c91d6466959e1eba5e1476c10e47691e3119846e62785ee49551db089829a36b8cfe3dc91da15180de8de51df08991dd476c22647691df3638a42262892a8964d47163989e3519f7228f51db36b8d12109843a00251d70a3a4a694885fa49246db11c84661b6518378d9d8a326c6126be497b25e8c9a4da513b39f8009109c22647484251eccefa526463b1ec9139109c226043863a2c58a3a2eb834a2da8d8e460842518ec2263dc863a2da8d8e043841e2eb8a3a2c4842a82491810a5c10e0898f7210c83322da841e10a8bae28e829618e88ba2eb8a3a2c48d8e824887d0a5c1220be829693897d5474c2a201f829d2e6cb9a55551cf47387ae1e19391473d5421e393990d1df266dc40df089829a0739e7a0d180dd471d56e32b8a41470c7961f093bd46ee48226781e9043c10e20151a74679ae218a9d65467c5fe1819ab91ecc7b21eb87aa4eb4eff57f8efe575410f0898f7210e82a20a7807e04386392dac22628f8a422eb8b6918ec226013834664da481043c22610e829e06582a201fa526091919e0cc812e107842a0ed8bae2058a3a) (ReplayFast.packedGroup 6 0x2f5983529ccc223d28f99289c48a288c5f2890872927bcd6a276ccfe36b498329c81d259a4927081a929247c3c20f947c73be96ad18cc63216e46bb13b9d35074c1d25234423344848a9e743ff12295ca93485ed0c5e6320a841d3074964d080c2f62be41d310882020c583fe07496921ae84367fe82be3a683c22f296ae58a8f061f1934e069863a0fa8bfa3df97d240aa1aa57c47c74ad92ba10d833283da0f25a0a0e25a746bb08083160ffa3c9169c65e689442308083160ff8421126d7322ad442321a9ada4ae8ab68f243ff10888722ec8eea36381524ada7fd0c5d64e0c5934e0749692069a8f25414317080843e0c596ae3bd96aa484a0050c5d50608081d25a48e9a67a83162f283fe126962a5aa98ca57c855e56c81aea22903240e90123e3a11e0fa95720af90f9157c43e5f4449b541884658a44272478d910ecc016a4243170ee83c25374203523964e501820207496920ec962a0c5950612695f283784265ab449b58a8316541962a4ad92ba1ae96ae38a884a3a683c22f2849a4d398c63df8f9240a916645887f63b3856a35d972a2fe87fe5f498b68bf841234496c61829919126ce9a0f0843a5f48bfa999924e89b43173a683c22f28846334a01e8b6911215a95f23e682be3e0a0da454a3be99987f20658bfa1a083150ecd64e3a694064ae92b607496922f2820247796ae12695f26ac83b2541449b80a96823a683c22f2849a541886a6da98b64d38bfa6318a563548f8a3e48f5645889823af855e55c449b3a683c22f2a2c62158dc23e691121a08f8283691520afa3be99987f60658bfa15a83171ffa8990c4c04a950423f0f0a665080c1d25a4948e50196aa080830e57c8e0e90b82ca0c542035aa8ef65ab964e0f094064ae92b6187820258a823e541887218993164d398c63e18f6e621a43e56480e25a09572345849a159423f3bd96ae080962a3a683c2211a2da3e68f9e3e0a0da404a6662fe87fe980848a8479571080ce9a0f0a6f621b8d8e62d969e2fe8992354a89254193164d38a4e3b041d30748202593948e4ae92b62f38e9a08f921258a83fe5ab85a621295064929ffa30a934e0af808218e8bfa35b97d280895f20c4a1aa3d6802e40a8d7648f914e276463b2f383c291945a7484962a5938a265f48bfa8b6a54a3e68dce3e0a17e1f1a1e50ffd62a2d4964e4ae92b6876a7764e095f108fc1d2593948e3a68bce08083c210d843e541934e07f823e5ab88560ff8f9a3e0a0da993a3bea2187f62fe81961a0856a35b85f622987fe57ca01e335962908fc1d210d95060808b5259392ba4ad8c0e8768a2658a420307492b64ae964e5aa8ef65ab82029ff9505080cef65ab82029a1962a52383c22f3823e4d3a43a8b695f23e68f825f4a64e2fe423f0808ef65ab81d2497936a2fe42033bd96ae4ae92b6074843610f95064d381fe080884e549a37e2fe8fa235ba11a3eb8dae3699c128da8d1635d962a9ed9571080c1d210d950610f8ef65ab948e080899e9c58d8e386a6f62c4962a8cb8eee8998b8a08f8afe24942039149682074843e4d3843654181fe3bd96ae52383c25a785a658a8e4a21b823a080884e5499b068eb823d169c326389a1a5074c1d2523964e0f094064ae92b61698bce3a6863a54189ee5ab8a224d383b257c97d22fea64e3df902aa464a234978bfa214a26e40ca0da404916e288a43258a4a2338a90ea4828ecd18ed64e5238e9a2f381d20f09406169863a5ab88568b18dc2a2391123e6868257c82be3e0a0da454a3be1fd97d2065856a2fe82e24968ebe4d38dce0a98b1a39f463b501948e5938e9a0748a22a2495f22fe863a3bf49ef38ca44e21ca44aa1a8b323aa938d074d40616981d25a0948e5aa92ba4ad8ef65aba6f24e2969e5aa8ef65ab964e3a683f23fca89208495f22fe89ee1ff823a6a541d352385a65aa92ba4ad8ef65ab81d22678d8e386a5362c48ee22e28ea68228a428c79f35074d6aa3bd96ae501964e4ae92b65a79276541949e21c86263028d66a04930a63f81d28a582a54c2c9324d3a72e03b992664b8e668eb8e0d49dd6aa3bd96ae5938e9a3fc810e57c934e27ba8922fe520b35d9572281cd1236a49278cea30d080c2022438a528d445a759392b64ae948e5018e9a2f38a065aa92765ab85a654183b257c920a24996810ece0de844962a3df834a21a902aa27868221483b1482cb3610e934e4ae92b6482962a0c88e2a4c288a610493925a7899e9c18a3a3608b122bba5954e4cbdea37820624391725d78f2d4c2ce2a2128bce3a698b62fe920e3df8f863e491663db91623b3959235d89da55c520b2f3834a21a98b6a278bfa1a0920e3df902a214a885169d48e2f38e9a0f094064ae92b60fc88568b18dc2a2391121108f9a1a095f20af8f82836915218ea3be1fd8bfa065856a16585a64828ebe3568d66373a09a8ad8e7e1c9872a8099572229963e5a080f665c52774ae92b64c29276541530b59383f24c284424718bf94e3ce32)))) (q (q (q (ReplayFast.packedGroup 6 0x4b0891e81a98c606582be5a5a2e635ba49a5a185f25a88a5215a82061fd90363d5a11a09e8646291c0e212f8551287c04659583c24b084ae2f08a7e29a8432287979e83c96965a88f4a264904a432a00e3df95769a2a06928fc3c2a22903a8368f8e412a06a483a00e0af935255d84328c1495325489771968bf9254ca7e4b092ca198866a55d9352287812e1228432433a0f25a585660e796865a88cc20af890e2928951226d6322069655204c5960f944af011940e12b8046595a92e54344af011940e01184ae21d881112bc0462fa889229f889a392834a8049f6ea4ca6aea148d862e88bb2822845210b84ae0a28cfa36b8c7a25f489b01188135958de658c47df2be96551b6dc522269c81135c452a4c44af2d5a62d121c58200684b108dc0ba08d447339288765c944636b9a082771416b049a25903fd98e7ae9eae7ac80fe6be40470118169064c2069ed409717b91d617d40472248046121a30235f8d8e38c8bea29f8096809a57685f8b520cea756064926d025ce328098892121a3023618d7e3638b329dd8b522faa696a31809600c802238483aa8108432051409795d8d9633da02685f8b5206480962018b1e03781b224b43df00b832e42e435f3b09c7d037c5ee97985f5025c81212b85122fe9f72948404703780965d2912249e83262248e3285fa57603780960fca6965d2912211b84660118e920ee8dce2f0835e3bb88168d68f9a3e091520f883e60af8196651880a88f85f10d7c3ba3b68d9620d8c6e8d68bfa3e68db217c40df2faa7565cc9121025ca7e025974a4899121025cb5271b8e32809a77625d912200c8022025892e36380de8c08eee0518baa8b7841228f409725d912211b8466008803e0cc8e32809a57685f8b522fa8b1e2e58b822e7a30236580960d784320f7435f077859e0d743df84e97ad05ac89229f8462091845205a830e1218b328c0881636383de0fca76208e93ce0b7937e69d43df224824611483dea4c8dc10f7c24622484522a386d905ac89211882461148a7e05a84725d28c023738dfa37b83de2628e32809824605383f25d291ae4fa93fa4ea81fea3ca1da03c98e60698aee08e8e1a4ff4473224816a0fc8e329a58ea6118847213587de3c78e328098246053889211499224ea90e203c91a91f7cdfa2248d127cf974a21e8625135ca7e46d84d511cc3f238c889229fa92e81683de373830a39fa69649c87dd05ac89211882461148a4611c8c8e46d8efe3738dfa37b8f2a05a91a21e591953cac66a7144c8f22484620918452291a2b63448c8e3b0880a40184213b0c89e7154c8f34484ea1b09c7e722880a1c4858e70084223128c8e8924a4729fa932291447311c8dce5d28efd11ccb2e3fd4463118847229f830e2cc881622483f2111a7624f382de47f44731188b3211c8876370c89211193862a3ca7e0c382ce6cf889e6ce44731188dc211c86db22488061b693ce1e193dd1b6ca7e0c39bb60b793cd11cc2ce38ca0268ff8bc211c8dce2a38f2a800447338ca02639fa2b622484868c08d8e0548a7e0c388063b084721b691c248c4dc329f830e224844637093764dc82de1e19b3d370c2ce6cf87ae1e694b1118c46229f8dc25d28c0237383ba52a974a29f8c0237e8dee22491ae4fa92da876a04a3a68aee8c08baa3d8a39e471940229c93fd262ce323448e8a7cf8aee812a2ae2624dc3370974a37b8dfa42f8dce52a83f222484464388f1f3c793dd438cdee71f871246b93aa7fc9c09370c3f238c889229fa6965d28ea6135c30a8f6446329f84621358a475d28c023738a45300c30a2e9ce7e3388cf67fca08a8a24a474e1910e0f094e1135c89221e92265d29251118c4620a5ce320d288769aba0120a58d8e05444731fb84721fb974a38c8a7e46b93de4fa92da4ea8ec220a83c23a6a00e39e90464128aee40aa88a4ee91c64ff8f4a5008d8e87144738ff8472551960286f961d11cc2ce0c88ba6332954d118d74a3bf8dce37e8dee42f8e32809a3fe3fd816a11a919646884c21e599f905ace32809a3fe3fd9252812a1da7fc88168c08aee11c8e922eaa08a3238cbe13594a60298a46118a3fe2f08a6a4ea93de4fa93fa46c9402370a00e1a3868a0f08bda0b69046412902a4328cde1fd816a2658a862358c0142fd74a3449f3e8128a053fdc2ce443980e3cac3c24308f2a8fa96013bfce328098a7e39fa2b60c28ec333da3fea1d99e29b888161a084733bf84723b08f1f1e593a93bfd3de58082ce1f44ec311c93ea4ea83c23a6869911cc2ce1f48ba6553430b11c802201184660c287292e9e3ea852a00d2bfe51e1444ac31e588a1262e08a8c040e70cc8bea039877d245c7961e1953507dc3c22068afd039c0e68aa898a2e89f9a3c740e721d833232ca582137842e0368ba65cb40b70ca84c607d80e624580b5107cba61074abf1a190e242f8ff62b08abe7124dc381aa1868034c0f0ee8bc20f8a0168004b1b9fb95c12bfe16e861a7512bec81e1f44ab7) (ReplayFast.packedGroup 6 0x2cc881622488065d2878256b84322449c7d1e0cb4285c8df6303464701182965a4962a1918b3220595f259386861e18e9a0f087d21a682ca55c95ae50146470a5804658a974a4ad964e3a6881a2df8bfa19187822d296822e58ea63b69ff236a4b974ad974a8c0a19635d8d8635f969e814a31a8ad90a255c905680347834ada1d9191c62633d878115cc79a1f09545133c04613396ae2248c7a201965a57f8646504833210c895a15c46475968e9a2f383c21eb82ca844a1d23e480e24588b961918c8f86c8d4e3514c7ba438dfe83fa2b6a2e82be2aa9412222879a191d65a55e968a0f08bce8e444cf133864531bdc3270190022fe44cf0a59fd22cc88162248806451974a30395ae10c895a1339c55303c04a8c08b4285c8dea812926646b928249e8c031a1873f0b287d1191c2964ad91c6593962a2fe83c2206865aa22a0da412a752473864657c873e5014ba3596856e56e4b97343a6392dfe26e493823d12bcbc212b49572c98a4a2554ac32f6a3292afe3fa02341f70ee83c2539404701181f63ec475738e8b52344a65e3a18dbe967a03619bc756877423319e9c5107dcefa07d804608c9512596a8a657f423301181f619b8abe18082325cc833a9d58e3a2d48bc229f8892596845a88ba0269658dce330968a30382be80d83aa11280e20a3a52a7ef969a6a788d242b90c242c984e3e489be8ef42332248bc258d961a7f79f6a0af904608ca00e2994abf01181f65444a8f04ba1dd29ce09a965423308c8b52a3a844a8104a3f38d8e2e3a347730698771244c91655187aa570447f55e9636596881a1e589110adc9d276841f719b804611f82b63be95fe59683c219a9a4207d8d025a242b73be8a7e4b492ce4d595ae0ad957a19881f5287c3c243d447f3be847e19b8da20cc8bee01197329d58e3a2d48bc229f965a4d5a3d60f0a31655e9c6e116a22e8098dce37b8cc25a28b2603ca00234282be5a69976290901e94a877a1a0a88640e8f8e247819628048bf1309d8d11fc04658d965a011866e4b492cea3e93560f0881a3a68bc2287957a1e5867a22888be237904656e8196069902a11f9699287c04619b8d124b492ce716a2b5004cc52004496b3be9699254d6361309579244c3c223749030b3a7c660347731dc83d9239e1c281a489735d8b6a500466f0118efa225941258d965a38e83c24438dce66ea2b619b48973be94123799659222cefa58d480313083cf616a59275941f759695fe07d96350adc3322fb8b5210c980a0ad83ce8fc473f56b9246a3e472f00a84e50ebc72a1de43370cd81120eb472b2c79f9aa1e42b70cc8b5238e8da280da22a4338a7a0ad88e519bd65a504968a80b957912bdffe63343933458dad011c3920118bc212b873e19b95fa0b7950e1f9965519bc3920129f6e011839257e82de2f096321e18de22af965512bc39201184ae19b950e57ea8a6595466f0e4804a7db44af0e4804612b950e57e971658c44af12b80462248392201843229f8e0e72b8de257e45732fe856e15c45770ee969648d98c50e4c72a15d84ae0e48046595881e19a83c25a581a63a6a8f219b8876543472b15d84ae0e480462f09656224881e19a83c20918e9a19b8876112950e89f81fe1f98fa20af8f567fb839e2bb8b4e0388e1a5a1827a29496a119bce4a0ce9fe21dfa4921a084be35d8d8e1fc96a240d82063f7464b5a8856e196864915dc04622485761cf866ea14965654383920f084ae0ce8e4a82480462248bc229a8e9a5a5872a447872e2ea8bb23dfa39e97d94ea0f88aee08682be222473f011935119bc57601196561cf83ba2f08a6a19b8f7e7da872e1a3cc225a8466f0e480461cf83ba12b88922f08a7e0f983e219b81960af868e386a7160a2a2f91a3c33a04c889259588225a88c223e6a0daa228bfa35b923a1a3473f011950d1cbdf6a66c99f29d7472b29c96a119bc33a2f08a7e0f983e206582be9a0839e048866e35b92562d9468f2809f961a385f20a681825ba89011a3c80a1cb466f202872e2808d6612ca60515dc4ae0e48046a4c84324d4439301196320e4950e5869f6a41192ca4b08576224887a803862655d8c061288a8d191c66e2b045770e48046225963254380460ee8bfa5868f9a836a88a59545733919c310e4c4ae01188922f0889aa14963259583c23a6895228f95b628793520e495761e5a00e237904606581a640a969611fc7f635b856a17c85f679087123ae9e450e4cbc201184ae2248952a1496325958e9a2268a3e56d8a1e4d483c24b0833229f8a6a12286463df8f863e0902a42d904aa2187f622886821a3873e1d0873a15a857615c8afa18983920afa2e61ca96862dfa5022c9a81a7c0a9165a843931228afa5958e9a4af92c60cc8a6a0e4979e7d490ca5a18b266339c723c38dde24443930cc8a6a1048392363a71625a969663396850e4d2c22fa9f025a890ca081898e2649a7a6ad97525a5839235b847e200a0c92becc062a3ccfe9e7464712283c2)) (q (ReplayFast.packedGroup 6 0x17f9c1d013c04e0648fb1013c192224940e013844654383ba20d891a3e69f6a3e0a0da45490460e1935219a82310e1c192013950e5038892111891a7da90463e691528368f8220d83ba0e1823308c88a257e87c255d96567158bce3a6a1e68efa88620287f60af81961a0848a15a8a210e1c192503889201384465439656227819219895762468f9e3db8f9a3e0831e1eb404f0e18192013889221d92c24b2804626096562079e4a201880a4808d6a3809e663ae9e6d0e1c19201388761d4404f064940e011898258c879a0c8882a013935219a96560f088a2412904e3e08f6e63189225a596869aa9fa9013c192503804e57e9d120b287dd013c19250396321e6965620a8386228904a3e0904640a83c24b092ca2f38e9aa22a886879a3be1fd8bfa1a082be065856a88584a2189865a0878216089841201396a25e6849e2b085f235b9695196d04e3db940e58c83221e6829a1e08f1246944a335a84a10e1c1921968bfa1989576595963220a940e0c8879a4b092ca1d487560af8386087821610487aa3d98f7e1ebc7829b6a3bd1ead02aa2186828859e7a92982a50e1c1923a68bce1968bfa19895760f0882a50383221e6804626083863d98f7e8ef81960a6878303881360de8b365a14387402902a1fd85fe1d68ad22b290ca263a5f65a88ac25a58bd20e147573a68bce0f0882a1e6a06a3df8f86402902a3db87f68fa85fe85147534b092ca1898662196957627b8bf91a3c8c62328929039ce4a0ce88769ab8a6e2d1972e5da82fe0ea80e604e80d232b467b1a3950d15ce8ea122812e99a44cf38c878237f8dea38c804a8ee44a7075829908ce1ca1eb8fa5064c19201184a61fb84ce224844a15c8b421d4867a12e882e1d58efa57f957a1ea82311d5c8921d5482f2d0a0ba2f383ba3be95fe504874655e467b224844a34d8d8e201823a19e9a9623c931d1d4c5722d084ce224844a52f867b224a0ba49845731338892112934e5418efa5ab8d36363880608e81fe6a544cf38e84ce0eea8ba809934e4ae92b61f19682448a1da2e994062c88dee37e80ee26281fe99f87c255c44cfa2e950512ecefa4d544a706484a615c84ce1fb8efa1d484ba0ce8e3a0ee8b4229b889257f883619e957a1ea86624c682125a98be61ca88861df47ef3be8192129857213384ba58d95fe80796591e0cb4237da739133c19213384a51d4c4ba22484461338efa0ee95fe50482ca1eb8bce439a1d23df80e27daa6b689544cf12e84cd1b6ca4a898467b2d0a0b915cc4a6a2e84a615c829737f829515cc19212984ba37fa2b615c889211188821b6457315c8f1d133cefa54444bb2d0974a7f484ba133a756116a20288b44cf2cc8d363638892201844682e881613383ba1d493ce54d95ee1f09051133d38652f94a253882ca1eb86622f388e512ec8927f48aa50a5e1360a544a70648046129950657c83ba3be96ae34d8b3236388165a7a88e30894067daa77641195721eaa8f5129c19201184a654192ba59392b612e940644887c512ec8223a68bce4ad92ba9108f9a4548efa5ab8d9a2e944a7224962a54192ba59392b63be882e5868bce3a68cd25ab8f9a7da856a38c91223e09152411a696501891e3a9879a06588a21658bfa1298d868128e8e128c4a217c44a74ae92b65938e9a241447f814a2b5064cefa064429737f8b95064c4a60648b4213388924d5847e0a59636946880657fa0ba12e95790a5d65a3a693561cc881a0a595fe1e1a0b6135e0da412a5d111fc4a60648bce59683c213393562d0941211f9636a2e95fe1d1a0ba55e447f5968732206829630095fd0a5cbce31e8dfe5a6a2b6069957a19e847d064ce321338c0e06484d60cc893a01282969dda302580891219a8d7636383c22f3881e23788a2239962606990460af820658890927eaa92a58744d722487ee135881e1e047ef1359601064cc0e38c87ee0cca77624e891619a804a2cca3022058d7636388a24118fd240a8cc21cc8e9aa21a0b61b8819257b4cc3553819259247ef1cc87ee20687837f48782012a8c205447ef1cc92864fa879a0c8866a20a88a21e0904e37f8f6e1fb8922590493b2d08dfe0bf893a93d4c0f1338c0e0a59321303c4ce4ca8e9a0f091864628732303a7764489312245a1621a64c0f4ca881a1cc918a38c9fc61e0493b83fa515129c0465ab804659384a60a59629129c4a60118e9a0f092b64ae91229dd95f255c891624e44a7011881a133934e501879a0c884a62d296822488f6e413a5d1129c79a20680462f38e9a4ad92ba133934e19a88a2411904a413900a40a91523db84a6a2195f21a08d9a8534b9783f82fe93d99767798e7d191c0f6590408f26b808d133cefa13380465ab8bce4b492ce19189530cc888b10ca331191d65a2d0941219195fe84487ae0b28f7e3e1900a3db888a58d8e3a8f588e6198a31255e488b20684a5191d65a2d08a6e2fb8892a2e8dfe222a2b6206957a21f8952964866275b44cf13386467f48296) (ReplayFast.packedGroup 4 0x5958bce3a68a1e56d84d61d480465aa92ca4b08b462f4869281f8df2812a2f119ec192039889a58c87522f396560f0849e01196aa0139faa8b9969655d81a61e588dd039c4d601181925aa804e224849e091a1ce11280e680444d706496563a6849e57e867a58c889a1a78786135467b012889220181922f396560f080465aa849e19e891e48398c606595b65a58bd22684753064889200281925958e9a01196aa01382fe57e8bce0afa06a3df902a1a7804a19e469f064965658c889a82d467b3df9f6a06496560f0849e89f9f6e543464b3e28f5683b460399087e5127c1924d48602064804e01196aa595849e1d4950e20783c22d18a6e22488060028e4a5cb804a2428ee644799ca5a8867a35d82123e68fa2192a3523e0909e56da3be28a895a26f9695180c19201380465aa965612787520ce881e0f08b4629b92c24b286020bfa1cea3a8efa0ea96b2048828a39283ae1a0869ea21903a7f9a6ee19e47530ce92c24b28889127c192595881e0f080465aa804e58c8752543961a3e69f6a8369046803957658ca01ea2295fa12795b51d4c04e01181925aa92c24b289511b6c3328cc465b373a54915cc9921b6449f0bf8b4615c438799aa8e908cdc32))) (ReplayFast.packedGroup 2 0x39c0ee294827d013cd7a24940470648892002819203984d61d4965601380465aa8b4612792ca4b08892192950e21e85761898e0281f464b127866a064875259583c201380465aa8b460cc867a5a186925a598c629586491a4c192127804e039889a)))
set_option maxRecDepth 524288 in
private def tab1 : List (Nat × Nat) := [(0,55399466),(2,66711744),(3,24753123380773),(4,515403273611205962635782),(17,31490589),(18,66975412),(19,22969371628049),(20,16315023723145),(22,66968787),(28,13219817402511),(34,8985303291095208),(35,7296795679728785),(37,4259608950400701608),(39,30913940105),(42,8636626986706594),(44,32125832838),(45,29490467840519),(50,13145724755594),(53,4439649310555860135),(55,4421844090102305960),(57,4902700982944932364),(63,4258307123523383320),(65,2649307716688660411413),(67,4262747667444241),(76,13833189533841),(84,105667),(85,16449637535366),(87,17140191679138),(90,6415191361522821),(92,3104116989732395657),(99,27702433451),(108,62740103),(111,16454869930151),(116,55673428),(122,27425577607),(125,17063668103707),(126,32122949799),(128,13287192601221),(140,12942122238001),(141,14179201261193),(143,19526681647645),(164,6415123048637068),(165,33476143769),(170,16317849118379),(171,14179335478925),(173,3537448191894244365),(193,8391708130841),(194,16796054013592),(196,34276208308),(197,21512918664),(205,14864921993863),(209,3212414830327654950),(214,8354387356111013),(215,49365057),(217,868657186339310818333),(218,3284185508604034073),(220,19257708261908),(224,17280324184781),(225,1995532937938808677000),(228,61969065),(229,2272955696431133692548),(235,2272956331815449743510),(236,27418237575),(242,7047331200645658),(243,4006808822984237094),(244,13079830937759),(247,1163827537165161588667027),(255,1116363541258790416752772),(259,6624288730003985),(262,16246439254668),(263,14521326185614),(264,8776738604931753),(265,8953285926556359),(277,4476101140643661464),(278,33484271257),(280,16380513033264),(284,34273578143),(286,8175711852450343),(287,4493834203495223970),(289,8248834239844517),(293,7048439057683078),(294,2300625637311062294169),(296,15761099019404),(297,14110750481544),(299,2995972832769044),(302,34129084944),(307,8989158971638946),(317,6624014254755365),(318,8777019662107810),(324,31724754084),(343,13287197848209),(348,22962928652814),(358,16243074618508),(359,16240656586797),(360,4474264337791513),(361,5990970032661004),(362,8315354557268013),(365,16790401081386),(378,25277581452),(382,603152198860711980064916630),(384,1007554825627279420045841),(387,34288012990),(391,33341648985),(393,17554119163042),(396,5408123800811478540),(398,2185491566045201),(401,13751690736137),(406,8624233004678685),(411,1995713574849786491540),(413,9859946361662484),(419,62490254),(422,2199836351795843610),(429,19597012516381),(430,6625942697169447),(433,12254117390896),(435,8598067397290544),(437,16791486097968),(438,3843903804776723089),(439,4169151857929825321),(440,12531148023336),(441,10281058110280196),(444,11407237199202829),(450,33463022134),(456,4476813809827357),(458,4439367835573112470),(459,30917873291),(461,11910509778445),(463,2185492645296665),(465,1659192255990739473),(467,24199113351),(476,2995972832765969),(492,66617884),(497,34146920513),(500,4268539525652),(505,3241020849661969),(506,8776880610693794),(512,2051486117367931232297),(516,5119329512230500890),(549,2887908541530414104),(554,8989151986277024),(559,6696446466223657),(568,2165426927223971337),(570,577245857898997371646998),(576,7982875423244),(589,4476100595317551764),(597,2996110820121608),(600,4296555239854618),(602,34144819265),(605,45122097),(606,7472301440264725),(609,17135624611481),(620,31853726349),(630,61983401),(631,22825489685009),(635,60119721),(641,65395881),(642,65045020),(649,919640016123224057598506076),(653,122051),(655,8777914221419170),(656,8530935485400226),(657,22725807625),(665,24471747624),(668,4493834069012474530),(675,7612422758410385),(683,8671255282406038),(685,2310156275984832214159),(687,1912486243806747106442),(688,7444245411029359130),(689,19662099986958),(694,2254038814370378574365),(697,13940516023474220),(702,30783656612),(703,31736821924),(704,16105633552522),(710,12531148023847),(716,34290891956),(726,2079664646142489),(728,6697630564434079),(730,16383060557457),(731,3429006858427067957),(732,8988464387024040),(735,4297793131534877),(739,6626351792806413),(742,34141720616),(744,34136456235),(745,4602449322206653090),(772,8773300747840137),(775,17144093698217),(778,17137095488136),(779,17070925867550),(782,4257390681363076116),(784,10738460324532740),(790,16240656543789),(791,4256608639892867604),(794,17143948734130),(795,12942391724192),(800,7473197636989585),(802,2959572290268838425),(803,26146865738844),(804,3429002803305275413),(806,12938335248935),(808,1173300048544921586585750),(820,4296761935680543),(821,17136699139225),(845,34290916532),(856,3483476540207735428),(866,8985303419531408),(882,1182846347077307508543655),(898,4257390681363073044),(901,8315339091761701),(904,10281332988987913),(913,11842743254678),(916,31182112809),(918,16383071567505),(921,16240655496749),(936,66665535),(939,31182098473),(945,11429486858281),(948,4263157299426316),(949,17479207779899),(961,34139045435),(962,6626366556754959),(965,4440174804361358482),(966,27425580685),(968,16240785823880),(972,12943191206448),(974,8597928905074733),(979,27425588877),(980,1442842726172465160),(982,4475982331013661),(983,3681984076846471689),(988,99982),(1003,121063),(1006,34276210847),(1007,23380213668425),(1008,8316522924425361),(1009,6273821281380889),(1019,34139094079),(1030,12942121713709),(1040,12942121672749),(1056,6626366573011498),(1057,8386822673031722),(1058,5781250957926957),(1061,8600951751733284),(1065,12942121704484),(1073,8354665730480776),(1079,13288130026121),(1086,13285581990033),(1099,51199120),(1101,2678969353654309),(1102,11056284545341981),(1118,3898617360413706900),(1120,8315422332229768),(1126,1737242633261678925961),(1127,11426506760747),(1134,14248055216775),(1140,21512920197),(1141,16035841395341),(1142,8989158832432290),(1144,61962403),(1152,8987709009642655),(1153,17556937473197),(1155,9998691795745297),(1156,33468268697),(1157,10035937754765853),(1158,31724750988),(1160,11703801371177),(1162,4060497066513),(1163,11839114910345),(1166,14596089127561),(1174,9998689913027089),(1191,17556949260459),(1196,19730420481562),(1219,4296761935682079),(1229,8391709448735),(1319,17549412613774),(1353,7930658321),(1462,16453804856975),(1485,33480855193),(1488,31333109385),(1490,130755),(1491,28368005286),(1497,3811454284453059009050),(1522,25814917649),(1530,33216123572),(1539,23380213643801),(1570,10281065629633037),(1588,11407237869474308),(1592,34273581227),(1594,11969020128410137),(1597,1894190602793263113),(1622,5840366359381545476),(1630,23380884757065),(1675,33339572300),(1705,26213949583)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : fits4 (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).1 tab1 = true := by rfl
set_option maxRecDepth 524288 in
private def after1 : Store4 := carry4 6 after0 tab1
set_option maxRecDepth 524288 in
private def part2 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x35fa08a70a858a9639e2e00e818a12286ae2eda6e22f48e0d28acd8e0548d7e33fa2268329e52912825228a92dd3c8cd8e3fd8dae0548cfe151862622e991a0a196bd3a1c25a6b94df769f86126dd438b0e6838a2c745f77299c9a2719c9d0d4cf22166421f1198a71025cdae3a180965d28da6361821e0d48e3235f9066119985617d8cf63439c2a822956e9128a6642f859a47596ca37d828e5f450bf3fd858a3c882b700a801a052409736b8e8608785f650d86562fe82b616680965f4828e0a18f2a14b9dea1819af90adc3523438da632785f650d906634f8ff606f8d920ad8a237e7841a7e542b7280947e5fb84fe0ad421f17d8e860d48da61ec8a2236b84665d28d863638e3235f8bea33d8d0e7fc86268228a760878afe7e590bd087c4665d28d8633da08a7fc8d7e166902247596ca9b8a28a1a9956e21e9e7a0878f0942fcff6063ca022f5818d2bfcdea7f04a231ec8da635f8afd063c18e2884e8717d8e85362e77636250a388b844117de1b20d4d0a217d90864198da63a48d7e4c588ae22ea2d23b7843e55b90ba166953e162802a00e835236b974a35f8bea1198f1a339829a25c8a7687d50bb3fd90b30a18f09428c5f63a1d43619992f917dd0864198da6428859a17d8e92396c392124d74a3618d8e2fa8d3e119931622b88ba8b48ede3b6843e162a58e78b802a00e818a12284920d4892e1ab87529b88a763838e5a2ed4a9f3c78e8517dcda63a48d8e0549066428859a34f953e2fa9086119a2d222b858a9639e2e3b6803a062848a12486ae1d4a6e229d8e0e2ed8bd22a78dae153825617d92fe4ba87924b950a342190663698ff642c88ba0a190a142cd0664218e923698d8e3fd88ae22e96be428cdae1518f09421ca0a51d506736990631448d3e2bf499b15888ae26688b9147c51e13b850674e451f730851e76a505776989c6768505378085fe769504f3078e7d25dc9765f29331412d65e2349669411db0a1849da112ec4ba4cc5023119a05297950072fba251037e05203750034b48efa4a64ff71719f713f7cc3629d91493ecc98a88b8dc13e9c65e36649a70a189a5366cd9a4cc4a0f6388a0d3d8cd8e0548d8635f8bea1d4a0ca8228a765634f4b7288506707409f32c809d3c2cf0a6b485fe6af4f0b1818f093cad8f218199613c7c26e0989a613c6cc9e31c8d1d1f2d53e34fa58e1f246d36ab9aee1b49a7d31ecc7a668825e63c4dc31558cb29e7498b26285651f8c7e21988dc11f8d33219995551f5d10640884ea1b087061f887d678983621ce996e1509d693c3c0865b94eff44f87793b5c9ce794496b25a966132fcdc255544d33aaa08a92a84d221e46930c9869104fcaee2bc8cbe8e140bf02f813e0e288b90adda220ad9dad1ecc7b251d4ec31889db21849b193a4e46a5254e87637826a117425709598de09398f1396ca922c745f7693998e5fb82624bc459b17d859938de83e4d4425709582626734e13051814e2d4914914dc5361409da937dcdf66548e0b13f998d37dc502379c52e7624dc33c0957536cd8b26298a825df4da365885fe6544d9b3c09351351cd46669852e7ad4d4714d85326634d0b421860a1819b19340de561499e3533ec4fe746451b8b0851a13b9951330c28e715400f318807a236a702003462318586226af41037bb9d3e09b805e040893225182e67b94caf2719e4d31ec26e0959b0d317c2867074c5b0a188b916bdcc275a85ae76b4c473ae9e61190de5e1909e4930ed0662364c2301d88d9303cf1a2074c0327191352e7c062954878506dc15a09489422728c4606d4b9758584c25554b9334588e520fc83e59d88625854b1315b935d2aac0ea2aa4ad306c80b12b2ced65964aaf4ffa6c24fe4aab03b95592a9d2da03c93f928ac2124bd4a236628589287df7a8bb8a0127ece0a30e8592317417b9228a0227e8b9e05e49a70b89ca5268c07e578498b01fa2c9260c2ce6d0495b163880d254d1ca1ca493b065a68124dc4360cc9fb524adaa628f8dad249d8c65914923075829d123c2be0b3a722074416b005848e05a491f1ed878e551491b8a5821e05247730b38771245c49e8c949132d1833a24da07a3908dbe1dd449b21a9ada2fb8499242ce4e2ab49072539e5123cd01e0a648e71228559237c4922be466f2d1866e84248cb65b9e522519e4d231cc7231648a31228d6e17c489f05482263dc489b65b824a6b9488b15b96451eac7aa05b90f215448831228555131cdce0e8432b131832915cc57218da3190cac32a1d64877233879520de6620a8482f35b923a075918120ac0ee03c9395207ca3661747ef07189a51f7cc4665644ab12a91791ebc6fe81b46e701786e51bcc9d21bc47ab0a0922d1e5cbc263a478701898d11e0cc4a62247572e496d91d4cd8635f8d8e0548c351a7cd8e3968baa2da843a4474693211906119ec18264c466b2f39259192d9c6733825663545777ea87162aa44d72d78555127cb12390a285011cf0201141930819501) (ReplayFast.packedGroup 6 0x1439b95032d1e21ba906209680ca1bc45fb21c8a65032c6ea22b88ba478906209696ca47585c60588d0e4c48c7a17f816e03484125af80ca00085f9096d96e4c49c5622b9e52618986634382660969a3e6b9816e03484125af80ca17ee282110912e17e46eb0258046555455f1ba83521ba855e419806e5b285c632f90b222e46eb157906601b86f21ba855e419806e5b285c617f931209b9e011bac55e419806e1ba86f32a793111bad6ca171864317f9961157c55e419835201b96ca1718cbe22e8286646455f65b9e5a419806e3699e5232f88ae22e855e68f82664c4455f3c696ca171991a05b841203284427d5850f96a8c4511ecef655e439b017a1f90baddaa14c9d89087c50613f9eb502fce7239d80bd06cd19673c40bf87d8e1101dc47a1418502669406f36b81b201d80be143a4ca31c9dae0918096011855e1669a223699da634f89ce01b8d0e056966222e843e42f415b28088c2460821d01bda2276b9da62738fae166963e1638c720ba896e347867a76889326af806e1bc815a0e6455f0a39c1d143d21a730828e1ba41b302f811f75a8de665440bf142807646580be14184fe7ad9d1a58fa4ca021850e1668642343811e157814a06c8da5047e4ca58f9eba0478eba7b0411f47880960118dee37fa52a48e97ee0474643166873a0ba450f17182823c240bf46582467969cf278d850e7958c7258fa4ca16380be22e855e0a2828e6b9859a68f8fae3699e520568d3e273864234390bd190c96e3479e4e24c806e1bc839b7e181b902fde5a478809601180be311a4ca58f8dee37f923a3309a3e3b5811f25a928a7fc40bf33082e901dccfa0478642654808660197fe75a9dae762853276a80763438e1239c870501dccfa04786426549d8a75a853276a807622b97fe6018c7202180be22e839a36989722598b1e3b7866638d439b053839a328407776b80766dda5aa1c1ceba76d407758f858e31c9dae0ba85c67578fae349896e3479da241589323148075190c11e3799d69047ccfa0478642142870614184fe02188ba62498967ada4ca343814e38482960e38e72074a52a6ed9ec22a09ead1c1d862619850a02188ba78d850e795a4ca343814e38482960e38e72074a52a7bc46430478cfa14286421c184fe166873b19e8c991c1da3e3c89e5a31c963e932858e1b08fae794896e34789ce793893231486f2417906e3de911a3558bfe3ae9e6296a87066e59e36789873a2c14643047850a33e864214184fe7ad96ca17185fe77a407701d8c3a35546433c89e5a5b285c67718d261638c7202188ba3eb9e5225b8d1e793893231489c635591167e0862a2369ae601da55a0e39b95047ccfa0258046047850a308864214184fe7ad8086343814602e9a4e6be824e4cc4643166850a4788f2261898660218c723438146384803602e8e3a38ca09a6b98d3e21f8641308c11e33e850a308850613f9eb65b28d0e1719dbe3c24c233c896ca34385c676f9919047c50a04782eb02580463eb8dae25b8a2a2809661047ccfa1428fae3698dae25b8f1a5b2893216385c604784fe7ac9dea7ae9eae3498c522719c7e35584520e391166ed9f82308411f36b96ca171858e24c91d602191e27969e527939dc631489c63498d564459f8218a88da6b9807605ba55a6e582ea047974a4004e0b65b9e5268f8266366450b1428502382450b65b850a78d4cfb33e9d6a73085167624cfb4658cfa73c519713c84ee78d44f714684f673c51832d08b4a7e5517b2e2951d452cbea021a3a238444272d2a78a80684251cbccb61cb8579451ce8a2d2814d44dd0066434c877d8a9051b9c6e63214f0336688fb23e8a525a88f0259948fb23e965d3becefa59748fb3c0968517eccf62d485f923dc8fa23d801630184dd325c6e67b88c87253999d1b9c94225199a514ad9ce6af9b124419aad149cc961b945231489d3a650853a746452314a852214999a514adeb614a998d28aca2a7bb8c8669a47c71f19669441cc963128cce923a555350cd423b850f73508ee9439dc6e1394efb3be96891b9cc4a14aa2461b950e341288d21f14c872729ee528ae61a27389c6697418f5a68ef65a5409f769995276890562519679025cdae0638096369906643d943628a9e5678d850e14e9d6a027996d28ad0f641990e228a80967968da63278d0e43988ae32188b9439de527969a3e16689ce34f947e3648e5b2888a01321cc9e47c80925b28e5a36090e60758c8651f50f786c8a29439d2fa5af9ae60819485438c7b20638dad3ecc446715418f28a8da63618d7e4788d8e0548e320259862796986633d8d0e7fca08a4188fb21668afe7e5818d3eccd8636381523448d7e396d0223114caf3eca3723704c8733d8d0e79488fe32b489b2269a3d28ad06628a90860259e5a4788da63a48d8e05494363219c2a55b8e593c8de561439e35396dd6a130945928acda63a4906642180964788f2268f859a396953e6b98a2a36b4c873218c45062cd8e0548d86)) (q (ReplayFast.packedGroup 6 0x96aa17d09bcf1a0278e362d3866661883ad062c18a36b41cb73c996e79381ca536425765b9ae678d9e4e7958e6a238424b826a575072de4e2529e55062c006369818a1519061062cda6001818a07e8599062c006369a58232c846a0628d7e5d281ee5b1901e07e801603686be144a7f631ca08a1d4a28a29d90223c68ef21118fb20a887e1062cda606281767ca418b0628006369a582025804614496ca47596c607281d60028d0ea2ea2be25a904a5d641cb0018da632c901e9608096011800a2e693323438c7a3be80f265b41bb31e839a65b418b33d8009059cf2a65b415b88b914503ee22e5cd84e5026c016520406f366a87612e400736b8006344806d001c09a76b9d6a025804601b84ea05681ca166921a68885b20019daa30f80fa762867a39a9abe5318fe63f891024358cda33389320628bf103ec09a01b81ca158800776b9d6a68885b248697fa600809601184ea1539952762826219f8fe63f88f363d0800684a9da5001c05606e80060ef81662f38eb603e8b7a0d88f920f841cb117809a654815a75a806e15488ba07282863699abe1818ff675741cb05688ae22e80920269d6a0b99d5e1819abe05b81de104809a75a91e201b9da644b826e38da49a5af415b01b815a072a71248641cb36b815a01f809a76b9d6a025804601b84ea1538cfe3459cc216b8c562fe81ca09181d688e88fe01e9da1072c09a01b815a153851205d8d1601f91e2077a852002a49a3c09da5056c06e158809a6549dae75a8096011806e13a815a4869a2209885b20158d167628bfa19f848a3f98fe23cd8f4206281ba3ae80065989db603e8a0266f83626dd418b26d89d27e79da1056c06e026995275a85520569da609b8c5e366415b0269d6a6af860675781761718579026c15a486806e9c4815a0d4806e056921a9c4806e5e2809a36b40af0958899026c09a056921a01b88ae22e8d1602b96be396815a486806e345854e7e7818a2a78a2a4cf418b345921a7e7854e65b9a3e7938f5e79440af01b809a056921a31c854e16691e202b81ca0958e362fa8ec2184976206241cb478921a31c854e1669866618996e68f9ae60928e36062863e79740af01b8d16056921a153809601184ea7e780ae09581ca19f8fe67e086126c598f26c287866c341cb1849b1616c99cd02bd96e68f9ae602b824a072415b01b855e9c4806e0568d12155455f01b978a056c15a117cdae01b854e419415b01b8562117809a22e815a07581c60a18da65bb8479072de5a7949e4e2328b9d056c15a07282e705d85c643c41cb026806e05688ae22e80921178cfe33a8d1626d855e07285fa19088c2a178da60b98a6e47898667969dc618a9ae603484125af84423608b4630d913636d8c45190c58e02688ae22e8da617d82e711e96be3638e3609b82e517dde5a7949e4e7718c521e18d267ec455f01b87aa11e445f026815a61f88ba117828611e450f57e87a64f3445f056987e02481de05b84790e4e2263b842e717f9e01026c09a486806e9c482e602683510b9cdae01b809a486854e34481033828a9e366409b36b806e143839215781d60269f9e171858e091809601184ea15381020a19c5619f8fe63f89f8243582e672985fe77f878678042e766a9962667845e3498c522718d55040c55e190809b36b850e15781d6163806e0e48246025804613a82e617d82821ba867e3f98fb67e08f3602680ae0408e2274d878674c45f7143855e075806e0e482e6163809601187060a385f659847070e482e6091809601184ea1ba867e3f98fb63cd809a02b810238886f31849aad026c09a65046eb7969cf265b9e527938946300455f1578bfa14389a611e455f7dc8da5143cdae478806e3448d16143809215785c61ba816e077a852002a49a3c09e0217f9e511bac06e024855e190c5c611e45fb190996d157c7aa076817611e450f01b8d1634491e21448176056a45ea14800a9268f02794a5be1849b0d0e6ce86794415b154806d031c94aa568c4d026c482667406f36b815a01b91e23388cf61ba809a38c974a70aa08a9128a65026c09a056806e36986ea3388d0e0e69856143808605280ba03187ca11e450f43792190e6c09a056806e36986ea33d8ce234391e2053a84a2d488ba10d912e971839a9328a7234f847b3c299190e6c14e2d491e2486851201f8d3e5c081468268fdd032c0ca22c415b056806e32f80ca22b425b021a3e5056c06e027409b0268dad032c86e17e409f11e9575026c06e0329da602580466549d6a09b839a4c486ea31c91e222e843a096806e1438da60329da602580466549dae75a826e0e68d0e4c486ea22e9d8a6158c7232793aa1bc83621669b7634f809a364a7f6288815a027450f025804601b80ca6549d6a3699da609b839a32f931222e90ba0d4439b75a9dae16b839a730425b5d2850d032c06e1578da603286ea22e906209683521bcd6ca0a185c63c2425b03286ea796996e418985678d825a4ea450f70a8a65096c362) (ReplayFast.packedGroup 6 0x6a8d66048837d06ac1c22fe956206a82a901fc07e0008042047cd96155407f000804234a8d9600981c20478d662fe809e01f828e66d901901fc07e64e8122076411f35c855631d8e7e027402700080423658562009406f78185966994027000804234a806e31f8d96003851a117846601da4e612c809e4c488ae0808026826829a0a98412047406f000804236580762fe855a01ba41e09996f20a6931101bc0420008d9615680762fe806e27c897e078851f00081fb66d8479078d6f294490421b9955901bc0020108d2a35c8d9615680760d4809d003c0020108d9607e800e35a8d6e002900225a851e02e806e11985e2172852e28fa0263a28bf63be8b420e490e276885fe77f400f07e80020108d9634a96f214d800e1198c7e021a41612c800a400a2b629c986a37f8b522d287c68a8828a1ec804626093f1003cbfa17aa512410816e0a0807e078897626d89f275a9cf27938942003453b68885fe68a45370008042147cd9601d85622e643931479a3d0e2d99e7b8894e7b741fb000806e07e82e7172847907ec00201b8c7e11980423dc8d2a002a09a11e8582121801a8c5a4168ad9fc661a87c61ec80464fc82ce07e406f0008042365855601b41fb37d9b9506fcb4237a8e79060c53667341470a3901901bc0420008d960708b99010c2e60009f3a00082e634c806e15f85ca11b868e06080020b98d3201b804211b857e35a868e937858a006802a8328ee23a9887217299b69bd81460708a65051c68e33981460a6829e10f8149051c14606f80ae4c440430b9800201085ca31f806e34c846e7ce837e1a3801a12c817636a40430b980027ce804200082e601b846e34c868e060c55605dcc660e44043000804201b82e67ce868e11b85d635b855e32f81c206f855277981faa0d89ca68b404300082e601b8d3211b837e0108176060853a0e2855e32f438b010805a2fa81c206f8c66832829e3b88ea68228ce6329838a0ad453b1a38bfa00082e601b846e66d853a157e87636a453b32f8d9a19c8552094dae60949e51093c24e092453768f825e69844bb0979a950d6c02a8f4424b0709d6a73c9106795418b00786ad01bc06e36a4123010824aa0e406f0b9806e0009d461728d3266d8266048857a38d41231728c66344835901bc06e14e82e6000812216385d635b9de606284ea344867a0aa84ba0918ec201adcf21479ae6793806a1208f469ea44bb38d81b2103c26a0939b0d06cc51e063418b01b840e61582e611b800234c8a36319853a01b840e06c8ce230da09a0b988ba22b8afe10e8816074818a4ea853650d41b30b9809e062c67a062862206c440f14e80020488d6e77982e6175806e19e82aa103931250d81a6558440f07ea83627281b209a933d0aada3e68886126734123000a41a0b9406f002853a00082e634c846e33882aa15792e207e806e04885d635b9de625aa8362728551048c0024b88d3211b8c6628da09a33882aa3438d1266d840e04881120df803a060881e0a7892e0e2440f0ad837d01bcd0e3be8c6628da09a3448e1201f806e35b896a29584b901bca362fe87b2103806d154da3e68884ee684454f25e95d514ec1be154800231982e634c846e3448ce228da09a30d855e15385d6099931261582a610e811e50d93aa2bf81d20c38539153c2e615481be0008d3215399b615ee5660a6454f0b98002344854e4c4455f3448b99154c55215e426715782667948f1e6684267099826a65b457b06f809d157da3e3c798dd153cd3266d858206080ad050e5765c6814113dc4ea7959e366e587d633642e713d82e514ec2ce6dd9bd21859b95047d78a22b88160479fc64ea943607485379d894a114bc08631f846612ca56a28f8e89142cd12487407701d850a75a451f79389ca794451b15889b1142c07614245131659961024c092178a339142c53665444f713d9db217f9e0d13dc60a420411f142811d118c1a23a442eb027821f118821e0ba44633c89d69117ca9e65b9a3e0999e510efcdaa0008c6e28d8d5e0e490860ecc0464a4439b93585590e4e0ca0e4436310483b2968435331da86d06cc1b275a42e775a9dc618b9e5d07ede521ae9da5070c51e75aa50679541bf13d851a75a418b76c9d4213c9ebd025c28602541631cb8d4103fd7da22e40df3428461025c0ce104a5a1018cd467959e3614e996d001cd0273c40030018da6000859a4869fce07e400336980060009fce4184003001818a3698062418a5823dc8cb2025846a22e88ae36b828e10f843a55b876a1d9876231c96ca47581ee8b48ff616381c2075816200b80da05983d600081be1a58d929578baa372a65696a80de074a5b602782e614ba93e03f42e777d85f506fcc2634e81bea2e8bd5000d762618860600041bf3c68f26942a3b1018c1be36b40570188056697426f6b99e5678d81fe39a950d06fd0660018da632c854606f859a419800615196ca4758162369818a22e88ae55b85ce21b886a1da87661d8844209b9976))) (q (q (ReplayFast.packedGroup 6 0x2729679017c8ba22b881610f843a00380026558d9632c8d2a3dc84ea091846a353805e11d8c7e15080520a6848a11f81962fe8d7246e8e9226d81c627c81560bc975a09581d23ca80769d882ce0f68f863e290b63f3980e16f8dce181856e6be9b32539407750398f690a856e781405f03f85e9014c5428fd8299010e41e1508299006c30e0ae400f00080420038d8e0068052017807635a8d6641d4077003804236380520178002006a8ce66d974a0328625017c00207e8053006800e0108d8e01d805217a823600080420148d96070818215580d1014c076006800e00080425d28d8e3658d2a1198c7e1d4a0ca1898a7601f823a5af8872017914a014405f003846600080425d28c7e189807e0068d8e08e88725af8d2a8328076365805e0218bfa3e99c55021c002010800e363801a119974a31f862601f96be0d7823a21c953e35b80865988142293966501fc00201082e62fe9e2e07840770008042365826601d807e15680d3006931101fc002010801a003974a363846631f862601f953e032d6be0aa4087119974a31f8626363823a10588721d48a7634aa0ca361a08a3658bea35b8d9a06f8ab501fc00231f804234a840e11e85ca121401b00080ca049804200680d2076800201f80ca00380425d28d9600680ba14b828a014c2ea32f401b07680ca01f800e0008042365808617a81c2014837e00a801a32fa56a87a40530008042076808617a846e36581c2032807e003974a3618d2a1638d6a35b8e8e1138cbe83295560e68e5606f8046092852a01490460f881b66884087032807e0008c7e02182e612c41db032943200080420a7807e0038d960878215032c07e0108002365807603295560119435032c1da08c82860038042000807e3658076032423300081fa076421710ea2d229941db0008042365807601f800e5d28d863638d2a0a682a6034846631fa0ca822862610496ea12d81da32fa0522e9a695076e36a29941270a081f901fc002010807e66d82520a0847901fc042076807e034d53e17a407f076807e0038002010974a3618d2a1198c7e832a08a1d48a76103813604b81260a280d211796f2905847e08c821692990061a9a6562d5445f00080420d78c7e3658d6e1728bf659881420e4853a2729c99103c00201082533658561076c0020108d9615580420008d2a07682e6000407f01080023658252103855a0a3828201f440f4378519094c0020108d9609480020108d961558002010829a04d8d9634a800e361840e1248479113de526c38612769440f5d2978a8ad85567cf8252049a0529e084790ecc3b247a43e318485290e6de5676a86126c443630a0a5bd0aadc1e71585fe70c426b1139c9e12e9c5508cc2323ec41434149e51048d3f21e99615047c4460a7406b01a9a3d017c5563a2a5760218b4a8a840277ba99a22529edd003c0420008d960038026017811e22e85567cf88ae39f848a3078122094843a3dc8a3e3a387ea36f8af61de888d048c00236585565e2808622b9f3e22e812202e841224a8141048c0020b98555047c05e000800e0108d96048811e094c8ba0a28561093dd3a1209ee106cda121209a5d047c0020108026003805e048824e35b8e3604785ca22e88ae06c853a09a905106cc41238d826668f844204e90da06c411f0008042047805d093cd6e36585e20e6412301784ea000802635b858e0038892048818238d82aa0a6813643682e601a867e4118fe63ed84821bc9cc1060c1821038251048c05e00080260108d96178855501fda967158612707405f000802635a800e0108d9601f81f2017824e04898560d893aa0f897d20a9953e117424b0929a3d0f8c43a50d8bce528a2560ee8f9a3e083e20b282ce54d9f4e074436301d83620a297d1048c24e0008042009805e9618d6e01f875635a800e3658d2a04883624c4826619e845f46685e90d8c1c201d808612d42eb3d29c55093c0020108d960ba405f01f8002009858e00388920108d9626c85d6070809e395824e09182820d88da211785fe730805e76a445f7369e06017cc4a017a2390d8dd6a73c9e56149996d093c0020098d6e01f800e22e836222b412362d88ba39f96be1048dee94d912e30d407f00080260b98002009858e00388920108d96070809e395851e14a807e0aa824a19f8fe61848fb6730878276a407f070852a0938181009c00e000804234a8bfa00988ba048807e0a2857e078422f7959e5213d894279341e30aa991a1659d5e1849ad101fc0020108d2a01f8c7e048800e009808612ca41622b88ba1198bfa07880ba104822e5af912e061a53611f8e36197846268f41e3000804234a81db15f847906ace36197826d048c00e000804201f8c7e009808612c8d96437851e05b899901fc0020108d9615580020108bfa01fa41e5bc8f7211b8d9607080260038d2a0278122615943606a8d66826858280982b506ac1c22fe956206b82a9048c0420008d96070809e2fe807e90796f211b802634a9312) (ReplayFast.packedGroup 6 0xbc81168c381d2187893201a9e5678d805e39a986a13d406b2f08bfa01b805e373986a2a182ba42b90c20ed8fd23e48812194405f2f08f3a1c98e5e0af81f67ff8a89015e15227f8b822f497b9010cbe62848c7e163848a35b8042230a5b62458bf5010c24613aa152005867e0108a7e0c38e0e2d58db22c740177959e3639a8015010c4ea3f991020159ee27ab9ede39a8041015cfea42a8fe67e0806a01587de6999eea325805d01ad9a663799a2897805f2728a59006c00e00180ce344801a15080fa01a8b4a0178282262405f000800e001801a15080277ce85e9006cd1236a801a344856600180020248025006cd12159a2b60008352006800e11a805e8fd8daa37b8cb21d49002569406b82e90e5009c05e3448566001800e2d78266321a0ba4ce91823258025017cd120178da9018c5ca901405f3448566003800603380fa8ad801a2d782a682e8b428d9807295c401b344800e00180ce22e80fa22b84120068441014c07e65b40433258cd9005d96e7958016793401b00188ba00388ae02584128ad8dce344856603380fa00083522248e5613a846a091801a0748daa3219f968d9a3fe34a8cb22d780aa21ba1ae7ce8dba2ba8042122871a08b8bfa35c806e26d805d010c30e0108f3201489b635b8bfa01b805f017859663780c6697405f65880c677f405334a8d722ad858e0ed867e85d8fe64db9f820b5990a6769bce6f2906a6f1402b22b867a22e809617a401b39f8b4237fa1ae41384e5005c39203140070068016003802a4078f1232c8cba001805200280de0168b76a0e8ef2a124053003801a00a901e32d80c207b8f120058159001c00e006802a4078cb203081ee3c48016000a6f6014809e38d80de199807600140534078cb603081ee03e914500ac01a003854a36a801a003854215280160008dc200a805e366800a0608d8e1af99b609a813a23e8052794405f00a8002003801a152854237080c200588ae8b488ba713815638d81aa09b81822fe99b635b844204e838e1c78052063825e29586d2577405378086066c3402b000800e006854a1508d2a0058dc288ba37232b835a2c0401b00a800e000801600681ba4c480de34c8076148a74e07b402b00680160008d9606e8051006c00200a99b6037800200a8016003805e00681ba3668d968b4856602c85e2026405f0038cb20008d2a00a801611a8d963dc847e8fd8cad00ac016003800202b805e0188d9a38da6f6037802a05885ca1594063017800234480de15985ca906405f02b8016003846a0008d2a32c806a3668d963dc847e01e805e2fe8a0e907a05e029405f02b801601a8d9a01e8e320008f72365800e32c8d2a11a8e8e06f8566000801635b8f72366800e11a85ca96d8062021805d01ec0023dc8d960038cb234a80161098efa01e897665b8906795407b3be800e11a800235b8a3e3a3896a06f90e2988838901ac0ae005800e11a800201a8e363638d96054807a2fe8a0e907805e31f862670a881621c80ca39aa4fe2e39e35032d3264c1932e3a6930d029c05e25f80875d6a25e4ce407b3638152365889232c8d2a02b84ea11a858e35a8e8e5c786268329c2a29d80d62b4a77e01781669b88e0e29f8a96095975a0158c4219f406b224800e00080ae13a801611a8e560d48d961599f623dc8c861fa9182095806a8b48ad201781665d6894a4ce406b34a995628e899e35c858e172867e3f9910201781665d6894a336405f0179e5500accaa15184e617a802a96c40630d484f9014c0624c4401b06e8e35005c016014806a00040173dc8002005805226c800e11a8cb2365956e40784de148801a0278cbe70a8d6a35981e9006c00236580160038cb240782a255ba22e00686be8b48445006c00201480160038cb24078d9613780da43180a626c852266d82466558b9a224801a16391b9014c052005800e01e8da901fc512637407b32a88f101dcd321728c7e1214053005800e32c88f1005c002014801601ad9b60374053005800e20c8299010d44e4f394aa44383c252d401b429975a01e807607240170008d9613a800e00680160148dc2159813604b806a01f8bfa2838146010407f1af80020038f72091846a1638d6a35b86263d890da1d88b56047a6e22a699b60a3a832429975a3ec835e01dcc6288e406b0008d96014856604b801a37086be003801632c8d2a3dc846a11fa2b65698dea047828e0c3835e1539b41014c002003801a0058bea3658cb234a8f7213a824611a8c7e15080521d48626822829a0a8848a29d9f7235c89b627c89e65d682561028f2a111835663d805f6c4860678140172fa8d9632c846a4c588ae8b48eda9e784e631f8542014801600a802e1d4829a12283d629d89f5006c002365800e32c8d2a3dc846a655805e002847e8ad83528269f623a2a57601495a636f8dea28e89ae2bd85662eb801a929405f0008d9613a8246224805e66d9e2e172829a1638d6e04d90da01a867e3f98fb606c824e1e09d3674c8942)) (q (ReplayFast.packedGroup 6 0x4ea81f20849402363a5f636a8da626a8175050d3ea3a683c246b8bce229862603e856e21387f62df9dca40e93fe3e38d667c383e5019cbd2019413f195a19901ec04204f807a35481424c594e1050c1ae0eea6663df8f8a7da8fce910a256186863101ec13e01083c23a6807a0508f7e999414340aa89244e950e58c843aa4c407b01e813d049c4766a6407b3a68d5206b89b65d28bce1ff823e3e491623af8dce3988e5e01e88b62058b7d01ec8a60498f4e1898c0a01e85863198c7e78f9df2164909504fc04204f96563a6a8924c5950d04fc13e5918b3a05088b621b887258094e20c887a6389a6e62f8802a5e99c863e781d23cb8f6e15d837a24f9641050d2825d288a610e862653881420eea0fa074413f3a683c21ffa0fa074813e05188b621b887205594ce15b87a670b815b9068fc1055ce9aa2441475d288a610e8142189a89248941432f48d6623b8e020e0a44681c413f3a6a8924c594f901ecc0a6959ed216188c5019c8ee380a0722ae86fe95c40431ff8bfa019940e01987fe01089b6079813e4fa406701080664d4965608f8e9a3df8f8a40a908e27796a2363a6f6051406701087fe26d81e6019813e4ca406706b87fe26d81e6354807a074813e1ff81e60509a020558d7234c8065055ce023199a0639799fd050d2824a188a61898e021979a4a3989a3904fcd5206b8bca26d823e3a68f924588ebe3988e5e67b81272299a566948d963198eea3aa8d71010c7fe2fe80424b680424ff940e04f8bce4fa83c2068a3be3df8f9240a91620498816a2241274fa8e9a46b91b61ff81260748dd23af80fa0b8413f46b91b64fa81a2229a3be014811e1898f864fe9402359907e84f89da4ea4043010933e4d4932a0f08e9a461918a83e81d20498872a249301049cbd21ff8bea1898d6638088ee05e8ab9047cd8e1838e19014c5767048052189410f263986d010c1a2047812604396564b292c23a6a3be3df8f8a40a8f56050968603b804204f9c2a051d13a58c413f2f4968603b87fe359a53238088ee64b96a22ae89a2039870e4229a01010c3c25aa910e01f804230b832204f414306896568ef8f7e40a9f6a3a683c215da6f25aa96a2443a36e30b913a04fe93258c410f04981a201e81d215d813e05092864a0810e70a96021e9865e714410f2f4a53238088ee592a072043a44e5384143068807a074857604fa3be3df8f867da8f6e90f88b6205886e21c96ba533413f06892a64a896420f08e9a8ef8f7e7da902a04f9c2a44e961d04fcbd294c8e0223b967e81ca36e91394f5049c1a21ff88a6110812659592ca4b08e9a8ef86263df8d6640a913a58ca6f67db86be36382ae45e412722981a21ff8bce01e81d215d8bd204980ee04f92864a0862694c8e0223b964a2ae865e29482be3d4413f03b81a24838f863dba43e04f9e2e15b865e68989a2657413f5d28da69bd8eee3598d5a49ea0c9049d2a64a89642189a53203e967e15b865e0819aca0ab9a25047c1a21ff8bce0799696591807a0f08e9a48381d23df8f867da8f6e04796fa5bf90ca263812659ea43e9a19621049d2ae4aa96462cf986e5a3a36e53e88728ae86260f4a6a2399411f1ff81e6229888a03e85a5045e0620dc40c70319979040e1fe9f340ff2dca6f503ede2e43d40df51a95264bf40db7f58669034ce9a03440d740e8f8e48340d30f090c9031df4663140af560a62236b40ab218a761029c0ea1eda28d028c99227540972028b667e5882d024c4d204f40870c780ee630407f0ee831e015407b0b383da3e190b60c0407716c8ebd01cc79a0c8881a70d406f480a0121af847227ba58101ace9e1fd40632b090ad017c322015cb2e74182ce0db40533058c323818309010cb2e0b3836e879402b0c783ba2f082ce819a0bd009c2ce2f383c2332a1d20c880ee583401b389a209005c6fe1dd400f2ee9079001d15e3ef40030038006033800296081ee36a4003003800611a80020068016150802a7ce85ea0d8800aa14a49a9354017006800e00180ce11a800200580420099f3a17aa5a2927800aa148d8e80484e6301a4de0259c32715860a72a4027010801600380060338026014a5a1009c01600180260004043005801a001800e00080567ce85ea05b8286002804236a8c660ef404303380422d740577ce8c5a17a4053713a5d9005c01a0038006000854600585e205b90f205b80ce0a18daa22e8b5e0028043a4c8d8e0904017006801604080160038006151801a22e88ae5af8daa363826638d4017003854636a801a010800a003846a0008c7ea1486262fa8246001806215184ea0338d2a2d7a78636387523b6a6e20a992020908a76061817e2ed80562fe8d7201489b6278801601c806e0d598f6697859677f40571228e0e2a48aa22a38071010c0020038006018854631f801a03381f211a84be22488ba22b843e10e881636a8d7634a8cb22d7a78621b876a1d98e926558be60868a3228b80422fe8d7201588c223380a227aa05e) (ReplayFast.packedGroup 6 0x42d91621d68a863af8ad627080d1031c7a239580ca0189332199963a21081223a694762d182fe031965e33180f204c853e5988fca81f914213140c739580ca58e884238980624cc94760f08e9a2f3857659898c63df900a1d68ad62b38ac2034810e59940b7048833239580ca037959e58e961621080624cc94760f08e9a4a392964a692921228afa04d966a3748b2a80082be0b682c68b9965e031966235ba49a59988fa08180b68ef8f7e3e2902a4248f561fda92a182827502dcbda29a88420f08e9a2f3819606685f215a87f60d9903240e902a26590b602d914e2a184ca3af88d62b941374a4833258e94762d182fe416a2e6038965e04c966235ba07e37c875236941330f098c60698a563df8f8a40a8f561fd827e1818271028d1423f2853d018c12239580ca037959e51d963a0f08bce2fa806253b817a392833a05d955604d966a3748b2a80082be04c965e028809659840a329a997a02890ae5999f6a67d417753b963a4a69292122812e05d856659a8d16889965e4479666028882e598417b58e94ee2138e9a51d929a4a4961621ea2da33486263e6856a1288f82285406339580ca037959e51d963a0f08e9a2f3816e433869e59a8c82597966629a9662018997904dc33a29b8b460bf872a0eb81321c086fa84586de8308e51048ce5603280de567947658e83c23a693f204894ee111884e8bd831e3e68f9e3e0a0da3dba3be1fd819615a81364cc98c662e9662228955504dd63a3a694ee21394760f0a2f63e6a0da1fd856a3e0a3be0658f9e3db91520c186822f391120af831e2ce8a2655587ce9a48379048ce5603293f2037959e51d963a0f08e9a04d9332114a932585812238988420c8817a597a43e3d98f6a402902a3e0875a1fda3be6318b9615a8196228966105ed6160c8963a2108e2651d83c283e966a15d96626318f7e3e1900a3db875a62184be2e580e22e4413739580ca4a69292037959e1a7806e39580ca59980de567947658e83c24fca0fa59a8e9a2fa9616048884204d965e05e8b96555801a03d9c4505ed65e599947658e83c2122817a5988bd20758d6e1fba2f27ca85f105ec84205e903242685721fd417b0c88e263db901205e413758e961621081222f68a6e4fc94760f08e9a2f385762cf966204d89922e5a59200697f2449413704da5fe3459f5a239417b1d68a4662141770bf8b46122812e19b838505bc432059c3328d24117045a1e504fcd5e05d411f011908503ecd522f18ebd037c58e20280cb1ff80ca2fe40cf10f90fa04b870e97682a1032c0421ff80ce03291f647e946a9ff94260f180de080843e67a97a25178816a22903a7f9a7ce07c821203e9489032c0ce59580ce01087fe032931610f99ea5e8881604794d23a6913a40e8f8e8ef81969a08a660a4813d047c3c2a22903a3e39fe68efa6462b140cb3a683c22f3816204780ca4c194d2485a64d032d5264c98846032411f21ba6f66388d8e08e811e4c1819215b865e6b2411f54997be4d240fb363a716303829d033c04203e80ce519410b3708da9033d1ea47ca7fe50883c6033843e67a97a25168816a22903240e90127f9a11e9f3943607c812e0a840cf47a91f29ff942203392fa516810321183c607f8102a2240fb01080fa0428162538410b03e8042047931667a843e3a687fe2fa94ce44e903243490b605981d229b82fe2d1810a82aa59229984aa9098155059d4ce10f8dd24f982be856a30653d83a2299411f010811e058c8729fc411f01080ce03e93025338e9a2f3921648340fb01080fa04797a2205843e67a96020c981660af82fe05881d1059d6028c1839e5538f129f941630ee93e642b90c27da8f92101a30a07c8212591a716592411f03383ba4ca960219a83263df9f6a54840fb0fc80421ff8bea03e843e67a811e29b82fe2d1810a856a59229984aa394a15e15f815715b86567549dc213c9d55047c04203e97a220599ea0fc811d050cdd23a68bce4f990ae43090b640a8f9245687f695183e9047c1d2374843e3a68bce1ff856e89b903240a90b645393e63af82be353a15a8c18a661958dae3f0934277640fb01080ce3a693365499321033c7fe21b97226b6a5429bd98e21c086fa1a88b8a1d48ab20748dd27398d6636581e669640538f38669010c7fe2fe80424db8142010805250993164bf865e51a856e1ff887203e91fa47d86267728842517a05611c86be80486fa0338d8e927859e6898d6634b40530108142508931601091ea47c8142508887218994661ff92fa014948e38080fa15b865e16d405337480424be91ea47c8142508887218994661ff805203e856e1979dda31d9dd1014c0424be8142508887251991f21ff8d5251f811e014948651e80ee03e856e1978206657a72e6b2414301081424db4147213a889050c042519807b0f192b28bd40431ff8bfa01e804250381424c59385050d3ea3a683c25d287fe050856e21387f640c903a4049fe6051a6864f7414746b974a847a7ce)))) (q (q (q (ReplayFast.packedGroup 6 0x2681ed017c7fe2fe80ca01d807e0178dce37f800e01b81d1017e2b639f8a66343805e5389602590831e7c1879e86e405f39f8d0e8ad8a661ff8e96001805e0748a6e2d09fc612a8b0a05f8ea29649d1e1e7a892533405f0f085a253d94ce03d805d01fce964fa93864f788564c34077032a8ba074807601f8dce003806d01fc076a2e81d280a80ca1ff8bfa001a2b684d80a2229a89e1a080fe538964201f954d03fc2ce3a887d1028c8b6205a76253894a2488865615b96d603f407738e80ca1ff8bfa3a593ea4e181920288dce1c48076229a89e1dba5720d3a0ba07b8e8901dd3ea2f380f215b903a40a80fe3e3914e01da3bd028c7fe2fe93ea032938606480a22298c69064c85646b91b63a586821a8a88640ea0da3e39fe645b823e8d693fe2b7a74604c40a31cc80a1032c7fe2fe8bce3a5843a6daa7d206c881603281b60748dfe06441b758083220b38192373871287ba0ae55380e29ca4193580a2b639f954e5b18191028ce964fa87fe2fea91a40d8fce15ba2b64ea865602893fe35481ae16e40a31ff8bfa8ad93aa1958e7e3a593eaa46902a453856e0918bce0118e561b089b605680a27769dc23ae87da774902636590aa7758d7a29741b34fa88b6205a7d24f7a91a38aa0da45b8ecea37889506ac2ce74184ae3e1966242d88762d9419b35ba6362468921015c05648441931e7a7e1061c7121c38e7e84d963e65d418330a9ffa05e80ba0bd850905fc006223417b95d8e7e1c5a0a905dc33a8b880160e741470ce870e1bea0aa1de4137173941613741333698daa3388a41047ce9a15ba88a1fe88161a08c6903fc58e709a41a16a40cb1638e9a89b800e2df903a8ada1363e38e4687992221239561031d6c602dce4646440a315b858e3a6815a773865632393a9025d4660119639024c45a88b8e3a1c5870265d877a5cd974101cc672640405722980431168702335402721a820235840132058639003cdce37f973e074400700480060119465001c026004804622491ea47c91224db8006508804220894361f086623e54007004804600991ea47c91224db8892202858e47b91e63a68e320159fd2516948e0c8879a2cb800650da026198947a01c80f64be869e0259486003947d001cbbe38ca2b61088d128098dce361947a3678d4e35b8ebe001947d015e0560fd80b5010cd12024402700480462824013009801203280424a09286448404300980121ff80ca5c48dce8238bfa5d291221c291ea9529225004c02600496724a4929a448402b75e8eba75d40270158026010974a00a811e21b870203f402b00980420319fd2074805600a802601080c61ff80560288bf9037c21250040a302880421ff8a663a680de2c493624d681232118cd1037d74a7f487fe037812249488a64884123463830a19691a1028c0425d29fd207487fe0378a66048925220588a6028807a507879e15b9c2d028d73e0b380a1048c30a373973e01e91bd031c7fe0379fd238ca44a21c93162eca86a36381524948466a33993a527842e2578af61678d9687a402b55393ea580946600a94e1009c056004802659c92924a693f22e9a8ba02d8dce0319669047ce4a2e9a136824407f03d807d02dc0b611c410f29b8b421ca40b7804a5821af402758e96164fc8056555879e02d8e327f4a02659a810e4cc802651d410f555965e03d96161e78322597966a51d80960b3910a59840df78b929d00ac79e00a400f255910a003820e08282d20b09169028c7d23738682476405701580a201080de21b8e4a39f8e8a1c0a571037c0de02840f30f18145028c0a202d80f2024e2b67cfa1ea37b8dfa5d2875202440f302d80a2015913281540b70049671028c0123449671015c0560109fd207480de39f8dce1c480a202d922647a94aa46b40b701080de02d8e7d037cd1201040c753b94aa51d4093024a301015c01259c805639f8dce7f4966a58e93f25cf9475015c01259c9fd259a93f24a6929234199e2205805653ba76251d4057004967258e8d1a5979fd259a96164fc805651d40b737b8dfa1d48da9028ce323a28af691288722eca86a135842d01bd4664fa94aa538405720283c20b3832201584ae01b80e203b9662599933208984a501bc3c23a682ce29a8b360c88cca8798f7e40aa0ce1d0874a1fc401339580ca0478011018d53e17c401339580ca037959e51d8bce58e929a4a481220189332004833a0289556199806e53b844a8df81fea3c87e63e881a60af8f5659883a60e78aee2d380e238688fa09e40a351d963a0f08e9a4a69292122806e53b884e8dfa8f23e68196069a0da59887f635b85d1004ce5603280de567801202d8179004ce56032961638980de56780624cc947658e83c23a68b9655586661e8869a1a280c659a8dd22ca80125978cc603c80a20e84013210810e5988e9a2f3928e24ca6f2599820604c8fd63f68f823379152404a3be2a18ebe0ca801104ccd6e79d864d043ca6a0f08e9a2f398c63df8f863e4900a) (ReplayFast.packedGroup 6 0x3a687fe56e8ea201780f25ab902a374814245380fa3af82be5a68d4e85690fa0568dae28793427394017004800a001800e544967652687fe56e965a015963601480764d540130028006003951259d949a5968e9a1ff95baa249411003c00a001967600396b2004801610d81665ab8dd20cc843652687fe56e9356068965a4b392d22e88e4619780262b2807d009c33210d87fe21a893605da57205c870268d4017002800659d800600287fe56e949a2f3965a0049356504920e3e28fce3d58f7e40a800e5ac8b0e07481a20f08e9a4b392d22e8865e44ea88a1fe85ba58d88161a08d520d287765a68e4e15d80665a280e612796a5004c00a001800e5ac965a3a6949a1ff95ba10e801200990ce05b9636033968a5ab913a55e8dd240c90d20e8401300187fe0028ba200396b2526965a0f08e9a56e941290c96368f78aca1e9832244ea0e640d903a40a86823f38f8e45380125a681ae35480fa8c2812616f40131ff800a001a43250496362b2800e5ac87a6596949a3a695ba44e9032404801a42d8302074903e0c8a3de2ce8ba210e8576056968a770982660786122b89ace24382265a9400f00280065268bce59683c21ff95ba00593560049412483800e3df8f868ad8e7e40a8f6e55e8d0e5a28b36564811e58d40172fb800600287fe56e92ce4b4843a90ca8fa2e8963650480160748a6e37f8b428ada13696480b655e40170028006596949a58d8e9a1ff95ba44e903a3e3903242d8ba22f383c20b38796603a30a0fa88ce373969a0659fbe8ad829215f919255e400b0058006002801600187fe3bd8e922fe965601c950e010922a38d40433bd801601c80063a487fe2fe804210f88b60058ef65958bce1ff8bfa3a58006223a91a40e8f8e10f96560f087fe056807a0af870e0fa81960a9a682044957604d815501ec43e59590fa0e7957604481360518155010d6563a5804101cc0163bd96561ff80063a48e9601e807101fc63a0af839e05c9a2501cc7fe2fe8ef65958bce3a5807101ecbfa10e8852a46a0da45ba43258c8e2a3b3a8de35d8b6a5a8407301f9351017c00610fa1ce8014043503a892543401701780960058006017804201c805e0058006202807a21f87b2011933201188522d49c6e10884da5558b96849407b0cc809101cc016001805e01e8043221804201c8b52202809a1ec8e9601194ee334872218b860a71b9d6e10884d9026d616011945901ecb5222783b2848405f01792864a08016015960251987fe565800601e932a197809a53880da7c1409b51987fe0fb8186015843630a833205e883a05c8d12687954d01ecb525e8a122223405f1ff8bfa005807601587fe01e809a516810250884367fe8716017409b005807601e82960748bbe3a5807f035a919004c4367fe833206082be004842901ec2960748bbe29a80563a58bde4be93220f0a91a214856e38a903240ea0da0d98f8e7f9916e263a8de3b3934635da3364ce8b2601e93020c9a7ce8ac8f2d01ed2fa10d9ffa06082be9c1a30a4cf40772d49c6e1ff8186015800610f80ce5e88336138888e2fe889e0cca8fa3918156490407397e882653b401701c801600187b101cc0161ff936e01d807a516807e1c49442519856e516807250d8d12042407f4be936e1ff94428ad8e7e01f943501ed2fa51987fe510807a549942101ed36e4bea02a51e80ee47c91ea1ff94420d2886aa2787021a8a2b639f94360538ce233d86726618c3665c8eba3b2997e34a998101dc0164db8076508936e51987fe01e944101dd1f247a94661ff944210ea7d2516856e0178dee37e871201c9436344a79e3708c1a04c94ad01cc79e1959cee770a41a385405f510946615b945a8ad8e7e84d80c650d401701180164fc805e585800601c94ee0ee883e87280aa3e7966a4048dfe8ad90ea2e64073005804658e8bee01180164fc805e58583223a580060f0884a01ca2b62e6879e332966a29b8b42585884a38a887e2e5a59243a9d6e40390128369172966806901cc80a0f08bce3a580063738dfe1c487c60b3980e42b90c242d902a3e4915a01a83ea1cd8ebd017c04600593f2001a8ba80a87c6597805e11493321dc80ee598880a58e8d6e5cf8dce8ad814e64b405f01193f2011a02a597880a58e83c206a40171ff8bfa017801601c807658083ee0268dce37f8902074409b4caa2b639f954e01fcd0e1e7867203a814e65a40771ff8bfa017801601c800e2f38e96a46885240e8b7e3e3920e879848e4cf40732f393ea4b693de0f0884a918920d005c05e1ff8bfa001a8ba07480163a880720b3a762538863a4c040734fa92da5499385005c05ea2e81d280a8e3a1ff8bfa0d2886aa2780161a087021bea2b639f814e01d82ce01f9642553932a20a807101fc2ce29a8bce3a58bde0f0973e87987d23778f7e3e18eca40a80d242d87fa1e5856a27e8d966fb991626e8aaa298407780a834a21aa89e1c0a2b60538e7e38e877e1ff8bfa4b693aa0688aa619c98da)) (q (ReplayFast.packedGroup 6 0xf932253395c258086661f98c9278e403f00d803e06b418738d803e047417b39f8eae0968e5104cc02a10d80fe0148132056c17a000413304c8036056800200188a601295863ba8d8e07f823a6b09aea13f9afd056c092050413308494e103fc0fe04c802a4be800200188a6513815a01da02a110936e05380c603a87b6074830e0b59905056c17e10d944e4db87b64be9466056866678e417f5139466508a01e516417b00188a62cc40ef1e780ed04cce9203fc02a0148002229817901dcb520ce8cd6116a02a03f403706f94e206f885a580402b00a803601d88b65f4881621a9536049d3aa50da88e528407700d802a01d812622e800622d881621a813201ea02a053817e03a8666647417f4c0a88e4c7407b05d807a38d41334b6a8424e1a02a2a98131049c07600d802a22e80064be8e924db944e03a87b680aa8b101de68600d405301d831100dc02a00d80524ea954650d808355e954e837809254d405300d8a1a299403700a803651693de4c897d257096020f0813500dc05200d802a02097d202e879e02f80ea648814e3439c0a0968e7d02fc17e4ca40bb4fa83c207d4083014803600a936e51992fa526879e5f4944e33b81b6074942229b8b422fba59284b405300d802a22a887201493de4c894ce03a8131014c02a00d88aa21c8e325f488ba809804a34d814e8cb956e3b1823a014818a19281ad00dc02a00d8e9205d8e365f4807b0f0818500dca1a00a97d222d8816051814200d81fa06e83c208481ea0674037049950d00ac07a484802a01e88ba0018a667fea08e0af9436551954e55e95362f3902d00cd32a07f94e100ac07a48488ba001807a2d48192080898600a9322570866671b86d622d86c6136888e394833230a8d0e39c80b900ac07a22e800606489860808b5271b88b647284da2238e5213083327fe8c2a34380829f7850a02e80be00c803628f81ae199802906bc20a4ca419306488ba001807a2d4a1728238e325e5804a9f581ae084820e4c8a32e19981fe96e421308494cd083e19e082e7ba4c742032d480f239f8e82932a2e1064c19201e8b5222e80064be944e2619c6e22d84da223a3ee0cc9ffa30a8666020a7de3048e5202f86d5064c07a2d4979622e80062618192516a7ba513407b080807a22d886e027420301e833a08088b621a886e3a49352595950e2f3866607f87e60af839e0e98b4e6a2a84a971420301e88b621b8e3621b8ef6000800619995fe1ee9c5101ec07a2999246490a7fe027407b080807a49f927a53396329ff810901ec20a01e96563a683c2000800625895f901ec20a08087a222da3ee083821221c8e3619984c201e83ce2d18e0e90b9c91084c3c23a68002258800652f420f90a8872538420b0808e920589421080c3f22998202049d6320499351081e37e51542030fc97d205081fa1999c5107ec7ba97541f73a693de25893cd07ac31e62e9f220fe419f4f7832684781fe06741430509351078c1e24fa41e70f0a3de04286860c8816683a41e34e193de90e940d077d4e25958ff24fa41db58c8b5a543418b062a2e906dce9e06d41cb03d81c72928b362148d7a83197662b78f660dd41c306e965506fc84221394cd06ed6024e794e106dce2a1a441b304596b106bd32a8679601057e1e21ada16d00fc4ea057402300f8022119846e96181de35b85ed06ad366515a00a51141a34bb92d64ba8cee4b941934bba19e515415b05688525184187a108136060e4ba57e417f4b693564c7a0de4c8417305c86664ca92da4d5a0de4c7417b13a92fa5168156057c666130815d05dd65a3bd965505cc4ea1308166057416f4a0928618941672178ac9057dd6e348956e5299dca79a86366ba415b210885e51b415751688425194147508945a519944e90e9495050d32a4c7930290e932104dcbce1d1413319981fe6479a8aa0ea5c5049c1fe86786665299a89047c10a58c41133bd9495042cef658d40b738e80b5040c8a600040ff63e9f7e03f83a9018c1d635b8b668bc89229a09fa201840ff00b849503ec66620040430128bea38c8d362d497125f3a776809a32e3618d960108b52615843e0cd805e03c9e7a018883503ce5aa096839d02ec0822fb923e38480ba10740ef21088bd039c2be84181d101ed7d201e40db3449f3e03340d70f08e9a25840d337681d1033cb52057407b01e8bf9032c86a2d8407b01e8001031c34a21a8bee2d08e3a82e80b7043877d02acd1202280a39e785de86c408f0288b160cf808d028c22680c8abd026ce2a217a901025d56e5b18d9d024c006000408b33c904d01fc006651401b1e9801901ec0062564077001a2d101cc5423c3406738b8afd017c00620340570018805014c0067ee404700183fd010ca7a0f740270208395005c86e02240130019c4d003c85201a400b10f921222397a1001c00e00280060119499003c00600296761ff95ba003951200493565499659004c0060029676004843e00596b200395125268bce59683c2) (ReplayFast.packedGroup 6 0x3c96c239440bf52580be014a46902fc14602dc0064c58e9102cdd9a79184ee140850674a999a9329ed5029c43a032408790c8005020cdce37880a501fcbce01e83c2084a79607d407b4faa796538405b51394664db8cee516404f5049112544403f0eea68d00ac1fa57e878a58c40131aca7d6659400f690910e0579379001c00e00f802a01380060048e3a0d2886a1dda37234480c6016a2b5001c04e001800e00f8e3a00a84425f48d1201b404f003803e38ea31600a403f0248006003802a00f807a34488de8ad808a7cfa79e373a7d611d808202c800217788a602f8d9e35d807e570926a57395fe4f38166013407f2f3807e58096364f78e9a3c1808501fc16601f86863d69e821e3941102cc872481408300a800e0228d129e784768ada7d63739f3e237807a00f800622e88b6177881621c8d9e35d80be02095c249a95ce57f93ce013ce9a5cf8e2a0748ece019917630d909e36095ee013a02257740832f3808258096364f78e9a021d73e84481d23df8b42459a74a3a2408301f8fc63d6941101fd65a4fa8e9638a82ca1e38ece8f186f501ec03e001800e00aa08e000808a34480da9e792864b4927e49a85de01ce2223d6403f001800e00a8d12022a79e00f844222d806e38c888d00fcd1200da7768c5800238785de3678d7600f807a01c95ce52f95fe3a6872101ec036533960258d83ba3a688663b3407301c94e23d6951101cc3ba88da01e3ea965a45f8e963b3406f39f8e8a3738b222d081d201b973e9de93cd00fd3224c0932a807931d00ccd7628f8d9d003c0920018bce00a803200f818205d83c201c834a21a88b62428436a10a1120b28f7e3e1902a4598ffe4348f6e01e92ca5ac9ada3a683c200388521f486821dd8e1e3908ece3a38d761828d9e5fa86cd01ec2ca2f38dd62ce87be19da1d21bd8ade03884767fa8e6d01cc18238d8bcea118072a1084429e5881622d4073000a84605d83c20608bce01c8816229815e18081d101ce84605d83c20608bce3a887e6a3c815e0af81a607489122f4818d00fc31200cc00600a80320608176047803e807a84610da8420b2a0de06c403f05d8e9a04781822f388b6205a0b640c903a8368ffe42d8f8e45b803e01ca112a1040733a683327d480724b092ca5ac968602696a208a80760748b468b783a6046812a84340772f382de3789b3501ccdd61e48dda0399f0900fe01e011807100cc00600a804a237803200f844221ca44a3ba8dc638f84561d4403f22d881621c814200f807257093ce52f95fa1438b3a07fa8f2714826243f40732f381e29e581da0b28116533403f07795cd00cc162a03814200c803e01d807a807926601c407b49e807101dd22601cc102189403f040816d00cc04a05880362f3804600c95c257e95ce1f982be82a839e8cb813a57ba8ca57740330ee816200d8bce05781d22d180323a6a37e07f87e63e682be836a0aa0e9a8861fda32e62086ca08e919e96e40330ee8036580928200c803e88d9a923e6823a3e0a49a249403f00f9601011d50e53894be5338dd61e48e2637683c23a6a0b61a1a0e607490320c68b463ff8f3e0e9403f1e49655008d5c221694bd001c02a0088006122803e34488ba5c785560308a0602c8012428402300a804600f8d128ad80220d2886a80a849a031a89e016df7e8d9801e8b2402300a803e8ad8dce3449f3e022802247c949a513946651680ce1a1884a38a936e80f878e4038ffa1bb84769e7404700a803e34494224be944e05fa0ba80aa22e2d0947a4db8086074403f3a4802300a8bea014807200197d262d848a0088fba1108d8a5d292fa989947a51694225199496a32803e5218f9a9268d8e337947e016997a07482fe2d1807e00b801e0cba096011813e2204073014807221c9206371945a51981565258b6e5134073012805200a974a051a7763448e328ad808a1109f3e9e7a32e133a7d622e85c2176823a07481a206a864a01c807607f9a8a6a185fe6a04077507941a3f1935900fc402081402b03a8082014803e00a80762fb807a21a834a02798b602d954e54d81d2378973d01dc08200a844201d803e020805202740eb00f9435029dfc2074408300f802a50d80a601e9546020954621c954e62d88421b8873e54d40a700f8a6501ec4364ea403f03f802a00f844201e80ee21aa02a62d814e03181d20c380fa02983c20f293ce57780ea0b3973e43b8eba5798d6e64440a74fa80a657340fb4ca931e0f083c903bc09200a80fe00f807a056800222980be03b83c207d813605c95c103bc172580407b00a803e11080ee21a80fe01498b601e40ef02480fe00f802a1108bee00088a601e804a37195863b98af204180fa0f081f604d80ee57040fb4fa96021e780f9041d32a082932100fc02a00f810601dc09200088a601d410700a80fe04c817600088a610d8e362f38e9a001818205d83c23a8866678e87ba54387e6041a37d00fc0fe04c802a10d8bce223803662d81862d4898671b84da))) (q (q (ReplayFast.packedGroup 6 0x5c00e001843a9f480160d5800e001931602d802659696b24f581e5005c00e001843a0239316002801656b80864db93de504940200793e9005c006003931600580269f6a841009c00e001843a023931602d81763bd811e5a8801f35e8f59005c006003843a02381524c5949a59694124b396b29f686da0348109003c00a005801e009802e8ad8dce00e8e96003a0ba2d081d22ef802a61d400f3fb803e2f3800e01e403f508946641c945900ec00a00b8d120098016526804e3fb803738e806d00bc026007801600b8046044402f52695123fc96b1009c01e005800a5d2805200d8026344a2b67cf84ce074805a2f0a88e0da8079009c146a2381de54394ce3a683c21ef832223a401f005800a46b936e46d93864fa8e9a0079412a108d128ad808a0098b42019a0ba3a380724f7402737393ea3a6936e2f39406009a3724fe807600ad0b64568ebe353a1b1009d3ea1d793dd007d36e4fa9386014804a00d93de078a30282d8d8e40e80de7f9803d005c00a001843e43e812e00482be8b8a6368c595160058ef65a59686543949622d801e5aa8b469dc888d007c3ba2f298ce4308f9224e83e9005c006002843e04ba2e28c5801252696b259695120f0a43a58da7722d181d224e8ed1004c00a001843e04ba2e28c5a81698d90fa2fa974a67a804a22e8ee2237816a1eba7de9b88e0e2a88a9a0bb83369af82b260d400fa23a0de533400b00180160028012014a02a38e80863a8800e52f9266513926a4f395fe57795ce0eea4421688e9601b8f9a57c8cf63388f828368b42019a3be01a8e8e30d819615a85f27e89a722d98b862e295e6352809e36095ed003c01201480863a8800a049801600480523a88e3a80a800a02080422f3800201e83c200788a6003806e07480667f0834207b802e0d39f7ea27401f002801600480523a880420138bce01e8e9a0f08e3a020a02a22d801e0b287b6a2394f603d80262f9802a53e803a1d9810e0c381d202b88d26ee403b1ed800600580120008e3a80a800a5d3817a02c8e7600e82a61768f7500ec7b60b2a4ca455a50e7c58c89009d4f600194fe071802653e401f0018016004805201088b60028ea20138bce01e8e9a0f0800238e808280a93860188be600a803a00787621d9810e501830e02b8aae0b797866e79bea0eb853239d9be5007c01600a80062f9800a46d91ae004800238e817a33d8ce200783160a882a608885e60739e7a3698efe1aaa279007c01605e801280a800a779801e2d08e76501830e2ab8ad9007c01605ea4ca004974e38ea02a002a0b2455a50e052801e7df86c614584fe72e86ca6d1403b2f991b646b8e3a00e876604394060c380ae2ab82de6ee403b2f98e3a5d3817a02c8e7600e83160a882a617981ce369913e7f2403b5d3915600e814a0c6801e3c540634fe9386001940202780264ff404f2f394120b2804d010c016004a02a014800a4db9466508949a51e87b60c78b3603d943900ed74e0f1a4ca455a50e052801e4749f7e07c83461b1840617fa67900ac00607582a635b841a48e402707582a624882b696240130028006004944e4f39536570802657f8e9643a885e40590127f99172910809a52f95ee10e808d009c012570953600293ce1e78b1a0058d3655b815a7064013002800600493aa50d954667094a24c5957a837954d004c00a0018016004843a4c5808e22e809605e8d0e06680262f3802a58093de588963658796260f08e9a24782ca072402b005817a34384c21e280ba0b29b721d3a06e943a7ba191994d009d466516949a521947a51f8e9a838401300280123a8807e519945a00a942206d9499004c00a0058d3638c803655b808201f803a00aa7d602c400b005800610f921279c80625e88202002926649a953657095ce57980423948e9a22395fe343808e577a0e257b400b005800610f921279c80625e8a3ee2058b52004833671b8202002931602390ce7fe8c2a24b802638780a602f957a558955a55a955283840bf39484c21e28e7275f40a7580962258d961e8609625002c016001843e4849e722d480120028a665d280421c2a7ba4a0403b50d944e519a7ba516402b1ed878a4d8401700e801602f800600a80a6011c182a11a8428eaa88d00ec00600580be10f88b620595162f3802a9f6833a05da84606080620f08e9a01192ca4b096865a596b202796a200e912a38381d25668a6a37880760b788d242b90c27bd99b23e489be0fa409f292a0c635e8ade90d403b00e821a20d4047001843e00588b600a806202781825458ef637587ba5a6968a030876a0118e0e07488f67b340470ce800610f8a6e2d182fa568a40e254402b00580be05d818202780d6047401702f80064c58016299802a01181c20f080c600a94be570a16a38995f9031c03601f4047001931602f8016299802a10f95166158096030803601280460ee8eb203195fa595896258c40c73ae8e5e3758b1a7649d967fd8d6a347409702585e60a440c302ca346) (ReplayFast.packedGroup 2 0xd401300394be49a944e499800a570801257f8e960608d12005806e00c8721004c00e57094be49a944e499800a00495ce00888de4f38e9a8b686269d881223e795f2404801a133a2b5006d3ce57e850e006800217f9c39005e24e001400f0028006003843a0058d1202288ba02180a1)) (ReplayFast.packedGroup 1 0x805601780920028006003801210e931622d800221a80aa0604013003944e002801201481823448016))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z148:=zu 3 0 [2,7,35] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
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
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z283:=zu 5 1 [4,21,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z306:=zu 6 0 [7,2,22] (by decide)
  have Z307:=zu 6 0 [7,2,38] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z316:=zu 6 0 [4,22,38] (by decide)
  have Z319:=zu 6 0 [2,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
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
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z466:=zu 9 0 [8,13,41] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z477:=zu 9 0 [13,1,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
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
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z604:=zu 11 1 [9,15,43] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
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
  have Z753:=zu 14 1 [15,12,30] (by decide)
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
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z928:=zu 17 1 [21,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z953:=zu 18 0 [22,26,2] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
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
  have Z1014:=zl 19 0 [18,23,27,3,51] (by decide)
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
  have Z1056:=zu 20 0 [22,28,4] (by decide)
  have Z1057:=zu 20 0 [22,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
  have Z1120:=zl 21 0 [20,17,29,5,53] (by decide)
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
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1169:=zl 22 0 [23,20,18,30,6] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1174:=zl 22 0 [20,18,30,6,54] (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1290:=zu 24 1 [25,8,56] (by decide)
  have Z1296:=zu 24 1 [26,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1329:=zl 25 0 [24,27,29,17,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1339:=zu 25 1 [24,29,9] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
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
  have Z1363:=zu 26 0 [27,24,10] (by decide)
  have Z1364:=zu 26 0 [27,24,58] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1367:=zu 26 0 [27,30,58] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1386:=zl 26 0 [24,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1436:=zl 27 0 [26,25,31,11,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1491:=zl 28 0 [29,24,20,12,60] (by decide)
  have Z1556:=zu 29 1 [31,25,21] (by decide)
  have Z1567:=zl 29 1 [28,31,25,21,61] (by decide)
  have Z1568:=zl 29 1 [28,31,25,13,61] (by decide)
  have Z1569:=zl 29 1 [28,31,21,13,61] (by decide)
  have Z1570:=zl 29 1 [28,25,21,13,61] (by decide)
  have Z1571:=zl 29 1 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1654:=zu 31 1 [30,29,15] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1745:=zu 33 0 [35,41,49] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1777:=zu 33 1 [41,49,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1844:=zu 35 0 [34,39,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1913:=zl 36 0 [37,38,32,52,4] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1944:=zu 37 0 [36,39,33] (by decide)
  have Z1947:=zu 37 0 [36,39,5] (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2008:=zu 38 0 [36,34,54] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2073:=zl 39 0 [38,37,47,55,7] (by decide)
  have Z2075:=zl 39 0 [37,35,47,55,7] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2193:=zu 41 1 [43,45,57] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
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
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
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
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2959:=zu 57 0 [59,61,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2963:=zu 57 0 [61,49,41] (by decide)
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
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3061:=zu 59 0 [58,51,27] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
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
  have Z3159:=zu 61 0 [60,63,57] (by decide)
  have Z3160:=zu 61 0 [60,63,53] (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3183:=zl 61 0 [60,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3216:=zu 62 0 [63,58,54] (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3248:=zu 62 1 [60,58,54] (by decide)
  have Z3250:=zu 62 1 [60,58,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3265:=zu 63 0 [62,61,59] (by decide)
  intro h16 h23 h30 h48 h62 h64 h78 h87 h88 h92 h93 h104 h112 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u56 := (R u120 (m.sepC 55 (by decide)) 120)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s35167 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 25 4 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R Z749 u16 16),(R (R (zp true [11,38,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R Z1567 u93 93) u126 126),(R (zp false [18,29] [46] 0 0 (by decide)) u30 30),(R (R Z1567 u93 93) u126 126),(R (R Z1567 u93 93) u126 126)⟩,⟨(R u49 Z2505 49),(R (R (zp false [15,17,27] [] 0 0 (by decide)) u16 16) u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z164,(zb 51 2 (by decide)),Z164,Z164⟩,⟨Z995,(zp true [14,38,59] [] 0 0 (by decide)),Z995,Z995⟩,⟨Z1781,(R (zp false [3,9,23] [] 0 0 (by decide)) u88 88),Z1781,Z1781⟩,⟨Z2668,(R (zp false [17,23,57] [] 0 0 (by decide)) u88 88),Z2668,Z2668⟩⟩,⟨⟨Z309,(zp true [14,19] [32] 0 1 (by decide)),Z309,Z309⟩,⟨(R u23 Z1150 23),(R (R (R (zp true [26,28,47] [] 0 0 (by decide)) u48 48) u93 93) u112 112),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨(R Z1992 u104 104),(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨Z2992,(R (R (zp false [20,29,39] [] 0 0 (by decide)) u30 30) u104 104),Z2992,Z2992⟩⟩,⟨⟨Z505,(R (R (zp true [7,14,47] [] 0 0 (by decide)) u48 48) u112 112),Z505,Z505⟩,⟨Z1340,(R (zp false [5,15] [46] 0 1 (by decide)) u16 16),Z1340,Z1340⟩,⟨bk107.1.2.2.1.1,(R (zp false [6,27,54] [] 0 0 (by decide)) u92 92),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(R u64 (R u62 (zu 63 0 [61,59,31] (by decide)) 62) 64)⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(m.conC 5 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R (R Z825 u78 78) u112 112),(R (R (R (zp true [13,21,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),(R (R Z825 u78 78) u112 112),(R (R Z825 u78 78) u112 112)⟩,⟨(R u23 Z1583 23),(zp false [20,51] [40] 1 0 (by decide)),(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨bk49.1.2.2.1.1,(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨Z189,(zb 59 3 (by decide)),Z189,Z189⟩,⟨Z1018,(zp true [19,26,31] [] 0 0 (by decide)),Z1018,Z1018⟩,⟨Z1849,(R (zp false [3,17,29] [] 0 0 (by decide)) u30 30),Z1849,Z1849⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [17,29,54] [] 0 0 (by decide)) u30 30),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨(R Z352 u87 87),(R (R (zp true [19,47] [16] 1 0 (by decide)) u48 48) u112 112),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u23 Z1168 23),(R (R (R (zp true [28,35,47] [] 0 0 (by decide)) u48 48) u93 93) u112 112),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R Z2047 u104 104),(R (zp false [5,23,30] [] 0 0 (by decide)) u88 88),(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨bk107.2.2.1.2.2.2,(R (R (zp false [23,27,53] [] 0 0 (by decide)) u88 88) u92 92),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [7,37,59] [] 0 0 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1364,(zp false [6,20] [40] 0 0 (by decide)),Z1364,Z1364⟩,⟨bk107.2.1.2.2.1.1,(R (R (zp false [9,15,29] [] 0 0 (by decide)) u16 16) u30 30),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,(zb 5 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 36 2 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z906,(R (zp true [13,37,59] [] 0 0 (by decide)) u78 78),Z906,Z906⟩,⟨(R Z1621 u93 93),(R (zp false [23,54] [46] 0 1 (by decide)) u88 88),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨bk113.2.1.1.1.1,(R (R (zp false [15,27,30] [] 0 0 (by decide)) u16 16) u92 92),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zp true [7,14] [32] 0 1 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R Z1091 u87 87),(zp true [21,25,37] [] 0 0 (by decide)),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1887,(R (zp false [3,23,54] [] 0 0 (by decide)) u88 88),Z1887,Z1887⟩,⟨(R u120 Z2816 120),(R (zp false [18,24,29] [] 0 0 (by decide)) u30 30),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨Z380,(R (R (R (zp true [28,47] [16] 1 0 (by decide)) u48 48) u93 93) u112 112),Z380,Z380⟩,⟨Z1254,(R (R (zp true [35,41,47] [] 0 0 (by decide)) u48 48) u112 112),Z1254,Z1254⟩,⟨Z2175,(R (zp false [6,15,18] [] 0 0 (by decide)) u16 16),Z2175,Z2175⟩,⟨(R (R Z3101 u92 92) u128 128),(R (zp false [24,27,30] [] 0 0 (by decide)) u92 92),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z592,(zp true [11,14,41] [] 0 0 (by decide)),Z592,Z592⟩,⟨Z1412,(R (zp false [9,29] [46] 0 1 (by decide)) u30 30),Z1412,Z1412⟩,⟨bk109.1.2.2.2.2.1,(R (zp false [9,20,29] [] 0 0 (by decide)) u30 30),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(zb 13 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 41 5 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R u23 Z941 23),(zp true [14,25,59] [] 0 0 (by decide)),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp false [33,39] [46] 0 1 (by decide)) u104 104),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨Z2628,(R (zp false [17,18,29] [] 0 0 (by decide)) u30 30),Z2628,Z2628⟩⟩,⟨⟨Z276,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),Z276,Z276⟩,⟨Z1126,(R (R (zp true [25,26,47] [] 0 0 (by decide)) u48 48) u112 112),Z1126,Z1126⟩,⟨Z1949,(R (zp false [3,39,57] [] 0 0 (by decide)) u104 104),Z1949,Z1949⟩,⟨bk113.2.2.2.2.1.2,(R (R (zp false [20,23,27] [] 0 0 (by decide)) u88 88) u92 92),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨Z463,(R (R (zp true [47,59] [16] 1 0 (by decide)) u48 48) u112 112),Z463,Z463⟩,⟨Z1307,(zp false [3,6] [46] 0 1 (by decide)),Z1307,Z1307⟩,⟨bk43.1.2.2.2.1.1,(zp false [6,18,30] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z3211,(R (R (zp false [27,29,57] [] 0 0 (by decide)) u30 30) u92 92),Z3211,Z3211⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(zp true [11,25,31] [] 0 0 (by decide)),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨Z1430,(zp false [17,20] [40] 1 0 (by decide)),Z1430,Z1430⟩,⟨bk45.2.1.2.1.2.2,(R (zp false [9,29,30] [] 0 0 (by decide)) u30 30),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,(zb 17 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 26 2 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z758,(R (R (zp true [11,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z758,Z758⟩,⟨(R (R Z1571 u78 78) u126 126),(R (zp false [20,23] [40] 1 0 (by decide)) u88 88),(R (R Z1571 u78 78) u126 126),(R (R Z1571 u78 78) u126 126)⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨Z172,(zb 53 1 (by decide)),Z172,Z172⟩,⟨Z999,(R (R (zp true [14,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z999,Z999⟩,⟨bk43.1.1.2.2.1.2,(zp false [3,9,53] [] 0 0 (by decide)),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,⟨(R u120 Z2672 120),(zp false [17,24,53] [] 0 0 (by decide)),(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨(R u23 Z320 23),(zp true [14,31] [16] 1 0 (by decide)),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u23 Z1154 23),(zp true [26,31,41] [] 0 0 (by decide)),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z1996,(R (zp false [5,17,29] [] 0 0 (by decide)) u30 30),Z1996,Z1996⟩,⟨Z2996,(R (zp false [20,29,57] [] 0 0 (by decide)) u30 30),Z2996,Z2996⟩⟩,⟨⟨(R Z510 u78 78),(R (R (zp true [7,19,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1351,(zp false [5,20] [46] 0 1 (by decide)),Z1351,Z1351⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [6,29,51] [] 0 0 (by decide)) u30 30),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(m.conC 2 (by decide))⟩⟩,⟨⟨⟨Z35,(zb 31 4 (by decide)),Z35,Z35⟩,⟨(R (R Z829 u78 78) u112 112),(R (zp true [13,25,59] [] 0 0 (by decide)) u78 78),(R (R Z829 u78 78) u112 112),(R (R Z829 u78 78) u112 112)⟩,⟨(R u23 Z1587 23),(zp false [20,57] [40] 1 0 (by decide)),(R u23 Z1587 23),(R u23 Z1587 23)⟩,⟨bk49.1.2.2.1.2.2,(R (R (R (zp false [15,23,27] [] 0 0 (by decide)) u16 16) u88 88) u92 92),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨Z193,(zb 61 1 (by decide)),Z193,Z193⟩,⟨(R (R Z1036 u88 88) u92 92),(R (zp true [19,28,62] [] 0 0 (by decide)) u93 93),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1858,(R (zp false [3,18,29] [] 0 0 (by decide)) u30 30),Z1858,Z1858⟩,⟨(R u62 Z2754 62),(zp false [17,53,57] [] 0 0 (by decide)),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z357,(R (zp true [21,28] [32] 0 1 (by decide)) u93 93),Z357,Z357⟩,⟨(R u23 Z1174 23),(R (zp true [28,41,59] [] 0 0 (by decide)) u93 93),(R u23 Z1174 23),(R u23 Z1174 23)⟩,⟨Z2056,(R (zp false [5,27,51] [] 0 0 (by decide)) u92 92),Z2056,Z2056⟩,⟨Z3047,(R (R (R (zp false [23,29,39] [] 0 0 (by decide)) u30 30) u88 88) u104 104),Z3047,Z3047⟩⟩,⟨⟨Z559,(R (R (zp true [7,47,59] [] 0 0 (by decide)) u48 48) u112 112),Z559,Z559⟩,⟨Z1382,(R (zp false [6,23] [40] 1 0 (by decide)) u88 88),Z1382,Z1382⟩,⟨bk107.2.2.1.1.1,(zp false [9,17,24] [] 0 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,(zb 7 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 38 0 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z922,(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),Z922,Z922⟩,⟨Z1625,(R (R (zp false [27,29] [40] 1 0 (by decide)) u30 30) u92 92),Z1625,Z1625⟩,⟨bk49.2.1.2.1.2.1,(R (R (zp false [15,27,57] [] 0 0 (by decide)) u16 16) u92 92),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨Z244,(zp true [11,14] [32] 0 1 (by decide)),Z244,Z244⟩,⟨Z1096,(zp true [21,26,59] [] 0 0 (by decide)),Z1096,Z1096⟩,⟨bk45.1.1.2.2.1,(R (R (zp false [3,27,39] [] 0 0 (by decide)) u92 92) u104 104),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R Z2839 u87 87),(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R Z400 u88 88),(R (R (zp true [31,47] [16] 1 0 (by decide)) u48 48) u112 112),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1275,(R (R (zp true [37,41,47] [] 0 0 (by decide)) u48 48) u112 112),Z1275,Z1275⟩,⟨Z2193,(R (R (zp false [6,15,27] [] 0 0 (by decide)) u16 16) u92 92),Z2193,Z2193⟩,⟨Z3105,(R (zp false [24,29,51] [] 0 0 (by decide)) u30 30),Z3105,Z3105⟩⟩,⟨⟨Z604,(zp true [11,19,26] [] 0 0 (by decide)),Z604,Z604⟩,⟨Z1417,(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),Z1417,Z1417⟩,⟨bk109.2.1.1.2.1,(R (R (zp false [9,23,27] [] 0 0 (by decide)) u88 88) u92 92),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,(zb 13 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 42 4 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z971,(zp true [14,26,59] [] 0 0 (by decide)),Z971,Z971⟩,⟨Z1742,(zp false [3,5,9] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨(R Z2651 u56 56),(zp false [17,20,24] [] 0 0 (by decide)),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z286,(R (zp true [13,25] [32] 0 0 (by decide)) u78 78),Z286,Z286⟩,⟨Z1130,(zp true [25,31,41] [] 0 0 (by decide)),Z1130,Z1130⟩,⟨Z1962,(R (zp false [5,6,39] [] 0 0 (by decide)) u104 104),Z1962,Z1962⟩,⟨(R u62 Z2958 62),(R (zp false [20,23,53] [] 0 0 (by decide)) u88 88),(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨Z474,(R (R (zp true [47,62] [32] 0 1 (by decide)) u48 48) u112 112),Z474,Z474⟩,⟨Z1315,(zp false [3,20] [46] 0 1 (by decide)),Z1315,Z1315⟩,⟨bk43.2.1.1.2.1.1,(R (zp false [6,20,29] [] 0 0 (by decide)) u30 30),bk43.2.1.1.2.1.1,bk43.2.1.1.2.1.1⟩,⟨Z3248,(R (zp false [27,51,53] [] 0 0 (by decide)) u92 92),Z3248,Z3248⟩⟩,⟨⟨bk109.1.1.1.1.2,(zp true [11,25,59] [] 0 0 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1434,(R (zp false [17,29] [46] 0 1 (by decide)) u30 30),Z1434,Z1434⟩,⟨bk109.2.1.2.2.1,(R (zp false [9,29,54] [] 0 0 (by decide)) u30 30),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,(zb 22 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 27 3 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z773,(R (R (R (zp true [13,14,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),Z773,Z773⟩,⟨Z1575,(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),Z1575,Z1575⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [15,18,54] [] 0 0 (by decide)) u16 16),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨Z178,(m.conC 9 (by decide)),Z178,Z178⟩,⟨Z1003,(zp true [19,25,31] [] 0 0 (by decide)),Z1003,Z1003⟩,⟨bk107.1.1.2.2.1.1,(R (R (zp false [3,15,27] [] 0 0 (by decide)) u16 16) u92 92),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨Z2681,(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),Z2681,Z2681⟩⟩,⟨⟨Z333,(zp true [14,41] [32] 0 1 (by decide)),Z333,Z333⟩,⟨(R u23 Z1158 23),(R (R (zp true [26,37,47] [] 0 0 (by decide)) u48 48) u112 112),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2018,(R (zp false [5,18,29] [] 0 0 (by decide)) u30 30),Z2018,Z2018⟩,⟨bk43.2.2.2.2.1.2,(R (R (zp false [23,24,27] [] 0 0 (by decide)) u88 88) u92 92),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (R (zp true [7,26,47] [] 0 0 (by decide)) u48 48) u112 112),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R Z1355 u92 92),(zp false [5,30] [46] 0 1 (by decide)),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2242,(zp false [6,30,51] [] 0 0 (by decide)),Z2242,Z2242⟩,(zb 0 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 33 1 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1591,(R (R (zp false [23,29] [40] 1 0 (by decide)) u30 30) u88 88),Z1591,Z1591⟩,⟨bk49.1.2.1.1.2.2,(R (R (zp false [15,23,51] [] 0 0 (by decide)) u16 16) u88 88),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 61 5 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨(R (R Z1040 u88 88) u92 92),(R (R (zp true [19,37,47] [] 0 0 (by decide)) u48 48) u112 112),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1866,(R (zp false [3,20,29] [] 0 0 (by decide)) u30 30),Z1866,Z1866⟩,⟨Z2770,(R (zp false [18,23,24] [] 0 0 (by decide)) u88 88),Z2770,Z2770⟩⟩,⟨⟨Z365,(zp true [25,41] [16] 1 0 (by decide)),Z365,Z365⟩,⟨(R u23 Z1206 23),(R (R (zp true [31,37,47] [] 0 0 (by decide)) u48 48) u112 112),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨(R (R Z2075 u48 48) u56 56),(R (R (zp false [5,29,39] [] 0 0 (by decide)) u30 30) u104 104),(R (R Z2075 u48 48) u56 56),(R (R Z2075 u48 48) u56 56)⟩,⟨(R u64 Z3065 64),(R (R (zp false [23,29,57] [] 0 0 (by decide)) u30 30) u88 88),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z579,(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),Z579,Z579⟩,⟨Z1397,(R (zp false [6,29] [40] 1 0 (by decide)) u30 30),Z1397,Z1397⟩,⟨bk45.2.1.1.1.2.1,(zp false [9,17,53] [] 0 0 (by decide)),bk45.2.1.1.1.2.1,bk45.2.1.1.1.2.1⟩,(zb 9 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 38 5 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z927,(R (R (zp true [14,19,47] [] 0 0 (by decide)) u48 48) u112 112),Z927,Z927⟩,⟨(R (R Z1646 u16 16) u30 30),(R (zp false [29,30] [46] 0 1 (by decide)) u30 30),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨bk113.2.1.2.2.1,(R (R (zp false [15,29,51] [] 0 0 (by decide)) u16 16) u30 30),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z261,(zp true [11,26] [16] 1 0 (by decide)),Z261,Z261⟩,⟨Z1102,(R (R (zp true [21,35,47] [] 0 0 (by decide)) u48 48) u112 112),Z1102,Z1102⟩,⟨bk109.1.1.2.2.1,(R (R (zp false [3,29,39] [] 0 0 (by decide)) u30 30) u104 104),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨(R u120 (R (R Z2889 u88 88) u104 104) 120),(R (zp false [18,29,33] [] 0 0 (by decide)) u30 30),(R u120 (R (R Z2889 u88 88) u104 104) 120),(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R (zp true [35,47] [16] 1 0 (by decide)) u48 48) u112 112),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1284,(R (R (zp true [38,47,59] [] 0 0 (by decide)) u48 48) u112 112),Z1284,Z1284⟩,⟨Z2200,(R (zp false [6,15,54] [] 0 0 (by decide)) u16 16),Z2200,Z2200⟩,⟨bk45.2.2.1.2.2.2,(zp false [24,30,54] [] 0 0 (by decide)),bk45.2.2.1.2.2.2,bk45.2.2.1.2.2.2⟩⟩,⟨⟨Z613,(zp true [11,19,37] [] 0 0 (by decide)),Z613,Z613⟩,⟨Z1422,(R (R (zp false [15,23] [46] 0 1 (by decide)) u16 16) u88 88),Z1422,Z1422⟩,⟨bk109.1.2.2.1.1,(R (zp false [9,23,53] [] 0 0 (by decide)) u88 88),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zb 14 3 (by decide))⟩⟩,⟨⟨⟨Z141,(zb 44 4 (by decide)),Z141,Z141⟩,⟨Z986,(R (R (R (zp true [14,28,47] [] 0 0 (by decide)) u48 48) u93 93) u112 112),Z986,Z986⟩,⟨Z1756,(R (zp false [3,5,39] [] 0 0 (by decide)) u104 104),Z1756,Z1756⟩,⟨(R u120 Z2659 120),(zp false [17,20,53] [] 0 0 (by decide)),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨Z296,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),Z296,Z296⟩,⟨Z1140,(zp true [25,37,41] [] 0 0 (by decide)),Z1140,Z1140⟩,⟨Z1975,(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),Z1975,Z1975⟩,⟨(R u62 Z2965 62),(zp false [20,24,30] [] 0 0 (by decide)),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z483,(R (zp true [7,13,19] [] 0 0 (by decide)) u78 78),Z483,Z483⟩,⟨Z1322,(zp false [3,30] [40] 0 0 (by decide)),Z1322,Z1322⟩,⟨(R u43 Z2225 43),(R (R (zp false [6,23,27] [] 0 0 (by decide)) u88 88) u92 92),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z3258 u128 128),(R (zp false [29,33,51] [] 0 0 (by decide)) u30 30),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),(zp true [11,26,59] [] 0 0 (by decide)),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1439,(zp false [17,54] [46] 0 1 (by decide)),Z1439,Z1439⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [9,30,57] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zb 23 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 28 2 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z808,(R (zp true [13,19,38] [] 0 0 (by decide)) u78 78),Z808,Z808⟩,⟨Z1579,(zp false [20,30] [40] 1 0 (by decide)),Z1579,Z1579⟩,⟨bk113.1.2.1.1.2.1,(R (R (zp false [15,20,29] [] 0 0 (by decide)) u16 16) u30 30),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨Z185,(zb 57 5 (by decide)),Z185,Z185⟩,⟨Z1007,(zp true [19,25,41] [] 0 0 (by decide)),Z1007,Z1007⟩,⟨Z1837,(R (zp false [3,15,57] [] 0 0 (by decide)) u16 16),Z1837,Z1837⟩,⟨bk113.2.2.1.1.1,(R (zp false [17,29,33] [] 0 0 (by decide)) u30 30),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z348,(zp true [19,25] [16] 1 0 (by decide)),Z348,Z348⟩,⟨(R u23 Z1162 23),(R (R (zp true [26,47,59] [] 0 0 (by decide)) u48 48) u112 112),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2041,(zp false [5,20,53] [] 0 0 (by decide)),Z2041,Z2041⟩,⟨bk107.2.2.2.2.1.2,(R (zp false [23,24,57] [] 0 0 (by decide)) u88 88),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (R (zp true [7,31,47] [] 0 0 (by decide)) u48 48) u112 112),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1360,(zp false [5,54] [46] 0 1 (by decide)),Z1360,Z1360⟩,⟨bk43.2.1.1.2.2.2,(zp false [6,51,57] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,(zb 3 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 33 5 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [13,31,41] [] 0 0 (by decide)) u78 78),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1608,(R (zp false [23,33] [46] 0 1 (by decide)) u88 88),Z1608,Z1608⟩,⟨bk113.1.2.1.2.2.1,(R (R (zp false [15,24,27] [] 0 0 (by decide)) u16 16) u92 92),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 62 2 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨(R u23 Z1056 23),(R (R (zp true [19,41,47] [] 0 0 (by decide)) u48 48) u112 112),(R u23 Z1056 23),(R u23 Z1056 23)⟩,⟨Z1883,(R (zp false [3,23,30] [] 0 0 (by decide)) u88 88),Z1883,Z1883⟩,⟨(R Z2785 u126 126),(R (zp false [18,23,51] [] 0 0 (by decide)) u88 88),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z375 u16 16),(R (zp true [26,28] [32] 0 1 (by decide)) u93 93),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1213,(R (R (zp true [31,47,59] [] 0 0 (by decide)) u48 48) u112 112),Z1213,Z1213⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [5,51,57] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z3080,(R (R (zp false [23,33,39] [] 0 0 (by decide)) u88 88) u104 104),Z3080,Z3080⟩⟩,⟨⟨(R Z588 u16 16),(zp true [11,14,25] [] 0 0 (by decide)),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1408 u92 92),(zp false [6,51] [46] 0 1 (by decide)),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨bk45.1.2.1.2.1,(R (zp false [9,18,27] [] 0 0 (by decide)) u92 92),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,(zb 11 3 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 41 1 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z932,(zp true [14,25,26] [] 0 0 (by decide)),Z932,Z932⟩,⟨(R (R Z1675 u88 88) u128 128),(R (zp false [29,57] [40] 1 0 (by decide)) u30 30),(R (R Z1675 u88 88) u128 128),(R (R Z1675 u88 88) u128 128)⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [15,30,54] [] 0 0 (by decide)) u16 16),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z268,(R (R (zp true [11,47] [32] 0 0 (by decide)) u48 48) u112 112),Z268,Z268⟩,⟨Z1111,(R (R (zp true [21,41,47] [] 0 0 (by decide)) u48 48) u112 112),Z1111,Z1111⟩,⟨Z1939,(R (zp false [3,33,39] [] 0 0 (by decide)) u104 104),Z1939,Z1939⟩,⟨bk49.2.2.2.1.1,(R (zp false [18,29,54] [] 0 0 (by decide)) u30 30),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(R (R (zp true [38,47] [32] 0 1 (by decide)) u48 48) u112 112),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨(R Z1302 u93 93),(R (R (zp true [47,59,62] [] 0 0 (by decide)) u48 48) u112 112),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨Z2204,(zp false [6,18,20] [] 0 0 (by decide)),Z2204,Z2204⟩,⟨(R u64 (R u62 Z3159 62) 64),(R (R (R (zp false [27,29,39] [] 0 0 (by decide)) u30 30) u92 92) u104 104),(R u64 (R u62 Z3159 62) 64),(R u64 (R u62 Z3159 62) 64)⟩⟩,⟨⟨(R Z617 u92 92),(zp true [11,21,25] [] 0 0 (by decide)),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1426,(R (R (zp false [15,29] [46] 0 0 (by decide)) u16 16) u30 30),Z1426,Z1426⟩,⟨bk109.2.1.2.1.1,(zp false [9,24,57] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zb 17 1 (by decide))⟩⟩,⟨⟨⟨Z160,(zb 48 2 (by decide)),Z160,Z160⟩,⟨Z991,(zp true [14,31,62] [] 0 0 (by decide)),Z991,Z991⟩,⟨Z1777,(R (zp false [3,6,29] [] 0 0 (by decide)) u30 30),Z1777,Z1777⟩,⟨Z2663,(R (R (zp false [17,23,29] [] 0 0 (by decide)) u30 30) u88 88),Z2663,Z2663⟩⟩,⟨⟨Z300,(R (R (R (zp true [13,47] [32] 0 1 (by decide)) u48 48) u78 78) u112 112),Z300,Z300⟩,⟨(R Z1144 u88 88),(R (R (zp true [25,41,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1988,(R (R (zp false [5,15,29] [] 0 0 (by decide)) u16 16) u30 30),Z1988,Z1988⟩,⟨Z2982,(R (zp false [20,27,51] [] 0 0 (by decide)) u92 92),Z2982,Z2982⟩⟩,⟨⟨Z495,(R (zp true [7,13,37] [] 0 0 (by decide)) u78 78),Z495,Z495⟩,⟨(R Z1330 u30 30),(zp false [3,54] [46] 0 1 (by decide)),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨bk107.2.1.1.1.1,(zp false [6,24,30] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z3263,(R (zp false [29,53,57] [] 0 0 (by decide)) u30 30),Z3263,Z3263⟩⟩,⟨⟨Z724,(R (R (zp true [11,31,47] [] 0 0 (by decide)) u48 48) u112 112),Z724,Z724⟩,⟨(R Z1489 u30 30),(R (zp false [18,27] [40] 0 0 (by decide)) u92 92),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨bk49.1.1.1.1.2.2,(zp false [9,51,57] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zb 24 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 25 5 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z750,(R (R (zp true [11,41,47] [] 0 0 (by decide)) u48 48) u112 112),Z750,Z750⟩,⟨(R (R (R Z1568 u78 78) u93 93) u126 126),(R (zp false [18,29] [46] 0 1 (by decide)) u30 30),(R (R (R Z1568 u78 78) u93 93) u126 126),(R (R (R Z1568 u78 78) u93 93) u126 126)⟩,⟨bk113.1.1.1.2.1,(R (R (zp false [15,17,29] [] 0 0 (by decide)) u16 16) u30 30),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨Z165,(zb 51 3 (by decide)),Z165,Z165⟩,⟨Z996,(R (R (zp true [14,41,47] [] 0 0 (by decide)) u48 48) u112 112),Z996,Z996⟩,⟨Z1782,(R (zp false [3,9,27] [] 0 0 (by decide)) u92 92),Z1782,Z1782⟩,⟨Z2669,(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),Z2669,Z2669⟩⟩,⟨⟨(R u23 Z310 23),(zp true [14,25] [16] 1 0 (by decide)),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u23 Z1151 23),(R (zp true [26,28,59] [] 0 0 (by decide)) u93 93),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R Z1993 u104 104),(R (zp false [5,15,57] [] 0 0 (by decide)) u16 16),(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨(R Z2993 u126 126),(R (zp false [20,29,51] [] 0 0 (by decide)) u30 30),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R Z506 u78 78),(zp true [7,14,59] [] 0 0 (by decide)),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1342,(zp false [5,17] [46] 0 1 (by decide)),Z1342,Z1342⟩,⟨bk107.2.1.1.1.2.2,(R (zp false [6,29,30] [] 0 0 (by decide)) u30 30),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,(zb 0 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 31 0 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨(R (R Z826 u78 78) u112 112),(R (R (zp true [13,25,28] [] 0 0 (by decide)) u78 78) u93 93),(R (R Z826 u78 78) u112 112),(R (R Z826 u78 78) u112 112)⟩,⟨Z1584,(zp false [20,53] [40] 1 0 (by decide)),Z1584,Z1584⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [15,20,54] [] 0 0 (by decide)) u16 16),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨Z190,(m.conC 0 (by decide)),Z190,Z190⟩,⟨Z1019,(R (R (zp true [19,26,47] [] 0 0 (by decide)) u48 48) u112 112),Z1019,Z1019⟩,⟨Z1850,(zp false [3,17,51] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [17,29,57] [] 0 0 (by decide)) u30 30),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z353,(R (R (zp true [19,47] [32] 0 1 (by decide)) u48 48) u112 112),Z353,Z353⟩,⟨(R u23 Z1169 23),(R (R (R (zp true [28,37,47] [] 0 0 (by decide)) u48 48) u93 93) u112 112),(R u23 Z1169 23),(R u23 Z1169 23)⟩,⟨Z2048,(R (zp false [5,23,53] [] 0 0 (by decide)) u88 88),Z2048,Z2048⟩,⟨bk107.2.2.2.2.2.2,(R (R (zp false [23,27,57] [] 0 0 (by decide)) u88 88) u92 92),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (R (zp true [7,38,47] [] 0 0 (by decide)) u48 48) u112 112),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1365,(zp false [6,20] [40] 1 0 (by decide)),Z1365,Z1365⟩,⟨bk107.2.1.2.1.1,(zp false [9,17,18] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(zb 5 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 37 0 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z907,(R (R (R (zp true [13,38,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),Z907,Z907⟩,⟨(R (R Z1622 u87 87) u93 93),(R (zp false [23,57] [46] 0 1 (by decide)) u88 88),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨bk113.1.2.2.2.2.2,(R (R (R (zp false [15,27,39] [] 0 0 (by decide)) u16 16) u92 92) u104 104),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨bk65.2.2.2.1.1,(R (R (zp true [7,47] [16] 1 0 (by decide)) u48 48) u112 112),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨(R Z1093 u93 93),(zp true [21,25,41] [] 0 0 (by decide)),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R Z1888 u104 104),(R (zp false [3,23,57] [] 0 0 (by decide)) u88 88),(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨(R u120 Z2818 120),(zp false [18,24,30] [] 0 0 (by decide)),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z381,(R (R (R (zp true [28,47] [32] 0 1 (by decide)) u48 48) u93 93) u112 112),Z381,Z381⟩,⟨Z1255,(R (R (zp true [35,47,59] [] 0 0 (by decide)) u48 48) u112 112),Z1255,Z1255⟩,⟨Z2176,(R (zp false [6,15,20] [] 0 0 (by decide)) u16 16),Z2176,Z2176⟩,⟨(R Z3102 u92 92),(R (zp false [24,27,54] [] 0 0 (by decide)) u92 92),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z593,(R (R (zp true [11,14,47] [] 0 0 (by decide)) u48 48) u112 112),Z593,Z593⟩,⟨Z1414,(zp false [9,33] [40] 1 0 (by decide)),Z1414,Z1414⟩,⟨bk109.1.2.2.2.1,(zp false [9,20,30] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(zb 13 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 42 0 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R u23 Z953 23),(R (zp true [14,26,28] [] 0 0 (by decide)) u93 93),(R u23 Z953 23),(R u23 Z953 23)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp false [39,51] [46] 0 1 (by decide)) u104 104),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨Z2648,(zp false [17,18,30] [] 0 0 (by decide)),Z2648,Z2648⟩⟩,⟨⟨Z277,(R (zp true [13,19] [16] 1 0 (by decide)) u78 78),Z277,Z277⟩,⟨Z1127,(zp true [25,26,59] [] 0 0 (by decide)),Z1127,Z1127⟩,⟨Z1955,(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),Z1955,Z1955⟩,⟨bk113.2.2.2.2.2.2,(R (R (zp false [20,23,29] [] 0 0 (by decide)) u30 30) u88 88),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨Z466,(R (R (zp true [47,59] [32] 0 0 (by decide)) u48 48) u112 112),Z466,Z466⟩,⟨Z1309,(zp false [3,17] [46] 0 1 (by decide)),Z1309,Z1309⟩,⟨bk43.1.2.2.1.2.1,(zp false [6,18,54] [] 0 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨(R u64 Z3216 64),(R (zp false [27,30,54] [] 0 0 (by decide)) u92 92),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [11,25,35] [] 0 0 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1431,(zp false [17,20] [46] 0 1 (by decide)),Z1431,Z1431⟩,⟨(R u62 bk45.2.1.2.1.2.1 62),(R (zp false [9,29,33] [] 0 0 (by decide)) u30 30),(R u62 bk45.2.1.2.1.2.1 62),(R u62 bk45.2.1.2.1.2.1 62)⟩,(zb 18 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 26 4 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z764,(R (zp true [13,14,19] [] 0 0 (by decide)) u78 78),Z764,Z764⟩,⟨Z1572,(R (zp false [20,23] [46] 0 1 (by decide)) u88 88),Z1572,Z1572⟩,⟨bk113.1.1.1.1.2.1,(R (R (zp false [15,18,23] [] 0 0 (by decide)) u16 16) u88 88),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨Z173,(zb 53 2 (by decide)),Z173,Z173⟩,⟨Z1000,(zp true [19,21,41] [] 0 0 (by decide)),Z1000,Z1000⟩,⟨bk43.1.1.2.2.1.1,(zp false [3,9,54] [] 0 0 (by decide)),bk43.1.1.2.2.1.1,bk43.1.1.2.2.1.1⟩,⟨(R u120 Z2673 120),(zp false [17,24,57] [] 0 0 (by decide)),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z328,(zp true [14,31] [32] 0 1 (by decide)),Z328,Z328⟩,⟨(R u23 Z1155 23),(R (R (zp true [26,31,47] [] 0 0 (by decide)) u48 48) u112 112),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2006,(zp false [5,17,30] [] 0 0 (by decide)),Z2006,Z2006⟩,⟨(R Z2997 u126 126),(zp false [20,30,53] [] 0 0 (by decide)),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R Z511 u78 78),(R (R (zp true [7,21,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1352,(R (zp false [5,23] [46] 0 1 (by decide)) u88 88),Z1352,Z1352⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [6,29,53] [] 0 0 (by decide)) u30 30),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(m.conC 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 31 5 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (zp true [13,26,28] [] 0 0 (by decide)) u78 78) u93 93),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1588,(R (zp false [23,24] [46] 0 1 (by decide)) u88 88),Z1588,Z1588⟩,⟨bk49.1.2.2.1.2.1,(R (R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u30 30) u88 88),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨Z194,(m.conC 7 (by decide)),Z194,Z194⟩,⟨(R (R Z1037 u88 88) u92 92),(R (R (zp true [19,31,47] [] 0 0 (by decide)) u48 48) u112 112),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1859,(R (zp false [3,18,39] [] 0 0 (by decide)) u104 104),Z1859,Z1859⟩,⟨(R Z2757 u56 56),(R (zp false [18,20,23] [] 0 0 (by decide)) u88 88),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z359,(R (R (zp true [21,47] [16] 1 0 (by decide)) u48 48) u112 112),Z359,Z359⟩,⟨(R u23 Z1202 23),(R (R (R (zp true [28,47,59] [] 0 0 (by decide)) u48 48) u93 93) u112 112),(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨Z2062,(R (zp false [5,27,53] [] 0 0 (by decide)) u92 92),Z2062,Z2062⟩,⟨Z3052,(R (R (zp false [23,29,51] [] 0 0 (by decide)) u30 30) u88 88),Z3052,Z3052⟩⟩,⟨⟨Z565,(R (R (zp true [7,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z565,Z565⟩,⟨Z1383,(R (zp false [6,23] [46] 0 1 (by decide)) u88 88),Z1383,Z1383⟩,⟨(R Z2294 u112 112),(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),(R Z2294 u112 112),(R Z2294 u112 112)⟩,(zb 7 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 38 1 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z923,(R (R (R (zp true [13,47,59] [] 0 0 (by decide)) u48 48) u78 78) u112 112),Z923,Z923⟩,⟨Z1630,(R (R (zp false [27,29] [46] 0 1 (by decide)) u30 30) u92 92),Z1630,Z1630⟩,⟨bk49.2.1.1.2.2.2,(R (R (zp false [15,29,30] [] 0 0 (by decide)) u16 16) u30 30),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z247,(zp true [11,19] [16] 1 0 (by decide)),Z247,Z247⟩,⟨Z1098,(R (R (R (zp true [21,28,47] [] 0 0 (by decide)) u48 48) u93 93) u112 112),Z1098,Z1098⟩,⟨bk45.1.2.1.1.2.1,(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),bk45.1.2.1.1.2.1,bk45.1.2.1.1.2.1⟩,⟨(R u120 Z2867 120),(R (zp false [18,27,53] [] 0 0 (by decide)) u92 92),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R Z401 u104 104),(R (R (zp true [31,47] [32] 0 0 (by decide)) u48 48) u112 112),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1276,(R (R (zp true [37,47,59] [] 0 0 (by decide)) u48 48) u112 112),Z1276,Z1276⟩,⟨Z2195,(R (R (zp false [6,15,29] [] 0 0 (by decide)) u16 16) u30 30),Z2195,Z2195⟩,⟨(R u62 bk45.2.2.2.2.1.1 62),(R (zp false [24,29,54] [] 0 0 (by decide)) u30 30),(R u62 bk45.2.2.2.2.1.1 62),(R u62 bk45.2.2.2.2.1.1 62)⟩⟩,⟨⟨Z606,(R (zp true [11,19,28] [] 0 0 (by decide)) u93 93),Z606,Z606⟩,⟨Z1418,(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),Z1418,Z1418⟩,⟨bk109.2.1.1.2.2.2,(R (R (zp false [9,23,29] [] 0 0 (by decide)) u30 30) u88 88),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(zb 14 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 42 5 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨(R Z983 u87 87),(zp true [14,26,62] [] 0 0 (by decide)),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1745,(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),Z1745,Z1745⟩,⟨Z2652,(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),Z2652,Z2652⟩⟩,⟨⟨Z289,(R (zp true [13,26] [16] 1 0 (by decide)) u78 78),Z289,Z289⟩,⟨Z1131,(R (R (zp true [25,31,47] [] 0 0 (by decide)) u48 48) u112 112),Z1131,Z1131⟩,⟨Z1964,(R (zp false [5,9,15] [] 0 0 (by decide)) u16 16),Z1964,Z1964⟩,⟨(R u62 Z2959 62),(R (zp false [20,23,54] [] 0 0 (by decide)) u88 88),(R u62 Z2959 62),(R u62 Z2959 62)⟩⟩,⟨⟨Z475,(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),Z475,Z475⟩,⟨Z1316,(R (zp false [3,23] [46] 0 1 (by decide)) u88 88),Z1316,Z1316⟩,⟨bk43.2.1.1.1.2.1,(zp false [6,20,30] [] 0 0 (by decide)),bk43.2.1.1.1.2.1,bk43.2.1.1.1.2.1⟩,⟨Z3250,(R (zp false [27,51,57] [] 0 0 (by decide)) u92 92),Z3250,Z3250⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(zp true [11,25,62] [] 0 0 (by decide)),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1435,(zp false [17,30] [46] 0 1 (by decide)),Z1435,Z1435⟩,⟨(R (R (R Z2381 u78 78) u112 112) u126 126),(R (zp false [9,29,57] [] 0 0 (by decide)) u30 30),(R (R (R Z2381 u78 78) u112 112) u126 126),(R (R (R Z2381 u78 78) u112 112) u126 126)⟩,(zb 22 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 27 4 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z774,(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),Z774,Z774⟩,⟨Z1576,(R (zp false [20,27] [46] 0 0 (by decide)) u92 92),Z1576,Z1576⟩,⟨bk113.1.2.1.1.1,(R (R (zp false [15,20,23] [] 0 0 (by decide)) u16 16) u88 88),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨Z179,(zb 57 0 (by decide)),Z179,Z179⟩,⟨Z1004,(zp true [19,25,35] [] 0 0 (by decide)),Z1004,Z1004⟩,⟨bk107.1.1.2.2.2.2,(R (R (zp false [3,15,29] [] 0 0 (by decide)) u16 16) u30 30),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z335,(R (R (zp true [14,47] [16] 1 0 (by decide)) u48 48) u112 112),Z335,Z335⟩,⟨(R u23 Z1159 23),(R (R (zp true [26,38,47] [] 0 0 (by decide)) u48 48) u112 112),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2021,(R (zp false [5,20,23] [] 0 0 (by decide)) u88 88),Z2021,Z2021⟩,⟨bk43.2.2.2.1.2.1,(R (R (zp false [23,24,29] [] 0 0 (by decide)) u30 30) u88 88),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [7,26,59] [] 0 0 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R Z1356 u92 92),(zp false [5,33] [46] 0 1 (by decide)),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨bk43.2.1.2.1.2.1,(zp false [6,30,54] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(m.conC 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 33 2 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (R (R (zp true [13,28,47] [] 0 0 (by decide)) u48 48) u78 78) u93 93) u112 112),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R u23 Z1592 23),(R (R (zp false [23,29] [46] 0 1 (by decide)) u30 30) u88 88),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨bk113.1.2.2.1.1,(R (R (zp false [15,23,53] [] 0 0 (by decide)) u16 16) u88 88),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨bk1.2.2.1.2.1.1,(zb 62 0 (by decide)),bk1.2.2.1.2.1.1,bk1.2.2.1.2.1.1⟩,⟨(R (R Z1041 u88 88) u92 92),(zp true [19,37,59] [] 0 0 (by decide)),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1873,(R (zp false [3,20,39] [] 0 0 (by decide)) u104 104),Z1873,Z1873⟩,⟨(R u120 Z2772 120),(R (R (zp false [18,23,27] [] 0 0 (by decide)) u88 88) u92 92),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z366,(R (R (zp true [25,47] [16] 1 0 (by decide)) u48 48) u112 112),Z366,Z366⟩,⟨(R u23 Z1207 23),(R (R (zp true [31,38,47] [] 0 0 (by decide)) u48 48) u112 112),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z2102,(R (zp false [5,29,51] [] 0 0 (by decide)) u30 30),Z2102,Z2102⟩,⟨Z3067,(R (zp false [23,30,53] [] 0 0 (by decide)) u88 88),Z3067,Z3067⟩⟩,⟨⟨Z581,(R (R (zp true [11,13,28] [] 0 0 (by decide)) u78 78) u93 93),Z581,Z581⟩,⟨Z1403,(R (zp false [6,29] [46] 0 1 (by decide)) u30 30),Z1403,Z1403⟩,⟨bk45.1.2.2.1.1,(zp false [9,17,57] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,(zb 11 0 (by decide))⟩⟩,⟨⟨⟨Z88,(zb 39 1 (by decide)),Z88,Z88⟩,⟨Z928,(zp true [14,19,62] [] 0 0 (by decide)),Z928,Z928⟩,⟨Z1654,(R (zp false [29,33] [40] 1 0 (by decide)) u30 30),Z1654,Z1654⟩,⟨bk113.2.1.2.1.2.1,(R (R (zp false [15,29,53] [] 0 0 (by decide)) u16 16) u30 30),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z262,(zp true [11,26] [32] 0 1 (by decide)),Z262,Z262⟩,⟨Z1105,(R (R (zp true [21,37,47] [] 0 0 (by decide)) u48 48) u112 112),Z1105,Z1105⟩,⟨bk109.1.1.2.1.2,(R (zp false [3,29,51] [] 0 0 (by decide)) u30 30),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128),(R (R (zp false [18,29,39] [] 0 0 (by decide)) u30 30) u104 104),(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R (zp true [35,47] [32] 0 1 (by decide)) u48 48) u112 112),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1290,(R (R (zp true [38,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z1290,Z1290⟩,⟨Z2201,(R (zp false [6,15,57] [] 0 0 (by decide)) u16 16),Z2201,Z2201⟩,⟨bk109.2.2.2.2.2.2,(zp false [24,30,57] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨(R Z614 u92 92),(zp true [11,19,41] [] 0 0 (by decide)),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1423,(R (R (zp false [15,27] [40] 0 0 (by decide)) u16 16) u92 92),Z1423,Z1423⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zb 14 4 (by decide))⟩⟩,⟨⟨⟨Z148,(zb 44 5 (by decide)),Z148,Z148⟩,⟨(R Z988 u87 87),(R (zp true [14,28,59] [] 0 0 (by decide)) u93 93),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1768,(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),Z1768,Z1768⟩,⟨(R u120 Z2660 120),(zp false [17,20,57] [] 0 0 (by decide)),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R Z297 u78 78),(R (R (R (zp true [13,47] [16] 0 0 (by decide)) u48 48) u78 78) u112 112),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1141,(R (R (zp true [25,37,47] [] 0 0 (by decide)) u48 48) u112 112),Z1141,Z1141⟩,⟨Z1979,(R (R (zp false [5,15,23] [] 0 0 (by decide)) u16 16) u88 88),Z1979,Z1979⟩,⟨Z2970,(zp false [20,24,53] [] 0 0 (by decide)),Z2970,Z2970⟩⟩,⟨⟨Z484,(R (zp true [7,13,25] [] 0 0 (by decide)) u78 78),Z484,Z484⟩,⟨Z1323,(zp false [3,30] [46] 0 1 (by decide)),Z1323,Z1323⟩,⟨bk107.1.2.2.2.2.1,(R (R (zp false [6,23,29] [] 0 0 (by decide)) u30 30) u88 88),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨(R Z3260 u128 128),(R (zp false [29,33,53] [] 0 0 (by decide)) u30 30),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(zp true [11,26,62] [] 0 0 (by decide)),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1477,(zp false [18,20] [40] 1 0 (by decide)),Z1477,Z1477⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [9,33,51] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(zb 23 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 28 3 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z809,(R (R (R (zp true [13,19,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),Z809,Z809⟩,⟨(R u23 Z1580 23),(zp false [20,30] [46] 0 1 (by decide)),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u113 Z2521 113),(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z186,(m.conC 2 (by decide)),Z186,Z186⟩,⟨Z1008,(R (R (zp true [19,25,47] [] 0 0 (by decide)) u48 48) u112 112),Z1008,Z1008⟩,⟨Z1840,(zp false [3,17,18] [] 0 0 (by decide)),Z1840,Z1840⟩,⟨bk113.2.2.2.1.1,(R (R (zp false [17,29,39] [] 0 0 (by decide)) u30 30) u104 104),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨(R Z349 u87 87),(zp true [19,25] [32] 0 0 (by decide)),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u23 Z1164 23),(R (R (zp true [26,47,62] [] 0 0 (by decide)) u48 48) u112 112),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R Z2043 u104 104),(zp false [5,20,57] [] 0 0 (by decide)),(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨bk107.2.2.2.1.2.2,(R (R (R (zp false [23,27,29] [] 0 0 (by decide)) u30 30) u88 88) u92 92),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [7,35,37] [] 0 0 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1361,(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),Z1361,Z1361⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,(zb 3 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 35 0 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z883,(R (R (R (zp true [13,31,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),Z883,Z883⟩,⟨Z1617,(R (R (zp false [23,39] [46] 0 1 (by decide)) u88 88) u104 104),Z1617,Z1617⟩,⟨bk113.1.2.2.2.2.1,(R (R (zp false [15,24,29] [] 0 0 (by decide)) u16 16) u30 30),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 62 3 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨(R u23 Z1057 23),(R (R (zp true [19,47,59] [] 0 0 (by decide)) u48 48) u112 112),(R u23 Z1057 23),(R u23 Z1057 23)⟩,⟨(R Z1884 u104 104),(R (R (zp false [3,23,39] [] 0 0 (by decide)) u88 88) u104 104),(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨Z2787,(R (zp false [18,23,53] [] 0 0 (by decide)) u88 88),Z2787,Z2787⟩⟩,⟨⟨(R Z377 u16 16),(zp true [26,31] [16] 1 0 (by decide)),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1215,(R (R (zp true [31,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z1215,Z1215⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp false [6,9,15] [] 0 0 (by decide)) u16 16),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z3092,(R (zp false [23,51,57] [] 0 0 (by decide)) u88 88),Z3092,Z3092⟩⟩,⟨⟨Z589,(zp true [11,14,26] [] 0 0 (by decide)),Z589,Z589⟩,⟨(R Z1409 u92 92),(zp false [6,54] [46] 0 1 (by decide)),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk45.2.1.1.2.2.2,(R (zp false [9,18,29] [] 0 0 (by decide)) u30 30),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(zb 11 4 (by decide))⟩⟩,⟨⟨⟨Z113,(zb 41 2 (by decide)),Z113,Z113⟩,⟨Z933,(R (zp true [14,25,28] [] 0 0 (by decide)) u93 93),Z933,Z933⟩,⟨(R (R (R Z1676 u88 88) u92 92) u128 128),(R (zp false [30,39] [46] 0 1 (by decide)) u104 104),(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R (R Z1676 u88 88) u92 92) u128 128)⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [17,18,23] [] 0 0 (by decide)) u88 88),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z269,(R (R (zp true [11,47] [32] 0 1 (by decide)) u48 48) u112 112),Z269,Z269⟩,⟨Z1114,(R (R (zp true [21,47,59] [] 0 0 (by decide)) u48 48) u112 112),Z1114,Z1114⟩,⟨Z1943,(R (zp false [3,39,51] [] 0 0 (by decide)) u104 104),Z1943,Z1943⟩,⟨bk113.2.2.2.1.2.2,(R (zp false [18,29,57] [] 0 0 (by decide)) u30 30),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (R (zp true [41,47] [16] 1 0 (by decide)) u48 48) u112 112),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1304,(zp false [20] [40,46] 1 0 (by decide)),Z1304,Z1304⟩,⟨Z2205,(R (zp false [6,18,23] [] 0 0 (by decide)) u88 88),Z2205,Z2205⟩,⟨(R u64 (R u62 Z3160 62) 64),(R (R (zp false [27,29,51] [] 0 0 (by decide)) u30 30) u92 92),(R u64 (R u62 Z3160 62) 64),(R u64 (R u62 Z3160 62) 64)⟩⟩,⟨⟨Z618,(zp true [11,21,26] [] 0 0 (by decide)),Z618,Z618⟩,⟨Z1427,(R (R (zp false [15,29] [46] 0 1 (by decide)) u16 16) u30 30),Z1427,Z1427⟩,⟨(R u109 Z2328 109),(R (R (zp false [9,27,29] [] 0 0 (by decide)) u30 30) u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(zb 17 2 (by decide))⟩⟩,⟨⟨⟨Z161,(zb 48 4 (by decide)),Z161,Z161⟩,⟨Z992,(R (R (zp true [14,35,47] [] 0 0 (by decide)) u48 48) u112 112),Z992,Z992⟩,⟨Z1778,(zp false [3,6,30] [] 0 0 (by decide)),Z1778,Z1778⟩,⟨(R u120 Z2665 120),(R (zp false [17,23,30] [] 0 0 (by decide)) u88 88),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨(R u23 Z306 23),(R (zp true [13,59] [16] 1 0 (by decide)) u78 78),(R u23 Z306 23),(R u23 Z306 23)⟩,⟨(R Z1145 u88 88),(zp true [25,41,59] [] 0 0 (by decide)),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1989,(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),Z1989,Z1989⟩,⟨Z2986,(R (zp false [20,27,53] [] 0 0 (by decide)) u92 92),Z2986,Z2986⟩⟩,⟨⟨Z499,(R (zp true [7,13,38] [] 0 0 (by decide)) u78 78),Z499,Z499⟩,⟨(R Z1333 u30 30),(zp false [5,6] [46] 0 1 (by decide)),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨bk107.1.2.2.2.1.1,(zp false [6,24,54] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨(R u64 (R u62 Z3265 62) 64),(R (zp false [33,39,57] [] 0 0 (by decide)) u104 104),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R Z746 u16 16),(zp true [11,31,59] [] 0 0 (by decide)),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1490 u30 30),(R (zp false [18,27] [46] 0 1 (by decide)) u92 92),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(zb 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 26 0 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨Z753,(zp true [11,41,59] [] 0 0 (by decide)),Z753,Z753⟩,⟨(R (R (R Z1569 u78 78) u93 93) u126 126),(zp false [18,30] [46] 0 1 (by decide)),(R (R (R Z1569 u78 78) u93 93) u126 126),(R (R (R Z1569 u78 78) u93 93) u126 126)⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨Z166,(zb 51 4 (by decide)),Z166,Z166⟩,⟨Z997,(zp true [14,41,59] [] 0 0 (by decide)),Z997,Z997⟩,⟨Z1784,(R (zp false [3,9,29] [] 0 0 (by decide)) u30 30),Z1784,Z1784⟩,⟨Z2670,(R (zp false [17,24,29] [] 0 0 (by decide)) u30 30),Z2670,Z2670⟩⟩,⟨⟨(R u23 Z316 23),(zp true [14,25] [32] 0 1 (by decide)),(R u23 Z316 23),(R u23 Z316 23)⟩,⟨(R u23 Z1152 23),(R (zp true [26,28,62] [] 0 0 (by decide)) u93 93),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z1994,(zp false [5,17,20] [] 0 0 (by decide)),Z1994,Z1994⟩,⟨(R Z2994 u126 126),(R (zp false [20,29,53] [] 0 0 (by decide)) u30 30),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨(R Z507 u78 78),(zp true [7,19,25] [] 0 0 (by decide)),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1343,(zp false [5,18] [46] 0 1 (by decide)),Z1343,Z1343⟩,⟨bk107.2.1.1.2.1.1,(R (zp false [6,29,33] [] 0 0 (by decide)) u30 30),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,(m.conC 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 31 1 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R (R Z827 u78 78) u112 112),(R (zp true [13,25,38] [] 0 0 (by decide)) u78 78),(R (R Z827 u78 78) u112 112),(R (R Z827 u78 78) u112 112)⟩,⟨Z1585,(zp false [20,54] [40] 1 0 (by decide)),Z1585,Z1585⟩,⟨bk49.1.2.1.2.1,(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨Z191,(m.conC 1 (by decide)),Z191,Z191⟩,⟨Z1025,(R (zp true [19,28,31] [] 0 0 (by decide)) u93 93),Z1025,Z1025⟩,⟨Z1853,(R (zp false [3,18,23] [] 0 0 (by decide)) u88 88),Z1853,Z1853⟩,⟨Z2731,(zp false [17,30,53] [] 0 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨Z354,(zp true [21,25] [16] 1 0 (by decide)),Z354,Z354⟩,⟨(R u23 Z1172 23),(R (R (R (zp true [28,38,47] [] 0 0 (by decide)) u48 48) u93 93) u112 112),(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨Z2050,(R (zp false [5,23,57] [] 0 0 (by decide)) u88 88),Z2050,Z2050⟩,⟨bk107.2.2.2.2.2.1,(R (R (zp false [23,29,30] [] 0 0 (by decide)) u30 30) u88 88),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [7,38,59] [] 0 0 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1367,(zp false [6,20] [46] 0 1 (by decide)),Z1367,Z1367⟩,⟨bk107.2.1.1.2.2.2,(zp false [9,17,20] [] 0 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,(zb 5 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 37 1 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z920,(R (zp true [13,38,59] [] 0 0 (by decide)) u78 78),Z920,Z920⟩,⟨(R Z1623 u87 87),(zp false [24,30] [40] 0 0 (by decide)),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨bk113.1.2.1.2.1,(R (R (zp false [15,27,51] [] 0 0 (by decide)) u16 16) u92 92),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(R (R (zp true [7,47] [32] 0 1 (by decide)) u48 48) u112 112),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R (R Z1094 u87 87) u93 93),(R (R (zp true [21,25,47] [] 0 0 (by decide)) u48 48) u112 112),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨(R Z1889 u104 104),(R (zp false [3,24,39] [] 0 0 (by decide)) u104 104),(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨(R u120 Z2819 120),(R (R (zp false [18,27,29] [] 0 0 (by decide)) u30 30) u92 92),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z384,(zp true [31,37] [32] 0 1 (by decide)),Z384,Z384⟩,⟨Z1266,(R (R (zp true [35,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z1266,Z1266⟩,⟨Z2177,(R (R (zp false [6,15,23] [] 0 0 (by decide)) u16 16) u88 88),Z2177,Z2177⟩,⟨(R (R Z3103 u92 92) u128 128),(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨Z596,(zp true [11,14,59] [] 0 0 (by decide)),Z596,Z596⟩,⟨Z1415,(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),Z1415,Z1415⟩,⟨bk109.2.1.1.1.1,(zp false [9,20,53] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(zb 13 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 42 1 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z960,(zp true [14,26,41] [] 0 0 (by decide)),Z960,Z960⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp false [39,54] [46] 0 1 (by decide)) u104 104),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨(R Z2649 u56 56),(zp false [17,18,51] [] 0 0 (by decide)),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z283,(R (zp true [13,19] [32] 0 1 (by decide)) u78 78),Z283,Z283⟩,⟨Z1128,(zp true [25,26,62] [] 0 0 (by decide)),Z1128,Z1128⟩,⟨Z1956,(R (zp false [5,6,27] [] 0 0 (by decide)) u92 92),Z1956,Z1956⟩,⟨Z2942,(R (zp false [20,23,30] [] 0 0 (by decide)) u88 88),Z2942,Z2942⟩⟩,⟨⟨Z471,(R (R (zp true [47,59] [32] 0 1 (by decide)) u48 48) u112 112),Z471,Z471⟩,⟨Z1310,(zp false [3,18] [46] 0 1 (by decide)),Z1310,Z1310⟩,⟨bk43.1.2.2.1.2.2,(R (zp false [6,20,23] [] 0 0 (by decide)) u88 88),bk43.1.2.2.1.2.2,bk43.1.2.2.1.2.2⟩,⟨(R u64 Z3220 64),(R (zp false [27,30,57] [] 0 0 (by decide)) u92 92),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨bk45.1.1.2.1.2.2,(zp true [11,25,41] [] 0 0 (by decide)),bk45.1.1.2.1.2.2,bk45.1.1.2.1.2.2⟩,⟨Z1432,(R (zp false [17,23] [46] 0 1 (by decide)) u88 88),Z1432,Z1432⟩,⟨bk45.2.1.2.1.1,(R (R (zp false [9,29,39] [] 0 0 (by decide)) u30 30) u104 104),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,(zb 19 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 27 0 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z767,(R (zp true [13,14,25] [] 0 0 (by decide)) u78 78),Z767,Z767⟩,⟨Z1573,(zp false [20,24] [40] 1 0 (by decide)),Z1573,Z1573⟩,⟨bk113.1.1.2.1.2.2,(R (R (zp false [15,18,27] [] 0 0 (by decide)) u16 16) u92 92),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨Z175,(zb 53 4 (by decide)),Z175,Z175⟩,⟨Z1001,(R (R (zp true [19,21,47] [] 0 0 (by decide)) u48 48) u112 112),Z1001,Z1001⟩,⟨bk107.1.1.2.1.2.2,(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨Z2674,(R (R (zp false [17,27,29] [] 0 0 (by decide)) u30 30) u92 92),Z2674,Z2674⟩⟩,⟨⟨Z330,(zp true [14,35] [32] 0 1 (by decide)),Z330,Z330⟩,⟨(R u23 Z1156 23),(zp true [26,31,59] [] 0 0 (by decide)),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2008,(zp false [5,17,53] [] 0 0 (by decide)),Z2008,Z2008⟩,⟨(R Z2998 u126 126),(zp false [20,30,54] [] 0 0 (by decide)),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨Z512,(zp true [7,25,37] [] 0 0 (by decide)),Z512,Z512⟩,⟨Z1353,(R (zp false [5,29] [46] 0 1 (by decide)) u30 30),Z1353,Z1353⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [6,29,54] [] 0 0 (by decide)) u30 30),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(zb 0 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(m.conC 11 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (R (zp true [13,26,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R u23 Z1589 23),(R (R (zp false [23,27] [40] 1 0 (by decide)) u88 88) u92 92),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨bk49.1.2.2.2.2.2,(R (R (zp false [15,23,33] [] 0 0 (by decide)) u16 16) u88 88),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 61 2 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨(R Z1038 u88 88),(R (R (zp true [19,35,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1862,(zp false [3,18,51] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨(R u120 Z2763 120),(zp false [18,20,24] [] 0 0 (by decide)),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z360,(R (R (zp true [21,47] [32] 0 1 (by decide)) u48 48) u112 112),Z360,Z360⟩,⟨(R u23 Z1203 23),(R (R (R (zp true [28,47,62] [] 0 0 (by decide)) u48 48) u93 93) u112 112),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨(R Z2072 u56 56),(R (zp false [5,27,57] [] 0 0 (by decide)) u92 92),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨Z3061,(R (R (zp false [23,29,53] [] 0 0 (by decide)) u30 30) u88 88),Z3061,Z3061⟩⟩,⟨⟨Z568,(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),Z568,Z568⟩,⟨Z1385,(R (zp false [6,27] [46] 0 1 (by decide)) u92 92),Z1385,Z1385⟩,⟨bk45.2.1.1.1.1,(R (zp false [9,17,29] [] 0 0 (by decide)) u30 30),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,(zb 9 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 38 2 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z924,(R (R (R (zp true [13,47,62] [] 0 0 (by decide)) u48 48) u78 78) u112 112),Z924,Z924⟩,⟨(R u64 Z1634 64),(R (zp false [27,30] [46] 0 1 (by decide)) u92 92),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨bk49.2.1.1.2.2.1,(R (R (zp false [15,29,33] [] 0 0 (by decide)) u16 16) u30 30),bk49.2.1.1.2.2.1,bk49.2.1.1.2.2.1⟩⟩,⟨⟨Z249,(zp true [11,21] [16] 1 0 (by decide)),Z249,Z249⟩,⟨Z1099,(R (zp true [21,28,59] [] 0 0 (by decide)) u93 93),Z1099,Z1099⟩,⟨Z1913,(R (zp false [3,27,57] [] 0 0 (by decide)) u92 92),Z1913,Z1913⟩,⟨(R (R u120 (R Z2887 u104 104) 120) u128 128),(R (zp false [18,27,57] [] 0 0 (by decide)) u92 92),(R (R u120 (R Z2887 u104 104) 120) u128 128),(R (R u120 (R Z2887 u104 104) 120) u128 128)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R (zp true [31,47] [32] 0 1 (by decide)) u48 48) u112 112),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1278,(R (R (zp true [37,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z1278,Z1278⟩,⟨Z2197,(R (zp false [6,15,30] [] 0 0 (by decide)) u16 16),Z2197,Z2197⟩,⟨(R u62 bk45.2.2.2.1.1 62),(R (zp false [24,29,57] [] 0 0 (by decide)) u30 30),(R u62 bk45.2.2.2.1.1 62),(R u62 bk45.2.2.2.1.1 62)⟩⟩,⟨⟨Z609,(zp true [11,19,31] [] 0 0 (by decide)),Z609,Z609⟩,⟨Z1419,(R (R (zp false [15,23] [40] 0 0 (by decide)) u16 16) u88 88),Z1419,Z1419⟩,⟨bk109.2.1.1.1.2,(R (zp false [9,23,30] [] 0 0 (by decide)) u88 88),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,(zb 14 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 44 0 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R Z984 u87 87),(R (zp true [14,28,31] [] 0 0 (by decide)) u93 93),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1754,(R (zp false [3,5,23] [] 0 0 (by decide)) u88 88),Z1754,Z1754⟩,⟨(R Z2653 u56 56),(R (zp false [17,20,29] [] 0 0 (by decide)) u30 30),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨(R Z294 u78 78),(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1138,(zp true [25,31,59] [] 0 0 (by decide)),Z1138,Z1138⟩,⟨Z1965,(R (zp false [5,9,29] [] 0 0 (by decide)) u30 30),Z1965,Z1965⟩,⟨Z2962,(R (zp false [20,23,57] [] 0 0 (by decide)) u88 88),Z2962,Z2962⟩⟩,⟨⟨Z477,(R (R (zp true [7,11,47] [] 0 0 (by decide)) u48 48) u112 112),Z477,Z477⟩,⟨Z1317,(R (zp false [3,27] [46] 0 1 (by decide)) u92 92),Z1317,Z1317⟩,⟨bk43.1.2.1.2.2.1,(zp false [6,20,51] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨Z3252,(R (zp false [29,30,57] [] 0 0 (by decide)) u30 30),Z3252,Z3252⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),(zp true [11,26,41] [] 0 0 (by decide)),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1436,(R (zp false [17,39] [46] 0 1 (by decide)) u104 104),Z1436,Z1436⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [9,30,33] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zb 22 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 28 0 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z775,(R (zp true [13,19,25] [] 0 0 (by decide)) u78 78),Z775,Z775⟩,⟨(R u23 Z1577 23),(R (zp false [20,29] [40] 1 0 (by decide)) u30 30),(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨Z181,(zb 57 1 (by decide)),Z181,Z181⟩,⟨Z1005,(zp true [19,25,37] [] 0 0 (by decide)),Z1005,Z1005⟩,⟨bk107.1.1.2.2.2.1,(R (R (zp false [3,15,39] [] 0 0 (by decide)) u16 16) u104 104),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.2.2.1.2.1,(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z341,(R (R (zp true [14,47] [32] 0 1 (by decide)) u48 48) u112 112),Z341,Z341⟩,⟨(R u23 Z1160 23),(R (R (zp true [26,41,47] [] 0 0 (by decide)) u48 48) u112 112),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2022,(R (zp false [5,20,29] [] 0 0 (by decide)) u30 30),Z2022,Z2022⟩,⟨bk43.2.2.2.2.2.1,(R (zp false [23,24,30] [] 0 0 (by decide)) u88 88),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨bk43.1.1.1.2.2.2,(R (R (R (zp true [7,28,47] [] 0 0 (by decide)) u48 48) u93 93) u112 112),bk43.1.1.1.2.2.2,bk43.1.1.1.2.2.2⟩,⟨(R Z1357 u92 92),(R (zp false [5,39] [46] 0 1 (by decide)) u104 104),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨bk43.2.1.2.2.1.1,(zp false [6,30,57] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,(m.conC 11 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 33 3 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(R (R (zp true [13,28,59] [] 0 0 (by decide)) u78 78) u93 93),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1604,(R (zp false [23,30] [46] 0 1 (by decide)) u88 88),Z1604,Z1604⟩,⟨bk113.1.2.2.1.2.1,(R (R (zp false [15,23,54] [] 0 0 (by decide)) u16 16) u88 88),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨bk1.2.2.1.1.1,(m.conC 6 (by decide)),bk1.2.2.1.1.1,bk1.2.2.1.1.1⟩,⟨Z1042,(R (R (zp true [19,38,47] [] 0 0 (by decide)) u48 48) u112 112),Z1042,Z1042⟩,⟨Z1877,(R (R (zp false [3,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z1877,Z1877⟩,⟨(R u120 Z2773 120),(R (R (zp false [18,23,29] [] 0 0 (by decide)) u30 30) u88 88),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z369,(R (R (zp true [25,47] [32] 0 1 (by decide)) u48 48) u112 112),Z369,Z369⟩,⟨(R u23 Z1209 23),(R (R (zp true [31,41,47] [] 0 0 (by decide)) u48 48) u112 112),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [5,29,53] [] 0 0 (by decide)) u30 30),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R u64 Z3070 64),(R (zp false [23,30,54] [] 0 0 (by decide)) u88 88),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R Z586 u16 16),(R (zp true [11,13,31] [] 0 0 (by decide)) u78 78),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1404,(zp false [6,30] [46] 0 1 (by decide)),Z1404,Z1404⟩,⟨bk45.1.2.2.1.2.1,(R (zp false [9,18,23] [] 0 0 (by decide)) u88 88),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,(zb 11 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 39 4 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z930,(R (R (zp true [14,21,47] [] 0 0 (by decide)) u48 48) u112 112),Z930,Z930⟩,⟨(R (R Z1672 u88 88) u92 92),(R (zp false [29,51] [46] 0 1 (by decide)) u30 30),(R (R Z1672 u88 88) u92 92),(R (R Z1672 u88 88) u92 92)⟩,⟨bk113.2.1.2.1.1,(R (R (zp false [15,29,54] [] 0 0 (by decide)) u16 16) u30 30),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z263,(zp true [11,35] [32] 0 1 (by decide)),Z263,Z263⟩,⟨Z1107,(zp true [21,37,59] [] 0 0 (by decide)),Z1107,Z1107⟩,⟨bk109.1.1.2.2.2.2,(R (zp false [3,29,53] [] 0 0 (by decide)) u30 30),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128),(R (zp false [18,29,51] [] 0 0 (by decide)) u30 30),(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (R (zp true [37,47] [16] 1 0 (by decide)) u48 48) u112 112),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1296,(R (R (zp true [41,47,59] [] 0 0 (by decide)) u48 48) u112 112),Z1296,Z1296⟩,⟨Z2202,(R (zp false [6,17,23] [] 0 0 (by decide)) u88 88),Z2202,Z2202⟩,⟨bk109.2.2.2.2.2.1,(R (R (zp false [27,29,30] [] 0 0 (by decide)) u30 30) u92 92),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨(R Z615 u92 92),(R (R (zp true [11,19,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1424,(R (R (zp false [15,29] [40] 0 0 (by decide)) u16 16) u30 30),Z1424,Z1424⟩,⟨bk109.1.2.1.2.1,(R (zp false [9,24,29] [] 0 0 (by decide)) u30 30),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zb 14 5 (by decide))⟩⟩,⟨⟨⟨Z158,(m.conC 4 (by decide)),Z158,Z158⟩,⟨Z989,(R (zp true [14,28,62] [] 0 0 (by decide)) u93 93),Z989,Z989⟩,⟨Z1771,(zp false [3,6,20] [] 0 0 (by decide)),Z1771,Z1771⟩,⟨(R u120 Z2661 120),(R (zp false [17,23,24] [] 0 0 (by decide)) u88 88),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R Z298 u78 78),(R (R (R (zp true [13,47] [16] 1 0 (by decide)) u48 48) u78 78) u112 112),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1142 u88 88),(zp true [25,37,59] [] 0 0 (by decide)),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1986,(R (zp false [5,15,24] [] 0 0 (by decide)) u16 16),Z1986,Z1986⟩,⟨Z2975,(R (R (zp false [20,27,29] [] 0 0 (by decide)) u30 30) u92 92),Z2975,Z2975⟩⟩,⟨⟨Z488,(R (zp true [7,13,26] [] 0 0 (by decide)) u78 78),Z488,Z488⟩,⟨Z1327,(R (zp false [3,39] [40] 1 0 (by decide)) u104 104),Z1327,Z1327⟩,⟨bk107.1.2.2.2.2.2,(R (zp false [6,23,30] [] 0 0 (by decide)) u88 88),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨(R Z3261 u128 128),(R (R (zp false [29,39,51] [] 0 0 (by decide)) u30 30) u104 104),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R Z696 u30 30),(R (R (R (zp true [11,28,47] [] 0 0 (by decide)) u48 48) u93 93) u112 112),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R Z1487 u30 30),(zp false [18,20] [46] 0 1 (by decide)),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [9,33,57] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,(zb 23 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 28 4 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z811,(R (zp true [13,21,25] [] 0 0 (by decide)) u78 78),Z811,Z811⟩,⟨(R u23 Z1581 23),(zp false [20,33] [40] 1 0 (by decide)),(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨Z2522,(R (R (zp false [15,20,39] [] 0 0 (by decide)) u16 16) u104 104),Z2522,Z2522⟩⟩,⟨⟨Z187,(zb 59 2 (by decide)),Z187,Z187⟩,⟨Z1009,(zp true [19,25,59] [] 0 0 (by decide)),Z1009,Z1009⟩,⟨Z1841,(R (zp false [3,17,23] [] 0 0 (by decide)) u88 88),Z1841,Z1841⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [17,29,51] [] 0 0 (by decide)) u30 30),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨(R Z350 u87 87),(zp true [19,26] [16] 1 0 (by decide)),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u23 Z1166 23),(R (R (R (zp true [28,31,47] [] 0 0 (by decide)) u48 48) u93 93) u112 112),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R Z2044 u104 104),(R (R (zp false [5,23,27] [] 0 0 (by decide)) u88 88) u92 92),(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨bk107.2.2.2.1.2.1,(R (R (zp false [23,27,30] [] 0 0 (by decide)) u88 88) u92 92),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (R (zp true [7,35,47] [] 0 0 (by decide)) u48 48) u112 112),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1362,(zp false [6,17] [46] 0 1 (by decide)),Z1362,Z1362⟩,⟨bk43.2.2.1.1.1,(R (R (zp false [9,15,23] [] 0 0 (by decide)) u16 16) u88 88),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,(zb 3 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 35 1 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z904,(R (R (R (zp true [13,35,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),Z904,Z904⟩,⟨(R (R Z1619 u87 87) u93 93),(R (zp false [23,51] [46] 0 1 (by decide)) u88 88),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨bk113.1.2.2.2.1,(R (zp false [15,24,54] [] 0 0 (by decide)) u16 16),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 62 4 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨(R (R Z1089 u87 87) u93 93),(R (R (zp true [19,47,62] [] 0 0 (by decide)) u48 48) u112 112),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨(R Z1885 u104 104),(R (zp false [3,23,51] [] 0 0 (by decide)) u88 88),(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨(R u23 Z2807 23),(R (zp false [18,23,57] [] 0 0 (by decide)) u88 88),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R Z378 u16 16),(R (R (zp true [26,47] [16] 1 0 (by decide)) u48 48) u112 112),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1218,(R (R (zp true [35,37,47] [] 0 0 (by decide)) u48 48) u112 112),Z1218,Z1218⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp false [6,9,23] [] 0 0 (by decide)) u88 88),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨(R Z3099 u128 128),(R (zp false [23,53,57] [] 0 0 (by decide)) u88 88),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R Z590 u16 16),(zp true [11,14,35] [] 0 0 (by decide)),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1410 u92 92),(zp false [9,20] [40] 1 0 (by decide)),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2312 45),(R (zp false [9,20,23] [] 0 0 (by decide)) u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(zb 11 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 41 3 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z934,(zp true [14,25,41] [] 0 0 (by decide)),Z934,Z934⟩,⟨(R (R (R Z1677 u88 88) u92 92) u128 128),(zp false [30,53] [46] 0 1 (by decide)),(R (R (R Z1677 u88 88) u92 92) u128 128),(R (R (R Z1677 u88 88) u92 92) u128 128)⟩,⟨bk113.2.1.1.1.2.1,(zp false [17,18,24] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z270,(zp true [11,59] [32] 0 1 (by decide)),Z270,Z270⟩,⟨(R Z1119 u30 30),(R (R (zp true [21,47,62] [] 0 0 (by decide)) u48 48) u112 112),(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨Z1944,(R (zp false [3,39,53] [] 0 0 (by decide)) u104 104),Z1944,Z1944⟩,⟨bk113.2.2.2.2.1.1,(zp false [18,30,54] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨Z455,(R (R (zp true [41,47] [32] 0 1 (by decide)) u48 48) u112 112),Z455,Z455⟩,⟨(R Z1305 u93 93),(zp false [3,5] [46] 0 1 (by decide)),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨Z2206,(R (zp false [6,18,27] [] 0 0 (by decide)) u92 92),Z2206,Z2206⟩,⟨(R u64 (R u62 Z3169 62) 64),(R (R (zp false [27,29,53] [] 0 0 (by decide)) u30 30) u92 92),(R u64 (R u62 Z3169 62) 64),(R u64 (R u62 Z3169 62) 64)⟩⟩,⟨⟨bk45.1.1.1.1.1,(R (R (zp true [11,21,47] [] 0 0 (by decide)) u48 48) u112 112),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1428,(R (zp false [15,30] [46] 0 1 (by decide)) u16 16),Z1428,Z1428⟩,⟨bk45.2.1.2.2.1,(R (zp false [9,27,33] [] 0 0 (by decide)) u92 92),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(zb 17 3 (by decide))⟩⟩,⟨⟨⟨Z162,(zb 51 0 (by decide)),Z162,Z162⟩,⟨Z993,(R (R (zp true [14,37,47] [] 0 0 (by decide)) u48 48) u112 112),Z993,Z993⟩,⟨Z1779,(R (zp false [3,6,39] [] 0 0 (by decide)) u104 104),Z1779,Z1779⟩,⟨(R u120 Z2666 120),(R (zp false [17,23,51] [] 0 0 (by decide)) u88 88),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z307,(R (zp true [13,59] [32] 0 1 (by decide)) u78 78),Z307,Z307⟩,⟨(R Z1147 u88 88),(R (R (zp true [25,47,59] [] 0 0 (by decide)) u48 48) u112 112),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1990 u104 104),(R (R (zp false [5,15,39] [] 0 0 (by decide)) u16 16) u104 104),(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨Z2987,(R (zp false [20,29,30] [] 0 0 (by decide)) u30 30),Z2987,Z2987⟩⟩,⟨⟨Z500,(R (R (R (zp true [7,13,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),Z500,Z500⟩,⟨Z1338,(R (zp false [5,15] [40] 0 0 (by decide)) u16 16),Z1338,Z1338⟩,⟨bk107.1.2.2.1.2.1,(R (R (zp false [6,27,29] [] 0 0 (by decide)) u30 30) u92 92),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(R u64 (R u62 (zu 63 0 [62,61,31] (by decide)) 62) 64)⟩,⟨⟨(R Z747 u16 16),(R (R (zp true [11,35,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1491 u30 30),(R (zp false [18,29] [40] 0 0 (by decide)) u30 30),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨bk49.1.1.2.1.2.2,(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,(zb 25 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 26 1 (by decide)),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨Z756,(R (R (zp true [11,47,59] [] 0 0 (by decide)) u48 48) u112 112),Z756,Z756⟩,⟨(R (R (R Z1570 u78 78) u93 93) u126 126),(zp false [18,53] [46] 0 1 (by decide)),(R (R (R Z1570 u78 78) u93 93) u126 126),(R (R (R Z1570 u78 78) u93 93) u126 126)⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨Z167,(zb 51 5 (by decide)),Z167,Z167⟩,⟨Z998,(R (R (zp true [14,47,59] [] 0 0 (by decide)) u48 48) u112 112),Z998,Z998⟩,⟨bk43.1.1.2.1.2.2,(R (zp false [3,9,39] [] 0 0 (by decide)) u104 104),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨(R u120 Z2671 120),(zp false [17,24,30] [] 0 0 (by decide)),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨(R u23 Z319 23),(zp true [14,26] [16] 1 0 (by decide)),(R u23 Z319 23),(R u23 Z319 23)⟩,⟨(R u23 Z1153 23),(zp true [26,31,35] [] 0 0 (by decide)),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R Z1995 u104 104),(R (zp false [5,17,23] [] 0 0 (by decide)) u88 88),(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨(R Z2995 u126 126),(R (zp false [20,29,54] [] 0 0 (by decide)) u30 30),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨(R Z508 u78 78),(zp true [7,19,35] [] 0 0 (by decide)),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1350,(zp false [5,20] [40] 1 0 (by decide)),Z1350,Z1350⟩,⟨bk107.2.1.1.1.2.1,(R (R (zp false [6,29,39] [] 0 0 (by decide)) u30 30) u104 104),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,(zb 0 2 (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 31 2 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z828 u112 112),(R (R (R (zp true [13,25,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),(R Z828 u112 112),(R Z828 u112 112)⟩,⟨(R u23 Z1586 23),(zp false [20,54] [46] 0 1 (by decide)),(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨bk49.1.2.2.2.1,(R (R (zp false [15,23,24] [] 0 0 (by decide)) u16 16) u88 88),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨Z192,(zb 61 0 (by decide)),Z192,Z192⟩,⟨Z1031,(R (R (R (zp true [19,28,47] [] 0 0 (by decide)) u48 48) u93 93) u112 112),Z1031,Z1031⟩,⟨Z1856,(R (zp false [3,18,27] [] 0 0 (by decide)) u92 92),Z1856,Z1856⟩,⟨Z2734,(zp false [17,51,57] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨Z356,(R (zp true [21,28] [16] 1 0 (by decide)) u93 93),Z356,Z356⟩,⟨(R u23 Z1173 23),(R (R (R (zp true [28,41,47] [] 0 0 (by decide)) u48 48) u93 93) u112 112),(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨Z2053,(R (R (zp false [5,27,29] [] 0 0 (by decide)) u30 30) u92 92),Z2053,Z2053⟩,⟨bk107.2.2.1.2.2.1,(R (R (zp false [23,29,33] [] 0 0 (by decide)) u30 30) u88 88),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (R (zp true [7,41,47] [] 0 0 (by decide)) u48 48) u112 112),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1381,(R (zp false [6,23] [40] 0 0 (by decide)) u88 88),Z1381,Z1381⟩,⟨bk107.2.1.1.2.2.1,(R (zp false [9,17,23] [] 0 0 (by decide)) u88 88),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(zb 7 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 37 3 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z921,(R (R (R (zp true [13,41,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),Z921,Z921⟩,⟨(R (R Z1624 u87 87) u93 93),(zp false [24,30] [46] 0 1 (by decide)),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨Z2575,(R (R (zp false [15,27,54] [] 0 0 (by decide)) u16 16) u92 92),Z2575,Z2575⟩⟩,⟨⟨bk65.2.2.1.1.1,(zp true [11,14] [16] 1 0 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1095,(R (R (zp true [21,26,47] [] 0 0 (by decide)) u48 48) u112 112),Z1095,Z1095⟩,⟨Z1890,(R (R (zp false [3,27,29] [] 0 0 (by decide)) u30 30) u92 92),Z1890,Z1890⟩,⟨(R u120 Z2821 120),(R (zp false [18,27,30] [] 0 0 (by decide)) u92 92),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨Z390,(R (R (zp true [31,47] [16] 0 0 (by decide)) u48 48) u112 112),Z390,Z390⟩,⟨Z1267,(R (R (zp true [37,38,47] [] 0 0 (by decide)) u48 48) u112 112),Z1267,Z1267⟩,⟨Z2178,(R (zp false [6,15,24] [] 0 0 (by decide)) u16 16),Z2178,Z2178⟩,⟨(R (R Z3104 u92 92) u128 128),(R (zp false [24,29,30] [] 0 0 (by decide)) u30 30),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨Z602,(zp true [11,19,25] [] 0 0 (by decide)),Z602,Z602⟩,⟨Z1416,(R (zp false [15,18] [46] 0 1 (by decide)) u16 16),Z1416,Z1416⟩,⟨bk109.1.2.2.1.2,(R (zp false [9,23,24] [] 0 0 (by decide)) u88 88),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(zb 13 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 42 2 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z970,(R (R (zp true [14,26,47] [] 0 0 (by decide)) u48 48) u112 112),Z970,Z970⟩,⟨Z1731,(zp false [53,54] [46] 0 1 (by decide)),Z1731,Z1731⟩,⟨(R Z2650 u56 56),(R (zp false [17,20,23] [] 0 0 (by decide)) u88 88),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z285,(R (zp true [13,25] [16] 1 0 (by decide)) u78 78),Z285,Z285⟩,⟨Z1129,(R (R (R (zp true [25,28,47] [] 0 0 (by decide)) u48 48) u93 93) u112 112),Z1129,Z1129⟩,⟨Z1959,(R (zp false [5,6,29] [] 0 0 (by decide)) u30 30),Z1959,Z1959⟩,⟨Z2946,(R (R (zp false [20,23,39] [] 0 0 (by decide)) u88 88) u104 104),Z2946,Z2946⟩⟩,⟨⟨Z472,(R (R (zp true [47,62] [16] 1 0 (by decide)) u48 48) u112 112),Z472,Z472⟩,⟨Z1311,(zp false [3,20] [40] 1 0 (by decide)),Z1311,Z1311⟩,⟨bk43.1.2.2.1.1,(R (zp false [6,20,27] [] 0 0 (by decide)) u92 92),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,⟨Z3237,(R (zp false [27,33,57] [] 0 0 (by decide)) u92 92),Z3237,Z3237⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (R (zp true [11,25,47] [] 0 0 (by decide)) u48 48) u112 112),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1433,(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),Z1433,Z1433⟩,⟨(R u62 bk45.2.2.1.2.1 62),(R (zp false [9,29,51] [] 0 0 (by decide)) u30 30),(R u62 bk45.2.2.1.2.1 62),(R u62 bk45.2.2.1.2.1 62)⟩,(zb 21 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 27 2 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z772,(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),Z772,Z772⟩,⟨(R u23 Z1574 23),(R (zp false [20,27] [40] 0 0 (by decide)) u92 92),(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨bk113.1.1.2.2.1,(R (R (zp false [15,18,29] [] 0 0 (by decide)) u16 16) u30 30),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨Z176,(m.conC 3 (by decide)),Z176,Z176⟩,⟨Z1002,(zp true [19,21,59] [] 0 0 (by decide)),Z1002,Z1002⟩,⟨bk107.1.1.2.2.1.2,(R (R (zp false [3,15,23] [] 0 0 (by decide)) u16 16) u88 88),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨Z2678,(R (zp false [17,27,30] [] 0 0 (by decide)) u92 92),Z2678,Z2678⟩⟩,⟨⟨Z331,(zp true [14,37] [32] 0 1 (by decide)),Z331,Z331⟩,⟨(R u23 Z1157 23),(R (R (zp true [26,35,47] [] 0 0 (by decide)) u48 48) u112 112),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z2017,(R (zp false [5,18,23] [] 0 0 (by decide)) u88 88),Z2017,Z2017⟩,⟨Z2999,(zp false [20,53,57] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (R (zp true [7,25,47] [] 0 0 (by decide)) u48 48) u112 112),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R Z1354 u92 92),(zp false [5,30] [40] 1 0 (by decide)),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u107 Z2241 107),(R (zp false [6,29,57] [] 0 0 (by decide)) u30 30),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(m.conC 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 33 0 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R u23 Z1590 23),(R (R (zp false [23,27] [46] 0 1 (by decide)) u88 88) u92 92),(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨bk49.1.2.2.2.2.1,(R (R (R (zp false [15,23,39] [] 0 0 (by decide)) u16 16) u88 88) u104 104),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨bk1.2.2.1.1.2.1,(zb 61 4 (by decide)),bk1.2.2.1.1.2.1,bk1.2.2.1.1.2.1⟩,⟨(R Z1039 u92 92),(zp true [19,35,59] [] 0 0 (by decide)),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1863,(R (zp false [3,20,23] [] 0 0 (by decide)) u88 88),Z1863,Z1863⟩,⟨(R u120 Z2764 120),(R (zp false [18,20,29] [] 0 0 (by decide)) u30 30),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z363,(zp true [25,26] [16] 1 0 (by decide)),Z363,Z363⟩,⟨(R u23 Z1204 23),(R (R (zp true [31,35,47] [] 0 0 (by decide)) u48 48) u112 112),(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨(R (R Z2073 u48 48) u56 56),(R (zp false [5,29,33] [] 0 0 (by decide)) u30 30),(R (R Z2073 u48 48) u56 56),(R (R Z2073 u48 48) u56 56)⟩,⟨(R u64 Z3063 64),(R (R (zp false [23,29,54] [] 0 0 (by decide)) u30 30) u88 88),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z573,(R (zp true [11,13,21] [] 0 0 (by decide)) u78 78),Z573,Z573⟩,⟨Z1386,(R (zp false [6,29] [40] 0 0 (by decide)) u30 30),Z1386,Z1386⟩,⟨bk45.1.2.2.1.2.2,(zp false [9,17,30] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,(zb 9 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 38 3 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z926,(R (zp true [14,19,28] [] 0 0 (by decide)) u93 93),Z926,Z926⟩,⟨(R u64 Z1643 64),(R (zp false [27,51] [46] 0 1 (by decide)) u92 92),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨bk113.2.1.2.1.2.2,(R (R (R (zp false [15,29,39] [] 0 0 (by decide)) u16 16) u30 30) u104 104),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z258,(zp true [11,25] [16] 1 0 (by decide)),Z258,Z258⟩,⟨Z1101,(R (R (zp true [21,31,47] [] 0 0 (by decide)) u48 48) u112 112),Z1101,Z1101⟩,⟨bk109.1.1.2.1.1,(R (zp false [3,29,33] [] 0 0 (by decide)) u30 30),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (zp false [18,29,30] [] 0 0 (by decide)) u30 30),(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(zp true [31,59] [16] 1 0 (by decide)),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1283,(R (R (zp true [38,41,47] [] 0 0 (by decide)) u48 48) u112 112),Z1283,Z1283⟩,⟨Z2198,(R (R (zp false [6,15,39] [] 0 0 (by decide)) u16 16) u104 104),Z2198,Z2198⟩,⟨bk45.2.2.2.2.1.2,(R (zp false [24,30,39] [] 0 0 (by decide)) u104 104),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨(R Z612 u92 92),(zp true [11,19,35] [] 0 0 (by decide)),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1421,(R (R (zp false [15,23] [46] 0 0 (by decide)) u16 16) u88 88),Z1421,Z1421⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [9,23,33] [] 0 0 (by decide)) u88 88),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zb 14 2 (by decide))⟩⟩,⟨⟨⟨Z139,(zb 44 1 (by decide)),Z139,Z139⟩,⟨(R Z985 u87 87),(R (zp true [14,28,41] [] 0 0 (by decide)) u93 93),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1755,(R (zp false [3,5,29] [] 0 0 (by decide)) u30 30),Z1755,Z1755⟩,⟨(R Z2654 u56 56),(zp false [17,20,30] [] 0 0 (by decide)),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨(R Z295 u78 78),(R (R (zp true [13,28] [16] 1 0 (by decide)) u78 78) u93 93),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1139,(R (R (zp true [25,35,47] [] 0 0 (by decide)) u48 48) u112 112),Z1139,Z1139⟩,⟨Z1967,(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),Z1967,Z1967⟩,⟨(R u62 Z2963 62),(R (zp false [20,24,29] [] 0 0 (by decide)) u30 30),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z478,(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),Z478,Z478⟩,⟨Z1321,(R (zp false [3,29] [46] 0 1 (by decide)) u30 30),Z1321,Z1321⟩,⟨bk43.2.1.1.2.1.2,(zp false [6,20,54] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z3255,(R (R (zp false [29,33,39] [] 0 0 (by decide)) u30 30) u104 104),Z3255,Z3255⟩⟩,⟨⟨(R Z693 u16 16),(R (R (zp true [11,26,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1437,(zp false [17,51] [46] 0 1 (by decide)),Z1437,Z1437⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [9,30,51] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(zb 22 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 28 1 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z776,(R (zp true [13,19,31] [] 0 0 (by decide)) u78 78),Z776,Z776⟩,⟨Z1578,(R (zp false [20,29] [46] 0 1 (by decide)) u30 30),Z1578,Z1578⟩,⟨bk113.1.2.1.1.2.2,(R (R (zp false [15,20,27] [] 0 0 (by decide)) u16 16) u92 92),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨Z184,(zb 57 3 (by decide)),Z184,Z184⟩,⟨Z1006,(zp true [19,25,38] [] 0 0 (by decide)),Z1006,Z1006⟩,⟨Z1833,(R (zp false [3,15,53] [] 0 0 (by decide)) u16 16),Z1833,Z1833⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [17,29,30] [] 0 0 (by decide)) u30 30),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨(R Z347 u87 87),(zp true [14,62] [32] 0 1 (by decide)),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u23 Z1161 23),(zp true [26,41,59] [] 0 0 (by decide)),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2038,(zp false [5,20,30] [] 0 0 (by decide)),Z2038,Z2038⟩,⟨bk107.2.2.2.2.1.1,(R (zp false [23,24,53] [] 0 0 (by decide)) u88 88),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp true [7,28,59] [] 0 0 (by decide)) u93 93),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R Z1359 u92 92),(zp false [5,53] [46] 0 1 (by decide)),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨bk43.2.1.2.1.1,(R (zp false [6,39,57] [] 0 0 (by decide)) u104 104),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(zb 2 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 33 4 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(R (R (zp true [13,28,62] [] 0 0 (by decide)) u78 78) u93 93),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1605,(R (zp false [23,33] [40] 1 0 (by decide)) u88 88),Z1605,Z1605⟩,⟨bk113.1.2.1.2.2.2,(R (R (zp false [15,23,57] [] 0 0 (by decide)) u16 16) u88 88),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 62 1 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨(R u23 Z1044 23),(zp true [19,38,62] [] 0 0 (by decide)),(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1879,(R (R (zp false [3,23,29] [] 0 0 (by decide)) u30 30) u88 88),Z1879,Z1879⟩,⟨(R u120 Z2776 120),(R (zp false [18,23,30] [] 0 0 (by decide)) u88 88),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z372,(zp true [25,59] [16] 1 0 (by decide)),Z372,Z372⟩,⟨Z1212,(zp true [31,41,59] [] 0 0 (by decide)),Z1212,Z1212⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [5,29,57] [] 0 0 (by decide)) u30 30),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z3076,(R (zp false [23,30,57] [] 0 0 (by decide)) u88 88),Z3076,Z3076⟩⟩,⟨⟨(R Z587 u16 16),(R (R (R (zp true [11,13,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1407 u92 92),(R (zp false [6,39] [46] 0 1 (by decide)) u104 104),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨bk45.1.2.1.2.2.2,(zp false [9,18,24] [] 0 0 (by decide)),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,(zb 11 2 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 41 0 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z931,(zp true [14,21,59] [] 0 0 (by decide)),Z931,Z931⟩,⟨(R (R (R Z1673 u88 88) u92 92) u128 128),(R (zp false [29,54] [46] 0 1 (by decide)) u30 30),(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R (R Z1673 u88 88) u92 92) u128 128)⟩,⟨bk113.2.1.1.2.1,(R (R (zp false [15,29,57] [] 0 0 (by decide)) u16 16) u30 30),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z267,(R (R (zp true [11,47] [16] 1 0 (by decide)) u48 48) u112 112),Z267,Z267⟩,⟨Z1108,(R (R (zp true [21,38,47] [] 0 0 (by decide)) u48 48) u112 112),Z1108,Z1108⟩,⟨bk109.1.1.2.2.2.1,(R (zp false [3,30,39] [] 0 0 (by decide)) u104 104),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128),(R (zp false [18,29,53] [] 0 0 (by decide)) u30 30),(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (R (zp true [37,47] [32] 0 1 (by decide)) u48 48) u112 112),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R Z1301 u93 93),(R (R (zp true [41,47,62] [] 0 0 (by decide)) u48 48) u112 112),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨Z2203,(R (zp false [6,17,29] [] 0 0 (by decide)) u30 30),Z2203,Z2203⟩,⟨(R (R Z3153 u93 93) u126 126),(R (R (zp false [27,29,33] [] 0 0 (by decide)) u30 30) u92 92),(R (R Z3153 u93 93) u126 126),(R (R Z3153 u93 93) u126 126)⟩⟩,⟨⟨(R Z616 u92 92),(zp true [11,19,59] [] 0 0 (by decide)),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1425,(R (R (zp false [15,29] [40] 1 0 (by decide)) u16 16) u30 30),Z1425,Z1425⟩,⟨bk109.1.2.1.1.2,(zp false [9,24,30] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zb 17 0 (by decide))⟩⟩,⟨⟨⟨Z159,(m.conC 10 (by decide)),Z159,Z159⟩,⟨Z990,(R (R (zp true [14,31,47] [] 0 0 (by decide)) u48 48) u112 112),Z990,Z990⟩,⟨Z1774,(R (zp false [3,6,23] [] 0 0 (by decide)) u88 88),Z1774,Z1774⟩,⟨Z2662,(R (R (zp false [17,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z2662,Z2662⟩⟩,⟨⟨(R Z299 u78 78),(R (R (R (zp true [13,47] [32] 0 0 (by decide)) u48 48) u78 78) u112 112),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R Z1143 u88 88),(R (R (zp true [25,38,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1987,(R (R (zp false [5,15,27] [] 0 0 (by decide)) u16 16) u92 92),Z1987,Z1987⟩,⟨Z2976,(R (zp false [20,27,30] [] 0 0 (by decide)) u92 92),Z2976,Z2976⟩⟩,⟨⟨Z489,(R (R (zp true [7,13,28] [] 0 0 (by decide)) u78 78) u93 93),Z489,Z489⟩,⟨(R Z1329 u30 30),(zp false [3,51] [46] 0 1 (by decide)),(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [6,24,29] [] 0 0 (by decide)) u30 30),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨(R Z3262 u128 128),(R (R (zp false [29,39,53] [] 0 0 (by decide)) u30 30) u104 104),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),(zp true [11,31,41] [] 0 0 (by decide)),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R Z1488 u30 30),(R (zp false [18,23] [46] 0 1 (by decide)) u88 88),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp false [9,39,54] [] 0 0 (by decide)) u104 104),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(zb 24 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 28 5 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z820,(R (zp true [13,21,41] [] 0 0 (by decide)) u78 78),Z820,Z820⟩,⟨Z1582,(R (zp false [20,39] [40] 1 0 (by decide)) u104 104),Z1582,Z1582⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨Z188,(m.conC 8 (by decide)),Z188,Z188⟩,⟨Z1014,(R (zp true [19,26,28] [] 0 0 (by decide)) u93 93),Z1014,Z1014⟩,⟨Z1844,(R (zp false [3,17,27] [] 0 0 (by decide)) u92 92),Z1844,Z1844⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [17,29,53] [] 0 0 (by decide)) u30 30),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨(R Z351 u87 87),(zp true [19,37] [32] 0 1 (by decide)),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u23 Z1167 23),(R (zp true [28,31,62] [] 0 0 (by decide)) u93 93),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R Z2046 u104 104),(R (R (zp false [5,23,29] [] 0 0 (by decide)) u30 30) u88 88),(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨bk107.2.2.2.1.1,(R (R (zp false [23,27,51] [] 0 0 (by decide)) u88 88) u92 92),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (R (zp true [7,37,47] [] 0 0 (by decide)) u48 48) u112 112),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1363,(zp false [6,18] [46] 0 1 (by decide)),Z1363,Z1363⟩,⟨bk107.2.1.2.1.2.1,(R (R (zp false [9,15,27] [] 0 0 (by decide)) u16 16) u92 92),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(zb 3 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 35 2 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z905,(R (R (R (zp true [13,37,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),Z905,Z905⟩,⟨(R (R Z1620 u87 87) u93 93),(R (zp false [23,53] [46] 0 1 (by decide)) u88 88),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨bk113.1.2.2.1.2.2,(R (R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u30 30) u92 92),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 62 5 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨(R (R Z1090 u87 87) u93 93),(zp true [21,25,31] [] 0 0 (by decide)),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨(R Z1886 u104 104),(R (zp false [3,23,53] [] 0 0 (by decide)) u88 88),(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨(R u120 Z2815 120),(R (zp false [18,24,27] [] 0 0 (by decide)) u92 92),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R Z379 u16 16),(R (R (zp true [26,47] [32] 0 1 (by decide)) u48 48) u112 112),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R Z1227 u56 56),(R (R (zp true [35,38,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2155,(R (zp false [6,9,29] [] 0 0 (by decide)) u30 30),Z2155,Z2155⟩,⟨(R (R Z3100 u92 92) u128 128),(R (R (zp false [24,27,29] [] 0 0 (by decide)) u30 30) u92 92),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R Z591 u16 16),(zp true [11,14,38] [] 0 0 (by decide)),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R Z1411 u92 92),(R (zp false [9,29] [40] 1 0 (by decide)) u30 30),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk109.1.2.2.2.2.2,(zp false [9,20,24] [] 0 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,(zb 13 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 41 4 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z936,(R (R (zp true [14,25,47] [] 0 0 (by decide)) u48 48) u112 112),Z936,Z936⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [30,54] [46] 0 1 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨Z2626,(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),Z2626,Z2626⟩⟩,⟨⟨Z272,(R (zp true [13,14] [16] 1 0 (by decide)) u78 78),Z272,Z272⟩,⟨(R Z1120 u30 30),(R (zp true [25,26,28] [] 0 0 (by decide)) u93 93),(R Z1120 u30 30),(R Z1120 u30 30)⟩,⟨Z1947,(R (zp false [3,39,54] [] 0 0 (by decide)) u104 104),Z1947,Z1947⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [20,23,24] [] 0 0 (by decide)) u88 88),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z459,(R (R (zp true [47,59] [16] 0 0 (by decide)) u48 48) u112 112),Z459,Z459⟩,⟨(R Z1306 u93 93),(zp false [3,6] [40] 1 0 (by decide)),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨bk43.2.1.1.1.1,(R (zp false [6,18,29] [] 0 0 (by decide)) u30 30),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨(R u62 (R Z3183 u30 30) 62),(R (R (zp false [27,29,54] [] 0 0 (by decide)) u30 30) u92 92),(R u62 (R Z3183 u30 30) 62),(R u62 (R Z3183 u30 30) 62)⟩⟩,⟨⟨bk45.1.1.1.1.2.2,(zp true [11,25,26] [] 0 0 (by decide)),bk45.1.1.1.1.2.2,bk45.1.1.1.1.2.2⟩,⟨Z1429,(zp false [17,18] [46] 0 1 (by decide)),Z1429,Z1429⟩,⟨(R u62 bk45.2.1.2.2.2.1 62),(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),(R u62 bk45.2.1.2.2.2.1 62),(R u62 bk45.2.1.2.2.2.1 62)⟩,(zb 17 4 (by decide))⟩⟩,⟨⟨⟨Z163,(zb 51 1 (by decide)),Z163,Z163⟩,⟨Z994,(R (R (zp true [14,38,47] [] 0 0 (by decide)) u48 48) u112 112),Z994,Z994⟩,⟨Z1780,(R (zp false [3,9,15] [] 0 0 (by decide)) u16 16),Z1780,Z1780⟩,⟨(R u120 Z2667 120),(R (zp false [17,23,53] [] 0 0 (by decide)) u88 88),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R u23 Z308 23),(zp true [14,19] [16] 1 0 (by decide)),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u23 Z1149 23),(R (R (zp true [25,47,62] [] 0 0 (by decide)) u48 48) u112 112),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R Z1991 u104 104),(R (zp false [5,15,51] [] 0 0 (by decide)) u16 16),(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨Z2988,(R (zp false [20,29,33] [] 0 0 (by decide)) u30 30),Z2988,Z2988⟩⟩,⟨⟨Z501,(R (zp true [7,13,59] [] 0 0 (by decide)) u78 78),Z501,Z501⟩,⟨Z1339,(R (zp false [5,15] [46] 0 0 (by decide)) u16 16),Z1339,Z1339⟩,⟨bk107.1.2.2.1.2.2,(R (zp false [6,27,30] [] 0 0 (by decide)) u92 92),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(R u64 (zu 63 0 [62,59,31] (by decide)) 64)⟩,⟨⟨(R Z748 u16 16),(R (R (zp true [11,37,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1556,(R (zp false [18,29] [40] 1 0 (by decide)) u30 30),Z1556,Z1556⟩,⟨bk49.1.1.2.2.2.2,(R (R (zp false [15,17,23] [] 0 0 (by decide)) u16 16) u88 88),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,(zb 25 2 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part1) (a:=tab1) (depth:=6) (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) check1) part2 check2)
