import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1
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
private def s36106 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 112163272884270) (lf 107763951566916) (lf 57349)) (node (lf 61027123585067) (lf 819749696624312364) (lf 61027123585067) (lf 61027123585067)) (node (lf 62128917192777) (lf 140751649472524) (lf 62128917192777) (lf 62128917192777)) (node (lf 8523800679) (lf 1153025967607234572) (lf 8523800679) (lf 8523800679))) (node (node (lf 92368171745412) (lf 139648916504640) (lf 7674728343549600366652) (lf 92368171745412)) (node (lf 9076653869361651925158) (lf 131948912050222) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136354006204616) (lf 116011094081596) (lf 136354006204616) (lf 136354006204616)) (node (lf 141304358985975) (lf 7010501419716539875348) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 12282159251) (lf 102258474074136) (lf 12282159251) (lf 12282159251)) (node (lf 21475369020) (lf 102261024358458) (lf 21475369020) (lf 21475369020)) (node (lf 16577798375) (lf 8560054936911655288840) (lf 16577798375) (lf 16577798375)) (node (lf 3506485) (lf 801730900873592868) (lf 3506485) (lf 3506485))) (node (node (lf 101716705222823) (lf 7379472340983537303592) (lf 101716705222823) (lf 101716705222823)) (node (lf 1663051) (lf 8855365006862502707272) (lf 1663051) (lf 1663051)) (node (lf 69826438094895) (lf 1153002877862707212) (lf 69826438094895) (lf 69826438094895)) (node (lf 3252619) (lf 936845490925469738) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1335443) (lf 954863187500105782) (lf 855785096216035378) (lf 1335443)) (node (lf 3959873587) (lf 94564442964012) (lf 3959873587) (lf 3959873587)) (node (lf 1990867) (lf 116010826104868) (lf 1990867) (lf 1990867)) (node (lf 1693419988264484952) (lf 1153002877996924942) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 909820592747806859) (lf 112163273048140) (lf 7674728344649111994430) (lf 909820592747806859)) (node (lf 67624059232307) (lf 113256140750894) (lf 67624059232307) (lf 67624059232307)) (node (lf 1040479) (lf 127557509677160) (lf 1040479) (lf 1040479)) (node (lf 17249018097) (lf 140749300727828) (lf 17249018097) (lf 17249018097))) (node (node (lf 1237135) (lf 1116992771199516696) (lf 1237135) (lf 1237135)) (node (lf 125908377247941) (lf 9371864826031473524794) (lf 125908377247941) (lf 125908377247941)) (node (lf 108807456308923179341512744) (lf 1153019370268934152) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3547567) (lf 9002857874867945439268) (lf 3547567) (lf 3547567))) (node (node (lf 6789194545579406164104) (lf 6863008542915004121128) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 114912724082885) (lf 9371873843126332932172) (lf 114912724082885) (lf 114912724082885)) (node (lf 1144046262788374734) (lf 6936723446222775697420) (lf 1144046262788374734) (lf 1144046262788374734)) (node (lf 3539327) (lf 140749837778986) (lf 3539327) (lf 3539327)))) (node (node (node (lf 13221568645) (lf 918841538850160698) (lf 140749434617906) (lf 13221568645)) (node (lf 3422855189) (lf 9150512896649229615148) (lf 3422855189) (lf 3422855189)) (node (lf 974937) (lf 1044951123436044330) (lf 974937) (lf 974937)) (node (lf 9445854497302812360888) (lf 855780695753605134) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 13892706443) (lf 1144030864524427348) (lf 8781695128555888640080) (lf 13892706443)) (node (lf 1126004372998078634) (lf 900819985864589366) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1892547) (lf 7010402333927667777544) (lf 1892547) (lf 1892547)) (node (lf 3293453) (lf 9002857866071852417044) (lf 3293453) (lf 3293453))) (node (node (lf 125905692565637) (lf 131948912050200) (lf 125905692565637) (lf 125905692565637)) (node (lf 1646665) (lf 109957605818432) (lf 1646665) (lf 1646665)) (node (lf 136905372803273) (lf 9002857859474782650376) (lf 136905372803273) (lf 136905372803273)) (node (lf 3473749) (lf 1153055656032239652) (lf 3473749) (lf 3473749))) (node (node (lf 837764100167843978) (lf 7527172394363048755240) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 100949364644899552838074382) (lf 9372026966613175435342) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 141303419314385) (lf 101166882062348) (lf 141303419314385) (lf 141303419314385)) (node (lf 131952334995480) (lf 1071950177185398826) (lf 131952334995480) (lf 131952334995480)))) (node (node (node (lf 10134610055) (lf 112161125400640) (lf 140750643200068) (lf 10134610055)) (node (lf 105015777091763) (lf 1116992771199516718) (lf 105015777091763) (lf 105015777091763)) (node (lf 2023575) (lf 950362887414054962) (lf 2023575) (lf 2023575)) (node (lf 16846250171) (lf 7674701296663068655630) (lf 16846250171) (lf 16846250171))) (node (node (lf 12013723795) (lf 819747494782369816) (lf 12013723795) (lf 12013723795)) (node (lf 69823350956087) (lf 8855355989767643299894) (lf 69823350956087) (lf 69823350956087)) (node (lf 7315693605) (lf 7674584199774221926408) (lf 7315693605) (lf 7315693605)) (node (lf 3195173) (lf 8560054952304818077732) (lf 3195173) (lf 3195173))) (node (node (lf 127004935774343) (lf 113256140750872) (lf 127004935774343) (lf 127004935774343)) (node (lf 119311039013061) (lf 1080980466318344256) (lf 119311039013061) (lf 119311039013061)) (node (lf 16846250155) (lf 8781695088973470040072) (lf 16846250155) (lf 16846250155)) (node (lf 3178857) (lf 7010609516003201613862) (lf 3178857) (lf 3178857))) (node (node (lf 97318390292645) (lf 9372026945722454507560) (lf 97318390292645) (lf 97318390292645)) (node (lf 1712209) (lf 950373879711924232) (lf 1712209) (lf 1712209)) (node (lf 8121131123) (lf 855785093665898508) (lf 8121131123) (lf 8121131123)) (node (lf 900827139401121836) (lf 134152768061556) (lf 900827139401121836) (lf 900827139401121836))))) (node (node (node (node (lf 1106053) (lf 13087014958) (lf 114361021333584) (lf 1106053)) (node (lf 61026049777679) (lf 837764092986343468) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912858317001) (lf 950349691261059092) (lf 114912858317001) (lf 114912858317001)) (node (lf 16712130791) (lf 936825695555420172) (lf 16712130791) (lf 16712130791))) (node (node (lf 109962438189190) (lf 954873085252239432) (lf 1153029269363392572) (lf 109962438189190)) (node (lf 9076653868811560468630) (lf 927851479636181038) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1007691) (lf 140751649865788) (lf 1007691) (lf 1007691)) (node (lf 141304358953151) (lf 6567788569145960087572) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 48929945329673) (lf 116553870065688) (lf 48929945329673) (lf 48929945329673)) (node (lf 1663171) (lf 7527172404258653405242) (lf 1663171) (lf 1663171)) (node (lf 16040911047) (lf 846773496096194568) (lf 16040911047) (lf 16040911047)) (node (lf 3359035) (lf 855785095276511268) (lf 3359035) (lf 3359035))) (node (node (lf 128105521160359) (lf 774711501327269928) (lf 128105521160359) (lf 128105521160359)) (node (lf 13758980235) (lf 8855392028460266979400) (lf 13758980235) (lf 13758980235)) (node (lf 110621361578709332567638062) (lf 828752500785184780) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 3449251) (lf 1098975077511102506) (lf 3449251) (lf 3449251)))) (node (node (node (lf 872488965) (lf 100062001127478) (lf 1098979476094484530) (lf 872488965)) (node (lf 102816619585683) (lf 7527172396562072010796) (lf 102816619585683) (lf 102816619585683)) (node (lf 102762974726248130400632900) (lf 1098994318561935396) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303956300009) (lf 738668411462385678) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 5167751181) (lf 1144026466477916236) (lf 936853183346114622) (lf 5167751181)) (node (lf 94905178124558541550665754) (lf 136347495694382) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1585320401457348688) (lf 6051162634893771505672) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3195139) (lf 7674647256766074994708) (lf 3195139) (lf 3195139))) (node (node (lf 303139) (lf 918836583665713176) (lf 303139) (lf 303139)) (node (lf 8412634141899923931268) (lf 954865382027067450) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136905372803303) (lf 936849886690279432) (lf 136905372803303) (lf 136905372803303)) (node (lf 3293509) (lf 1153025969217847332) (lf 3293509) (lf 3293509))) (node (node (lf 8560118009301034123400) (lf 9150404808059149271080) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 114362968260804) (lf 9371900864724097204300) (lf 114362968260804) (lf 114362968260804)) (node (lf 62129856946281) (lf 792727002301153292) (lf 62129856946281) (lf 62129856946281)) (node (lf 100066497314840) (lf 846770195682263082) (lf 100066497314840) (lf 100066497314840)))) (node (node (node (lf 11074183301) (lf 102265520914490) (lf 936852088934760508) (lf 11074183301)) (node (lf 7852236837) (lf 9150539918246993887276) (lf 7852236837) (lf 7852236837)) (node (lf 581655) (lf 140751649718314) (lf 581655) (lf 581655)) (node (lf 9445854496202495295672) (lf 140749300678670) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 5435940877) (lf 136350381572192) (lf 1153055658985029712) (lf 5435940877)) (node (lf 4094124077) (lf 100062001102902) (lf 4094124077) (lf 4094124077)) (node (lf 1925283) (lf 6051198663690790535176) (lf 1925283) (lf 1925283)) (node (lf 3440913) (lf 140747421351956) (lf 3440913) (lf 3440913))) (node (node (lf 1026913085091496068) (lf 927851479636181016) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 57729796874249) (lf 927853678659469376) (lf 57729796874249) (lf 57729796874249)) (node (lf 9150666052579048063176) (lf 8560145008904202862600) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3375457) (lf 846773498109460518) (lf 3375457) (lf 3375457))) (node (node (lf 1053944578863022218) (lf 9371846801737359360040) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 131405666967751) (lf 9150666041026793046100) (lf 131405666967751) (lf 131405666967751)) (node (lf 1153054011731804368) (lf 936845488912203788) (lf 1153054011731804368) (lf 1153054011731804368)) (node (lf 139648916504600) (lf 101167016575026) (lf 139648916504600) (lf 139648916504600)))) (node (node (node (lf 13356032135) (lf 116559171977280) (lf 140751448506448) (lf 13356032135)) (node (lf 105015777091751) (lf 918836583665713198) (lf 105015777091751) (lf 105015777091751)) (node (lf 5973385289) (lf 116011228921918) (lf 5973385289) (lf 5973385289)) (node (lf 17248985277) (lf 7674728318260832927758) (lf 17248985277) (lf 17248985277))) (node (node (lf 5704425491) (lf 94561087356952) (lf 5704425491) (lf 5704425491)) (node (lf 69823216705583) (lf 8855364996966898057270) (lf 69823216705583) (lf 69823216705583)) (node (lf 16443580645) (lf 6272640657369000624136) (lf 16443580645) (lf 16443580645)) (node (lf 3326245) (lf 1153014974101405732) (lf 3326245) (lf 3326245))) (node (node (lf 1035920284480454790) (lf 1080980466318344216) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 119310502109321) (lf 136347495694400) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129722662989) (lf 6051171644292049518604) (lf 62129722662989) (lf 62129722662989)) (node (lf 3342697) (lf 846767996659007526) (lf 3342697) (lf 3342697))) (node (node (lf 103915728511141) (lf 94562295332908) (lf 103915728511141) (lf 103915728511141)) (node (lf 5436465229) (lf 950350790235832332) (lf 5436465229) (lf 5436465229)) (node (lf 16443662549) (lf 101164465881100) (lf 16443662549) (lf 16443662549)) (node (lf 107213927219244) (lf 936852088397889596) (lf 107213927219244) (lf 107213927219244))))) (node (node (node (node (lf 1597573) (lf 139648916504622) (lf 1071984266475061352) (lf 1597573)) (node (lf 132503030833321) (lf 837764095133827116) (lf 132503030833321) (lf 132503030833321)) (node (lf 114912791199944) (lf 950357387842568212) (lf 114912791199944) (lf 114912791199944)) (node (lf 17114783975) (lf 9003056020057410568204) (lf 17114783975) (lf 17114783975))) (node (node (lf 2885787659) (lf 1117002669690388552) (lf 1153035866433257532) (lf 2885787659)) (node (lf 16644513974) (lf 1117002666804314158) (lf 16644513974) (lf 16644513974)) (node (lf 2056403) (lf 950373883738456132) (lf 2056403) (lf 2056403)) (node (lf 1153061709118619886) (lf 6567806583544469602324) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 1261056275853262856) (lf 139646432821272) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 97926681115941660810297348) (lf 8855337977568157040698) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9076870068535266164902) (lf 1044931879700856840) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3277117) (lf 1071957877390688292) (lf 3277117) (lf 3277117))) (node (node (lf 128104984289445) (lf 819747494782418984) (lf 128104984289445) (lf 128104984289445)) (node (lf 8634004080183119200394) (lf 1117002666804510792) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 140203907735783) (lf 8560027917512914272268) (lf 140203907735783) (lf 140203907735783)) (node (lf 3187075) (lf 801734199408476202) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483134469) (lf 1116992774085738550) (lf 8781496953679609561138) (lf 2483134469)) (node (lf 837769598262853778) (lf 9371846803936382615596) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 119311307415701) (lf 116009617686566) (lf 119311307415701) (lf 119311307415701)) (node (lf 141303956283577) (lf 747675610717143054) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 11610988677) (lf 1117005970372755534) (lf 936856481880997956) (lf 11610988677)) (node (lf 138001394393267) (lf 837769590544482358) (lf 138001394393267) (lf 138001394393267)) (node (lf 106994141370981130044981282) (lf 7010393326728413020168) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326211) (lf 936849887495585812) (lf 3326211) (lf 3326211))) (node (node (lf 1351843) (lf 1080966172666970136) (lf 1351843) (lf 1351843)) (node (lf 5302198343) (lf 1116994970223116346) (lf 5302198343) (lf 5302198343)) (node (lf 136904835915945) (lf 1098979473275912200) (lf 136904835915945) (lf 136904835915945)) (node (lf 3457353) (lf 8781587017975575740452) (lf 3457353) (lf 3457353))) (node (node (lf 25841543503883) (lf 8855274917277769089064) (lf 25841543503883) (lf 25841543503883)) (node (lf 114362968211596) (lf 9150666036628746534988) (lf 114362968211596) (lf 114362968211596)) (node (lf 1657386792662171728) (lf 7010528436916257636364) (lf 1657386792662171728) (lf 1657386792662171728)) (node (lf 13086752792) (lf 1153025969620500522) (lf 13086752792) (lf 13086752792)))) (node (node (node (lf 1105927) (lf 1116994973108994106) (lf 1098981675520393276) (lf 1105927)) (node (lf 1387172460931465252) (lf 1144008871808598060) (lf 1387172460931465252) (lf 1387172460931465252)) (node (lf 1777863) (lf 116011631509572) (lf 1777863) (lf 1777863)) (node (lf 2089211) (lf 846777894545358862) (lf 2089211) (lf 2089211))) (node (node (lf 149538950201356) (lf 1117024659922944112) (lf 140753863868524) (lf 149538950201356)) (node (lf 12685107373) (lf 7600959378354602573878) (lf 12685107373) (lf 12685107373)) (node (lf 8929278100447367282850) (lf 9002677715489687502856) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3424531) (lf 6936723459416915230756) (lf 3424531) (lf 3424531))) (node (node (lf 30239724199943) (lf 1117002666804314136) (lf 30239724199943) (lf 30239724199943)) (node (lf 99135754527527676485877768) (lf 1117004865827602496) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 9150666052578913616040) (lf 882780301003620360) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3490145) (lf 1071953479478394918) (lf 3490145) (lf 3490145))) (node (node (lf 59926403964965) (lf 927833888658145320) (lf 59926403964965) (lf 59926403964965)) (node (lf 113813078204559) (lf 1144050653250650208) (lf 113813078204559) (lf 113813078204559)) (node (lf 9445818464106941382832) (lf 1098975075497836556) (lf 9445818464106941382832) (lf 9445818464106941382832)) (node (lf 92369916002344) (lf 140749435174962) (lf 92369916002344) (lf 92369916002344)))) (node (node (node (lf 1677795333) (lf 6442999872) (lf 130854232637548) (lf 1677795333)) (node (lf 135802102669479) (lf 1080966172666970158) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120967257) (lf 127557510299752) (lf 8120967257) (lf 8120967257)) (node (lf 16779215036) (lf 8781695092272004923406) (lf 16779215036) (lf 16779215036))) (node (node (lf 14295408787) (lf 900814488306286616) (lf 14295408787) (lf 14295408787)) (node (lf 17114325179) (lf 1116992771199860790) (lf 17114325179) (lf 17114325179)) (node (lf 16443547813) (lf 7010510420318724866056) (lf 16443547813) (lf 16443547813)) (node (lf 3326247) (lf 1044931881579905060) (lf 3326247) (lf 3326247))) (node (node (lf 22542605918217) (lf 139646433230872) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107132035209) (lf 1144050653250650176) (lf 128107132035209) (lf 128107132035209)) (node (lf 110016382146554406048989228) (lf 6936615359831718608908) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3309933) (lf 1044926380263669798) (lf 3309933) (lf 3309933))) (node (node (lf 792728653582860428) (lf 1080958476085477420) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6510223439) (lf 116010825908236) (lf 6510223439) (lf 6510223439)) (node (lf 16443547861) (lf 7674692288364302270476) (lf 16443547861) (lf 16443547861)) (node (lf 100066497314862) (lf 1098981674983522364) (lf 100066497314862) (lf 100066497314862))))) (node (node (node (node (lf 1597575) (lf 100066497396790) (lf 17181311084) (lf 1597575)) (node (lf 16107577516) (lf 900814488306450476) (lf 16107577516) (lf 16107577516)) (node (lf 696403) (lf 950350791846445092) (lf 696403) (lf 696403)) (node (lf 2039929) (lf 140746884481036) (lf 2039929) (lf 2039929))) (node (node (lf 13624254603) (lf 927853686511222860) (lf 1071960072790048828) (lf 13624254603)) (node (lf 34638710399027) (lf 112156629106734) (lf 34638710399027) (lf 34638710399027)) (node (lf 6510321741) (lf 116012436258896) (lf 6510321741) (lf 6510321741)) (node (lf 1148555360443678910) (lf 101166882127892) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1548437) (lf 918834384642424856) (lf 1548437) (lf 1548437)) (node (lf 112713432342661) (lf 7822338323837052616762) (lf 112713432342661) (lf 112713432342661)) (node (lf 62129453998121) (lf 828760197098258440) (lf 62129453998121) (lf 62129453998121)) (node (lf 3440961) (lf 7674692301558441803812) (lf 3440961) (lf 3440961))) (node (node (lf 101716705222793) (lf 918826688060964904) (lf 101716705222793) (lf 101716705222793)) (node (lf 59928820162573) (lf 9372062992111659581512) (lf 59928820162573) (lf 59928820162573)) (node (lf 140203773452495) (lf 1153011673955860492) (lf 140203773452495) (lf 140203773452495)) (node (lf 3383707) (lf 936849888971980842) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630814725) (lf 102265520652346) (lf 1153025970157371442) (lf 4630814725)) (node (lf 8929061901273685835922) (lf 9371864818334892130348) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 972894631594852500) (lf 116010826154026) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 141303956185273) (lf 7674611224670521081870) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1171471) (lf 1080980469741125716) (lf 1098986069003436100) (lf 1171471)) (node (lf 855787295844221098) (lf 837769592691966006) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1876163) (lf 8781280757807751200776) (lf 1876163) (lf 1876163)) (node (lf 3211529) (lf 1098979474081218580) (lf 3211529) (lf 3211529))) (node (node (lf 1351717) (lf 112155286831128) (lf 1351717) (lf 1351717)) (node (lf 15503843527) (lf 9372062984415078187066) (lf 15503843527) (lf 15503843527)) (node (lf 132506789388457) (lf 7674692286165279014920) (lf 132506789388457) (lf 132506789388457)) (node (lf 3440975) (lf 1153049058962374692) (lf 3440975) (lf 3440975))) (node (node (lf 90068884478223274941366282) (lf 92365419708456) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100949364644900102929465414) (lf 1080977167783559246) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507192074417) (lf 8781415867995595816972) (lf 132507192074417) (lf 132507192074417)) (node (lf 116561319460888) (lf 936842188229836842) (lf 116561319460888) (lf 116561319460888)))) (node (node (node (lf 9597689991) (lf 109955995140131) (lf 1098982775032021054) (lf 9597689991)) (node (lf 11437260579116744491030) (lf 900819985864507438) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 2023635) (lf 130856045117550) (lf 2023635) (lf 2023635)) (node (lf 17114816755) (lf 7674692289463813898254) (lf 17114816755) (lf 17114816755))) (node (node (lf 3422724115) (lf 1144050655733727352) (lf 3422724115) (lf 3422724115)) (node (lf 35738356244535) (lf 9150485880549023481910) (lf 35738356244535) (lf 35738356244535)) (node (lf 7047258181) (lf 6567779555349635563528) (lf 7047258181) (lf 7047258181)) (node (lf 3473689) (lf 828755800930730020) (lf 3473689) (lf 3473689))) (node (node (lf 88859811120682653817520134) (lf 112156629106712) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 110514274869385) (lf 1080977167783411776) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449960491) (lf 8781587002582412951560) (lf 7449960491) (lf 7449960491)) (node (lf 3195235) (lf 936849888703545382) (lf 3195235) (lf 3195235))) (node (node (lf 33538124849165) (lf 1080956277062631464) (lf 33538124849165) (lf 33538124849165)) (node (lf 936862535504150670) (lf 116010289004552) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16577880243) (lf 8560090967907697573900) (lf 16577880243) (lf 16577880243)) (node (lf 107213926809644) (lf 114361558761552) (lf 107213926809644) (lf 107213926809644)))) (node (node (node (lf 40134926082057) (lf 136347495432227) (lf 7674701321951836094524) (lf 40134926082057)) (node (lf 100617327796375) (lf 112155286831150) (lf 100617327796375) (lf 100617327796375)) (node (lf 8120901657) (lf 950363987596787772) (lf 8120901657) (lf 8120901657)) (node (lf 14093884496544902398014) (lf 792723704303091732) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 3691192343) (lf 1080958476085461016) (lf 3691192343) (lf 3691192343)) (node (lf 175926223028284) (lf 900822184887844922) (lf 175926223028284) (lf 175926223028284)) (node (lf 7449944167) (lf 828755799051681800) (lf 7449944167) (lf 7449944167)) (node (lf 3309867) (lf 828760198977306660) (lf 3309867) (lf 3309867))) (node (node (lf 97318121824421) (lf 774711497971826728) (lf 97318121824421) (lf 97318121824421)) (node (lf 8560226109437932765320) (lf 9150503904843137646664) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 69826572574799) (lf 8781289767206029213708) (lf 69826572574799) (lf 69826572574799)) (node (lf 3342703) (lf 101166882308138) (lf 3342703) (lf 3342703))) (node (node (lf 34637770743847) (lf 819749694476828716) (lf 34637770743847) (lf 34637770743847)) (node (lf 5436448841) (lf 950373879980359692) (lf 5436448841) (lf 5436448841)) (node (lf 8523817079) (lf 1153024868095590412) (lf 8523817079) (lf 8523817079)) (node (lf 10939269166) (lf 1071961176730878014) (lf 10939269166) (lf 10939269166)))))) (node (node (node (node (node (lf 90117) (lf 116559171977262) (lf 1071964475265761348) (lf 90117)) (node (lf 61026049810447) (lf 8855256905078282829868) (lf 61026049810447) (lf 61026049810447)) (node (lf 6510223433) (lf 950352989393338382) (lf 6510223433) (lf 6510223433)) (node (lf 8523800631) (lf 8560172032700990390284) (lf 8523800631) (lf 8523800631))) (node (node (lf 109960357789828) (lf 139651063988288) (lf 8560172059089269456956) (lf 109960357789828)) (node (lf 9076653869361651925142) (lf 136347495432238) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761931) (lf 1071972722408276028) (lf 761931) (lf 761931)) (node (lf 141304358985967) (lf 7674584206371291693076) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 1237127) (lf 4295344152) (lf 1237127) (lf 1237127)) (node (lf 565315) (lf 1080966172667019322) (lf 565315) (lf 565315)) (node (lf 15638257863) (lf 765686710691774472) (lf 15638257863) (lf 15638257863)) (node (lf 3359031) (lf 9002812838871671652388) (lf 3359031) (lf 3359031))) (node (node (lf 97318121824393) (lf 7527046293573482151976) (lf 97318121824393) (lf 97318121824393)) (node (lf 5302231115) (lf 9150512912042392404040) (lf 5302231115) (lf 5302231115)) (node (lf 110621361578709332567834702) (lf 6272631652368769122316) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (node (lf 3375481) (lf 1044931881982558250) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1597587) (lf 954870335600754742) (lf 936849889508851762) (lf 1597587)) (node (lf 3691405331) (lf 1080958476085624876) (lf 3691405331) (lf 3691405331)) (node (lf 1728659) (lf 950362886474530852) (lf 1728659) (lf 1728659)) (node (lf 1693419988130267224) (lf 6272631653468280750094) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1155085) (lf 1080976073842098252) (lf 8560172060188781084734) (lf 1155085)) (node (lf 34638576115755) (lf 1080980466318344238) (lf 34638576115755) (lf 34638576115755)) (node (lf 12986944728738600517712) (lf 140753059340392) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141304291852528) (lf 828760197903564820) (lf 141304291852528) (lf 141304291852528))) (node (node (lf 1564823) (lf 1144014369366392856) (lf 1564823) (lf 1564823)) (node (lf 125908377182341) (lf 927843784262795322) (lf 125908377182341) (lf 125908377182341)) (node (lf 108807751456828358694338600) (lf 846777894142705672) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3178821) (lf 1153024869706203172) (lf 3178821) (lf 3178821))) (node (node (lf 8560118009301034123428) (lf 819747495453573160) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 114912724082829) (lf 954875277631717452) (lf 114912724082829) (lf 114912724082829)) (node (lf 1144046262788341966) (lf 7010510422517748121612) (lf 1144046262788341966) (lf 1144046262788341966)) (node (lf 94568939094040) (lf 7010609518202224869418) (lf 94568939094040) (lf 94568939094040)))) (node (node (node (lf 10000375941) (lf 927848738104918074) (lf 1153055656971763762) (lf 10000375941)) (node (lf 7852154917) (lf 9371873825534146887724) (lf 7852154917) (lf 7852154917)) (node (lf 729111) (lf 116009886122026) (lf 729111) (lf 729111)) (node (lf 9445854497302812229816) (lf 936845489046421518) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 13892706439) (lf 1144030866671910996) (lf 1153049061915164752) (lf 13892706439)) (node (lf 1548349) (lf 918834384642506806) (lf 1548349) (lf 1548349)) (node (lf 1892515) (lf 7674485120582419595272) (lf 1892515) (lf 1892515)) (node (lf 3326221) (lf 1153024868632461332) (lf 3326221) (lf 3326221))) (node (node (lf 774711505958748292) (lf 136347495432216) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 57729796874309) (lf 1080973869248479296) (lf 57729796874309) (lf 57729796874309)) (node (lf 136905372803241) (lf 1153024867827154952) (lf 136905372803241) (lf 136905372803241)) (node (lf 3359063) (lf 792727004045983782) (lf 3359063) (lf 3359063))) (node (node (lf 1053944578930204834) (lf 7600959370658021179432) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 114912858300615) (lf 1080980466318442580) (lf 114912858300615) (lf 114912858300615)) (node (lf 141303419314353) (lf 846773496364630028) (lf 141303419314353) (lf 141303419314353)) (node (lf 131954482479128) (lf 1098971775352274986) (lf 131954482479128) (lf 131954482479128)))) (node (node (node (lf 11208351879) (lf 112163272884288) (lf 1044949475108126800) (lf 11208351879)) (node (lf 101717107957927) (lf 1144014369366392878) (lf 101717107957927) (lf 101717107957927)) (node (lf 1108004269683425430) (lf 116010422992946) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 17249034485) (lf 8560145012202737745934) (lf 17249034485) (lf 17249034485))) (node (node (lf 945853788350218387) (lf 92363272028184) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 69823350956079) (lf 9150503894947532996662) (lf 69823350956079) (lf 69823350956079)) (node (lf 7852564549) (lf 738665112927502344) (lf 7852564549) (lf 7852564549)) (node (lf 3227941) (lf 765702103854563364) (lf 3227941) (lf 3227941))) (node (node (lf 127005875298439) (lf 1080977167783411736) (lf 127005875298439) (lf 127005875298439)) (node (lf 128107132035269) (lf 1117009263874179136) (lf 128107132035269) (lf 128107132035269)) (node (lf 15772246187) (lf 1153049057083326472) (lf 15772246187) (lf 15772246187)) (node (lf 3211625) (lf 7231970444888118886438) (lf 3211625) (lf 3211625))) (node (node (lf 97318390292621) (lf 9372062974519473537064) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535523156041) (lf 116007604420616) (lf 44535523156041) (lf 44535523156041)) (node (lf 8121131109) (lf 882806691430170636) (lf 8121131109) (lf 8121131109)) (node (lf 954857689941966892) (lf 17181376688) (lf 954857689941966892) (lf 954857689941966892))))) (node (node (node (node (lf 1138821) (lf 131954482479150) (lf 1071971072335528016) (lf 1138821)) (node (lf 11142112669538808283150) (lf 7379535393577343860780) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 132505178595533) (lf 950350790772703252) (lf 132505178595533) (lf 132505178595533)) (node (lf 16712130743) (lf 8781587004781436207116) (lf 16712130743) (lf 16712130743))) (node (node (lf 109962438189188) (lf 109962102308936) (lf 8560226102284798001212) (lf 109962438189188)) (node (lf 136901614297257) (lf 954873077803057198) (lf 136901614297257) (lf 136901614297257)) (node (lf 1007643) (lf 140750105600060) (lf 1007643) (lf 1007643)) (node (lf 141304358887615) (lf 828753600833699860) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1261021641035644936) (lf 6442827800) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1613893) (lf 7600959380553625829434) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 855780695350951944) (lf 16040911015) (lf 16040911015)) (node (lf 3391803) (lf 936849888569327652) (lf 3391803) (lf 3391803))) (node (node (lf 128104447402121) (lf 8855211866882985787432) (lf 128104447402121) (lf 128104447402121)) (node (lf 15772278987) (lf 9150539933640156676168) (lf 15772278987) (lf 15772278987)) (node (lf 110621361578709332299202606) (lf 6936714439023520940044) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 3473785) (lf 140749300908074) (lf 3473785) (lf 3473785)))) (node (node (node (lf 2483101701) (lf 107214598307894) (lf 140749837844530) (lf 2483101701)) (node (lf 133603213631667) (lf 7822320301741961707564) (lf 133603213631667) (lf 133603213631667)) (node (lf 102762089264516544363790356) (lf 140751649669156) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 141303956299961) (lf 1153011674090078222) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 9887797121270128132100) (lf 1144026468625399884) (lf 8781587032269226901566) (lf 9887797121270128132100)) (node (lf 94905178124558541550600218) (lf 139646433230894) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1585320401457315920) (lf 792710509358055432) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3227907) (lf 9002812830075578630164) (lf 3227907) (lf 3227907))) (node (node (lf 319523) (lf 927843783054671896) (lf 319523) (lf 319523)) (node (lf 8412670170696942895236) (lf 9150539925943575281722) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 132506789404873) (lf 1044936277747367944) (lf 132506789404873) (lf 132506789404873)) (node (lf 3342661) (lf 7674728330355460833316) (lf 3342661) (lf 3342661))) (node (node (lf 8560118009301034107016) (lf 9371765736944066543656) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 936861435992506508) (lf 1080976068271931468) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 62129856946257) (lf 6567806579146423091212) (lf 62129856946257) (lf 62129856946257)) (node (lf 102265520603160) (lf 8781496949281563050026) (lf 102265520603160) (lf 102265520603160)))) (node (node (node (lf 13221666949) (lf 107214866743354) (lf 1044938479991849020) (lf 13221666949)) (node (lf 7852236821) (lf 9371900847131911159852) (lf 7852236821) (lf 7852236821)) (node (lf 974871) (lf 14161477808) (lf 974871) (lf 974871)) (node (lf 2056315) (lf 6936777490517815869454) (lf 2056315) (lf 2056315))) (node (node (lf 5435940873) (lf 136352529055840) (lf 140753058496616) (lf 5435940873)) (node (lf 4362575917) (lf 1080963973643763766) (lf 4362575917) (lf 4362575917)) (node (lf 1990851) (lf 6567707497755597504520) (lf 1990851) (lf 1990851)) (node (lf 3457297) (lf 1153055654958497812) (lf 3457297) (lf 3457297))) (node (node (lf 1026915284114751620) (lf 954873077803057176) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99135754527527676485877828) (lf 954875276826345536) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 9150666052579048063144) (lf 9002866866674037407752) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3408225) (lf 855780697364217894) (lf 3408225) (lf 3408225))) (node (node (lf 1417261) (lf 918826689403387944) (lf 1417261) (lf 1417261)) (node (lf 114912858267791) (lf 9372026969911710318676) (lf 114912858267791) (lf 114912858267791)) (node (lf 1153054011731804336) (lf 1044931879969292300) (lf 1153054011731804336) (lf 1153054011731804336)) (node (lf 139651063988248) (lf 846774598292176946) (lf 139651063988248) (lf 139651063988248)))) (node (node (node (lf 7305658333200028598407) (lf 116561319460928) (lf 127555697737832) (lf 7305658333200028598407)) (node (lf 105015777091735) (lf 927843783054671918) (lf 105015777091735) (lf 105015777091735)) (node (lf 8120901717) (lf 116011631575108) (lf 8120901717) (lf 8120901717)) (node (lf 17181917428) (lf 8781587005880947834894) (lf 17181917428) (lf 17181917428))) (node (node (lf 1677893637) (lf 819749693805658136) (lf 1677893637) (lf 1677893637)) (node (lf 69823216672815) (lf 954863183003811894) (lf 69823216672815) (lf 69823216672815)) (node (lf 15638241477) (lf 792724803009429512) (lf 15638241477) (lf 15638241477)) (node (lf 3162407) (lf 801737501701455908) (lf 3162407) (lf 3162407))) (node (node (lf 8486322021408760414342) (lf 1117009263874179096) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128106595131529) (lf 139646433230912) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129722466349) (lf 6272532573176966791180) (lf 62129722466349) (lf 62129722466349)) (node (lf 3178861) (lf 8781496947082539794470) (lf 3178861) (lf 3178861))) (node (node (lf 97318390243469) (lf 918828887084220460) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750412361) (lf 950352989259120652) (lf 53331750412361) (lf 53331750412361)) (node (lf 16712114405) (lf 1071957875780075532) (lf 16712114405) (lf 16712114405)) (node (lf 1116987276527599660) (lf 1044938479454978108) (lf 1116987276527599660) (lf 1116987276527599660))))) (node (node (node (node (lf 1138823) (lf 139651063988270) (lf 140753059053672) (lf 1138823)) (node (lf 11879678120) (lf 8855274919476792344620) (lf 11879678120) (lf 11879678120)) (node (lf 131955422773452) (lf 116010825973780) (lf 131955422773452) (lf 131955422773452)) (node (lf 17114783927) (lf 1153049057351761932) (lf 17114783927) (lf 17114783927))) (node (node (lf 2885804043) (lf 1117002671837872200) (lf 1044938474891575356) (lf 2885804043)) (node (lf 136351858475176) (lf 1144024264971190318) (lf 136351858475176) (lf 136351858475176)) (node (lf 2056395) (lf 116011630952516) (lf 2056395) (lf 2056395)) (node (lf 1153061709118619838) (lf 828755799856988180) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 1261056275853246472) (lf 837769590141796376) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 97926681115943859833552900) (lf 9150485882748046737466) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1908841) (lf 96766150934536) (lf 1908841) (lf 1908841)) (node (lf 3350935) (lf 1098979475154960420) (lf 3350935) (lf 3350935))) (node (node (lf 101716168319113) (lf 837761893560336424) (lf 101716168319113) (lf 101716168319113)) (node (lf 1679437) (lf 1144024264971386952) (lf 1679437) (lf 1679437)) (node (lf 132507192058063) (lf 738667311950757900) (lf 132507192058063) (lf 132507192058063)) (node (lf 3219847) (lf 1153019372550635562) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630618117) (lf 1116999922186387510) (lf 9002857882564526833714) (lf 4630618117)) (node (lf 1089973376620322978) (lf 7822338316140471222316) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 134704738771093) (lf 1098994318696153126) (lf 134704738771093) (lf 134704738771093)) (node (lf 136905641238713) (lf 792727002435371022) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 13758472325) (lf 1144027568137027662) (lf 8781587035567761784900) (lf 13758472325)) (node (lf 105015911276715) (lf 7379535399074901999670) (lf 105015911276715) (lf 105015911276715)) (node (lf 1892581) (lf 7674476113383164837896) (lf 1892581) (lf 1892581)) (node (lf 3350935) (lf 1044936278552674324) (lf 3350935) (lf 3350935))) (node (node (lf 1368227) (lf 1116994970222805016) (lf 1368227) (lf 1368227)) (node (lf 13893181639) (lf 1144016568389992506) (lf 13893181639) (lf 13893181639)) (node (lf 128108608430249) (lf 140749837500424) (lf 128108608430249) (lf 128108608430249)) (node (lf 3391821) (lf 9002947946860493013028) (lf 3391821) (lf 3391821))) (node (node (lf 58827026571307) (lf 9371783751342576058408) (lf 58827026571307) (lf 58827026571307)) (node (lf 1695823) (lf 9372026965513663807564) (lf 1695823) (lf 1695823)) (node (lf 1657386792662138960) (lf 7674611223571009454092) (lf 1657386792662138960) (lf 1657386792662138960)) (node (lf 109962102112280) (lf 7674728333653995716650) (lf 109962102112280) (lf 109962102112280)))) (node (node (node (lf 1006706695) (lf 1116999922454822970) (lf 140750106329148) (lf 1006706695)) (node (lf 1387172460260261908) (lf 9372062976718496792620) (lf 1387172460260261908) (lf 1387172460260261908)) (node (lf 2023641) (lf 116012436815952) (lf 2023641) (lf 2023641)) (node (lf 2056435) (lf 936849887092932622) (lf 2056435) (lf 2056435))) (node (node (lf 149538950201352) (lf 1117024662070427760) (lf 149538950201352) (lf 149538950201352)) (node (lf 1548475) (lf 7822320307239519846454) (lf 1548475) (lf 1548475)) (node (lf 1876069) (lf 1153002877594271752) (lf 1876069) (lf 1876069)) (node (lf 3375385) (lf 1153012775078117412) (lf 3375385) (lf 3375385))) (node (node (lf 88858040197222780681601030) (lf 1144024264971190296) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 99135754527527676485861384) (lf 1144026463994478656) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1925227) (lf 1153029265873731592) (lf 1925227) (lf 1925227)) (node (lf 3514795) (lf 140749300875302) (lf 3514795) (lf 3514795))) (node (node (lf 33538124898317) (lf 8855364989270316662824) (lf 33538124898317) (lf 33538124898317)) (node (lf 131405532717199) (lf 950336496316022792) (lf 131405532717199) (lf 131405532717199)) (node (lf 1153054011328954544) (lf 140749300662284) (lf 1153054011328954544) (lf 1153054011328954544)) (node (lf 107213658521640) (lf 103366442483772) (lf 107213658521640) (lf 107213658521640)))) (node (node (node (lf 2751668233) (lf 13087014976) (lf 134152767570028) (lf 2751668233)) (node (lf 105015642841255) (lf 1116994970222805038) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510288921) (lf 14161477740) (lf 6510288921) (lf 6510288921)) (node (lf 17181868220) (lf 1153049057485979662) (lf 17181868220) (lf 17181868220))) (node (node (lf 14295408773) (lf 918828887084204056) (lf 14295408773) (lf 14295408773)) (node (lf 17114325175) (lf 1144014369366736950) (lf 17114325175) (lf 17114325175)) (node (lf 15369543845) (lf 7674593206973476683784) (lf 15369543845) (lf 15369543845)) (node (lf 3162411) (lf 96768029982756) (lf 3162411) (lf 3162411))) (node (node (lf 57727112241189) (lf 1117024657037197336) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107668906121) (lf 7822338331533634011208) (lf 128107668906121) (lf 128107668906121)) (node (lf 13429720636300764741676) (lf 7010402336126691033100) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3342701) (lf 1153049059096592422) (lf 3342701) (lf 3342701))) (node (node (lf 846773498580123788) (lf 1116987273641312300) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 7583965263) (lf 950362884863918092) (lf 7583965263) (lf 7583965263)) (node (lf 1117027414004498644) (lf 8560136003903971360780) (lf 1117027414004498644) (lf 1117027414004498644)) (node (lf 107214597963822) (lf 140750106263612) (lf 107214597963822) (lf 107214597963822))))) (node (node (node (node (lf 1204363) (lf 107214598045750) (lf 140753461706862) (lf 1204363)) (node (lf 16107577512) (lf 918828887084367916) (lf 16107577512) (lf 16107577512)) (node (lf 679955) (lf 950352990869733412) (lf 679955) (lf 679955)) (node (lf 13872496543863466164312) (lf 1153052355886694412) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 11476787339) (lf 954875282128011340) (lf 140750105706556) (lf 11476787339)) (node (lf 34638710399019) (lf 1080976068271767598) (lf 34638710399019) (lf 34638710399019)) (node (lf 6241820749) (lf 1071972723750453328) (lf 6241820749) (lf 6241820749)) (node (lf 17249067257) (lf 846773496901500948) (lf 17249067257) (lf 17249067257))) (node (node (lf 1548429) (lf 954863182198259736) (lf 1548429) (lf 1548429)) (node (lf 125908377215173) (lf 918836585008037946) (lf 125908377215173) (lf 125908377215173)) (node (lf 66527500509225) (lf 6936777487219280986120) (lf 66527500509225) (lf 66527500509225)) (node (lf 3473729) (lf 8560136017098110894116) (lf 3473729) (lf 3473729))) (node (node (lf 128105521225897) (lf 92365419561000) (lf 128105521225897) (lf 128105521225897)) (node (lf 59928551661581) (lf 7822347340931912024140) (lf 59928551661581) (lf 59928551661581)) (node (lf 9372026984762366017742) (lf 6272640659568023879692) (lf 9372026984762366017742) (lf 9372026984762366017742)) (node (lf 3441023) (lf 1044936280029069354) (lf 3441023) (lf 3441023)))) (node (node (node (lf 9463472261) (lf 107214866481210) (lf 1153029268692303922) (lf 9463472261)) (node (lf 4094058533) (lf 7822347323339725979692) (lf 4094058533) (lf 4094058533)) (node (lf 1098997070630109332) (lf 950362886877184042) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 141303956054201) (lf 765690009226657806) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 3154239499) (lf 1080980471888609364) (lf 140750642577476) (lf 3154239499)) (node (lf 1126004373065261234) (lf 8855274924974350483510) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1876131) (lf 792711608869699592) (lf 1876131) (lf 1876131)) (node (lf 3293449) (lf 140749837598740) (lf 3293449) (lf 3293449))) (node (node (lf 88255274378863047984037892) (lf 113254932676632) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13893165191) (lf 918844280247222336) (lf 13893165191) (lf 13893165191)) (node (lf 136904835899593) (lf 8560136001704948105224) (lf 136904835899593) (lf 136904835899593)) (node (lf 3457359) (lf 1071946878650515492) (lf 3457359) (lf 3457359))) (node (node (lf 90068884532266470469812234) (lf 1080956277062369320) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 100948774286038799349235726) (lf 1117005965339394126) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 141303419363537) (lf 9002776796880513089548) (lf 141303419363537) (lf 141303419363537)) (node (lf 10939531288) (lf 8781587021274110623786) (lf 10939531288) (lf 10939531288)))) (node (node (node (lf 10134560903) (lf 109962102112320) (lf 936856486981271620) (lf 10134560903)) (node (lf 11437512784544503578662) (lf 918834384642424878) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1728663) (lf 134154580000884) (lf 1728663) (lf 1728663)) (node (lf 17114816747) (lf 8560136005003482988558) (lf 17114816747) (lf 17114816747))) (node (node (lf 82814444134824463330082835) (lf 1144050657881211000) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 35738356244527) (lf 9371846809433940754486) (lf 35738356244527) (lf 35738356244527)) (node (lf 7047258149) (lf 828752500516749320) (lf 7047258149) (lf 7047258149)) (node (lf 3490073) (lf 6936741473815424745508) (lf 3490073) (lf 3490073))) (node (node (lf 88859811120685952352403462) (lf 1080976068271767576) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128107132035271) (lf 1117005965339246656) (lf 128107132035271) (lf 128107132035271)) (node (lf 16846282987) (lf 9002947931467330224136) (lf 16846282987) (lf 16846282987)) (node (lf 3228003) (lf 1044936279760633894) (lf 3228003) (lf 3228003))) (node (node (lf 59927477723173) (lf 1116985074618466344) (lf 59927477723173) (lf 59927477723173)) (node (lf 1071971074416656526) (lf 116010825875464) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16846315699) (lf 801717706734059532) (lf 16846315699) (lf 16846315699)) (node (lf 837764099630121004) (lf 127555698294888) (lf 837764099630121004) (lf 837764099630121004)))) (node (node (node (lf 79791760605869319544422404) (lf 136350381572160) (lf 855787290541670460) (lf 79791760605869319544422404)) (node (lf 135801968418983) (lf 113254932676654) (lf 135801968418983) (lf 135801968418983)) (node (lf 14564368585) (lf 950367286131720252) (lf 14564368585) (lf 14564368585)) (node (lf 14093884496544365527102) (lf 6567779561946705330196) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 3691175955) (lf 1116987273641295896) (lf 3691175955) (lf 3691175955)) (node (lf 175926223028284) (lf 918836583665762362) (lf 175926223028284) (lf 175926223028284)) (node (lf 7047274535) (lf 6936741458422261956616) (lf 7047274535) (lf 7047274535)) (node (lf 3326251) (lf 6936777502612443775012) (lf 3326251) (lf 3326251))) (node (node (lf 101716168335525) (lf 6715389554328785485864) (lf 101716168335525) (lf 101716168335525)) (node (lf 8560262138234951729288) (lf 9371864833728054919240) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 69826572574767) (lf 1152999579327774732) (lf 69826572574767) (lf 69826572574767)) (node (lf 3375473) (lf 846773498377895978) (lf 3375473) (lf 3375473))) (node (node (lf 25841409253391) (lf 7527091331768779194412) (lf 25841409253391) (lf 25841409253391)) (node (lf 62128917192781) (lf 1044951121422778380) (lf 62128917192781) (lf 62128917192781)) (node (lf 8121147495) (lf 7674701295563557027852) (lf 8121147495) (lf 8121147495)) (node (lf 13086752814) (lf 140750240481342) (lf 13086752814) (lf 13086752814)))))) (node (node (node (node (node (lf 90119) (lf 116561319460910) (lf 140750643134532) (lf 90119)) (node (lf 34637770711055) (lf 9150404810258172526636) (lf 34637770711055) (lf 34637770711055)) (node (lf 7583965257) (lf 116010289053710) (lf 7583965257) (lf 7583965257)) (node (lf 16712130803) (lf 1153029266142167052) (lf 16712130803) (lf 16712130803))) (node (node (lf 900812293645844612) (lf 918844288233209928) (lf 882808888305942588) (lf 900812293645844612)) (node (lf 9076626847213796245654) (lf 139646432968750) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1007709) (lf 1098994320172548156) (lf 1007709) (lf 1007709)) (node (lf 141304358985919) (lf 9002749779680795328532) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 1499287) (lf 109955994992664) (lf 1499287) (lf 1499287)) (node (lf 1614019) (lf 1116994970222854202) (lf 1614019) (lf 1614019)) (node (lf 15638257831) (lf 1153014972222357512) (lf 15638257831) (lf 15638257831)) (node (lf 3424567) (lf 1153019372147982372) (lf 3424567) (lf 3424567))) (node (node (lf 128104984289447) (lf 7600833269868454576168) (lf 128104984289447) (lf 128104984289447)) (node (lf 13893214411) (lf 9371873840927309676616) (lf 13893214411) (lf 13893214411)) (node (lf 110621361578709332567834670) (lf 792723703766220812) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (node (lf 3408249) (lf 96768432635946) (lf 3408249) (lf 3408249)))) (node (node (node (lf 7158066364012550996100) (lf 100062001020963) (lf 101167016017970) (lf 7158066364012550996100)) (node (lf 7717969971) (lf 1116987273641459756) (lf 7717969971) (lf 7717969971)) (node (lf 1744981) (lf 950373881590972452) (lf 1744981) (lf 1744981)) (node (lf 141303956300021) (lf 6936714440123032567822) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 5167489035) (lf 1117004868713644108) (lf 1153029269497610302) (lf 5167489035)) (node (lf 94902964506261946789871642) (lf 1144030862041055278) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 12986944728738600517712) (lf 134154579509356) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3162371) (lf 6936777493816350752788) (lf 3162371) (lf 3162371))) (node (node (lf 1564815) (lf 102258876825624) (lf 1564815) (lf 1564815)) (node (lf 8412670172896167502018) (lf 8855364999165921312826) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 108807751488355205487591464) (lf 855785093397463048) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3195205) (lf 855774096402137124) (lf 3195205) (lf 3195205))) (node (node (lf 8560081976655523119240) (lf 7822239234749645635624) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 112713566560397) (lf 8855392030659290234956) (lf 112713566560397) (lf 112713566560397)) (node (lf 1144045712696983758) (lf 8560036924712169029644) (lf 1144045712696983758) (lf 1144045712696983758)) (node (lf 107213926793240) (lf 7674692304856976687146) (lf 107213926793240) (lf 107213926793240)))) (node (node (node (lf 11074117765) (lf 954865386523361338) (lf 855787295641944124) (lf 11074117765)) (node (lf 7852154901) (lf 954857685445673004) (lf 7852154901) (lf 7852154901)) (node (lf 778263) (lf 1071972721200316458) (lf 778263) (lf 778263)) (node (lf 9187586568371679461560) (lf 96766553587726) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 113259295359110) (lf 131952334995552) (lf 140751447883856) (lf 113259295359110)) (node (lf 4362575931) (lf 927841584031465526) (lf 4362575931) (lf 4362575931)) (node (lf 1990891) (lf 639585921125171208) (lf 1990891) (lf 1990891)) (node (lf 3375377) (lf 9002947938064399990804) (lf 3375377) (lf 3375377))) (node (node (lf 1026915284316102818) (lf 139646432968728) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 44535120437257) (lf 1117002666804314176) (lf 44535120437257) (lf 44535120437257)) (node (lf 132506789159081) (lf 7231979435594699227144) (lf 132506789159081) (lf 132506789159081)) (node (lf 3359067) (lf 828755801064947750) (lf 3359067) (lf 3359067))) (node (node (lf 1053936882281627786) (lf 7822320299542938452008) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 131405666967755) (lf 1117009263874277460) (lf 131405666967755) (lf 131405666967755)) (node (lf 132506789224625) (lf 855780695619387404) (lf 132506789224625) (lf 132506789224625)) (node (lf 136350381572120) (lf 140748897746986) (lf 136350381572120) (lf 136350381572120)))) (node (node (node (lf 13355835527) (lf 113260637044800) (lf 1071971072872398928) (lf 13355835527)) (node (lf 101717107957911) (lf 102258876825646) (lf 101717107957911) (lf 101717107957911)) (node (lf 1777753) (lf 140751649783858) (lf 1777753) (lf 1777753)) (node (lf 17249034429) (lf 855762001774231566) (lf 17249034429) (lf 17249034429))) (node (node (lf 1220629) (lf 92365419511832) (lf 1220629) (lf 1220629)) (node (lf 34638576148527) (lf 9371864823832450269238) (lf 34638576148527) (lf 34638576148527)) (node (lf 7852564517) (lf 9002749773083725561864) (lf 7852564517) (lf 7852564517)) (node (lf 3260709) (lf 8781415881189735350308) (lf 3260709) (lf 3260709))) (node (node (lf 819747502366670982) (lf 1144027563506122776) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 114912455598217) (lf 1144030862041055296) (lf 114912455598217) (lf 114912455598217)) (node (lf 1126030764498567338) (lf 1071931485487726600) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3228009) (lf 7674692302657953431590) (lf 3228009) (lf 3228009))) (node (node (lf 103915460059301) (lf 819749693805674540) (lf 103915460059301) (lf 103915460059301)) (node (lf 53331750412365) (lf 140751649439752) (lf 53331750412365) (lf 53331750412365)) (node (lf 8121131093) (lf 936849886958714892) (lf 8121131093) (lf 8121131093)) (node (lf 954870334929666092) (lf 855787295105073212) (lf 954870334929666092) (lf 954870334929666092))))) (node (node (node (node (lf 1204357) (lf 136350381572142) (lf 140751448440912) (lf 1204357)) (node (lf 11142328850567594852366) (lf 7527109346167288709164) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 132505178595529) (lf 950352989795991572) (lf 132505178595529) (lf 132505178595529)) (node (lf 17114783987) (lf 1153035863212032012) (lf 17114783987) (lf 17114783987))) (node (node (lf 1138699) (lf 109964249792584) (lf 936852083834486844) (lf 1138699)) (node (lf 12416630952) (lf 109957605818414) (lf 12416630952) (lf 12416630952)) (node (lf 104576584825608356753915930) (lf 950373883335802942) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 140204578824383) (lf 1153012774004375572) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 10330573011789929414664) (lf 131948911902744) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 46734412161093) (lf 7822320309438543102010) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577781927) (lf 882802293115224072) (lf 16577781927) (lf 16577781927)) (node (lf 3178813) (lf 1044936279626416164) (lf 3178813) (lf 3178813))) (node (node (lf 101716705222821) (lf 9150359772062875484200) (lf 101716705222821) (lf 101716705222821)) (node (lf 13893197963) (lf 9371900862525073948744) (lf 13893197963) (lf 13893197963)) (node (lf 140203907735787) (lf 7010501415318493364236) (lf 140203907735787) (lf 140203907735787)) (node (lf 3506553) (lf 828760199379959850) (lf 3506553) (lf 3506553)))) (node (node (node (lf 4630585349) (lf 1080963977066709046) (lf 7010609522600271380530) (lf 4630585349)) (node (lf 133602945163411) (lf 900814489917128748) (lf 133602945163411) (lf 133602945163411)) (node (lf 102762974726248130400632852) (lf 950352991003951142) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303956283625) (lf 6936723447322287325198) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 11610988683) (lf 954876383787122766) (lf 1153035866567475262) (lf 11610988683)) (node (lf 105016045559987) (lf 1117024657037197358) (lf 105016045559987) (lf 105016045559987)) (node (lf 843877) (lf 828739306377019400) (lf 843877) (lf 843877)) (node (lf 3252619) (lf 1153019371074240532) (lf 3252619) (lf 3252619))) (node (node (lf 352291) (lf 954865381221548056) (lf 352291) (lf 352291)) (node (lf 8412670172895966150788) (lf 9371900854828492554298) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 132506789404841) (lf 101164197445640) (lf 132506789404841) (lf 132506789404841)) (node (lf 3408201) (lf 8560226089090658467876) (lf 3408201) (lf 3408201))) (node (node (lf 1400875) (lf 837761893963087912) (lf 1400875) (lf 1400875)) (node (lf 114362968260748) (lf 1117004865827766348) (lf 114362968260748) (lf 114362968260748)) (node (lf 62129856913489) (lf 828755799320117260) (lf 62129856913489) (lf 62129856913489)) (node (lf 107214866432024) (lf 1153024870108856362) (lf 107214866432024) (lf 107214866432024)))) (node (node (node (lf 13221798021) (lf 1080966176089964602) (lf 103366441926716) (lf 13221798021)) (node (lf 7852040213) (lf 1080958476085887020) (lf 7852040213) (lf 7852040213)) (node (lf 103367511432038938879508502) (lf 116011094638652) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8523833451) (lf 7674647253467540111374) (lf 8523833451) (lf 8523833451))) (node (node (lf 5435924489) (lf 139648916504672) (lf 1153052362060709992) (lf 5435924489)) (node (lf 1423172670715281452) (lf 1116992771199598646) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 1990819) (lf 828743704423596040) (lf 1990819) (lf 1990819)) (node (lf 3490065) (lf 792724804888477732) (lf 3490065) (lf 3490065))) (node (node (lf 1368103) (lf 109957605818392) (lf 1368103) (lf 1368103)) (node (lf 99135164195684672269221896) (lf 112156629106752) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 8855486620552901755048) (lf 1153025967338799112) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3440993) (lf 1044931881714122790) (lf 3440993) (lf 3440993))) (node (node (lf 33538124898341) (lf 8855355982071061905448) (lf 33538124898341) (lf 33538124898341)) (node (lf 131405666967695) (lf 1117024657037197408) (lf 131405666967695) (lf 131405666967695)) (node (lf 1085498367650955440) (lf 96766419369996) (lf 1085498367650955440) (lf 1085498367650955440)) (node (lf 774711505823563816) (lf 97868346916914) (lf 774711505823563816) (lf 774711505823563816)))) (node (node (node (lf 1122313) (lf 6442975267) (lf 1071984267011932264) (lf 1122313)) (node (lf 135802505339063) (lf 954865381221548078) (lf 135802505339063) (lf 135802505339063)) (node (lf 5973385241) (lf 114361557999696) (lf 5973385241) (lf 5973385241)) (node (lf 140754267570364) (lf 1153035863346249742) (lf 140754267570364) (lf 140754267570364))) (node (node (lf 46730922074117) (lf 837764092583575576) (lf 46730922074117) (lf 46730922074117)) (node (lf 12819325111) (lf 8855392018564662329398) (lf 12819325111) (lf 12819325111)) (node (lf 15638241445) (lf 828753600028393480) (lf 15638241445) (lf 15638241445)) (node (lf 3211559) (lf 101166882258980) (lf 3211559) (lf 3211559))) (node (node (lf 1035927981061849222) (lf 131948912312344) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128107668971721) (lf 1117024657037197376) (lf 128107668971721) (lf 128107668971721)) (node (lf 13429734148749317144652) (lf 792711609138135052) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3195245) (lf 1153024869840420902) (lf 3195245) (lf 3195245))) (node (node (lf 103915460010125) (lf 954857684640055340) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436465225) (lf 116010289037324) (lf 5436465225) (lf 5436465225)) (node (lf 16712114389) (lf 140749837533196) (lf 16712114389) (lf 16712114389)) (node (lf 1116999921515298860) (lf 103365905055804) (lf 1116999921515298860) (lf 1116999921515298860))))) (node (node (node (node (lf 1204359) (lf 837769597188259894) (lf 130853695766636) (lf 1204359)) (node (lf 131953275011240) (lf 9150422824656682041388) (lf 131953275011240) (lf 131953275011240)) (node (lf 131955422773448) (lf 950362885400789012) (lf 131955422773448) (lf 131955422773448)) (node (lf 16577781943) (lf 1071933684510982156) (lf 16577781943) (lf 16577781943))) (node (node (lf 9597722763) (lf 1144024267454660680) (lf 8781695117560772362300) (lf 9597722763)) (node (lf 16644513960) (lf 927853678659469358) (lf 16644513960) (lf 16644513960)) (node (lf 16778936522) (lf 140751649931332) (lf 16778936522) (lf 16778936522)) (node (lf 1153061709118554302) (lf 1153014973027663892) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 3959644179) (lf 100059853537304) (lf 3959644179) (lf 3959644179)) (node (lf 117111747322053) (lf 9371846811632964010042) (lf 117111747322053) (lf 117111747322053)) (node (lf 66528037642313) (lf 1071953477465128968) (lf 66528037642313) (lf 66528037642313)) (node (lf 3375425) (lf 140749837729828) (lf 3375425) (lf 3375425))) (node (node (lf 128105521160357) (lf 92363272077352) (lf 128105521160357) (lf 128105521160357)) (node (lf 59928820162629) (lf 9150666034429723279432) (lf 59928820162629) (lf 59928820162629)) (node (lf 140203907735759) (lf 8781388846397831544844) (lf 140203907735759) (lf 140203907735759)) (node (lf 3416479) (lf 846777896424407082) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2483200005) (lf 1144014371850010678) (lf 1153024870645727282) (lf 2483200005)) (node (lf 1089971177395601554) (lf 8855355984270085161004) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 134704470204565) (lf 116010289283114) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905641107641) (lf 828755799454334990) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 13758734477) (lf 116559172075604) (lf 1153035866970128452) (lf 13758734477)) (node (lf 138001528610987) (lf 7527109351664846848054) (lf 138001528610987) (lf 138001528610987)) (node (lf 1925349) (lf 8559919828922833928200) (lf 1925349) (lf 1925349)) (node (lf 3547567) (lf 101165002752020) (lf 3547567) (lf 3547567))) (node (node (lf 1400995) (lf 1144016568389681176) (lf 1400995) (lf 1400995)) (node (lf 15503794375) (lf 9150666026733141884986) (lf 15503794375) (lf 15503794375)) (node (lf 136905372803301) (lf 7010609499510527197192) (lf 136905372803301) (lf 136905372803301)) (node (lf 3457357) (lf 1153035864822644772) (lf 3457357) (lf 3457357))) (node (node (lf 90067113590792198824411146) (lf 900812289283194920) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 61028331806735) (lf 9372062994310682837068) (lf 61028331806735) (lf 61028331806735)) (node (lf 1657386792527921232) (lf 8560054939110678544396) (lf 1657386792527921232) (lf 1657386792527921232)) (node (lf 112161125400600) (lf 8560172049193664806954) (lf 112161125400600) (lf 112161125400600)))) (node (node (node (lf 2617319431) (lf 1144016570873266234) (lf 936853188446388286) (lf 2617319431)) (node (lf 1499191) (lf 837769590141796398) (lf 1499191) (lf 1499191)) (node (lf 1777815) (lf 127557510234216) (lf 1777815) (lf 1777815)) (node (lf 2056427) (lf 101164600098830) (lf 2056427) (lf 2056427))) (node (node (lf 149538950184968) (lf 1144046257687216240) (lf 149538950184968) (lf 149538950184968)) (node (lf 1548461) (lf 900819987475267638) (lf 1548461) (lf 1548461)) (node (lf 7315726437) (lf 6272631650169745866760) (lf 7315726437) (lf 7315726437)) (node (lf 3408153) (lf 792727003911766052) (lf 3408153) (lf 3408153))) (node (node (lf 88859811120685952419553314) (lf 927853678659469336) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 114912455614661) (lf 954876376337989696) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449976939) (lf 8560226073697495678984) (lf 7449976939) (lf 7449976939)) (node (lf 3539297) (lf 6936777503711955402790) (lf 3539297) (lf 3539297))) (node (node (lf 59927477723179) (lf 954855486422417448) (lf 59927477723179) (lf 59927477723179)) (node (lf 131405532684431) (lf 950349690455752712) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577896691) (lf 828760197366693900) (lf 16577896691) (lf 16577896691)) (node (lf 918841537642201128) (lf 104465954111550) (lf 918841537642201128) (lf 918841537642201128)))) (node (node (node (lf 4899151881) (lf 131952334995520) (lf 17181376620) (lf 4899151881)) (node (lf 105015642841239) (lf 1144016568389681198) (lf 105015642841239) (lf 105015642841239)) (node (lf 8120901705) (lf 134154580066420) (lf 8120901705) (lf 8120901705)) (node (lf 2089087) (lf 1071934784022609934) (lf 2089087) (lf 2089087))) (node (node (lf 116558232961156) (lf 954857684640038936) (lf 116558232961156) (lf 116558232961156)) (node (lf 139650796044470) (lf 9150666024534118629430) (lf 139650796044470) (lf 139650796044470)) (node (lf 1099005867796758692) (lf 1153012773199069192) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3195179) (lf 1071953479344177188) (lf 3195179) (lf 3195179))) (node (node (lf 57727112241161) (lf 1144046255204073496) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560262142083443769540) (lf 918844281589432392) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 13429734148748914294828) (lf 8559928838321111941132) (lf 13429734148748914294828) (lf 13429734148748914294828)) (node (lf 3162479) (lf 1153052357631524902) (lf 3162479) (lf 3162479))) (node (node (lf 846771849111306380) (lf 1144008871808188460) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 53331750395977) (lf 950363984375562252) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023543) (lf 846753703007846412) (lf 2023543) (lf 2023543)) (node (lf 102265520603182) (lf 936853187909517374) (lf 102265520603182) (lf 102265520603182))))) (node (node (node (node (lf 1335435) (lf 900819991971561526) (lf 140753864360052) (lf 1335435)) (node (lf 131953275011240) (lf 927836086473326636) (lf 131953275011240) (lf 131953275011240)) (node (lf 1745107) (lf 116010289233956) (lf 1745107) (lf 1745107)) (node (lf 1693419988264583256) (lf 1153055654421626892) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 13624270987) (lf 954875284275494988) (lf 1153052359107919932) (lf 13624270987)) (node (lf 33539064487979) (lf 1117004865827602478) (lf 33539064487979) (lf 33539064487979)) (node (lf 794719) (lf 140751447679056) (lf 794719) (lf 794719)) (node (lf 17249067249) (lf 96766956240916) (lf 17249067249) (lf 17249067249))) (node (node (lf 12684796045) (lf 100062001020952) (lf 12684796045) (lf 12684796045)) (node (lf 117111478853765) (lf 8855355991966666555450) (lf 117111478853765) (lf 117111478853765)) (node (lf 108807751488355205487820872) (lf 7674647250169005228040) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3506497) (lf 846766897147379748) (lf 3506497) (lf 3506497))) (node (node (lf 128104984289417) (lf 1080956277062221864) (lf 128104984289417) (lf 128104984289417)) (node (lf 100344237589254090412032012) (lf 927853679867445324) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1144046262788374758) (lf 792724803277864972) (lf 1144046262788374758) (lf 1144046262788374758)) (node (lf 3473791) (lf 101166479147050) (lf 3473791) (lf 3473791)))) (node (node (node (lf 10000343173) (lf 900822190994817082) (lf 9002947954557074407474) (lf 10000343173)) (node (lf 4094058517) (lf 927836087681400876) (lf 4094058517) (lf 4094058517)) (node (lf 1098995421161226388) (lf 950367284923760682) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 136904835801273) (lf 101166882078734) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 3154239495) (lf 1117009266760155220) (lf 1153052359644790852) (lf 3154239495)) (node (lf 1126004373065261226) (lf 9150422830154240180278) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 1925351) (lf 828740405888663560) (lf 1925351) (lf 1925351)) (node (lf 3178765) (lf 7010609506107596963860) (lf 3178765) (lf 3178765))) (node (node (lf 95119098552453) (lf 116553870213144) (lf 95119098552453) (lf 95119098552453)) (node (lf 15503777927) (lf 927851479636181056) (lf 15503777927) (lf 15503777927)) (node (lf 136904835899561) (lf 846751503984590856) (lf 136904835899561) (lf 136904835899561)) (node (lf 3375445) (lf 1098968476817391652) (lf 3375445) (lf 3375445))) (node (node (lf 102815948431499) (lf 1116985074618204200) (lf 102815948431499) (lf 102815948431499)) (node (lf 100949364644900102929465358) (lf 1144027563506270286) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 141303419363505) (lf 1153014972490792972) (lf 141303419363505) (lf 141303419363505)) (node (lf 6442999832) (lf 1153035865225297962) (lf 6442999832) (lf 6442999832)))) (node (node (node (lf 11208302727) (lf 109955995164736) (lf 1044942878038360132) (lf 11208302727)) (node (lf 11437512784544503578646) (lf 100062001020974) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 2023623) (lf 17181597872) (lf 2023623) (lf 2023623)) (node (lf 17114816699) (lf 846754802519474190) (lf 17114816699) (lf 17114816699))) (node (node (lf 10134659219) (lf 774711497837576216) (lf 10134659219) (lf 10134659219)) (node (lf 69823350956091) (lf 7822338321638029361206) (lf 69823350956091) (lf 69823350956091)) (node (lf 7852630117) (lf 6936714436824497684488) (lf 7852630117) (lf 7852630117)) (node (lf 3522841) (lf 7010528450110397169700) (lf 3522841) (lf 3522841))) (node (node (lf 100616656707719) (lf 1117004865827602456) (lf 100616656707719) (lf 100616656707719)) (node (lf 114912455614601) (lf 1144027563506122816) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040943819) (lf 1153035862943596552) (lf 16040943819) (lf 16040943819)) (node (lf 3309923) (lf 101166210711590) (lf 3309923) (lf 3309923))) (node (node (lf 59926403915789) (lf 1144006672785342504) (lf 59926403915789) (lf 59926403915789)) (node (lf 1071971074416623758) (lf 950362884595482632) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 9224480056519836713138) (lf 1153019370537369612) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 94568939257900) (lf 12349472876) (lf 94568939257900) (lf 94568939257900)))) (node (node (node (lf 110512261111943) (lf 136347495456832) (lf 9002866895261339729980) (lf 110512261111943)) (node (lf 135802505322663) (lf 116553870213166) (lf 135802505322663) (lf 135802505322663)) (node (lf 16711885013) (lf 950373883201585212) (lf 16711885013) (lf 16711885013)) (node (lf 14093884494345342271550) (lf 828752501322055700) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 3691175943) (lf 1144008871808172056) (lf 3691175943) (lf 3691175943)) (node (lf 175926223028284) (lf 927843783054721082) (lf 175926223028284) (lf 175926223028284)) (node (lf 7449927719) (lf 7231889363602151653384) (lf 7449927719) (lf 7449927719)) (node (lf 3359023) (lf 7010564478907416199204) (lf 3359023) (lf 3359023))) (node (node (lf 92919941079177) (lf 6862963506918730334248) (lf 92919941079177) (lf 92919941079177)) (node (lf 8560262142083443769480) (lf 7822347338732888768584) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 62129856700463) (lf 792714907673067532) (lf 62129856700463) (lf 62129856700463)) (node (lf 3457393) (lf 855780697632653354) (lf 3457393) (lf 3457393))) (node (node (lf 61026049810471) (lf 7600878308063751618604) (lf 61026049810471) (lf 61026049810471)) (node (lf 6510223437) (lf 116007872856076) (lf 6510223437) (lf 6510223437)) (node (lf 8121147447) (lf 8560145011103226118156) (lf 8121147447) (lf 8121147447)) (node (lf 109964249595950) (lf 936856486444400708) (lf 109964249595950) (lf 109964249595950)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 10939531310) (lf 1044949474571255888) (lf 77978150488493595035746308)) (node (lf 61027123585063) (lf 9371765739143089799212) (lf 61027123585063) (lf 61027123585063)) (node (lf 7584096337) (lf 140751649488910) (lf 7584096337) (lf 7584096337)) (node (lf 17114800375) (lf 8560226075896518934540) (lf 17114800375) (lf 17114800375))) (node (node (lf 900812293645844612) (lf 927851487487967304) (lf 8781532987974186729532) (lf 900812293645844612)) (node (lf 9076653869361651826838) (lf 918844280247222318) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 761883) (lf 140750105501756) (lf 761883) (lf 761883)) (node (lf 141304358953199) (lf 1153011674492731412) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 12282159239) (lf 112155286683672) (lf 12282159239) (lf 12282159239)) (node (lf 1630403) (lf 1144016568389730362) (lf 1630403) (lf 1630403)) (node (lf 16577847527) (lf 101166882029576) (lf 16577847527) (lf 16577847527)) (node (lf 3522871) (lf 846777896021753892) (lf 3522871) (lf 3522871))) (node (node (lf 101716168335497) (lf 7822194198753371848744) (lf 101716168335497) (lf 101716168335497)) (node (lf 15772262603) (lf 954873078608461896) (lf 15772262603) (lf 15772262603)) (node (lf 110620845065368920025317422) (lf 6567779557548658819084) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3424633) (lf 1071953479746830378) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1089541) (lf 100066497658934) (lf 1071957878330212402) (lf 1089541)) (node (lf 32439284424723) (lf 1144008871808335916) (lf 32439284424723) (lf 32439284424723)) (node (lf 64327135043605) (lf 116009483468836) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905775554745) (lf 7010501416418004992014) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 5167489029) (lf 1117004870861127756) (lf 8560226103384309628990) (lf 5167489029)) (node (lf 94905178124558541550665770) (lf 131948912312366) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1585320401457348696) (lf 17181597804) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3187075) (lf 7010564470111323176980) (lf 3187075) (lf 3187075))) (node (node (lf 12751913102) (lf 900822184887795736) (lf 12751913102) (lf 12751913102)) (node (lf 7822338331541218279556) (lf 9150512904345811009594) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 108807751488355205353373736) (lf 882806691161735176) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3227973) (lf 9002866882067200196644) (lf 3227973) (lf 3227973))) (node (node (lf 8560118005452542083208) (lf 819747497601056808) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 114912724033677) (lf 9150539935839179931724) (lf 114912724033677) (lf 114912724033677)) (node (lf 1974385) (lf 1153012773467504652) (lf 1974385) (lf 1974385)) (node (lf 13086605336) (lf 8560136020396645777450) (lf 13086605336) (lf 13086605336)))) (node (node (node (lf 13221601413) (lf 954870335869190202) (lf 882808893406216252) (lf 13221601413)) (node (lf 4093943829) (lf 8855392013067104190508) (lf 4093943829) (lf 4093943829)) (node (lf 974919) (lf 1098994318964588586) (lf 974919) (lf 974919)) (node (lf 9445854497302006923448) (lf 1071953477867782158) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1006739465) (lf 131954482479200) (lf 1153052360450097232) (lf 1006739465)) (node (lf 35738222026797) (lf 954863182198341686) (lf 35738222026797) (lf 35738222026797)) (node (lf 1925315) (lf 8781289765007005958152) (lf 1925315) (lf 1925315)) (node (lf 3408145) (lf 1153035863748902932) (lf 3408145) (lf 3408145))) (node (node (lf 8412490009117514285188) (lf 918844280247222296) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729259970569) (lf 1144024264971190336) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835670185) (lf 7674701293364533772296) (lf 136904835670185) (lf 136904835670185)) (node (lf 3318163) (lf 765703203366191142) (lf 3318163) (lf 3318163))) (node (node (lf 8633913990596238000266) (lf 900812290893873192) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 114912858300559) (lf 1144030862041153620) (lf 114912858300559) (lf 114912858300559)) (node (lf 141303419117745) (lf 882802293383659532) (lf 141303419117745) (lf 141303419117745)) (node (lf 136352529055768) (lf 1153055656434892842) (lf 136352529055768) (lf 136352529055768)))) (node (node (node (lf 11208417415) (lf 113262784528448) (lf 1098992670636671056) (lf 11208417415)) (node (lf 135802102669491) (lf 900822184887795758) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510288981) (lf 116011094704188) (lf 6510288981) (lf 6510288981)) (node (lf 16846332093) (lf 1153025967741452302) (lf 16846332093) (lf 16846332093))) (node (node (lf 46730922074131) (lf 1144006672784883736) (lf 46730922074131) (lf 46730922074131)) (node (lf 69823216705591) (lf 927841585239539766) (lf 69823216705591) (lf 69823216705591)) (node (lf 6778560549) (lf 1153011673687425032) (lf 6778560549) (lf 6778560549)) (node (lf 3309861) (lf 9002776810074652622884) (lf 3309861) (lf 3309861))) (node (node (lf 1035927981128999074) (lf 116554675683352) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 128107668906181) (lf 131948912312384) (lf 128107668906181) (lf 128107668906181)) (node (lf 62129722712141) (lf 140746616045576) (lf 62129722712141) (lf 62129722712141)) (node (lf 3309929) (lf 8560136018197622521894) (lf 3309929) (lf 3309929))) (node (node (lf 95119232770189) (lf 837764092583591980) (lf 95119232770189) (lf 95119232770189)) (node (lf 62127843434573) (lf 950340894631034892) (lf 62127843434573) (lf 62127843434573)) (node (lf 16712114419) (lf 1044936278015803404) (lf 16712114419) (lf 16712114419)) (node (lf 94568939520044) (lf 882808892869345340) (lf 94568939520044) (lf 94568939520044))))) (node (node (node (node (lf 1335429) (lf 136352529055790) (lf 127555160866920) (lf 1335429)) (node (lf 11142328850567594819598) (lf 7822257251347178405932) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 132505178579145) (lf 116010289102868) (lf 132505178579145) (lf 132505178579145)) (node (lf 16577880247) (lf 1044912086612508684) (lf 16577880247) (lf 16577880247))) (node (node (lf 1006739467) (lf 1080973874818842696) (lf 8781587031169715273788) (lf 1006739467)) (node (lf 136351858475176) (lf 1080973869248479278) (lf 136351858475176) (lf 136351858475176)) (node (lf 1728715) (lf 140751649882174) (lf 1728715) (lf 1728715)) (node (lf 140204310388927) (lf 792727002838024212) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1261056275853262868) (lf 136347495284760) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 97926681079912863791333380) (lf 900822186498523194) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15503777959) (lf 936845488643768328) (lf 15503777959) (lf 15503777959)) (node (lf 3244349) (lf 101166076493860) (lf 3244349) (lf 3244349))) (node (node (lf 97318121808009) (lf 9371720700947792756776) (lf 97318121808009) (lf 97318121808009)) (node (lf 15772246155) (lf 1080973869248675912) (lf 15772246155) (lf 15772246155)) (node (lf 132507192090831) (lf 7674584201973245181964) (lf 132507192090831) (lf 132507192090831)) (node (lf 3539321) (lf 6936777505910978658346) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1409392645) (lf 1080971125167358006) (lf 846774593728774194) (lf 1409392645)) (node (lf 133603213598867) (lf 9150485875051465343020) (lf 133603213598867) (lf 133603213598867)) (node (lf 134704738771141) (lf 950362886608748582) (lf 134704738771141) (lf 134704738771141)) (node (lf 141303956283609) (lf 7010510423617259749390) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 13758472331) (lf 113262784675918) (lf 140750239924286) (lf 13758472331)) (node (lf 103916399648939) (lf 1144046255204073518) (lf 103916399648939) (lf 103916399648939)) (node (lf 876647) (lf 6936606350433440595976) (lf 876647) (lf 876647)) (node (lf 3293443) (lf 846777894948012052) (lf 3293443) (lf 3293443))) (node (node (lf 417827) (lf 102261024309272) (lf 417827) (lf 417827)) (node (lf 1630279) (lf 1080966172667281466) (lf 1630279) (lf 1630279)) (node (lf 136904835915977) (lf 1071957875511640072) (lf 136904835915977) (lf 136904835915977)) (node (lf 3424585) (lf 936838889694953508) (lf 3424585) (lf 3424585))) (node (node (lf 32438747504683) (lf 837761896110571560) (lf 32438747504683) (lf 32438747504683)) (node (lf 112713499443340) (lf 1144026463994642508) (lf 112713499443340) (lf 112713499443340)) (node (lf 62129722695761) (lf 6936741460621285212172) (lf 62129722695761) (lf 62129722695761)) (node (lf 10939269144) (lf 855777394937020458) (lf 10939269144) (lf 10939269144)))) (node (node (node (lf 7231862348606289805445) (lf 1080971125435793466) (lf 1071960077756121148) (lf 7231862348606289805445)) (node (lf 1387141673934684180) (lf 1116987273641721900) (lf 1387141673934684180) (lf 1387141673934684180)) (node (lf 1777875) (lf 116011228856382) (lf 1777875) (lf 1777875)) (node (lf 8523833403) (lf 1153019370671587342) (lf 8523833403) (lf 8523833403))) (node (node (lf 1225023080049508360) (lf 139651063988320) (lf 140753461166188) (lf 1225023080049508360)) (node (lf 12685107373) (lf 1144014369366474806) (lf 12685107373) (lf 12685107373)) (node (lf 1597603) (lf 7674512142180183867400) (lf 1597603) (lf 1597603)) (node (lf 3522833) (lf 828753601907441700) (lf 3522833) (lf 3522833))) (node (node (lf 30239724216359) (lf 1080973869248479256) (lf 30239724216359) (lf 30239724216359)) (node (lf 99135754527523827993837576) (lf 1080976068271767616) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 9150666052579047833768) (lf 7674728314962298044424) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3473761) (lf 96768164200486) (lf 3473761) (lf 3473761))) (node (node (lf 24741897609229) (lf 9371864816135868874792) (lf 24741897609229) (lf 24741897609229)) (node (lf 131405532717255) (lf 1144046255204073568) (lf 131405532717255) (lf 131405532717255)) (node (lf 1153054011731607728) (lf 1071953477733564428) (lf 1153054011731607728) (lf 1153054011731607728)) (node (lf 878304193193394216) (lf 1098976177425383474) (lf 878304193193394216) (lf 878304193193394216)))) (node (node (node (lf 1677795335) (lf 10939531328) (lf 140753059119208) (lf 1677795335)) (node (lf 101717107859607) (lf 102261024309294) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510288969) (lf 116012436881488) (lf 6510288969) (lf 6510288969)) (node (lf 17181917372) (lf 1044913186124136462) (lf 17181917372) (lf 17181917372))) (node (node (lf 5704458261) (lf 94562295316504) (lf 5704458261) (lf 5704458261)) (node (lf 140200551866551) (lf 1080963973644025910) (lf 140200551866551) (lf 140200551866551)) (node (lf 16443547845) (lf 6936723444023752441864) (lf 16443547845) (lf 16443547845)) (node (lf 3227943) (lf 846773497975242788) (lf 3227943) (lf 3227943))) (node (node (lf 1384489) (lf 136347495694360) (lf 1384489) (lf 1384489)) (node (lf 119311039013001) (lf 1144046255204073536) (lf 119311039013001) (lf 119311039013001)) (node (lf 13429734148749317144620) (lf 828740406157099020) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3244397) (lf 8781587019075087368230) (lf 3244397) (lf 3244397))) (node (node (lf 846773498580123812) (lf 94564442816556) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 62128917192783) (lf 950357387305697292) (lf 62128917192783) (lf 62128917192783)) (node (lf 136905641205973) (lf 7010609501709550452748) (lf 136905641205973) (lf 136905641205973)) (node (lf 1144021519279570988) (lf 1071960077219250236) (lf 1144021519279570988) (lf 1144021519279570988))))) (node (node (node (node (lf 1335431) (lf 878304194132918326) (lf 134152230699116) (lf 1335431)) (node (lf 131953275011240) (lf 9371783753541599313964) (lf 131953275011240) (lf 131953275011240)) (node (lf 131955422757064) (lf 116008409726996) (lf 131955422757064) (lf 131955422757064)) (node (lf 9372063017957968363702) (lf 1098955282677858316) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 11476770955) (lf 1144024269602144328) (lf 1153049060572987452) (lf 11476770955)) (node (lf 1531963) (lf 954875276826345518) (lf 1531963) (lf 1531963)) (node (lf 6510321749) (lf 1044951125986181200) (lf 6510321749) (lf 6510321749)) (node (lf 1153061708850118846) (lf 801737500627714068) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 1220749) (lf 900819985864507416) (lf 1220749) (lf 1220749)) (node (lf 125907840344261) (lf 7600977394952135344186) (lf 125907840344261) (lf 125907840344261)) (node (lf 66528037642281) (lf 140749300629512) (lf 66528037642281) (lf 66528037642281)) (node (lf 3408193) (lf 7010609514903689986084) (lf 3408193) (lf 3408193))) (node (node (lf 128104447385737) (lf 900812289283047464) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535388872717) (lf 9372026963314640552008) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203773485263) (lf 9002749775282748817420) (lf 140203773485263) (lf 140203773485263)) (node (lf 3359103) (lf 882806693443436586) (lf 3359103) (lf 3359103)))) (node (node (node (lf 4630683653) (lf 1144021519950659638) (lf 9002866889763781591090) (lf 4630683653)) (node (lf 1089973376418857106) (lf 9150503889449974857772) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1098997070630109380) (lf 950357389318963242) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 141303956185305) (lf 6936741461720796839950) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 918828891447050372) (lf 116561319559252) (lf 1044942872938086468) (lf 918828891447050372)) (node (lf 138001260109995) (lf 7822257256844736544822) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990885) (lf 630578721870413832) (lf 1990885) (lf 1990885)) (node (lf 3178761) (lf 1071957876316946452) (lf 3178761) (lf 3178761))) (node (node (lf 1466531) (lf 109955995140120) (lf 1466531) (lf 1466531)) (node (lf 13490512007) (lf 9372026955618059157562) (lf 13490512007) (lf 13490512007)) (node (lf 132506789388489) (lf 7231970428395444469768) (lf 132506789388489) (lf 132506789388489)) (node (lf 3359055) (lf 1044925280752042020) (lf 3359055) (lf 3359055))) (node (node (lf 90068884532267570048622626) (lf 918826688061112360) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 61028197523471) (lf 8855392031758801862734) (lf 61028197523471) (lf 61028197523471)) (node (lf 141303419363561) (lf 765688909715030028) (lf 141303419363561) (lf 141303419363561)) (node (lf 116559171977240) (lf 8560226092389193351210) (lf 116559171977240) (lf 116559171977240)))) (node (node (node (lf 2617368583) (lf 1144021520219095098) (lf 1044939579503476798) (lf 2617368583)) (node (lf 34638307680295) (lf 100059853537326) (lf 34638307680295) (lf 34638307680295)) (node (lf 1728711) (lf 14161412204) (lf 1728711) (lf 1728711)) (node (lf 2056379) (lf 1071957875914293262) (lf 2056379) (lf 2056379))) (node (node (lf 1204243) (lf 1144046259834699888) (lf 1204243) (lf 1204243)) (node (lf 1564735) (lf 8855337975369133785142) (lf 1564735) (lf 1564735)) (node (lf 7852597349) (lf 792723703497785352) (lf 7852597349) (lf 7852597349)) (node (lf 3424537) (lf 6567806592340562624548) (lf 3424537) (lf 3424537))) (node (node (lf 88859811084653856798556166) (lf 954875276826345496) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128106595147973) (lf 113256140750912) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315742763) (lf 936823496532164616) (lf 7315742763) (lf 7315742763)) (node (lf 3162467) (lf 846777896155971622) (lf 3162467) (lf 3162467))) (node (node (lf 59926403964941) (lf 9150539916047970631720) (lf 59926403964941) (lf 59926403964941)) (node (lf 1071971074416656582) (lf 950352988990685192) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16443662515) (lf 7674647252368028483596) (lf 16443662515) (lf 16443662515)) (node (lf 1144006675268616232) (lf 107764488994884) (lf 1144006675268616232) (lf 1144006675268616232)))) (node (node (node (lf 4899282953) (lf 131954482479168) (lf 140753864425588) (lf 4899282953)) (node (lf 135802505322675) (lf 109955995140142) (lf 135802505322675) (lf 135802505322675)) (node (lf 5973286937) (lf 17181597880) (lf 5973286937) (lf 5973286937)) (node (lf 14093884496544902529118) (lf 140747018698766) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1237015) (lf 94564442800152) (lf 1237015) (lf 1237015)) (node (lf 175926223028284) (lf 9372026953419035902006) (lf 175926223028284) (lf 175926223028284)) (node (lf 1892455) (lf 792727002032717832) (lf 1892455) (lf 1892455)) (node (lf 3244331) (lf 1098975077108449316) (lf 3244331) (lf 3244331))) (node (node (lf 57727112224777) (lf 1144050653250650136) (lf 57727112224777) (lf 57727112224777)) (node (lf 7969930299079227113608) (lf 8855355999663247949896) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1957999) (lf 639588120148426764) (lf 1957999) (lf 1957999)) (node (lf 3285391) (lf 801737502104109098) (lf 3285391) (lf 3285391))) (node (node (lf 846773498580074636) (lf 6863008545114027376684) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 62127843418185) (lf 950367282910494732) (lf 62127843418185) (lf 62127843418185)) (node (lf 8121147507) (lf 8781496932788888633356) (lf 8121147507) (lf 8121147507)) (node (lf 107214866432046) (lf 104465416683582) (lf 107214866432046) (lf 107214866432046))))) (node (node (node (node (lf 1597579) (lf 918834390481076278) (lf 846777896961278002) (lf 1597579)) (node (lf 1466419) (lf 954857684640202796) (lf 1466419) (lf 1466419)) (node (lf 1728707) (lf 950357388916310052) (lf 1728707) (lf 1728707)) (node (lf 13872496543863466164312) (lf 6567707501054132387854) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 13624500363) (lf 112161125564492) (lf 1153055657642852412) (lf 13624500363)) (node (lf 33539064487963) (lf 1144026463994478638) (lf 33539064487963) (lf 33539064487963)) (node (lf 778319) (lf 140751650029648) (lf 778319) (lf 778319)) (node (lf 141304358969585) (lf 1098975076034707476) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 12617678988) (lf 1080963973643681816) (lf 12617678988) (lf 12617678988)) (node (lf 125907571875973) (lf 9150503897146556252218) (lf 125907571875973) (lf 125907571875973)) (node (lf 108807751488355205487820840) (lf 9002812823478508863496) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3522881) (lf 8781496945983028166692) (lf 3522881) (lf 3522881))) (node (node (lf 128105521160329) (lf 1144006672784932904) (lf 128105521160329) (lf 128105521160329)) (node (lf 100344827939109294114947084) (lf 8855365009061525962828) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1080995317913796814) (lf 828753600296828940) (lf 1080995317913796814) (lf 1080995317913796814)) (node (lf 3506559) (lf 1071957877793341482) (lf 3506559) (lf 3506559)))) (node (node (node (lf 11074084997) (lf 900827140340645946) (lf 1153035865762168882) (lf 11074084997)) (node (lf 7852236851) (lf 8855364991469339918380) (lf 7852236851) (lf 7852236851)) (node (lf 729159) (lf 950373881993625642) (lf 729159) (lf 729159)) (node (lf 9445854497302812360920) (lf 846773496498847758) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 5301985295) (lf 1117009268907638868) (lf 1044949470007853136) (lf 5301985295)) (node (lf 1126003273486450858) (lf 9371783759039157452854) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1990887) (lf 6936615357632695353352) (lf 1990887) (lf 1990887)) (node (lf 3244301) (lf 846758101054357524) (lf 3244301) (lf 3244301))) (node (node (lf 125905692598437) (lf 6442975256) (lf 125905692598437) (lf 125905692598437)) (node (lf 8486430125394151096454) (lf 954873077803057216) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108474212521) (lf 8781496930589865377800) (lf 128108474212521) (lf 128108474212521)) (node (lf 3391829) (lf 140748495093796) (lf 3391829) (lf 3391829))) (node (node (lf 129205167038635) (lf 1144006672785080360) (lf 129205167038635) (lf 129205167038635)) (node (lf 100949364644900102929432590) (lf 9150666037728258162766) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507191877809) (lf 801737500090843148) (lf 132507191877809) (lf 132507191877809)) (node (lf 13087014936) (lf 1044928579286925354) (lf 13087014936) (lf 13087014936)))) (node (node (node (lf 13355786375) (lf 109964249595968) (lf 107764488437828) (lf 13355786375)) (node (lf 11437512784544503480342) (lf 1080963973643681838) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1630359) (lf 116010826219570) (lf 1630359) (lf 1630359)) (node (lf 16846315707) (lf 1153024868229808142) (lf 16846315707) (lf 16846315707))) (node (node (lf 12013707411) (lf 92362064068632) (lf 12013707411) (lf 12013707411)) (node (lf 35738356211759) (lf 918834385984782390) (lf 35738356211759) (lf 35738356211759)) (node (lf 7315693637) (lf 7010501413119470108680) (lf 7315693637) (lf 7315693637)) (node (lf 3178789) (lf 7674611236765148987428) (lf 3178789) (lf 3178789))) (node (node (lf 127005875314855) (lf 1144026463994478616) (lf 127005875314855) (lf 127005875314855)) (node (lf 128106595147913) (lf 116554675683392) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943787) (lf 1044909887589253128) (lf 16040943787) (lf 16040943787)) (node (lf 3342691) (lf 140749837746214) (lf 3342691) (lf 3342691))) (node (node (lf 59927477723149) (lf 9150666016837537234984) (lf 59927477723149) (lf 59927477723149)) (node (lf 1071970524325265550) (lf 950367282642059272) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2007157) (lf 846777894411141132) (lf 2007157) (lf 2007157)) (node (lf 107213926957100) (lf 130854233178222) (lf 107213926957100) (lf 107213926957100)))) (node (node (node (lf 110512261111941) (lf 136352529055808) (lf 1153025970828460092) (lf 110512261111941)) (node (lf 7010591510958326464662) (lf 6442975278) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16711885001) (lf 1044951124644003900) (lf 16711885001) (lf 16711885001)) (node (lf 115457101795695841518534718) (lf 6936714443421567451156) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1237139) (lf 100059182383128) (lf 1237139) (lf 1237139)) (node (lf 21475369022) (lf 954865381221597242) (lf 21475369022) (lf 21475369022)) (node (lf 16040927463) (lf 7674611221371986198536) (lf 16040927463) (lf 16040927463)) (node (lf 3375413) (lf 7674647265562168016932) (lf 3375413) (lf 3375413))) (node (node (lf 128104447402149) (lf 774711499179786280) (lf 128104447402149) (lf 128104447402149)) (node (lf 8560262142083443753096) (lf 927851480844189768) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 69826438324303) (lf 8559955859918876213260) (lf 69826438324303) (lf 69826438324303)) (node (lf 3482023) (lf 882802295396925482) (lf 3482023) (lf 3482023))) (node (node (lf 34637770743823) (lf 7822239236948668891180) (lf 34637770743823) (lf 34637770743823)) (node (lf 7583965261) (lf 1098994316951322636) (lf 7583965261) (lf 7583965261)) (node (lf 8523800691) (lf 855760902262603788) (lf 8523800691) (lf 8523800691)) (node (lf 112161125400622) (lf 1044942877501489220) (lf 112161125400622) (lf 112161125400622)))))))
set_option maxRecDepth 524288 in
private def p36106 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46c60fc8cf3030205928c5c19b236105568e381370dde338409491cf04aa09841318d4719e6474c8d98d5509b613ec0b9813b0dbe1e44375815902aa015c0fc8207198633fc8c58d58a367343c0cd91b2a3ab46c46ad51d3826e1bbc67080350062333c65980df023a456469c91d18492356a890c3a509290dfe2e18d5c865b1bbc670812917c20cb419583932242355427d817306fe05540029143015602d465951cf826e1bbc67082330462175c06f8d5b049a333a8e6c4fb0a45471e3778ce1026e343c8e38cff039a34e48e5c1cf2393046c65951c783961bbc6708be12296471c65981dd1aad471e04b919f238147163778ce103b6355a0dbc1e3012e07020dac1f9053606dc0da84af000a056a8e1c5570ae547060f181c6a36b16a48da51bf866e00928dec091015546ee1818427062146e609b84bd098a05b400a8238a36f04dc009801b02da12fc11c5169806245a28dac5550add06260c48cf30dbe1bbc67080311aae1384869816f02e634a46aa91b3852a18e46ae51b18c660a5289ec47b08c5062636f86ef19c200c489e8d55031234748d790d302de14140998d2904c6059a8d7c6ef19c213846ab4189a27a3554282876b0dde33841218d291ab618cc0c484e90a96169c6ab855709c215ba89ec76b0dbe1bbc670803109b6434c0b78d0f1a52355c89e91a98b4e086a89ec5570ae244f41c98d4f23523474131828ca35b01a40b551ab84c604cc2eb8627046a0054070816b0a1e118a8d4c6ef19c209041218ccf1ab6444e02591128c9304cc3778ce11a7244bc11d82491a3a356c13185d721a9190632084530c911d963c08764a34f1bdc3569134a34b13142ce46a58d4a001a354c6a9000d468e2eb8d5aa3431e04387519f8ac2125286bc7810edd138e18184e3084e0c4a36ec13121ad1ad635a86dca33b124c1d64149826213b40a4519b826205228ccc06508c5465e182832ca32b01a4231519389fe152a8c8c3b1073627aa8c7c131008a07b40a1513d8aae04b4048839b227946360318168a317026c2d1518989e205160988144a27b44f40dc5137826244da3b9c0df22b115d62ba86b38d661dca8c3c7910dd54516098804d09e60522377d1451a1d1a9e37586a70ed615ba356c6ad0ddd1d7e25886b30ebd46163188290a3070f4c24a5181860e01941ea8509067d45268a48cfea2ff155c0db517d8c320a428bcc5db0ce1058e268802502c645e28bdccb31aae0c146a783b1073620028bcc4d1004a18540838286a2ab006c0de8236829704c427885d70296003411a5145a28a455469446f58dda1e4c37a515b82f204c48bc8147096612d48ad51798012002c0b484bd0389450e0fc914319fd45de098800b0295450e1038205228545d6098814aa27304c489c5173860a01342798328a2e31a2c351516f860a0134279832aa2db04c42768144a2d71e443795169822e32ca8adc169002607128a2c13103d207ac0f08d571a7232cc67f915b228a353c2798149031a34a28b3c01501e945962b99163815645863b886c18e8e1b028afc47b0875457635f91478f021c9a8a2c1eb196600cc6ab839b09be0c0c0f48d3903c233fc8ad80910aae04b40e58131228a052425b84f11ab615cc3b5876f0d4e1ab4379872703760c4c14b829d084e34748a38ccea28b07ac65980331aae0e6c0f08cff0122072c0b78179032233cc6aa84fb22ba1a9c8a2515d9aae32cc0488557025a1bac37991350372330c0fc81251a8d456e0488557025a072c098800d004e01340248d4f199e0c0c26f839b01561af435f86a70d5a1bcc39381bb06260a5c14e84271a3a356c8acc5d7046d45560c6813122a2353c8aa81450092333c0228cb3004e002c1818131096a134c2788d571ab60e6c21383130e4e1ab435f81c519fe455e04881d7015545560c691538262050a8a8c131009a13cc0a3514f8ede45363c086e2a297158c04f81c6a2930abc69c514781be08da8a2c6bd01551d6e356875b0961450e6618d592283026c89fc55f038944f62b8913b8de61e443b55139855a44de1188233001a12dc0a55135825a015c0fd8156a267175c2f9513184c20a42897cce11a72091c667512d80aa13ec0ab512b889e44a604f8494a24f113c04e8494a24b0bfc891c7870f121c622a8c77f0e61153e2a884b30a9d33462e3821a99933324668824119c933261228243199144861b3835708c5447e2af859e97eb2fd4231511d8ac2071288dd10d0b35446615f91178cc2197c2685115866a0cdc0b6437f89f605621bcc37f08a20de2889c305086a13bc1965111826213cc0a5510f8d121a8a886c55d0ab61252885c38b092a156c1ef5105a20a1a8a293c74b0a4b1e5439f44ad8a4e12b4292510987060e72883c38d07bd441623184950c12181432a84d0a20704c409981a68d03118c3408494888b112c2228678a2030ccc1c2840907b143fe19983dca1fb197434a50fb8cae19c287cc385075143de32e85db046d168e2af81c88b43168c25e85a0a1eb07142b08563092943ce2ab856ea1e313e42ac8586a1df03fc09350ed858a0bea875c22104b943a623c861ca1cf16b42d59092a1cb12742338497094d438e24c83fd0951438624c83fd0739437e24e840708e612aa86ec499093a0ff486dc4730945436604c8494a1af01240a550d581be08d2869c1290275) (ReplayFast.packedGroup 6 0x26163cc87028e87475c3c1444d8f321d0c22649838c1a18442684981892a26141c2898292f72624907897b11ba03e40458293131a11c44bf85fd13020b64170897d131e0b4c34e898b043a437c7e987510e9a1d4c3c4878d0dae43a4125810e930325ec4bf88dd13021e64381920f01f2022c4c685fd04ba087c915898f0d3a262c91ad22921bd48ae4bd897f11ba26043cc8797011626342fe922b23aa192c327897d22f70b4c15d498181f2022c4c684710bfa1e0c369874921d245ec08790e50bbe01d40728987240211ec4c0520f81160a4c90752338f0e12643c4874d094d48c624b85e523551c7e390871ea45f43943a887530f1a48b62f2861ca457022c4c68471093a0b5c33c8485094e48a63a887530e3a0bfa913c79d0e771dfc39d522580ea0442911c5fd21d545068a082bca44311d490fc5150c41487605180d0894711bc20084a2a437108424a52198ca619b290bc44706a1485603a810ca4270cbc1a8521188de100c252520f84263f8a902c2491e091c163c48704a3e3043c8f7c74d23a31e2436b51c98c121814268408b92fe022c4c7898911ba4744350898b21be1d443a9871d23920bfa8e8c4730116263c8e891ef241a25f432782dd05f61c5438c871d0f321e243a987970dae1d44222810f23e24812906c65705a619b28f7c2c523de195c4be520b85c246bc8ea5191a3221e5a045c08b12fd48262ca83d6a40b03940779204a40f196c32c84d0a40b48044c352038cba0bc434c5201883a10ea8ffc315086d47f621d80e5021d47ee20e8436a3f31d4c3a851f781be08c2045c69b011547d606991f38172049a045c21323ea181c8e891f30c7e150404551f58c0e47444c5821d18ba47cc31f91f708c647d404551f7824604143498ffb12f6197416c897ca3eb0d6c199900d07e626128f9c47f011723744c080751a2e02260448009011547c623e847f11ba261c4c48981093a125c20190daa3df0b0c336497985b625e28f6c075069947ae20c91e981de10b28f2c69f0c0e179c2f5865123c9479e110902ca3cb1a448f1c58d0b22134239fc46d08321cfa383c7210e0d478687291df85f647763a887530e39476e23f85410c8d47663a491d78f321e5a8e8c9890bda261c2ef91d0a3ab128430182e10cf1474624b88dd01de46aa8e4c2e312f1471e33c91af8f2e1e6438a82faa35b0ccc1be51a388da106424b80ef23451cb63ca872ca357106423391a3885a149c872473f885a043c36ac73f0f2a1b528d0c5e70bd613428ccc7510ea61e328c8c7990e2904ee01c813aa31711ec21c517f862a10e28bdc479022145a604b913e8a1f143c2868462a293157c2ce51438cba44be30986929ab704cc28791ac8993132425e805d02d135563c68cf38ea61b6a667c4e90a95330e21a85f28dc746843714cb388fe118a0aac1551a511dde28085d904ee1a2431486168ee704dc3b947298ab2080c04981b88e2314140c2918c8de7018423146eb8eee1c42324c09303f606e21bfc13704e6059a0c4c60b08fe151c322415b813607120aac18902aa1bbc8974155831234e48a4826319e609846a38155045204dc3778ce11aae076c08b8cb302b6450c1bf91911a9d0dfe02580f51a721bbc6ad8ce082b71bbc670813702aa452413282610452098c67981891aae192436f87910dd6045c65980310252095469c81db0de6351c0da8cff0dce1d1c39484e104ce2f840de815b040a330c1bf8425199e353c182804b08624664012437f8dde3384094914904aa062469c81db0c921b7c3c886f304c633cc1308d470dd606d467f8155037a04dc6878229022e32cc37187810d7e1dbc1bf839b1a9e0c14025916700490dfe3778ce1006204a4055800522d205640b7817304360dfc6aa51698dde338427084af09f615c46aa85a7065b066c10d415b8dde3384094914904aa062469c8d5703b6192436f87910de6098c67982611a8e1bac0da8cff02aa06f409b82650452045c65980310dce1d1c39486e30f021afc3b784e104ce45ec8b4832d1a9e0e6c05580050ae612bc0ad432d8dde3384094804b004a0144196815b09d613ec6aa51698dde33840188d5709c234e42128ccf1a9e356e21a91d08c931bbc6709169031234e43778ce103b61384094813b0c9209240b791d51aa9333e181839b062506268a4826319e609846a38155052e343c3778ce1025246bc1578cff03f2468c6ab917f0dee1e043718189196604743778ce10252333c01a824d0276356c0b9918b1aa906263778ce10252351c67981f922fe1bcc3c88188a34705548e391c8a29305543778ce11aae468c0ed81d12291468e6ab86ef19c246ac8e98d5b09ca055414b812923ae32cc01891a31a720abc67f8557012206ec37b87810dc604ec0b7828ca34746ac8d151d7a356474c6ad86ef19c2468c1268d39023a333a8e9c1370bae08d28e7c1370bb608d28e5c7470e51471e3778ce1039e07648a451a3826e1bbc6708249234608d28e2d1870dbd19263778ce109b604a432451b3826e12dc11a4649827619248d951ab82aa1bbc67091ab238a34e415791cb19fd46ae37780df235644ba8d8c33506f946ae3778ce101be333c01a8155002a0a5c687813702522f848d782af055a33fc6a391b1049a356c6ab917f0dee1e04371813b02de0a3c31986351aaa46ac8d9c17319e5)) (q (ReplayFast.packedGroup 6 0x47da8c5c41d2315138e01b84e28e5304b4394415b826a056a0c4c28b03114636099918ca2d304d48b4513389e244ca8acc13722b144560999114a4f3142c88f511d826a447287bc13721ed168e09a85a2864b0c14192432b860a0caa2eec4210bb9038e21180e2828f04c40a3416b826605aa0b6c13302d9070609a81c082d304cc0b441678266059a0b2c13302c910f620e843c8873107421c439186120e42193c305064d0ca61828328867f0c1c19f41c9826a07220e1c1350385071e09a81c6838b04d40e24ce18dde338268ec1551a3908de09b8236847304dc11c4235826e08d2118c137046108ce09b8232a1ab04dc86a526185da08528e3c651238d1c460998710a29704d48a5515b83c2456a929c041010148ae05c90db85e60852393c727021d050e19a846280f3288403c81428ea303e436bc473093a04448f790da894f49b433540798ea223bc04584a7143201e4915843788e6127408584370dad48ce1c283ac8ea311f450f88ef0ea2022a915c0e501de49828f4c5410c7d450623985df0bda287c20c849723d1129e23f88ef08e612740458751143e17b48a091ff01ca286c24c917f094d1d4687280ef22fd1bfe328869b0cd9050e14a81428a371d0c30e434f807602020a1ca210286114c1a7848111de022c50c8a250a3649e43a886ff144d1d463ee87df0ca21a44941866a8a3723bc0458a1900f2289428d86ff144e1a742a780891a551bfe28d8473093a17e43108787086f1e243a6840309550d3e5128a21069e11ec50f8497086e23ba1a7c47b143e288404588ef144a11cc87287510ea61e343968a270d3a288c28b927c828723bc510834f0286022c51286ff143e48ac511851723fb107423990df0ea21d343a987890f1a1b5c8fe522b8d3a289c239849d087603948bf84a7095612641f08a1b062a0ea41c29252a2ff1d343c486d70e0701cc08546ff91de28841a78143144a1bfc512808b1446145c24b8473093a49fc25346ff8d3a289c2fc922f1441187e197898a828728940a1821d1fc5094620e85f12455050e93d8a1f011611cc3ee8251144e10ec07980f10232050c829866f1e2a195c329823b046e40aa21dc5f9083a12748bf843b0bbe286c919861c84a310742398651250e1a4434a85f50c260b5c4fc80f925120b0c1698a0924460884381879902321bfc3c186d3087604442ef825102ee187a944c6510cdd4a1e328841d0fba1f7c941843b250b046433652838be217a48f152818bf217f451389f90ca244ba93fc7510ea61e3493ec5e50c45495e0779256a4f7125c21bc437144e1cb62fc922e886f194407785e50e5a44bc4fc434f811623bc5128a211432146c21b834f143d10de50c8a2511de022c21b90e4a4f328940458a190a36153c83752778666118a939c5df0c89494e1f88a1ca1af0934783473f85da041414147318702028c1d6472d81f21cfa393c0f913f11b6e86b87268db30cc4884834d0e5a1cca21bc7510e9a1d4c3c4878d0dae494a1a7c41d00f211e4939844b088e044436c86db0efe1d4c398878d069e188c18585df086d494e23c80790a36494a93ac49d094d49ce20e84790a3649cc31084490f161e343bf87530e621b6c1a7810b0616039421c527388f201e428d81111aaa18828fec6210c46112c2ef91fca4e3464417f526f81ca4802936c6550ca61342397c7890e5d49ae8f7810aa4d31b5c3c4871905f5494e9298110a4cf18843c187978f3212843cb8678a4cb0b6c4fa52638c9e128417386030cf149868a08a1ea4bf108c231525d8afa27a292dc5fd0c4144be179912e885710642155259a48a0c0292bc5e50e7d49562478462a4a7112c31052518e6e1b12927c0e5249b11f48a0524b8d36181c32152498d3648ea357c0070e8e1aba89fc135227d1dee03981108e430ccc90446cf8e421b3a39bc7990e6d044e25085f90ef5042e08984430215261e17589868ef715ec2d9867d23ae1dea923c9850e2949160879243a3a21c628a0c41d22814906221844104bd47fe20e91fea47b10748bf52398e3e0c023bec77f0ef948de30485290c7d48ae18d8436a38f1a6c303869292f7184c4bd9202a2870b8c17f51418bda10ea4c7c7030f321c5417f498d8d4219ba4c5c06d06f9262638f82fe930f053c12f497f881a43fa4bdc65d05de450410a428188f20a024bcd22b0c39237625091c6842b0414093408b931225fc10a88dd131e25ec30982c30ca225e4349869d1316022c4c0c7510ea61c74180408b81162634238849d21ca12ac4c383fb07de10744c0497d870a12524bcc2f312f5237610a898912fe1274161808b131a0b4c4be864f246d08564c4923d247208544be897b0c2625fc32886930d3a262c4bc923511b91f3638e87530ea2437a10ac08b12f648e432e923d0c261a6415e855f22861a7414a87cd038a085404f8c4b092948fe1c08494a473022c4c6898912fe12744c785f9247e25f432782dd247148fe4c7923d1312022c4c685f90f9a195c15e922f130e107424a809f21e948be238922ea47b25ec91e82f3131d48f616b808b131a26244bf849d0bf248f44be864f247348e433c523d85da25ea140c10f1aaa187213fc27f08c20a0290bd2170c3548ee1779142a4731e5c3cc871521d948de2fc82dd238d48ae2928784a2bf10748af470b8f2a1c2a907c03b016d) (q (ReplayFast.packedGroup 6 0x4b56510915514361264477847307fa12943a585250f2628940779294a59f0414093926105ae0bcc5048a27256f193c946c5f9094149ce19992cf256d455603c89e914421f743ef9155143e49cc24b88ef08e60fc450e8385075249d43a58525236949ce24b80790a8a23bc23984a50e961494939806d23fa02e488092cea3fb125c4778473094a449e3aa86cf01a527a63c98a2511de28842398a23080e10b43a4874d0e6e1d5c8e8928d1436449c50f847b13d2144c8fe49e991de11ec20e898b13d2118c1be85f500da1874085926f8bbe49ba4c5c45f13164b5a893ca211446101c4778473144a10b43a687570e9614943a4873700f21f743ef92e925da144c29f853324da4a649788377089e114c22a849524b627e49758127224e4bcc34c92d4a5e744341e98390a5e31f743ef926d0a262884511840711de11cc512842d0e9a47443ab807900da067c0c592e113f2041497582870bea184c30d86a325df177c33552ed9442288c20388ef08e610b43aa86cf0e9a47441bc806d25c227e408291f525d72884511840705e64b5635192d493d3288c1998335256e4a6405c865513d14ba650d849911de11cc8da52e586660f62946d28d143e11ec18a923d022e0ec2946ca211446101c47784730f2610b43a585250e921cdc03c87dd0fbe125c94692e50a7e14cc93691b525320ddc2278453092a0e041c38385143a27a405c8125077a15dc2bc8699144d27a650e8a2313d2167c973c57d017e39aa94cc32f08ae0ccc24a8a1d07024a62972ca21092e11cc93952d18ca21a8a946ca211446101c4778473085a1d54367874d23a201b497089f925a604145108a23080e049c96882f30d4549ce8da83788f27288403c87dd0fbe151c3c986a124e6287c87183fd07e2286c50e83850b920eb41d4859302360c5c936898ca4e71a8423f8251249a17b408c923724da19b2871c8ef08e6125c24684a50c821d2c29291408f2711fc03c854711de28842398a23080e1e4c50d8499094a1d243a5874d0e6e1ccc8e892e521c6287c2f691eb83124b844fc50e3943601e43a4873708fe151c3a5873325ca1d3c3be87550d9e288c4f492d50d360354513857b21c60e6c2d847939442101c03c854711de11cc3ee87df251a287c24b848d094a1d2c3aa85250d9e47ac9398a2700da4b4c3a491d70e6e11fc03c85472202287492e879309120ee419783750616438a972c07900da48441be830b065e0ccc50e83832212031c1dd52b7865e0ccc95b51558a8a0c5423d915506f14b8e1c483aaa5c303e408852df91de3474670824102154a3623e8315251a455691e807f00fa045c8aa52dd86620eea871c74b0a4a438c47752db8a3e1ac43b1527388fe48441be830b08ba49cc21452b7a56e287296cc041064d4b5e07b8110a42f145490b52d584324032969c0b901a54b468808e6d259f287405f89e8a3d711fc30386450bbe47aa966c38709291e4608387908a4f149c21452cba3b249d2964c42b0a4a1d2c93a52c7a44e0ee2962d22314114ace24b92b2a5870efc913867aa58310ac292874b09494afe07f8024a57b11cc216529388fe151c949837aa57713bc19452b9870a0f5a95bc38307754ad626d90d2a1af435c24b88ef08e64ace252874b0a4a4a52958c4a50a4e1062957c19d03321912956c0ff01c51c9e886859e891b23bc239849701de12948f7872685430a8424646d18d5e1b42955c4eb06514aa636a810c86970d2c30d529b8a2a0d4a311c7572536188c18592a78bbe10f2950d2a1022144460269110a543474495052a58ca21a4a951d19908590d2e223834a8c47145431152a18e9a10b294fc74908594a7632b917aa5371cbc3ab85150696111c3105299a4ba0ee294bc38307714a562f28418a5271174322472780f223bc1458726a523012c194528f8af60bac33e528d862a48462a38378a38317b48fd51b58616438a8d5c4eb064945561d580f107120092896c30b14320d341d68331070a2872882c60b0c8943d618690e381de10aa86bc0ef11dd261e19983748f3300f402084388f2b017c23147938cf619dc16b8603024e04144fc4791820200923c4c68122091e1e24e90e2836b04ac0da4781826a43d23bfc603130d1de624b91aa8eeb0114888476d8496435a390c40d0e411da624e92108277139c09d475d89aa46d23a9c1352381192609586488cf300748aa44ab82ea44b20a9c12b02a510b624e84aa82af04ac0ab41b9825a06e20ddc12d03750c3e181830e86230c0c188431386060c4a1ddc49f0775106620c842c8853106421444a9893a12a2250c4a10cf119ee250867a8cef128433b467f894219fa1e0c49f07810efe24f83be8773127c1dc43bd893e0ef2366c7530d991aae3c086aa8d631e4c35846a98f261aa2392c7930e491b863c986e08eb31e4c3b647358efe1cd2365c77f0d95036e3c480da8eaf1e243c347338f2a1cca246c79909191c263cc87088dfb1e6437e47138e261de23a3c7130ed11cae389872a8d771d1c35d44b18f2212c2352c7910d491d163c8877489631d5c25846d18eba12c2358c759096112363a2848c81b71b4406d40078d62001a355c6ab000d4a2e27d815982560562251c49d09454a1e23984a5893a129293fc01b046d49f62eb80e104ca08d28ffc47b23fd19f6250867ca4f717f487451f7826e) (ReplayFast.packedGroup 6 0x102c87c52a785de1a62949c6070c8d4a1634d86512507181c34845dd84561772940c53d09a148be2ef920ca4270e141ef51fd89e6465a8f5c5fd245d435e39d874e944f0ccc2094a25881e0ea4510c4930ce1287e185839c943313fc2cf497992f210624f4c047065123be2ed90d48fbb4ba43ce449d812a02da246c40d25c910de954841880f328844778437143211dc24e83e1085a01e42468a2525021f7450f88ef086e286423b8075093a0f843a687570e5e474408580e50fbe18723eeca21091a1f74512448d891a27a49398a1e93d3123424e83e113d2288250ec1050c260bcc1414a1b8616039421c49f981ca042a3efc4770bbe10f418587928fbb23bc8f5849c8877124c1d7443780f2123424e83e111de10342078a21143a286c2398383093212943a4874d130a1cdc8eb91d121ae289421b8a1f08760394087844901f20eec4fc80b9259d10ee23d84730fba1f7c900843b144e1944941912f0d2a27e416b82f101f24b1221bd0d7086e2892871c15f0c2a144286bca2100f211fc8714437893a28848f588ee819f182c3234079891a12741f088ef144211cc21687490e9a1d548eb91d10d9e435c50f86a1144a01e450c807525c227e496780b9019e028c8fe80e5086d47f620e811f0cca19a424a843d078e0e842084079891a1a84512869d144e17e424e90d7143e10741f088ef144211cc216874d23a21d5c2e385c100f21f743ef847b04a2187421d85df01ca046407991fb0ce2043c8ba835506ca49b407b84630a1a06928aac0410105435e24e8a2107c223bc24686a121ad450630982f30d31435e92e8a2494130b4c32b866e8f130bc432e8692891b12741f0807911de288423987891432105420b8075070a4a145128a0921ae113c228847d092a287c32a8651092e1234252874b0eaa1494367914125a619041ef85310b39435e86b91fd143d435e4778473093a0f8403c87dd0fbe125c24684a50e9614948a086410c8614c429e8459144749b424a4a09893a1e2420a88ef143201d49428a25082e0e14510847307c21a6c2168a270e921d2c3a687550e9e475c292872f23a21b3c3be9141225a4b4c50f848d1412113c2288455092a0f7c093864b0aee0b5c33d4a099446125432b8a0924c627e430581050c8a118c28992129447288c22c84570c8a0f7c28985770b651e264778a21093a0f84949878911de2884239849d07c2438c5129281085a1d343ab90d7143e18742ef915524014a16510849d07c223bc239842d0eaa1b3c3a691d10e92475c95351eb87c24972871c49d07c201e43ee87df0a8e438c320863f091a182450f8251249a49b494250e3893a0f842f690e3143d1e264778a2108e612741f0842d0e9a1d548e886cf26161e2403691eb0d464b844fc922b01a547ae24e83e111de11cc216874d23a21d2c2928079228247aa985ca21093a0f84477929388fe11ec5128a1f24bb11cc07792b28f13288424e83e111de11cc216874d23a21d5c3a491d70e961e242098a1b0666126492e8a250d46194498589f901f249ec92d810f0bbe144c072837b24020c2c9498a1ea6174b3c179861325330f3434c52938a4a1794214525d893a28841f088ef08e610b43a585250e92475c03c869b2282289c0c489f924c628248dac2d321f51e26510849d07c223bc239842d0e9e1df43a585250e921cdc5118409143a1e243518651253249741bd8315143e125c8da525d8a2649742d94789944212741f088ef08e610b43a5852500f21f743ef914123fe1e242468a1e8f13151c949864506aa0c5c1d0846108b21e22984c57b0cf54c1e087930588961872981c04100760ec2980c6d502154bf639b91d725f94bfe1c383a8a5fb0ee497dc4890ced4be686c80b6a5ef134497ac38b0b1e0f5a978c55509aa1484976c57125d71d643b152e98e760ef2971c5f90ced4b7e15b84949aab4b846aa925aa5af00f404152d5815e4b8a87ac09b227d187e9708d5524f512764778a2108e6127450c80750806187c50d84990ed21d243a6875523ae1cbc8e886cf21ea287c8968a25254f4b844fc92d3259d43d624c87690e9a4744397840311de01d4239830d0f270d3422481108c3f187c510849d1432100c477847321ea287c9398a25085a286420188ef00ea11cc3a4874d0eaa475c8e886cf25be4b844fc8793259d49ce35091fda49a17b48aac1190ce543d620188ef00ea11cc24b87690e921d348eb91d113d2289497089f9259e02e48fe49e980f21a842a190e28c3f288424e8a19080623bc03a84731446187c50d84990ed21d2c3a685250eae1cbc8e890f5143e44b4512851513d144b623e924d0bda03948fd810d061631b6224834c931700ec05b80130105187e5118a21093a286420188ef00ea11cc30f8a1f1316289428a842d0e9a1d5c39791d113d30d4c1a8830b0892111c086861b01ca4a9a4c5c61f143e23bc24e8a1900ea28842018473085a11f492685ed0e9a045c8fd872f22591e4e05c8059019e020c05180410761187e5108497093a286420188ef00ea1da43a5852508e646d43aa86cf01aa028c1d8449d91de288423980790f2628944f4854522aa286c1fe8499094a1d243a6873723a24b5450f841d08f6262c24e927306fa118c03686130216289c072843a893b23bc5128473093a27e414880f90bfa4b84636861f0899)))) (q (q (ReplayFast.packedGroup 6 0x193c1dc546b8fe61fec172881a8fe70b6c16c87f2a8d311cc23688b6a8cf02d41d752b388e24acaa32c59d07bd518e0c78146a7c74f8c463546180e61b5aa2fc1391b5e076c6c9545d83a23f72a2dd3db03dd5166184841f28af195c24a489988165152443c3e1269a515444c83e507ea221a44cc89907d62212a2ac30506120ea2904c6511e9b0c2420f84948e6b1cd43a74ef186120c1c9044cd799ae344477881711e994d3618283072699514e0c8943aa8a311f421c544f820a0a1a788d0271e2208ec827544d9156225c18688c28ea7025c3a949878d3e4a0a245c40d130d0a9e21a832a854b0a9c24582a4a50314c4940544b8012004c05b5449969a0fe45a0543f8382070c005943ea88f04dc09a82be895704ac255544580ba0202a21c2ff232219f2a20c135038e131c012543f896a051aa1ec097038150ee2769439808a051aa1bc50502cd50d62768197007e051aa19c7450ec150c61b88084a85f155c0dc542da2761ca2a15c50b02cd50a60318164a84f15542b850f1876a43c2a10c5052841509602e8164a8470174150c50502d10a7e14f82a0a84305a400c84d0a82b0154a0a541f896a0722a0ec18300ba142c0b441ff83fe024c0dc541b80aa056297ec5f925f9506627c8520a82f015c104941589fa055a37ad1350dea1ca2a07c55f281d504e2dd85a0a823026c2d1533188ce4cc2a07c50b0b49503629087470de1502e2d385a084b7142c8c6425984b6112c12c540982ee341a043c47f010d501e01590d2a80b1384a00914f0ae1500e27c84db2752500601890d2a7ff0d948b94ea3a7fe3a8c1238ef8a7ff08f411d8e7ca7fb160433d53fb86620fac1dd53f98afa0fbc1de53f7913a226c01253f581c209d411a51c188fa47029f9c59306720f5a9f8c38508160c841d453ef818202829f6c46f08594bf6237833107d6160421692fd0e914c263279308a7d7018c93753e9816a047a1dcc3ef0af210fc33b8441088e129486b83b8887f1e743cf873b23f20ee421f84a4a7cf370c77781dd1fd94f6e0e181c9012e07da7adc04109d60dac19447438bf21d0a771cf0d1a5605c47ad4ecd8efa1d3a675c4ef0ce5335e66b817702e633aa66bcecd19ad36de6ec90d51afd36be6db8ee31b5e07446c54ee383ae4f6a6dbcdf51e3a073c7d44d939b26074c0ec8ee29b2736dc0e68d92a7cb075c84653e39196145444653e1853a3ec2958c46725614f7e06a93dd8d9e1d529edc1dd1db54f660229152a6cb08848154f9184863b2a780d3650c413b5e2af81c29d9b05d47664ddb831e454a6d5c22115e1361e6d58d8703a2073c6ed4d879e02075c6c34dab9f223b5c0ee8daaa7af40a4751824d1df14f561fe840712b54f4e2389274a7a317c433553cf877a120c25253558a8a4d529e3c45f01fe040c9e383d8a79b126425253cb89320fec25253c981864f1e0608024a3df11cc2018075085a47bc97053c58e9a43729e1c049009a10e29e0c4c1098e167a951c4b50b3d49be0b686110a161a6291ec75723a249ba90fc47108024a8c90f428188f647fc91e85df01ca0a029dfc47b26a94ef623c810ea4df11e4937927aa77712241dc526fa4de043a140c5fd05014ee62a2837c8e8718743a18676a76f143c0b653b5882a4ec420953b3a1de049c22f810307b20e3401253b188f648f29d7c0e300494b1e2c0833107064b1c33f48ef857a23bc15c53ad93061a5a9d5c09501894ea629093a78e8e1ba29d2c64f269d4e8e24983a8a743136c86991c502ad4e7e26285f2a6ef17e49bb539d8c0609729cdd319061d4e660ee8e9ca72f0f34209539587ca4e4e1c183bca57f040c95f539180ea042a753c23b1d4d4e3e0e681d11fd94e3625f85f2a2cf00248b3538b80924e262789174a70f002c00d80f4a6ff11c49bf53858096465a9c1c48524e94e0633e91d909494dfe235847912cd4df624d841886b70db41ad84628a07140c2808462a6f7125c20c496b92d611cc5e2537989d219ca902c4090755410e8219379240a40d29bcc23f04863c8a821cf412086427a9a7d34f09494dde24b8978a6eb03e49115373a3e243729b8c0f9021d4dbe06f80f4a6db195c15d536b8bca126c4bc5369861a10aa9b3c61d26cb466425253638bf217f4491536188f21d5c8e886210896043a9afc5d921a94d762eb90d4a6b70aec88e82b8a6b3195c15f50438476410a9abc1bf09a11c1e38387a0850303e4140533585ce180c99a5355866610341be5353880e12a2991d32324e94d4618e80f323154d3e3cb8748a69b11fc2a08374a697002c04153498bbe19ca9a3c57b0cf94d162bd85b28ebf026c01240078ebe01bc0035343879a10529a0c08b0312282a99fc64f05d2128299ec14d03514cee077810ea673177c3ab927aa66f025c0e253358442043c12e89850da54cce02e834e94530ff42018a28a663125c252532f88c2049a984c2e926114cb624a82bd2657158c04f81c4a65301148ba53278bf21872992c5330a7e1342991d19924f54c8632e82baa63f02bc08f531d8a8e191a98dc0730ea14c6639586e89d4340142138ea0a62f150c32053158b32165c268531387120eba988d1f924e94c3e32e8698a61b11741be530b86660f5a974d1f909514b960238326a5a7011c277832aa59f0cc494b52c5892e119c1fa830d25814aa621d8670a1f3) (ReplayFast.packedGroup 6 0x4a52510c3b1075a10d4510559d870a55541ef559b880e0fc45745599858e0bf2aadc38508160eb2909c577065e484a551d58115454a8620180752541188e23885152af610043a6955b0c45565eac08a6cab2b039496055938e4a1d8a90bc075242d564605a81f709e60eba7c0c29b1f01563e03b8350ab1b0e14204930aaaff0e1405a866f0ce60eb4204957eab1701d4069521ba7e6486aabfc4932afe047aac4c40b070a4fcc19992f524360c5c87c521b89a2445c90d473586425622390c3850e410e7639a839cab130e1c4c155878452038a1a5c5e5069556162c08a80ab070ce423153778bca4dda21fc499087d499e3279266a4b7145c92d53d18ca21a749e89475a8ea1a4aac0c49701de1794a5e52a78c264a9aabfc3af054f012c153557d8e3a47e49f6557b880210b2aafc7832abe1e32abcc7130de155de21c92bb240155d6988871ca4cf17e493355738092454aab7c4712add55c68ee90e4aadf1c5438e955fa3ae47e4aaf556d826e04cc1444ecd9d9a16ca28dc5f90a3651daab5c5450d4555a614a819b06f917762f485dcaacf0574a435565826e04d415c55638092533250fc383143d55866e081d71ef11bce03286f2aabf4e0c94652e5874e4b92aaec40301a9556e0729360aab3490c1805557a1b20e42967c3e3259d555622b8494aaa70c549d892d5a5aa53ee9a894fb2945554605a83aca6cf11c49b35239a4721e3a982c443260954e6221953886970fdc1a5554f85ae0bfa1a5c49b061a14541a5554daa7e1252724caa70b2a2a8268bcdd31a2e031c724554b8c2a050aaa4c60f08c5551e0f394d0aa8b0b3c08f434b88ea0d2aaa1c2d52a415506169811e8e83018c0d244298e3e43b21a5c4290e8214942a8878506954496892861caa7f1974a5a953d857a54ee2b18390a2130fa488455398eae4c127eac2bd03c63f52a9bc26508c554d638c8300a37f0c1c8df553387f20352a98d26d0cdd54be0cd8294aa5b1c6417f552b815a1e42a94c6130d21549e8948780aa3f195c169951eaa4b17c433855238bfa11e438a8719130a1d5c8e8825d24f6091408755218ca2547e34e866eaa3b53f424a551b8bbe457aa8cc01502ba041c8ac8288aa2f0114a6654fb8f2253ea751cea31e0e407c1208eaeaa2b123c1ef551382da0ce428583deaa23142c0d4550f8a1e05aaa86c4b909821522a32c4c1060e131c1849464aa1741ac6f3839b20b925e62358978aa130f7c2dd83d8aa0f07ac6ed5505850e09fc3078236a3fb01348fe55038092466aa80c0df046d53fe0b2816700ce143a3ccc3650f320ca2a7ec09f039153ee19b913ca9f3452c24a54f784763c4aa7ac47b23f5058e09b822902c553ce28a90c2a9e33f4c11e8fc8a9df114c22a82849aab01cc28b8d54a5570d8c95554ed8cba0af2a75c3c7092953a602480f4a9cf114c22a8282a9cb0cdc03e837aa9c7016404054e1a0a2091c78954df83c65342a6ec4ef008e465a13ac27704ea118aa6dc6130d2d53662358475170d10fe1c183e50b0210fc33e54d7866e0df29aac47b26a9535689e860f09a1534e1f293cca9a3025c05b54cf837a0af2a66c4f1233552ce8af94b2a997376c79154c9835e3e2aa62c2471e69530605f8e6ca8e701d4559536b8b4a17429a7c2e9269d4c8e1fe934e8daf2d9c4a0932308e212645a183f5094a1d348e8807513f22d0c24c83f500ea4dac5b08471094a1d348e8872f0eae1b5c3ef9304a6d711c424c83f5094a1d34397830d069a112436b532396ce11c44a0947315964c8c07294bea64717f4238849926d62d848af85df264551ce5b38471093225041c9861924ea1d248eb94c124ae03945b094bd0bbe51cc08c94c4a8e7195c90682ed28e61a8ca63c613240553165818a8129862dbc2fc933ea987194433854c1820a11c424c887710ea0e4c93a92570e9a2d843ab915f2316177c277861d0bea17e489e8b6f066a0bcc93694730d3152fe07c9372a97b11c493a874d0eae47449834a2786f6289c1bc54bb8bfa1872a5cc30d2169149e1fa830d0a4e1292a5bc3db07be0ccc20b54b58cba44a415e54b3a2e610f2a58c3fd279952be0d782aaa4af4dac2259256a95b17e42bd944385c6510aa55c57d272552a617f924704b9529e1658300a94b08dc14452578936495aa51c0f101e60092a50c2dd24e251daa4fc4790c415276779938f1f09526e8268f9d053a4092a4cc5fd0bf22b3aa4bce5d1c52073471d5495838e12d48ba5493860e107c231404f832a0d8c0275491a002075c7bf548f828a13c4335548d871a0282a45c13702660a12a44cfe71fe2109c74d5487866e01aaa42c37d06ee13ac8cb548380b200ec04254819f7a40fc14e9090a45b11ac916547f8cfa489c9c9539f896a4e7aa3ec6130c1a08d29b5c47901de4daa9b4c49b26d150860999420a80b0774a02537788e24dda958c4790ef5187e23c861e9aab11e46aa528f8c064a3a4b5c4972561106e9bf896a81b7106c06d42a789de0a9a999c18326654fbe1c693ee9bb700fc6ed547b8136070209dc129027506de09a81b6a8f3176426284bf0b3e176c34c52c188ce125c960425188f60942a3bc64f05ba4a329ddc579277619eaa3ac6110c1a481c8f18694a27b107489e5473820a049ca38c41d28df1254979c09d25e551b602f8359067d4fee1c193fa8773)) (q (ReplayFast.packedGroup 6 0xc2c03683e1068a2b5c23f9211051a190aab8d5712cad5a8e57795cb24195a865658aef0d36439457b87550e3e5a8417f8acaacaf0b14b2b4f039596247c5778473105a20bc2f6924d01ca5a8c34d8af72d4a19c4325865715760b1416e8f02ad4b2b2c16182d315760b743278f0391ba3c0c17d56a3a38217b423e86430c7e0a342758531094d5a861718a5e8abb15741c8552da3a254b2b4fc6cd0e395a7623f9276ad370ba42c0864f0cfd5a661e685a0ad2f26744d882e913c157fe26c95fead2b197417882bc800b13f42ac81fd000944d68c3916b226a12bc3244fb39f660d1c67f4f2b868e3caab49c6a11d555a4617891c6ad1f0c541d4568da13a3eb40fe8f6cad17573486a85db09295a26ae68494ad0f0b6cacc5685a4d649d24bcc5e512f15a0e16d89ee803b005c00e80c4ad03108411b567f813a0312b3ec68321b259d424a515da2ba02aab3dc1d71da959e61ae805f067d59de15181f904ae2952ad6c463221a56b2b3ad10d078a0e42b39c5f9245959c62e38218abef0b8c16e89e6a9c355bc17e454d8a9a152c3058cb2a1cf5384873908b0b524232a70d08f212a16bc84c538f9dde4e3c7bd450188fa14023b6d5f70eda538277cc2491df159be11f9028acdb3c1c121901eacd706448b65669a99e0092b33c58f26155996015941b238a434a73dc18d1cf5598e0f48ddaacc300f40cc94e2acbf0abc11b565d89c20774a0047dd8b0202fc3ee8676acb7181486a5659aaea0bf2988c4412621595e16e82fa8783111c1e052cda59a1342b2ac06902d1140633686410c86140493656538bf22372ae0d09b1e4607447d6526788e6570417d51a781ba03d2819c2d312f53c868b380c49e07112c9224efb989e1a2c62e4ec185aa0862755c65705a219ba752c2e924cd3a168d3864883ff155c0ff4e7f872a0d14187416b88aa09bc0b54e7b83d205126adc0910377155c0dd416b9ab605ac03384629b5f39ec6d78ea5049208ec7554e7b9cf639fc79082451df539fe11e824b1e0539ee73d8e7f047e3a12752cdaf1d4a090c7604daf849a091c12090329b27004c00580809b0736bc6c981df03aa360ab28c5ab284d18f631e836d0a9d00160ab80050371593e23b9224ac9b1d248eb9308ac9701649d55301a6024da28e1c1d123851a46328946f0d2159261308230ac8f3aec120902aac8b58e45138416ac87590cb228e87047a3c12b22c24704763ab2b21cf231d86090481a56419a860d1c844563f803e004405b563d803a003c05b563b89de27a2b1cc47f082d58de1c583deac6b005400d80c4ac6715e497d563183de19c487d865503913c062388f00ac5f45148cd84ed06f558b63c3962ba7ba03428ccc65d12fa0e1422c83ad079a4c3a251c4710a2a128c8cc861aac53404c2d6900cac4f175c1195551870a102caa856258ca21a74897562389aa13ec1a485af0a41588626c84ab061e1c94376561f83320202b08c09b03914f9e9f39610ac3b0bc4aa6c65d2a99586ea37932e8887110c2248350a7d7197490190f5057949be93793eb0206049aa7bc561038d40a681494f720a157be1f895eeac33585c8ec94768f2f112c3cb561788e210b297dc73723ae4bea4c3c5950ca2261ab0ac03f0291584e73e82451e254f9eb098dcd03b24f9ab09c1db03ba370ab08cef31b0a077c9f3560f8ac2070ab06c6510cd54d1e1719346ab17100cac5560b85be0bfab04c6130d314bee1df83bd088e4beaa21c5812885581e0068009046a12fc0b5560586061bb439286a9014a0c3ab01c00d00160abc0f281c7098a08dab00c02909aa0e6caffc347061d57f615985a2abf708c41198015097e05b2afcd2e9251d57de7578eb9049239f2afac98126a54cb6169932cabe703e4a9182faa65b195c99655f185a60af29adc0af016a4d6aa7ec2d50ce152ae1f394aaa6f7119c9bd54d988e253629b4c46926d146e62b194fca36f09cc15991b723720722983c479260d4b1e1f192c6886f11b421b46d987c61b62af7c40708062e02af6c3870ac957ae18a91c0abcf195c169944708b2182424a9459070e579aaf4d0ab215216a48535555870a195ca23840b2aaa43e433884ef2435579e8d08670abcb100c9f642cf859e4fa24b5c0ef12d5578e08f83a708715786a3c90d4a3e347c421647978f2e1c529c1d3830889577e1458644abbb1d2425455db8046004407a55d981be53a2aebd1f121bd1b7627686dcabab14bc32355d381de47c2ae8c309060a0eba0b1c22b02c5573e32b898cab9b108c2108234a98b531484853bb8cfa111c9dd55cb8bbe1de2ae4c63b08c5571e32b82d313195716886859cab8711f490052e9a5d21e7aadac4672b6931466288494aaab19842c7953f870a102caaa92b8a52b11c494a52a78ca2107424a82d3288e51641778613254e54fc2ee9525262957068ee842cab7f177c30e555f88e2557a830d061068e41baaddc5372b754a6e186929aaa8f0114aa34d4d818e3532adec24504b956ee29584d0ab730eb41d8838729fa07d40f98211228956de19e90e2ab6b177c9bd557f85aa55faad9d581165956c61f88b3cab5f100c2038b42ab5b14242cf55ab875e0ec41c28414ab533ba479f81d71b31569e25c84cb0be5569620783a8ab4710842f94a21823228821edc38507b55686203842cab3f1794a5d5295892e) (q (ReplayFast.packedGroup 6 0x4b1c3f494671141044635a8305238251a40884a5f8d6a0c148e0946905ba11fca498a5f2d8220aa52fc30523820b74327884324125b4452f879f23f2439421683ef1175297e93196cd14bd5b4623f8305060e221c2a0842d06f61d2403691d7088a0442459d2091166233c87287550e3e4824b67d0ed05b6204ab66c64f0af219eab65c887117522ce18291c1118522c618291c1116d22be0638d42915b0bcc8e347f38fe6219e179801f003204147894843a41222cc43388af28b2210c4589571115922c64339209116651644218305238252844584f13818a049a75cd3d71d7209047895615832e5852a49c60b020a524ab64c49108c5453e2aa84e10ade453ca034d899b1236b40e88de8ad8f58ac252458b95560b6c599458996ba15f454244af8b1212bc2c556c583d24622b61c4e90a995afe30586130d4546ee26b8347237556d60f09318ab3f0394ada499788d6567a46fd6bf11be01d44cb56bf80e601dc48253d38c9e4a348ec93d2a7070c148e0479ba8f208d2382c47305f61c5438c871d23ae47448fc9383021d10fe175843e85cf498c3cd870505ce5afa253c6a1094d5b06931879b0e0a5afe30190eaad7b03e4b5dc07508ee54b6a9681108f170b0c3374551a3a24c1a221c0750a2a1014910878b0f1a15446798442a46f01d491b52f9892a0e8c97c56b98c16150c1458646ad6f0a5412d8286a1d703e487552e180da4b828f6c30d23d94eee8eb87370af20fcc9dd56b585c25ace93782fead634d1c4f756af8c0619f2b56d46f261d46be8d7867aa38b4714a0347438af21d0a90ac4772429536e17994daad574f0c9c456a988ba181497b56a786e2105a3bfc0f90efd18363068232abff00b4aff525180ea0cc405f83ed01a649441df56a59e9238fc0fd8f7a8db30c3436c5301807a03d291bc0ef2601129e23e91c10bda48dc31f84eb094d5a8e23980f90ef55a86206930aa6370ff498d53cf88e601cc1f880bf01a61b1436587370e9e4f3aa02c3992809479e16c91e6aceb0e9c95549e989d627a2a87c46304e2543ab2bc4f90a421d848c381fd0955579e023912125f15786096809300a61a92aaec1cb2ab9574e0ba84fb068e00b426f9621095615aca0655c5808a56fe0e59152ab371d9c28e51bb806e46eaabec1cb2221056602a84fb02ea0562aaec4ed2651548e0e5803f22a553560e58ddaa95f016c04054638db615b29bdc0470652457c8cb531d83320a5298cc03f28c54b0e22e863ea5270d0404142b18562490e2ed8236a43711b48e1c0f92277574c8724ba189c244ec8e145d98bb22eba455c075080a145417f87190e5e4744221c4432c9d176654f895f08f222ac4549243085a437caf290e507c20fc45d98b7b17522e8423d8251083a0ccc97a85d916420b6c16295f315ca0414aa594d48bb3257c92195e516f611e421683f117420ccc86f8bb307c24bd48728ba904a24d4445588a90cae0b4c90d838d257e44f4949812705760af406194710bb2528cadd954129be1732949c95f05ae0bb417f8ae524df03e4a9152438e9a474439787572b022ea49218b7b00ea100cb2787df2609490e23d841d0eaa1c7c3a691d10eae2d4c23c88ab1152490c07293bd26e24c1c07b8ae50bbe529caa591fb14720c6c93694fca4871d343ab8b5322be462c2ef84ef24f643a457285f5088e11ec20e87550e3e1d2439b88ab11520414aa7954b24ee049c5d080b907e20eec1c08a22a47b03e491e5211858e52ba781c69b2525394e23f860b05164c7257bc4e706224c6409d407180c60312003c071000d2bd6a51924c95df4afc2314aed86620fb41df4ae98b024b0a244c64f0cf50f0624483c095c355bc17f4ad7aafa0bfa565c059069d2aee2fc934693f317b4335491fa486042a417c6070f111f7e4fc87de905b15dc33d4735ac5612a2321c64308b2297c3288495123e181c57a84790bea20b44178aef2b022bb439a85df0be243a44c1878d071647e4acd842c8e6b2bbc48f864314be181c57a8acb2b022bb456b8abb058a1164328849508a620b441791fb15d21cd45704ae99302437256bca5f105a190c41784590ca2125416996950ac6260c17893210c0e2bd448f860d08a64354ac08aed0be2480252fcaef15ee190c2fa8acb1ca62bd47818a5f2bce2aec16e864f09421e7c8fc90e527da2bb4af58ad694bf190c3048acb0bea1164416882f15c2126425487490eaa475c38f8ae914be0b8c99f82fd09422aec161864b092a0e2c8d090fa95d32b8456586430bea2ba452f82e3087d3c0e321860907c2190c22e845907fa566c57095c52571394e57b86190d46394c2388acb0c8617d4b0b96190e9a2aec3ab95bf2419394eacd83e10c86394c1fe8ae09ca7117422c92b912fa141c3298616940701d4aae46439596190c57a8a0315ee1a8ca508a091575280e7298aef123e2b2c3218af52b022bb420e865112fa566cb0b87550e3e0c0417f94a705860b1416b8a0315764c84af093e89ca72bbc48f8acb0c862bd4ac08aed083a0a4457083fd0f0e1d5438f830105fe529c16182c505ae280c55d865714be125415e82e3037a2bdc987926f28de59d472982051eb1190e5658aef123e3c0c57680ef2d425a8c55d82c52ae22bdc328869305ae0bdc48f80ef092e11cc38b87190e3a14948e891f926f610ac08593310bbe) (ReplayFast.packedGroup 6 0x4f8c32891c70d360b5c3c582fca8cb02e4ac587a6a8bf202c40484070ff6585c3aa871f058a0c043fd5453868e0c42038c095079a01c2975c4d509f21d749758520a87f16fc9cb416b88c205aa9f5c2f127d54fee016962088d70fdc23552a188ee4a82963c039258d4c6e0f2943ea44f126498d4af780722bda73fc4df1cfd0ee624c83b88cbf0e2cb3345dd8cbe1772083c107244d4f8ea328110a5e7123c97953d583d6514a04fc09f2a753bc67788110a7972264088521788ea485a896c47722594a6e2af951c88d711ac94d53c1913255529b9c47326e54e6e23994be809f067c027534f88de55ea973c2d527d1177630785dca44f01f4ab34aeda44e2bb28cac16d00ce4652970c3fd2c594b6e8fc9352a59f02448ae52c789ce4e6c09d51dd89c2434a767cf0d02ea3b3a7c8c241048a3d02750cea12039327669981711e29210e7c88e86906f4f544b683ff12b11d0e5b9807512ad145627094068627137ca318312889b3d3c80a82091c890cfe082950486630d0419f411182220cc441b43eb8bfa03e42264331a8b2044441d88430a2a0cc423883eb24ea1d248eb9209193a215a1f5c471060a0c242428499092e210442391ff2b4a48242ef884f0e86215a198c7ad107e0fac9f6874d23a21cbc3ab833108e201d4950834d02164c1421387df108d32762fc87f711a71604171867c90cf51643fb45158a2a044441bd4591095205e239960b23ba4f2a3f0d2fb2bb91c1618687fc8a2b145438294590fc11fce26c92da8fc34824088883b0222210424c884307e21eb4943874923ae215c3f086a1060a470442387f3102e524c23f883f082252e23f9d1d50c963d323f0c111060a0044183801908261fcc41f847f06ee0dd42a380808f9f11fc1bd47058a2a5164088884307e21f843f9883f0e0a1d348e887ad08e611fc18283072926205cb5187cf0a8e4b841bd47f390860fc41a084150222213c421801f00321fdc06293c125cd1f8608888430fc220fc41b87f30f5920de1f88705860a1c123f9c7550d9e562c05f87f68fc3103c9a64705a6624704423459b80e6034a28ac11128b2214a14fc5f908e2193c9a741118b360a7c08892c72942219c467429f82224b1c421851502224b1c42183f12c320a7c96792c7022211c442183ef085a1d5438f87d910ce204a14fc843258e0a7c088859b0e0a11c418283092c4a5694a5085d929a61d5438f96ce8fb30b6c17f470582224b1c42187d90e0a233a3ecd6250b351c162fc94431011166e963859b10561efc34ac2d924125b04467459b82224b1c42185158a2a0fc4b0c9209106d14561f882d90bfa11c421696190e921d344c2875723a252ec3e580f92b7a4dc2088c111258e232c421829f0a2a22fc872874923ae482446d864f05ba4ff4407451591961f1c28a80e5058a482446d82dd0e091456182918a853f4b1c0888843053e166c28a88cb112611bc34a957a8a2b4b1c14f85150fe6210c088859b08e20fbc21688430222166c3a491d728ee1f643e5d2090f951f6631192e88b37223c46988c707d658649674515a58e0a7c3ec81112a1a210c26384c1193a222445d85152412166c35187e111853276963829f0fb2210c64e888d111e0fbc998874923ae51dc974d209112d3276963829f0fb2536408888430fe6125c1f584a50e92475ca3b8c9ca59f482446b4c9daa1a105490486a329e6235a3f9c111053e54349f19209098e13044638843119e166c35187e18af243323ecc1111086232c46988bf07de4cc434ac74923ae297c90488da893f3cfc70c81cf1f890a7e963811110860a7c449888d08e2482444b82dd28ee1e7c3d091f90e3e534c44292252b321f8214fd2e90fb2210c1c992c70222104423794d30e921cdc9fd829f017e203a14fc46f29a61d248eb94770e6e4fec2658023017e204c23794d30e921cdc1f58383259e15dc3aa871f09320a5c24f86510d3a327434a952905ae08e481f829f05f51f6642192e907d64b1c08887d9114e586490485d88fb34ba442183eb08de4b1c91287d9022210b43aa871f2d0e203cb0c95990fe6204a3ecc84307d61f6416d8ad6a7af0b6c90852e990864b1c1f687bf00ea202416d80bf01a65a7c17f52c7822221fc42188732412220c1f896170e92475c3fd864f0bf2160433b5225860a0c24a334527817e034a088d20902210ee6233852682230ee408888728773044444181110f62008c0088305238203d4421811110d60fc4998874d23a2125c2398023052e132c11b8011097203bc4b585df07720b548ba8eb9021e042c07c807310360a2c3e943b980460a5c2658237002212e46d7917527d219cc43186a107060ee443b4eb99d724f5c12196129b07517c6c14ef9a0523be4b364887a5d2498a088c88702221efa52fc2dd2d99221e904811110860c148e087cb0f72193c16e888726621d248eb93fd0f4d221e42183ef110e1f0a459c305238222ea088c305238222cc16e864f108651a408887a10eaa4ff493196cd14be4894415888d08fe524a912c30523824394b65842c94bf0c148e09469108620241f5842c82231ad44218305238222cc16e864f14be0444912888921ca1d248eb93fd0ff9489618291c1108651a416e864f07d610b43a491d7088a4892088c8b314be1c7c421888d00ea0444225880905ba193c18283092d0e))))) (q (q (q (ReplayFast.packedGroup 6 0x174ab16d55f264d58ae6558d9d02ea372ab10ce3d011e3702a78d4f11d31529625f861529493de67bc8eecac3711c42525529a22254a2b01cd7d03ae3a728bbc1c3038212d48bb527fa4fe580c8ba5529ad5647ea6c2d5291b0a0774b3d4d859b0a07446d45613ac8e3c52294c529234157ee83b8ebb9d76093478a527f896a12dc93f81c6abbb13c499455bda296070c702939ea8bb05fc8b64f79a8ba3de2893c407224e437aaddc4072c56437aad2c1ad041955ee20385b4aaf3476494751a5897e46928e7c2b9239e0af24e6c40707fa2732ab3c0492a0212dc8cd556189261a341ef51e9849652ea574c0bf15d147968f291e8aaab194434d866eaa533bcc7c281cf1b9952a616f94a8aa1b137c97294d98db615ca6ffcddd1e0a073c7c94db19bfe36c476e81d71b1936c60ee81d11b6137fe6ff8f25039e3ebaa5acd8903ae077476c5427838652d40e2540d88b2586a9ecd46f024d47a623f86070d3e47a23c9c4770e5e47443c953ad85e24c82988c059079a4a62978c5a9284d4b9626f8033061d4b662d492f0a533026c06251e389b605dc86941b98ab207f40dc519588fa118a135c26b08c5152e27681910a9545f623f8376a1773ee470481cf1e5d106e20d937f08ce11b44b74d359a6a33ec1518d1a9de313ec7424c998eda54044004c47a0fe311c81a4c498cb2196c8f193ac988f0a8c7d64c4382be0a1a620c4eb09d247ea61fc50f232930f603193b698771c2438a4c3988465a0261bc221203d30d632782dd05f62374988871c872f0e5c85d8c98933f0b744cf4c1b86ca4b62606cc17194a109c6494397872e3bc25f5d40d25152dce0ca81488a3f30d428f8c1b17d6147c60d8b7303d2124421084231872303411b823504c20af2606c51f18362dcc0f48c3b186e147c60d823d047e3034ab18c4697af558c08f4b738a3e306c5b991890a3e2fac60d4b738a3e306c6238b7317ae2fae0c68c3897af147cab98c1a96e7147c60d8c39031a2dcc62084ed287639ec08f4b73981a147c60d8c39031a454461e8427187e2f5c22b844f0a260d1c1bd8b7327b22faa5b9c41d1456123c05180a9075e2dca61fc51f1836376c28f8c1b185a07ac0f4811e985b00fc516c41d084603d228fc41d0846147c5169301181928b661f8035145a310426d851f187230d40cc80890682310c616817309f654a4374874723521482621c51f1872066422d942504d2049a61fcc3f188630d2622c5a7272d310e61c851f00b228b422781991b260224062848b043530fe61c851f00b20104b0f8c349807136c0b984fb0a4128b661c8c03181a28b41268c469807536428f48178682022228fcbd7189230fc28f80cb1805147e5eb851f186a1c446168171005654a437486b30dce472c6248c3f1872066c40b81cb0922123c210841f083a115c10d85b9188631141eb856509c239fcb28801d2b7630f41c991aa9893147c61a85c5065a30e228fcc3517ae00ac61c8c4109b605dca9486e90e8e45f41a0834925ca30fc5f580c72a1a300c62195610a3e13dc27d95551859147e24884590a3e312430c85c70d464a6420a55618b4e16a420a83cd188945f66208bd7005605dca9486e90e8e136cab08c3f22fa311427c85210b52310aab0cbd7005605dca9486e90e8e136c61a8c390196300c62185af2c46148461684f72aab06048c6517d986a16fc6208bd7005605dca9486e90e8e1b7c8c384db1872086c0c08c2d00aa13ec945852304aa45f2a94c817039630e486984e509b6311c5168c40a5cb10749724817902e0924aaa8c3aa9b310742119300a7f70d1c9fd4817902e536461d8c4303ba54a2516c421083a13a431985f2902f311c61c8c490c62310c2708421083a17cc27484ef2ac230f401c8c41186a30e403c8457089e022c869819903021b7c37386e917ae0dec616918723961aec3a3834709f612ac02a96652bfe28b403d88170a41558661c816f052955562108423048630dc1698236a5cb0d041a38349187a4b9461f553b8306508aa94c11b17d554762108423055a08daa86c0c7024a300a613d4d9184e075460d54d983b6073462154d3889e1252a5fc4fd282e52e6abc8586a8d751aca5c8da903aa370aa5cc1df03ae3deaa35cdcd1f0a074c7f65467aac23f72a32d56323f5517e27c802b02ee0d249d4d3a921a54f8e4078b52a7831e1caf28b72a69b171c20b50bb87363242814c2d327813be625984b50b393bc61cc8c92992f32441a38c9696ef100c2038b769c0b107424a4d5787fe101c5ba48139026381485a839921750f4622b83d10929204e40990c5072e3862409c39507363832407c5d91769202617f91910cf5201608b876c90032004b369028900359bc77c47fda29207d23fdc095023d1fde1cd92c6856b0ad424a47a78d4618b4338478b84e657ea382c8090e0a1fec3c5880f07c24824a2c88132c321fda3c5c1110f161c1420687fd0816200418291c1100a0c34350801100321e9c041886780ea354a382c705101251541fe88008e0b1e2c778881310121feca2a880109321c144078471094a1d248eb947710cd1c163c5945510020c148e086a1269a201438290b490170d1c6ab478b90ce2024405945f101e1e2c9f190df0f4d4f8e23f87fb0eaa1c7ca49946b05fd1e2ea2f880f10121fec40587fd269e1d5438f86cf28ca) (ReplayFast.packedGroup 6 0x4242b95d1b9233d31b603a84770e5e47446365729839643ec33894f71da95c9e0e5821884af095c52e45798af22a82b92c2030cf55c8e0fc8f7aae4301d403989b4ab0b5614b8fc57b0af229eaac2d58516b15a3e1c2968e8e0f1c1c3bf5707a22e5c1ab8ec2e905d62ae2636cc6d24291cfe307822b0e7d5c6e0618106879f0f3c231547f8b020fa405f947e87c702fc1f15719ac2a350ab8bc3bd05b62ae2b8ad5211425310e30a8c42ae2705740d2571185f6448c38c844b23a24ef2b87d0f92b1a556c9698670946734240638e3e877b0b6416f8a6e82a30fcc1de40fd82a203f22a4c57914650d6e1ad8548ae1b0e6c84d40fd81fa097ab75c5fd224946469a391912dd55c2e16f8900ae1317f491cd2390c395c1e9ab82bcae0b0b8c5385681870a560c511512385f6448c87452eb8b524baab3ac5072d014bc626a92f0a8a71364a2950f18b5a43c20b5c45b02d5588e0ba96228583197416051e38056478a972c39b25c939fe0168e7e8cbf011cb3a4591881a197a2c6d2850b1a16444c381112341581601496048a0317b42805217880a485ab2bc1752cad5aa630496a891a70b8c57043eb88f20faa2c5c8d30b1543c610190f092f303bc4bc52d989f24b6297bc61525ed5c0e8df837ca5ef117430792f6ae030ed4a5fc209297d5bfe32e926128de531ab7ec58f037e55a2ac1c6152b055bee1e5846287c70e0c1f14add860e0c2456e472792fa1c9ab7cc5f121f556965e695a517a14b762bd8a6c87c70f8c96e527185c249c2b7bd63521dd4e562df9090a3bf477c3c352b18c164ac2966c06507aa4a6286bd11725990f961f290d727295bd65379247a51e4644b05524591ba0bec2258441248949069239240a1af435c25456f387b20442b78c073123e450ab77c2e305ba29caad2c64f2dc529d62bd95a494c729d455f82db14c55bb617182e114b929d616f8a74add70b8c17e56e988aa118431f56e78a8211fc245531785164c5a469c2e32dcd0f06171858111a60f049fe52b1a5624982b2ad6550509446e284911aacab118c2879654adcf0b745374a7585b229d2b72c2e305c223fab71c57b05c646ba4bfc59512fd29865308abd05be29caaacd55926e15b860cd8185289d298616d82d914c1513e30982f3289d5b7e30982f32db95b66b6c9202adbb194434c50fd85e243f2997d32f0d2d5b6e3c496d985e24cba160c2f1058105260f7814903e55b5e0f7951703e5167e25f859eadab31f463f85af1901572e07295caa7f302fc9fc459f898a167ab56c2df154d5a6e284850b08c618ec143564d8e2e0bda934d26926e155d623c82df01f217f417f94a9224a1c648e8824526e155be17096bca93f193c8d7525b829e490492d46cd8d9a1e32398c57d07e602fc1de873101a14ac6b3f84628a2f145c958844b293d55a61c585648227145c089547581724b829fbd3d307ad10fe301843ea7a7124c15d53c1ad362bb62c080bf15d94c8627f864698933124a3a4c3b85b20b141108c3b05f12c662388b18a42357d417d8487090a30ea8bec2db05f930ee61d82a897530f340934ba7a3be4d4a461c8c3118200925d1c2e927a50b4616890fa97370b7c0a782ff0e2a1c744c291f9248249d25a5c24b264d2b761ef8110952f2cb41718a6c94670fbc97d4957a26607ba44ec3a703ed226eb2690de8e872d2c44e8b4b15ba1d0c5d48ba311365b5416182cb173649841768a33018603044ab8657152e11cc15d967f05c608a417f93f70e3a55bc05891f9174e55049e0842d009600f41f0917c95bb2a5c56e874317520bac5d18b4b12ae47962398cb3a4e20bfc5d2c4852ae92c6691495a08e872d2c3a1889d96320b1444d474392ae5a4432e8ba319662b74a63926101724bccb128ba5272e2274a3794d3080e449c6378c5300da55a43a14cb396965a445d385fd01f20bc444d82c32642087ca548a96913b0bc432e845f08ba115cb56812691372e8c54b96d716320b6c6598ba905fa1c5438e870923f24f0444d8ba708e249d4ad08487090a2e9490895431465226e44e889b23ca2e9486f8956adaf32cc5d489572a3e2e8c5d287cd8f9a0c02659cba319662b7417091df19662b74905848524ea11cc4ab4cb3adae2c6408282ed24c22e8cb6a8b9b152e0b8c17e94e10e3a195c1698ba723f20f4463c860b19664f02b6acba312ae11cc93080b907e210b43a496d525f55b5e16e96d717362e8c1f8926712ad5b5e3278ba324162b7416e864f23be4f040828a9729c246bc5d385770af611fc3058ba524ee123cb505271a4e24752b6ac581152d3646b6a96d71e36077c6c856d783b607746f956d59c1e3cdc0ec9092ada705cc67656d1813e0ad2b67d43d27cd59fe0328457092a0f44b3f53ed846a36ba0a4c04502910fd61fa93ecad9b350c7918177212d5b2e6fc909b03ae3eb2b60d1a10ce55aae0eb8d2cad3f3a647f082451f915a1e75c86692c255a162399684a96b0b8c3fa4d89a96a3e746c481cf1e1d3c062fe8f00ad031a3cb3dc5d50c2d3f3e1268fce9853302460f82451851580eb018e8ea93b4e24339538f88a2114c2884ef3860e0c241eb81109dab4e3ca4e8ef303aa3b52a4ed38f03b65272b37c0972cdb53dc33756678cae583a0e3c097038d5996b3283d6a58711449615665a1ea4cac1ec5647801653322e7c5cf09fe)) (q (ReplayFast.packedGroup 6 0x5214282816b227a321e13894fe987f011c2708d430a2a1ba435983fd080e537c6458570977b3c8c2708d4319120d141ca8e7f258e472c0b796cd02e21dc47b690532ca2141484e816b0b7250dc0b4826300d25b0c8214541818e397a0adc15b211230fc1a08df9213615041b280411eb62ef46438ff3223f063c8a250ff8122155c7618571005e458a643d097213642442d78df91e4607743b38f6d190e07dc2e98a34990f032472f818329c51d9e0b98c03274e59722a0d09b1fe6056c8448df9187e15046a1834119121d9c8488363212e13546438e5f287e42742d490f51f5a595c7b68179228943d60f08e5381361e02643c0c71bf11d9e6438df88a833fcc79181dd1a860d04643909106c6425cb6680c71cbe50fc84e85a92805056e7f9909b0a821d9c61f83411bf22ef40ad909106e2425ca6a92e523961dc426f86c325e2023c84e943f1cbd056e72981cb03ae4c647d684b502b6032472f4e53a5ca472c3b884df0d865944048808f213a3eb472f89eb83c243d22a0cdf9187e1d9c2a0909a8e5750fca0e8e5f1eda05cc89a86df02751b0e019915d061d150679184e700660d045de92e503ba4b1c8e5872b0ee21b0c0558091011e3eb472f89eb212215047f949eb86e24c4484b92f1213915060b78f2303ba2ef4b28909d283a414c7b68295043605cc2a090968ecf3fcc7298d431bf200cc61f83412136137c1cd92e523961cac3b386c313d6072c0eb8fad22b63db487f911f212e05d427d80c70a42397c2d490f52139447e2e28191042d43fe185966b06f127ae06380ab1cbe033404890911f5a50fc092915b03c2427483f8f6d040e27aa729cdf9187e0d0484d8f231a860e6c0ee92c72d9a05c47b68e49818e1c4472f4c3f987e3fca645c5571f5930fe61f8595011130fe6fc8c3f2136169c6a180cd212217142df909d212e350c645908922e63c8cb6681dd229d322e2aa84d50736518cb004c87819a350a61fcd431bf2105c5e3c0cd21212ef61cc839b21220d948444ba98f02025c6fc4aa1822e3b0a4bfc0951cbd22be1a084108b2b066482941b7941206da2c2c03b023d0fae1e6911e876f072c05b41b79fe60edc0db83eb0b16095a1f5c3eb16d62c041748257824a41fa0dbc257076e0facb8e8105024e165472f858512fe084455090910b7e427410182091f5a3db40db8183115e37e2550c0c9019637e44c58d4292ff5cf404490911a8616fc063909d1bf2080cba445859cbe02fc16b82fd0e2a475c2c28bbd164651dc327933f177646bc2fa91db04125cfa2cace5f169a24fc05f8b570b0a2d04ba180750422350cba280788b0b397c246840d237242447d680c9019607ec6fc8d430a3b4ccc7b643ebae3a29bc5558a7f05ba193c53f890b05fa594c38a87191552475c8e884a1089611041f58e530ef6266a1f5d6bb15190ede12b85a7076e0bcc86d94db20fe16541f5851d212250fc7f9451d8a3a0b6c58d83e91645147654c83e91c910fae5a68b5707d24e547f943b784ae43fc1db812520fe0ef4b8b8a5c876f3fcc87f83b71cbe0facb8b80bf0a3a258457396bd16fd147672f8595213a080c1048fad1eda46e41ef833b2a250fae5378a8d14ba2f1c48543b79cbe43fc4bf83410cea169c1db9717017e41fc591812320a60fac108818117523db40d782091f5a3b5c84e43eb95ce3224ba089d10c0e11fc0a78c3f1ed90ede2d38c87191629bc54c8a5d1542242c16c83e905fa424438a85bf0b8a426c84e90970aaa13541db84f907d61614a19851ca1ff24fc53f8b0115920b9483f81251cbe02fc5ab859512fe42745a09743041201d47f98f6d0306350a10ec1cb04392f1e16c96bc8ac34224b868df887ef1584b084257ae5e095c5d58ff3043608640e58bc721220fe41fb4bc784ae3fcc10c81cb0436105c1a083f79752414a12bcbc721220fdcad2833324ee095c2c58ff320fe086c72982fd024a1c5472f90ff07b2475c1c591b92e8e16747d6850b2e710fde1fb972cab4b095cb8e43f787ee355a93bc3ff16992f1e20b825719125c740828bc70c1658e493b4bc7ae3a105c19997310b160bf483f871523ae5d1cba595a51576414c136913d178e495c2ec55a5ab4a2cc2ba5c92f261225c2ba3caab14de51dc5545731ae3a105c199886f10e629fc5b5857b213a3be48d2866f0ce649b430a913d0be55c7617a907f265f162cba3971d14fd095e12b8bab1fe6086c10c81cb20a62ea41a083f92e612ea60b7819b033206340c090971a863c8c7b684db280e4e9c601425799122ea4303825721224cbc08282f329b6049c1ea846307fe11fcb96532f99124cbc5a68a992e5a5c5c23f907f024649da997c3ff2121095e5d486071912105cb1c9277020a048c090825697532ea4848973b05e641fc1ff8b4d16360b6c54c4ba9ae76196608296df05e62ea212bd07f024e4cbc72f90ef08c2040c2cc869302da19647b68239040a095c81a5749836e3eb22bcd7490af615e2ba4cbbd0afa2aaab97c41321225cbc5d583e917715cbe209909107fe5cbaba3cb3315e60b9455548e3926e01dc47157458152262c6fc574381125c846a157418526414ab9fc2691ed95cf604480cb1a855cee1489052ae7307ec7b6573781de11b49be5735a83a3db2b99d1b909295cc620b9090ae5f104c5ce83f321215cb620b8b75080a) (q (ReplayFast.packedGroup 6 0x165484b82171bf22f1c2ca909701563db40a38ff30072426c10b8df90a823fcc01c85bf028e426c2ca9097042e37e4014808d07263224b4c89eb1f5a455c35f86ad228e12acaff81f9211241fc1d0868d092902ae0a38ff30072426c2ca9097042e37e4046817904b61502046c595212e00e47f98f23011a5b340b99734811b051c7f980392136165484b82171bf200c40ee83932cba1b9c360875901563eb4046808f0b46397c1f59091019a350c02c930303fd0fae2df83eb2d32141c3c442178d763c8c0f582171bb6350a10bc6bb1e4607ac1c982171eda1af484896230ec61c94aff911121111af62df8218842f05e412d8e5f01964e5410b46bb89c63eb42ab839303a21aec6a1941d1eda05cca0e8f6d09f6138c7d681d10aae13547428e5f00b24eac1e690910b5e15c43b7914d23ba00d4761966120a51aee26a839323c61b9c37491cb0d6657fc2b890890b5e0e9c84845959fe600e42dc832d20a5138e2af815683ff587c82941b982de086a01ccff3213600e40e581b903fe3eb40e894ca83ff072c6ed81cb2136322479181dd175106e601c81cb213a426c7f981470726350c0ff84e31f5a075c6fc804527aa425c26a85a90b2a1aec0dc4595a7aa425c8a883a702f242447b6851d8692595a271cd4309c637e42a08ff3191243d20ffcf23213600e40e88fad03ba07fc6fc44e3991218f20dccd430a3a422201cd09d213615547f98147072600e484b84f90b524bc43b5876f22d61d148a386bd0b2a350c3958f6d09c63eb4b4687290372161c72f8091076601649d58df889c7063cada81e109e213cc84f908909c655cc761472b807e063c8ad8fad0e52538c72f45958d7a42740a3839325e21dc4360876f228e1d943b591871fe63224aff90890e563db40ba96230956505c848968d040e397c1d081e10b2a41fa395cff3028e0e4c0bc915b22a23eb40f58df9012200a405546bda13a051c1c992f10ee21b043b7914d0ed645ac8c38ff31e46478c6a186bd1f5a1ca472f87591bf21cac7b6817300091d6601891bc8e57060c02c93ab2b1a520a35ec14707264bc43b7914d1e46478c6a187710d821d943b591870b521af47b681731806505c09d83411cbe422402c91548d7b3c8c8f18d431fe6051c1c98183099250940ab8df9006202ac04790531cbe098cb30964282af078c99b4039a13600e4b8c8ff327aa37e484e8147072600a435e819103c245b201cd09b213a3fcc0a383931e46055c6a180391bf200c439586bd9f5a024405586bd22d61ca4a178e5f0e225a32395c1471fe6427484d81571a8600e46fc819d0e56397c06487588e57067402c92992b1a022201cc19d1e4613841c9872b1f5a00e472f87290df61accb288759a1221b6e1b880888073138402c94830eea0d041b590912112594401c86db061d1cae64481e30c7b025c3c041579e46138484e81571bf21cac31e8f6c8e5705c4a0386df230e5054a0b820704af095c72f463d9c923fca0abc4e1213a3fcc0a3863d1f5a1cac7b6968d00aa05c427e91c502ad1cae1c987111cbe2e84394463d9fe6078c31e8f6d02e2322c045463d812e3fcc0f18147030a0704a1b905304d2098c9ad417d82fa02022cac2b528f51476b2095ff2b2645720dbc36322e505ae031929882b7136c27d8c030ec21d8c8c386e102ae0004869414782b606dc0a38ff32a0e426c791816b0a3a3c8c2ca909102de00eca6f8fad03a213842ab8f5b211200e41ca863d06825364187463d9eb642241ca803b29be3eb42ab85752906169c2dc8e5f0ae250b484e459595ee147684b81730a3909c6138846282d7426c01d94df1f5a0744270872b212205ac84b85af0c7a0d042ca89cd0b9250747b68c030ec61d64879463da12e424484d803b29be3eb42ab8a290aea08442e49483283a18f472f416b833a27342d3816a8e5700eca6f8fad03a213842ab8af7212e25fc1a0836521121cac09d909d0dd21d1c8ae497f95ee425c01d94df1f5a105c2df909d09f225fca4180851cbe01747428f6c92ff00eca6f8fad030608447b680b71d0a25fa57bc5c52d4d2a86a57808506ba0dbca874775807650c22bac3fd16ed05ae2708f5b211204ec1ca85750dd1051e0ad816b008a3fcc0f581470d7705bc8a941479a86426c9ea909703d60114a6f80b71f5a02542ab8e5f0d76051c7b681fb2ba61dd4844414783d6011405b801302f2051c4f4c4b302d11aee04581790c7b3bc47b6416b82b606dc7f9909b1e4605ac0e88fad03ff025c0e58c890f0105ae79184e11a8632244f4909102d6145435d86df0dd2197c023916b0d661d1c84b94df1f5a18f41a0835522ba42742df943f0826397c1e2913503fe3db483f850b22161254ab0859c8c7b424420b85a721e505ae7918d43191205bcb6681710b8a3db48298413082e141431e816b0666321c23146bba1120c0c84884e11a8600ac09d86df0dce1ba435d8747177a105c1a08af7187e002c058808b1916425c8ae909d287e44fc72f8aa11f5945762d494189917066c8294c3fa11242446a184e102761ba43a38bbd082e0d0457b86e70d761b7c181802b2122537c7d693310eaa1b3c20b834101460344550c0532bc201ec0738aa0977b169c2e285bf212e42741a3941893d33c8c6a18c8907c22ef48448047187e05bcb66817113d20d9c1ab8f6d20a6) (ReplayFast.packedGroup 6 0x56245234a0f91ea11cc03c8a0f149632ce1708cb2949348a493a4a0f80f223d423987212d22547c5248a472b421d343aa875723a21c7c9b891e906011c8650780790e420b6c4f6472191ea11cc87687150e3a475c8fc90dd21be579421692750e86291c51583f1090a28ec390958d105a292aae0c0b503e93ba6ae096291e7e07547745629839a076c7e25357826a4d5a7b9cd6302e23dcaa1bc5a90b56430a80ad6292035404680a9007201e16ac8085015a86e16bc2d69014a86f50dc804523988e248e2711c1d51c4538a6b198d6903be38a2b19c1db03b235dab00c1d71f155756b678ed4ab7b3d0486881dd1c3956d60de9358a4ab49541ef5219ac4e486411953218c124c82661c0b50cde4fa421d86730ca633ac66155a59a3208ec66d4bb597a243745da45038922140c9365593878a515aabcd5792b415616204968e9f9308fc7e44d57816a56aa2bac5751aae2e3c1fc8baaaa5702c408b95768fe702c4a95435185d651fa1a6c3510fe60d32076c0ed01ce1aaaab0c84b10924f245915557ae560722a9cc80123ee1db2a99c307060a0dd2a6bc07d29ad473e8e7822fa22e009415d822f2e0d544e20380d2aa1f543c22f8126aa1f441c3ac46d58daa485272fce5f1a45050e23f8142a89f182423f95d484b7513ca63825b24c154367e8829d1f15536e1fe936789324d9aa6cc499092e1d0aa65c0ef2d0952e6a5889cea8b712d409f945aa95f5b5c0e4964727b54f869f09038a39f006c8e7549faa721d32a42cf17048240b29fbc33327ed50862769420a90708d44005349aaca59a2636cc6d0e993b36766927489474d24251546385da5592a29c0770a4d1f8605f87e09f7b42b414d8fbca86f16a480541438c12050aa19d0ef046d50c6a2c96f909a150b60399126a84b01b489351cf837a473a9eec40d06f14f3e20e897c8f375bdc3cd47e187e216043f0458f8b26163cb6053b3a7ba280a2c4c581279d14762d38588830f16b428e405d830e01720adc17302b51e663cc8c1a822b464c9d940db822a036a7d5c1711f5550662118494a2bb13548ae54158cc25bf2958c1052561501e304969aa7db583cade52cf83ae4b3a1f2c49907c94f961cd950ca3cf0b148f353df88f648f2385c70b2c994ef63c9874ca597097412293bca4c74b2c9314b4987e22d229ebd47b024d089e6de81dd1dd1036e11380daa783121c24293d6a75f046c6c25395826a1d7c0934e39842638e29c6c0750fbd4d6e16c82faa697100c1fe8b3aa42f101403a87570e5e47443ef9216a257113c3c0960f22551b66259938c88d311a436c5337992a329c1cd8c0099eb05cc67a53338c9e49124bcc5f912f14c7e03a9532a6230c2c63652518afa4942981c2dd293d36e62fc93c08557193c1554d959b2a36e22c4d5850b114bc6aba8a70a5db0fccb19426b84da09aa884c49b221149de07793068db3126c36c4e39835e33da6b6c0cd1ad9385665696ab19f1382e101820919d136566ca81d1039e38526bcce0b1af203347354db99f8236e40ee8ee49b2b3cec0eb8d949c17032c0638e0a9ad738e46d980cb1ad538e606380cd1c7146f6006804327d9322e64591bc84e302b408b93ae84df09bc138520f81de4b028edc02d28a547161f483fd16ad46f68458d39068e42028d7c03f233546560548dc2a3270c1c18496f2a2c7004c9a55161878e027a8abc097241d454e14b8236a2a3003c01080f4a2930ff44db49cd87fe2eba2a6c1dd1bf101a60bf84ed00d250da282c9cd1a110a861748b6a80d3141415080690a9918d631a8672838b072c0e24fab83a23eaa888c4d52c46155c97649cd939a3fa287fcfa527ca37c21f5c3eb282141e683c80cd1bdd43d60fc9082a1a714549d39622a13b0d0420b5083824a41ea7d5d1350dbe14523cac05b0f293e8e01f94cc9eaf0324728454d80ce15322adc55b0b393c1e7ca904d03a23c1a6abc4051aad376e0198dda9de313cc026919b042245d2742c2972c4d397e78381711ead392678f81d11f55389600489e89bb7458c9784d3780c64eaa645cc8b21060d2469b4c8b86860d1469d4c8787f20ff44e34bc7978e424a642ccdd1a7a074467d4af795ee423263dcfa31e2e074483d4c3f87be10425ebce5d1ae207747124bc79e3607447d34bbd9c4a074471b4ba9883a46525d0d08d1e3207746f84b77952a0fc454c4af79f4a074478c4aa188060fb45ce4a198abe2862519d10d0bb528a65198dc2939b032c71f497f89fe45220e1c1cb03851dc627691928ecb4c7c16781c88eb34afc093472b8a0e16922edd55709290ade15b85db0471033e14580ce8a8319cca8b85408d830ff486e807327bd1afe05a943a8d7b011402683ae8d77182c146459588b21252043d167010d15065eb867286531554b804217990a31ec2138c1483ff45ac002405d80ba00ec550414789f213f47b340ab86820ca2046c4fd2972505201cc0391fe6051c1c9909b0b2a425c26a82171bf202342a0816f0156350c0ff9091076216bc27991512b6a540c0e590ff1f591a368b0915683ff00e47f9854102de07fa2a0c08d028e3fcc01c909b0b2a425c10b84d5072602ac6a1941d031e00fc7b684fb0a8242441d885af09e64544ada81cb1f5a155c74285711cbe1dbc02c8765010a0d042904541831e07fe2df821a8157051c7f980392136)))) (q (q (ReplayFast.packedGroup 6 0x2792475c08b058601e44c08151050223ac3d28a052b020f0420e84a7140e19442399275085a12644fd897d07e227f2475c151050211cc475842d11da19440a890e507821074045962505e604148a08e0502324f641c293b12bdd23b60a8828108e649d424c90e5078210b425389f7147123ae04582c3130201e2140c08b00f20b0c4c084a711fa054404582c300f21e9447d87a311da23d4475861308e2439493a842d078212641f088f30502100c47848f588e21fbe16c935b04421c5438e870923f223d493a47a580f21e8c25387a50fde285a3d2c69b0f491fbe3f784a724ca022c16184a702a2499c8f091df08060f0451c95eb14611e9604582c302a219443d247ef81160b0c253815111fa194434d87a5a38e0b5c8f089f907811e8e169808a8bb3129c90487ee8853028c970408b8bb219443388151011617643d283c10dfe23ec23887a32a4223e4ad087550e3e1d343ab80790bbe52ec475897b08520c023d2c5d9011627cc4f887a511f127c63d180792a3e58942c6869d052210a482947a593e205442ec87a5023e028c872874d0eae119c24b808b080e1cd405c955511f652ec86d88ea93e7530c2ec49f18bb2194450547a582a2176432880e514161de22ecc08b094e23f2214c2c511d90a069d883150f4a1e8c96a408b850210a417685d913e6129c0a8849721ca1d348e8958101de5a1452987790e0601d42ef808b031228c22ecc42905020a5c2ec897a885301e44f889f508520b140a88473094e0bf4b2c871d0932125c8fc8a39078210b44fbd5e507e228c4ac28a42885327d44f889f708521d524fbc28102a211cc872842d21be1e1c1e083f10ca2589451f93cf14691bfe2f686fe93eb129c50b828105e627da4f8c2d713ee0b6c25389f50502589416d89f102a211ccad087550e3e27fe162830093ef0a042538a1713ee1d348e8875702a2041409380b913fe284cadd80a3115a194408f8a1501ca4c1c505c5df0ce127fe2539625142d27de2538a1702a2437cb8a49e78e32582a4f2c0f902a2284c50a92a121be5604505874d27be0f02140c07913ca27dc14089ff13ce283616c90ec85030a0432889e502a211cc38c871d23a247e49b890e501ca0f0408f841d249a579c21e95dd0522589c75149ffac1601e24fbc9e505020544239865d2d2a4cac7028a0c93cb0a044f289f705e24cb422d845927d6049a4f2c28100f20544a90864321be1d5438f87d913c904be095812f04b1176609b81350fb6197415f4281894e281c253828114a603e40a885d9147227fc9b945d9894e0a0452984a702a203e49508a3108e657ac506428180f20544140958107810a06253815123de28c423d8281247a4f142ec4a0da3860f02474c74d23a21fae07c933a8fcf11cc3efc075080657943a687570e5e47443ef9326894f01e43f387eb141a28ac1e087a50f4623a447694a1058a193c47d96e30c16129c47c47eb8fd6283603c87e714560f040a88a3d11d2234c47d49f38782107499647eb80f21f9c47587e911d91f9e3f387eb00f20544afb8ae08fd701e43f38a2b078210740a8932d05ae2b823f3c7eb141a285403c815114560f041698657236a1f9c50793cf1482120c4f94a0f94560f0420e82d302a228dc50780e527362814176932c941f054451b90dd0eaa1b3c51583c1023e462c051931f145d1f9e20e84350fcd283651583c102a247042f6924d0616039451e87ed141e282c045831500e6283424c9684947b17b48da4a0f82a2282c0c4831513ee4e6c50647eb80f21fac50780788fdb100c63695e48fd70b743278a2b078205443f587ed24e20b149338a0511ba477c1f084030bea28dcaa98a2e9477119c24b8a48945728ec51e8a2b02a2486c50889f6947b0544ab88078945728ac51d815108ce125c93a874d23a201e4077872d2ae21de40858a150bbe01d43819340945728ac51dc15108ce125c93a87550e3e01e48a188e894570544508c0ef0ef228062ef91b493df03bc9c848f7a086567cb2147e7abce047a0a8c15100f21f9cb418a1082a301e43f38a11058a23dc0a88a0105f61c549378985149e43ac22089ff24d1054603c87e702a228423f4c64f058a482a3f3c8f70fce1fa452747e78fce5a4452847e780f21f9c50082d305c2180cae78a4d05fe1c548eb96b08fd31f9c50080792aea27ba3f3c7e700f21fa48198a2a8fd31fa41e08a3d149d1fa651d87e924c2284251ec8ad14a223dc03c815114220bb40778a3d051627bc99682e318d128f64568a5111ee01e404596f113dd1fa603c81050fce1fa451d8a11147a28ac527860b1752019420e9457013a2bd251eca3b14221f9c8194a3b82a201e2515ca5113de0b8ca5082ff14221c64176932d0eae1074b3983c082a305444568a5111ee283e16e864f058a49144ffc0e501de49341e04151949e0544b1294a114a1054652794a114a25a0c526810505e61944b6f81270aee02e410c82ff1df61c5424a93d90e6e0e041c28151147927b6784824920b123d6243848505511f961f8847325f64a7a241c3f105c61f84242848315d2111c3ee47e380ea579420193bc8e434d448df913c878329143f18721141e27fc1e0903314950f063908a0f13fe498405c88f508e601e43f287e313da0b8c17f87150e361c7439b91d70d9647e41e0958b24ea437c51d8a2b29b2) (ReplayFast.packedGroup 6 0x6bc152c70b054909661a8886f238e0b5c2518135026e049416088ad1092201c413822105ee1c544c2870904b20a940fd81af0782392a263c65d288d12e609881371d450d4643788cd06a20b8c403435190de23341a884a385860b14168884886a3128c17c871523ae0d42251c64b0c9e2124245c2d3288d0d4694688c90f76491407280ef249a22d2183cf9110850c160f78ed500f10b4632b944683170b4403c41118c060d4205bc4732c162e94938408f89664a8a011c5ed2c19007e00881350ebd00663b991792a01004600f801908e2004405b830528b20444904883b0f62220c3f3870510be3a9444d847b0a26122c43b401990e60046a2c80111096004400f92090bb10046a2c801f016e0444182808f0bbe128c25c8011107e462c07294bd093256144204011803e023c2ef84710a360c1405b808f0bbe128c00f84b925d2462c072847b09965164011823700220c1c00c82c511ea2604b0b90df07c20ddca998081033e5c440c5854505ae09fc32144b9803e5794a4f92a089475164251801e811f516400f808f09471eb4a5087ca811f02dc182843d01ca53d400f808f0cfe5284974408fabca01d4935401f811e232c05b808f0046133c00f945910a61f1c239887f058a1fbc41992091e9a041446d864b05ba237493385f508061c84449430985c619ea05bc0b7244a128c05180b72412023c0888309060e1c1426386c309721ee43519509119651d445346c3a412023c3d286c30d45131e7a6864b28b24824047888310fe20ec43988630bf20ba423894d9264512e6a2c84c7003e072438282d52412023c182811709723fcc3dc88bf10a63a844ab950c8f73023c20d8f4d0c96516490487b929b249d43a4875523ae1c7c3df87d910ad1efe171928c8f73176442547a5816e0b5404795a70ce51766a5088ce8973023c441887f107621cca6c8ba2894702dc16a85d8816f3d34a2c9209011e0044011801f0032510425180b709721a8c33281f30d87171c2de8ef28973007c00880b70032008ca2c801f0022510403c8f4d099612e4aed811f0cce08dc8ba8d872b52090cade44a3860a044487c808f241200640119459003e0044a2084a310961a8c36144a3aba2046c182811121f2023c90486a32ba2028c00c802328b2007c008944109461b0e03c87050d2b0864a6444a3860a044487c94592412023c4298857108e213c2fc8497080e1cd425180b9220219fa260c2d52aa9129e327882c811f04440478899011e1a54260888d1142129c91b88b08983130404793cb0022006434a8083094e044418291c1130e1a84a268867112d13060478111060a43e418291c1094e11cca6c92750e9a47440478695098222144f7874289831304253847329b249d43aa86cf0e92475c0088019011e1a5404184c7003e0ff4361888928b201d43508f4d108e07243828d050c960b74b9280d28d870ff425380110032023c34a8083060a1b0c03a830d1a9e354c9a68d0c8d87130404786952ae219fa34ac111060a5b9a33fd459107d13062538473011e0c148e093cb0e0a21ac431945907fa52c47a6883b0e921d3432582e923ae1cbc26085770cfe111c301881b292611fc8f6885e898311cca5887550d9e04441848add2d4202e4ac5885e894f1ec418291c128b21f2c3dc87ad2ae21efa047c305011e1f0c8e094590f961ee43d687bf21ca1d248eb93090e09107e1a18d48811f129c04788c7083e0ff420188a30f4a223a20fc08f1166023c46384c1092e516442794932412190c44388d6811f129c912841f0f9a11b4ad087550d9e125c20384a703961a543e985771d9a13543ea80d501a602e40479193082e0d043ed86c3241d1f6e1cd920e8fab107c20387cd08da125c3e985771d9a144c34a95a10eaa1b3c26084a7060a01b403a8a272c8a22148c980b901a20b54051839b2b2a047a3e9c695083e1f3423695a10eaa1b3c20384c1094e0c147798add082e02e4893942d01a201b40518a270a8e1f541cd92c105aa039408f4695883e1f3423695a10e9e1df420383052af616c428985771de62b74b2280b92849107e4398309083e1f4c415869528ae212a3e9c4c129251f3645884c108e656843a491d7060a0044011801f0032470443594931e9a4824411864b23aa230a3d2c111060a0c2405a92048f4703bc9b444c188fe129c1828d57098e1304b1c8ef324121672253d3830022132c01184b922ea576c25387b110ee21ac4399469080e03bc998896b0e9a177c8e894590fd61c0c11b881b0fa60a2c75c44a7894e0b0c9c1841f060e1e8c3df88b728d203bcaac830124b220ac38c80f70c164744231810b08fe01d444647a3a706129c16187a50f861e8c45d47a5a706129c16187a50f72125cafa47a5894e0b0c3e647a3892e11b44c092748bb3576c08f44a7894e08640088309083e008c00f801903e6515ca2044a7a70601e408880a32c7e51542049459094e176416387ad109620fc42393b321c917663d8887710e6217c9d990de894f004400c81112c7e5154204808300720c14184841f022e125433182191a12522444480750f710f0616a807883e751ac0f9807885033bac77b82451cf107d67f98f8b03aa40620a8d4d90951022e0fa8d8300f3022c16184a702a21e8c3d28079050211cc2ec88eb0fde285c3ed8a152b0257cc1e082d727a2)) (q (ReplayFast.packedGroup 6 0x448e748238022543a410c0112791207600893488b1f00442c7481b80224e52138c01104e120660088aee8eb300443ac481180225c1a406c01121ad201e00892f690070044b404529802214a23f8c01123911f9e0088c488fb70044b5447d780224afa3eac01115e9140600885008fa70044a7d41638022058a3e6c01129451e4600887908f97004494047c98022288a3e3c011278d1f1600893248f87004498a47bf802249b23dcc01123411ede00889828f67004490347b18022445a268c0112231127e00884d0804b00440124227893e56a40e882268f5f1ebc79b81cd1f7d1ebe0ed81d51dc11a465d0869103b6077c6c747ada0de3c540bb8d328f53403c7f581df1b951e963458ef88ebf07547bf44cf899e3bda396d13f01151c2e8da95388e0b27b482240a18022118c577812101411a4e6108c750486317a2a6cc9d1ebd07660ec8f231b32077c79f41d983b2153484d41d983b6076470c46919e5e0764704467f9d6a409412290728c4711f4a28957706b22ea22c4d3991af9133e6e881dd202d13367738f3d03ae365a25ccc2509290c1e0ee901704863f32168cdd1048636fa12cc2a904b20fa41f88baa85530fcc1ff8407173909665dc83fd173d07be7a7900127f6403a00bcfa120ea075c6f6400f83de005c434800f10320d4441c8221055221ec09a8131026604dc3d7915101de3a447448c1104b2181c34d87f903f606bc70f80790d220b54ae04259903220e41738880802f07bc12c83511072003c40c82a910f649343d782d1002e2202168c1ef0552008c43d401781f211cc0729334801f07bc00783511071003e0f782a910f61ebc3058259026a003c0998137002e128c0828881050a0a2c3e887f90102226c2c4807310ea219435082d105aa5544939867310c221a42ef83fd12d50b4671c8078855307bc12c87af0552560443442a983de1ebc12c82a9060e128c1684307826a04c444087e710b61c2c8af42d185521864098813705221d7c75c42a983de0d4441c85df055207bc12c8471094622042fc93270f06475c99f87f88553177c0f787af04b211c430c8135026e206414894bb04423e343c1902b130a19a49ba829b203d07be1a882d10e0a0aa442882590cfe0c1c0f78079059652d4a70430785860d44428872d0bf21e9408c87e7107a546c91c42d185521c1426782d106a2215416a869d0ca201e418382d702321a4c311861305210b460f7807905960aa438284cf05a2215434e96252e7507be38284cf026a04c40f7808b04220a5408b84b885531c1412c84cf026a04c40078133002e0b1426687a905521eb43d8807903de084414a80811cbe1f5a3d8d4a704b219fc3d482a908e61c5438e870923f249d49e088108f5b0b5403c8119294e1c748fc87872bca203c9d888948553096433f8705058a04c409994a10c9e0b7461a924505f6121c38a870923ae0aac154867b101a06bc12081fd00f20b5476847a9858a1c14267869d2c4a0a44829875f0c45133633f870504b2133c2668131097604dc2f991511d720a443d695712b021ea434e88d88f5b22f4b1294a111811c1633f825908e6133c09881370d421c148a8964305861ea43d282d50fde01e441083072c4a0b7446047a981de3ab474382430ef11e961a888448d87550c03c467f8f4a1b0c26787a90d42096409881370f5a01e4acc87050e2e1edc29288f7060f046408d867f060d1eb626786a1026a04c409b82d50116045cb2147a98f8a0d443d584cf0f5a1a7409b96250f520a449b247ad8f4a52843e447a586a21eaa382c4cf0d4204c409b85ed249a046482146c385b20b6c16e87c909461fc2183c135026204dc1838dfe8cff188c09a8131001e04cc09b80170cd236c46c395a91b0a0494120961f1c423a346698e951f563b22311c131026e5a1a267c623099e0d4442a82590cfe12143d5847324ea1fd434ac75505c6262233fc623099e0d4442a86950fea0b8c2bd88088c47188c16284cf04b219fc32782dd05f62374361871d088223448fc95a08d870b7432782c5186a478417d88dd09321c6438e844b088247448fc86c3249a039408787c10f6a4d3caf587b28d8722e4b7188028cff235446c87c9058a11cc3f78835020a182cab682d7080e499a311c2c5099e096423894a111aa17664c095a0899f09642ec86c3099e0b1425188f50c85133e361867f0bb2133c251870504b204c409b82910f52188c40e847b0ebe4804b09866909711d7e09a81310e17046408b808a8e0b0b1447a82588d8719fc12c85d90cea1a541a884cb0bfa11c4ad0921f0e9a20f49ef87aa8cff176433f867504b20d4442291eb09951a561a8884c8cff1764162825908e2128c34a867f0fde208234ac2d905b61fc233fd1e104b11766267825911a217641a88851058a57d22ecc35110a2121c24284a3187620c2267c2590d36471c16b84cf06a2008c4228467092e59641619288899f176433f82c5099d19fe34d813505aa1a5403c40238d36008a2ecd1c705ae1a6c12c83510fea0b148f080231005133e34d803889972154251881486a30b4c168425986a2096441384a38c2604cc09b82f305830414144425984b20d44328848b109221bc2518135026604dc11082c100f20b54aa18f8f1eaa40d48f39171206207f440342c186a21944245886f10920b6411084a3100e) (q (ReplayFast.packedGroup 6 0x1bfe16189ef12ea1f044a089f1058a24c403c89ef12ea1bfc4b986430bfa25043289525083a1f049d6969505e2087c3cd81bf121a25f43db94a9240603dc9ec49f192d20b0c4f789750ca205344f886712b96218a4f8c969058620dc4fa89f1015a4e1c08f49f593de25d4161814d128202c408f80e5058a4acc498969112e527c641b82c31282053487287550e3e125c3e089f1023e028c39a80b92a9e1d624f8c9ef12ea053432880e50ef2177c336869b256625ca106c577041927be0a68941121a0b8c4f789f10c8527ce4be959d024a313a4f7ca3b13dd27c64a0848312c60b8c30182ff0e2a1c748eb91f90cfa57943c38577129e56344ad49ef92d2053420e89ef1262195c4f8847d256127c633a89ef108624c24f7c941020a0b14a5089730c162ea4486917d09061c744b191f9066657944a749ed8c1220ce3df86708daf2d3c36b8b6c8fa73a2c73e81731d6501e63e980788397072c41949e7839659b20e3c1cb038d0c1e0e583068c7b072c31e472d83961cb24f2c1cb2ccd27660e5927e8983130403c49978396394a4c7c1cb27ad262e0e595d48023004403c4989a95e01e2416c82d00f1261ea9580789307330c03c422f845e01e2415c82b00f12606a2d8078913b227403c497ba99e01e240ec81d00f112760e5849c92db072c895427184e201e24abc1cb289523f60e5915691f7072ca1c47658eca01e247cd41500f1204640880788293052403c48f78396527247ac1cb2cdd23ce0e596648dbb072c36e48f183965772476c1cb22ed23ae0e5945c91bb072ca9448db839653e246cc1cb27d9235e0e5942691ab072ca1e47fd8ffa01e2468c1cb2ae5233e0e5916c9197072c98c48c78396579a462d69300f1230e0e5966a9183072c8c448bf83964ca245eceab00f122ee0e596709173072c9f548b7839653da45ac1cb2c1d22ceaa88078916358c403c48a783964caa451c1cb265922860e5963c9133072c9c44897a9fa01e2449d5b900f10b3e1678078911f551403c488da5ce01e2444d59100f1221eabf8078910b3f5403c48838396549a43fc1cb29a121de0e5949490e7072ca47486b839650d2434c1cb2875219e0e58ed690c74fa403c485f839644fa42bc1cb28f5214e0e5938a909f072c4c5484d839625ea425c1cb22d119e633c8078908f072c8a54845839644e20a5c1cb02951e060e591368aa3072c88e413d827a01e216ac1cb22e907a60f4807883db07b403c41e783ce01e20f5c1eb00f102d605a8078816302c403c41e583ca01e20f0c1e100f1078e0f18078837f06fc03c40ad815a01e20a2c1cb0289084e0e582128383072c0e04211842201e20fbc1f700f107c60f88078827f04fc03c4141828201e2152c1cb0f0106f60de807884170414aa5414d854a2f3c16a8b2f12da053403c8aa70aa22f345b388c52aea190c3e9820b17850b565b382c505a9154616a82a5179e2d9cb4882c5165d0b560a68079054a2f3c5b388c512da154442286430fa62f0c16a85df108e54d216ac14d00f20a945e782d52985211e8e88757054a2f3c16b91c724ee2f322a8cb67029a01e41528bcf05aa25b432888470c8622b48a082f3020a2f3463c93d905f64fa4a7e871901ca177c3ab8550908f211c5e18b6712da11b40779268908f053403c82a5179e2d9c462802312da2f3417d871923a21f4c32180f9247a593c23d8b8e8fa71944702841d05aa184c8a082f3020a4f649f480b529fa0e243e984352b552116b568b66898b108426286530bb5142607c94a8854b25b41528b2f16ce0b14173864305ba193ca509245179a03bc4238bc2854b195c5b382a50cea053403c88c50a12190c08282ed24c20af49b6820b2cfe06fc1158bc3286218545d488438d462822284cb6712da053403c8aa70cae0a94462860301f2210c5e1841d2a4a3814aba956f2952510c5e68b8f043e2ee423f9351066656d41c582f78fe22062152c14d078108664c782e1273905365b382cb05ee0b4c0e5814d05da0864626932c829b2d9c0a68b67154e190c16f82a5179a072c16582d305f21c643ab899717861074996829105e21a8c82942a5954e2d9c4228bcf05c60a9428482f6908b471c45682d7054914260e582ed0432313c99642a58c862d9c4218bc3147a2d9c55382cb165e06bc11082a485ef05345b3420f8a12127a0a6cb2f058a25b455382db05ee0534321884324de0b9c5e18bcd00462f3a0a6cb2f058a25b455382db05ee1c648e887570e2a475c37e8105108a2f0c20e8847179a51dc5e7865105e6450470281270aee4f641e980b9041e1c9cb1a814d2949211e456924d179e0394999484588da03bc087844b245a4cfc5e688ad179d082e421864324c20bb42128aa712da23141698657057a026c10582e3179e25ec8e38bcd24ae2eac16780b523323c82105c64305da195c16982bd035a498405c80ef08da2a9c17f87150e321bf43ab91d1041a082c087810b0e0613f42258075283627649168b8f0de22f342a38747051612b482b484392da03bc2368aa726e247444f34841ab8201e241fc3e928fe111c574483b8fe2191241ad729012e0c12419c379081e4b4497c47f3a01e07547c1466b88a2117c22e9654860f583c33541ffa30e07fa168c30705a1004600887f28a0700442814831802254c2416c01126ad08be008822e9057) (ReplayFast.packedGroup 6 0x11420e804f22de232c44c8c0c919707ac08d81d513891d4e0f580450262456c04b875310ae12d44658aa6938b07ac022841d009e45bc44c8216838b0714156c1eb031a084a01bc303006e476caf08722838b063420e804f22de30b40f496c52cc623444678c5b138a0714248848f0842108c22b845908b6113c5fb8bef146a2fecb2f82ad046a098c28f8bf513ea2fa24e2c41d009e45bc21084231926303c5f18c0d194208d41318347186205d44e241c5985a06340f495bf001639ec25a81d7038a147a62dc8d10842108c11b931b181e2fbc0eb851e985b107421194e9023d218eabe81e8809f013c431957d0781218e20e804f009a108c07a804f2afa107443191fc982f12443384bed97da31340ef8c5695df05fc43447c580660e6c96792e483db02b4012404f8f8a013c60b8a2f1895013e227845706f613b41bb8aef0f8a07b460b82d5119e013c6254c1783da2bbc1e0811e97df2f9c5ff824517dd303e60b8ca5048a318a577c4910842107422b844f009230b41bd962f09da151c2f981190ce11f1620e842329d2115c22787c506f60ddc2e288018322086a3e2c1ed0acb598c08f41ed88ae113c08b81ed27aa07aca6a837a83db011440081310922123c2108457089e07b41bd83772c5e151427687c502fe22fc0f38565272e02b455341ed9002113cb0a8aef03da04c40228423015a0094a729517181e31341258c5a95df551c08d8aee900304c4211844f1002360c02295c5117e13b4a728d809b07123c1d748018782218c0248a2d10c5185e3b680df100109de13b86169b0302bc0124d6d86ee06741ba4d69a09a075c6ef4d019abe34ec0ea8d0094270d24509905a9aaf379c2d48dea92c7229c4b14d53889e115c1ba4d4f8f2a0202671cf2d03b642fa553c45b08ae108c5534c7b88a211540354c6d98da31ea5ded497177a076c6a74af795ee338c0ea81db1dbd338e7dc81cd1e5d335666a81d519c5353e71194969a0b38240e98fb899d33f0484c81cd1e752f1e45382b519851ebe3d78bc699a7075470c4cc3914e22d424a4bd79c522f5a65dc01b001a0eda64ed5bf028a00348d94c75ae463f92636cc6d03aa07347924c6d9dba076c7d74c6993ca19ba62fc6572d124db2627c5c5171d1f962c087e4989312f44184c3b82ee30aa61ac0f905fe5bac38a8719130a47449654c27813e250234fc09f0609161602c85848b1b1a7c328858d0cd9309610885430d42172a106c6fd0419308634d928524964c842cb87b8923f247c17f42bd820a0bb493082bd05760164114881a980b4934594434f92ae0d3a4c3c0b5130d20ee007883a930308444c04bd387da514a5e7c3f30a4d2f3602291bc97874f6c1824a0f85be283a505c0cb14151fae23687ea90830f044204a3f82fe50824ecc00f0f7d2136251884c83cb04cc51f40fb93b2079206dc0fb01b507c66c281f09773099c9af4bab826e175c24f48b1ae5222c2138c0b104e12046ab28810948b164c5224ba185ba193c07782c524892e3e9f381f696cf027c96f4b4f83a235a2597ca7700ea240a57aca65017e2bf237fc6ff0b492bbe28f8c4d03aa315a395c72b08c52ba6103820119d12b761148290954f01ac0124a53816a0ec2471d72111c529467838a511db2076c7ce4a51839a07547874a4f983a31340ed8c56949b309c28f8c8103a2308a525cdc11c7a03247ec4a4980b2007a523c90d148e1bba479c8a7054a115c4794a47941632ea503c0b1027a07da486c90d140d161696b85850105291619c8a438a5a438a520c19d043528fe04a8063004907be05481ee947319a480c88f10cd228c40eb8f8b146f199c3348c5d110528d65e98494946319a46e94a2f8326548a3f7c2c50fdd28ae1679541128202c4a6f455d878a1572513c8a7075927be4f7880094473f6c2d48fde942f0a342a18290942b1ecc34c4a13868e0d0c6944a0f85ca0bac5834a0b819232aa486c0cb1219281e6b68e4285030a045038e9704863a7a503c2411f9d28167ed81771dd91a4e61c869291d323a494349fd879659e419a841093f7184c14449f993f23ccc77f82451d0527e64fc903d04823b124fcc243049a3aa24fbc3fd07fe05324fac1f92ba527ce6648cd893e33e6c83581d71bcd27be08c8eb892eb046c1134973807e22624b4c6a12d71258eabe83ae92b7038c012494f85ae59624a0c6572be11a1617886852e6524c626a84fb02ea1482486ce43018e372241bcff71e9e07e47c247c1a6b20af417691d28e431fc45d446ff8a5a5442260cddd1b02091470e4079921a1bfc4f789750f8219441e0814d0e42256c41b87870e9a1d5c260867100f225cc2ef80e508e252ec08f8643016202b400882f322821d649ec939718f901e648683c113de25d40a6872112b61e1c3a687570ca21f04260867112e6177c2388779297625a403c86428e4324341e089ef12ea053432887c10ce202d443185df01ca1de44b48e052a4a03cc0788435070e0e243db95ab0fae1c82486c9ef12ea250437f87c1029a2434169884d2d22190c4b984712e120c042ef871d23f257943c390e5129e256c8ff8968921b27bc4ba89411262243416d81af0ca21bfcb9389f1017202fc4b189f31ef6147c08d897d1b5202a44ad49f3908e219c4f994b693e327c442b8c05110527c67be81251c651bfe37f82cb1281)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3bc49b458988fa577a267c5af0b52419216acc132dca298a169c47323e10b0e07895c2855f47145a64281817e1f9210ec4732bad03ee07d83c083df34aca048cda8367182c8e0847d2bbe4512095c4730fdd03ee33480fb02560874169811902364ebc140878101520954abe8a2f04c205640f782af03ae52447a18f8319ee05d40d942af9b3a58ac6e58dc7195606ce02a81b3251507beabe81ee8503233cb0182af03ae0a02157cf89048a3dda0f7cdcd1a2620dc0f7421d82320b5410e42819b7e37441228d7c843b04ac3328669043a0abc140421d908e046c26784950b1230e4614412b85a60b0c476866505a60b0c08c812b0cd21a4c10e8eb88587046c07d812b0151073e35097268257084c0cc8181031a19a4169811902365c9c34e86a10b7a171c14881050256049c13089f313f203345f78cc3169d04ae08d8119058602e409288570256073c6d88d950542162c2f286dd15091796180871b0e3a1b2c8fc90e50dba2444552958b22be2a4a2c5c3f107fa100c36e858b2dde0b742f28a6d22be299a36ec20704022ba40668d9a8b1729e49198a7a8543162c53f82a11601133658182e716dd0b5616988ec85a30664109421d855e236a0f8c99504222a020cac41d2b4503ee1e0811b01f607c40ca88c314721b74b4f41f185a207c42e1821d1b110b4616882d50cd21994169869311b50b562e1821d83360872168c0fb0cd20b4433282d3108e302207dc2d3078230e466183c101f60b5434e9726839f133460881cf03ba3f0a07dc3c111d6065408d83c105a630d407d9466986b30e46618f788b1309342c442d5986a0b541578c390782199446d4c358b863b0216ac2d511d7046c0f842d5878213b416a8639117e519a16ac6a30782199416985c10b8630e424a8847186a3de4276961505aa22fc4758781001a0cfc0928a46986b30e424a8847032a4eba4f9c9f31992347c1268cca93f70bcc4fd4c318a8e55aa1e7c3cf0929183634c96090c190a16b5f8284806700cc26f839b22c930b6930943293f704144fd4c2ba302049a60fc6392a5d305e20e93cf2dfd303e52782a4916f025c42388b70929233e80b8e9d048a3f320cac195119d0566131817b1939052e0ac814a825742ec60781dd025530565418b0505d22dc2609c903124a0ba44a24c119b76074470b4c0f9b1e38240e88db2969f0f8406581251ad62d3c6bb4c0d947223c40f9438f871e3812604cc1d09292ffe0bd956297fb10ec3374bfb97f63c9c11f8efc97f7092411d903697f32fe466e8ce5047e33625fccbf91a3e092468d4bf98476090c6a04bf79f923f4a5fad0fb00312fc6098813506092fa6a9e84948f931074205838527e24fcc3e44be785e65b7c08293d8938f011424e46bb99d21aec0ea81db1dc927064e383fd138107366428cd503b607346814a2d8b8e1a424fac0cb019232dc0ed8ca893e30a3c4f3c6172905218e6448c2b03b6329a422d0491eae377a378c3a7008e537a368cf190b8e3c8a35dce4919d119fe50489e68c8346d442995408ad70ff406a86cb0e9e1e1a260c497299512c69a59448844b3ce4769817519cd088e31f86bb0c8107e620195b0836345244dc41598982075c8689041048a3b220a5cf931d2a09147e3414581de1c0a095cedf03ae363a054cd8913e2519c0a580a91c2a598c0958dad03aa377a095c1d703be3e52054c14b28ce3624054812b03ae3d140bc8145096646340638e348257367c0bc81451c4a56fa054c14b044a00b418184d51b1204ac27d80552ba606cc0ac8255015236b40ea855703f206c46ef8de1108a088c6ea40a982960894a3381d70152588c7cc88bb002d0896a338d89044a075c0ef8f9710c63e52112d4671b12378c6d6886303aa35a20d9c6f10e8e1bb439283472bfe15ac498414ba8ce36247ce8de9025a074c048904d2cc6218c70a905f068e00a418184d9096241ccb62885302f23ad47ae805502961bb4b02872501d2476a0a5c05509f604b40ac84ab04aa06cc0a590250447088c11286d08963074c826886320be13642ef84b111a20514adf8eb50cfe12cc00491bb193a1c8c12a918702b205a47ae44b1868e0c0c096816f02f23d7427d80a90a4617942f091db0e46461c25881b3095502a63b18725015257fa26bc4d909ae135485c4241848227d46088247183d27d611e823b181127165e188cb8abe0c123a9c0b5075d09066308c23048230522b2c0590049109e16588bc842f157c2e541c588e20b7c61a411d823a046c20e811d03d60714027916f091e085c21381d50a3e551c1d488bb18ed109e0e28c72842f0714633411d809e10748b7811d091e0ebc3a181e9082e107424783af0e8607a42e3933683d30e5c5fb8bfd072a2fe208ec41d084653a408e8753083a013c8b781e903d6159445f8217096a07540ab851e83d3047c08ec753023a071420e804f22de1084211845908b607a408d965f2a3a08d428f828703ae05e45fb8be71182109c5ff4753823a1074027916f08460aec60691592a82159647881ea823b0714639811d05770124516411d823a159408e848f083a013c8b783af057607a408f42bb838a1074027916f118631ac5f88bdb182631c41cd834701de251a08ec1310922011408e950702360afc15d915b012e0494553411d83d61d4c08e8853182d1d4e3a9851f03d6) (ReplayFast.packedGroup 6 0xd40b781291a7a016402e88db171d017600b816f19021dd4849817300b904a600b817702e21b6a01ac0171fda00c42648129109600d2094c01709fa13e43574035802e132401a90930b8a0cb48264035802e00c4094808b013600d469e84c91e3a320426d91e30dd21d1c376852306820d1c84d9085269a0e84a2b95568ddb005c01a8d3d1e3a478c36f9187002e04a404580351a7a132401886ed1ed212ac10390828ddb005c84d86190b8e1a8c3288c8129d605aa094c017006a34f42648f1d109604a40f186df1f5207fc7b485878cbe236a1b8c047093900d600b904d033246a400b8f1d0062598475f803505a2132446c834106e2424c26d84f92751132600b80311e3a15dc84685871a7a016427384c90ab259840cc86ed05a23afc84990e7006a136c27c92b50dd21d1c29083410686021402090848993005c7f6801702de3c74376909302e63da4a1484c904d2098c565808b011205ac9fb96108ddb005c434821a8db73fb4357d0930e223da22c3c0171e3a161c36d86af20991b6e00b908d0aee424c87384db28bd1abe00b8fed002e21a41964587802e3fb42c38017209a066c1094587802e3fb478e908d0062424c26d82130b0e3ea40c38f690cbf06048264587802e32044cb4559802e3fb2094c01723c604ec849865f210900c600b8fed002e00c472e8f1d190204a469e86af03c63ea439486f70d5a156484686db0b0e01767b4805d20991b6e00b816f030622e22c3c017282e05cc36d90928ab3005c3578e5d0062078c7d487290df61c4c1018559025234f41da90f121261bb42d385872a7613f47b446ed802e04a469e80310d5e078c7d48e5d0e521bec38990f11482424a357c017025234f416884e7802e4132094c06d002e39740188f1d1a7a00ac02981290196423408b8ebf0dda078c7d480930e521bdc37c914d228e478c849865f210a0c0c273813b0d5e01dc07483108ddb005c69e8e5d0196423445d909a8063005c72e8df51182233c00b8b8f006217145204031802e2e3c018816f0dd900c600b8df5119e005c5c7803103061bb246dc0170ddb334484d4031802e3c748498df500622e3c7b494170dda1b8495a884b9176212a46cc1990111233e0638d3c91870d0415348c1802e39746fa80c9211922e6a0b8f68916b13a45d54877a2e647f447d913c90d3170c84d484b802e426a419c01705e2116c22c88b9024d2016007849e8edb321c4e08403139519c600b8add0c2d18fe00b8e3e83b3005c774884b03b118d600b863b0c69161604b804510ee0ac647891b483eb005c0fa42278b92089c8da88d4844f089c00b863f0562171c57b85c9022e04943b68bbd0b070b4406581cc844f46d411385c92dee045c1e084d7802e490c6d74227802e18fc15885bd0d76170c3d785c715ee010c2e480b3042605bc11385a707660e141ed90f925725a8422891b5022e04943b6920118da16140c0832b039a134c46d84af89f20a8420185210ec21d142578c15167e2cbc5a38af9092e2e8a021c0170b920ac402194df093a2ef431f85c715ee032c0e682d11009010e00b85c912ae32ec158821302de18fc2e385c30b7a089c2d38047008600ec1bc8daf0eda06048da88d50d761ebc57b81cd0692135c27c85210ec21d14b248c6d096212bc06583b327562ef2257c2011522299ca5084ae84030b8c10382010b0615547a34665802e262a31fc0170b92150c04b8551114e218c24a45c9802e022c8da88b50783005c3384227802e0f042e4863f060a089c42585cc8b931a8400b863f0782089c2e484e31dd118fe3508597802e07621e0c01707c20f045c78a2d03b10f0600b82b10b8e089c1e0863f08b2165c05782a51dd1165e00b863f0c0a182c5e694df1dd10f0611382b10b8e4b0c2df847f078202bc04a8099187d0f0622782b10b8e0f044418543802e3ba21e0c0170562171c2a88ee88563005c33242278a86084c2a1886903df005c1828097181d074e0e98fc503be36f20e9c1d319a5070e20e804d085e0e8423183552aed021e01e80868297165cab4411b940a07ba08ccee302325b4c66d411982ee3b3a07dcd2d1a4e0e6c65640178782046400b811b038603ec4ba411b8386046c73d818d09e2052a08dc0fb1472407200bc3c1038603ec7d0811920ee41d400b81d111e23c5208cc0fb044e0f0408c8fe301f63aec46181c3023602a2113c3c1023603ec15881c3044d0ac62ef81c3023620cc0c6814b8562052a2b2c03b012a1592423c193235d20ce0e180fb0ccf4064b008dd28387070c1e04307919e404a0e1c1c301f628220e1c0fb060e199c433884701f6236424a9283038612d44b688c108b606544c788332e4e25a417a48c1946e03ec460830691d3125c23388e893d30e8c2ae48c181f64832419c3c11182084c41948cfa03216a480d48338cce046c9d788cf110512fe25f84b710651e5ea96879705fd23ee229930c842f085c0f948d191a21db2475d0ff1a0a077c0ea8db291b71a7433948d181f657ea439cf2b19c10ac607d95bf10e60034158408788fa021a467cc1d18ae0774518414ba31e03ec468814a906f30ac231441f883e351c8508347214d107e20f8d450692428a20fc345083d20d62f485f1093d1f9625a88fa8dbb075474746939fe2405c0ea8f888cd327a447d4665906a2e3a2f2cb3f0b17)) (q (ReplayFast.packedGroup 6 0x163600b858c9a03005c68041cd802e07325ebc01717ad317e00b8c5e8d3f005c34f4505802e1412624c01718912bde00b8af6910b005c4424983802e260a47bc01711ed23d600b88f493db005c4f64893802e224a69ac0171a69365e00b92a88e5b005c39644c7802e131a00cc01700311a4600b86908e17005c3854d95802e518a382c0170e09095e00b82569b23005c9444d8f802e48624c4c0171311326600b8c989063005c4184541802e15026c5c0172a71362600b94ec845f005c117482b802e20aa4c0c017130107de00b81f6913b005c44e497b802e25ea40ec0171039163e00b858e9b0f005c83c4a29802e28a26c2c0172329360e00b94889b03005caa64147802e051a3b2c0170ec9204600b88109afb005c9e94149802e05226bbc0172da935c600b8d909ad3005c9ac4d45802e53c246bc01711ad350e00b95548ffb005c3fe4c47802e311a3fdc0170ff507ce00b81f2986f005c61b4d41802e4eb23d3c0170f4d34fe00b96a49a7b005cb4a4501802e140269dc0171b5d34e600b90e69a6f005cb214d23802e5872458c01711612e3e00b8b8e9a3f005ca624d1b802e578a444c0171111342600b95649a0b005c7514d03802e549267dc0172a4133de00b949a977b005c5de4cef802e5202675c0171e2133a600b8cea9787005c5e148ef802e23ba672c01726f1337600b9042944b005c512484d802e21324c6c0171319134600b84d099b3005c6d04cd5802e3b425f9c01717e530be00b8c2e99a7005c6f94c7f802e31fa665c0171ecd332600b8f1a8cdb005c3364cc3802e41f265fc0171bdd32de00b8f60995f005c8234cab802e4222654c0171fcd329e00b8f62994b005c8404673802e19ca337c0170cdd328600b8e58993b005c8434c83802e320a649c017211d322600b8fee990f005c69f4c85802e4252640c0171bed31f600b904e98f3005c7b54c23802e308a63ac0171e4531ce00b8eda98e3005c6c54c6d802e3c5a045c017011531ae00b8cdc860b005c1824c67802e3a6a626c0171899318e00b8fe498c3005c63e4c5b802e3aba62bc0171d8530fe00b901e986b005c8164bdd802e2f72615c01718cd30a600b8c789827005c644411f802e047a608c0171f95302600b908a97df005c69d4bed802e3faa5e6c01720952d3e00b9050965f005c7a44ae9802e3bba552c0171fd128e600b8f64946f005c6f84a31802e32ba502c0171a7127e600b8e2c93e7005c67749eb802e41224e0c0171b85263e00b8d089317005c72d4975802e35c215fc017057d0ae600b82b892db005c7d24969802e38da47dc0171f4d236e00b8fac91b3005c7ca48cf802e3dea460c01719f522e600b8cbe90d3005c728484b802e3f4a420c0171bbd1f9600b8d228f83005c82247af802e37e23d4c01721211dd600b90968e27005c7b646fb802e414a37cc0171a851bb600b909e8dbb005c81a46db802e41fa357c0170d5e3a6a35dcd1303aa33da357c6dd1d39077e12c9009002e3fa40ef8dc88cbf1f940e34633802e2fb2307c0170782214c08f4595802e1ea20e9c01703a65b2a2c3c0171fe5160e307849e8ab33ecc7db4523871212520e2c5fd0389142e23f84c98a5e46c21f5c01707d63ba442044afa3821a8a1f5c01710820c141f587af0b86005cb93830487d7005c04580b3002e022c420850b149a13241138663092a0e9486c800f060a16f4af685230d761a842d385130ab2161c26984af0eb2160c1f58a50895f005c289884115ee022c273964b2c6a0de41968125002e022c1828d370426592c0e6816f18da0a841f884ae8b0f005c11386d90a260c14109808b0be62eac2ea93590b064eacb258d37024a546414881a68b07005c57b830501162ef408b85831d45156600b8841044e0c14109808b001e20d408b8439271e06045284523802e0e149f988352e1d132600b84c90609142e28580170b8e0c12285c01709ce210435181cf0609139e00b8305002e5484264d72710810cf600b833d290a3af219ec33d1d0208f477e433d848e3a9a033c33d08c6019c28843eb8c6244c219fcf0b002e091c824432d802e195c3e042ad802e18cc31c867282eb136c0b991cc82e3005c63a8f488073005c01c4129802e3c7c847909521a634fa02ec0171a7e34e46578555280900d61788758806319742ca9202803b005c7f68017003a132469e401d802e00d4018909902e2397402e81751bea04a464080cd211a16fc1e6812504365a642cf801d2c6a0ab44f583eb01364b3494c8f1d0d0e00249a1943f10320d041c98361258e4212156c01720f63da47d4808b2d2a063419f82372cee40ba01ac017006242640b78035043505c600b81751bea0324063908d1a7a005c01890990b7e05c20bac4e7002e00c484c81750b720cb20bac017099234f41568f1d006242642718fa902523da4849805d002e05d48f186df230e44d425590f51cb9132600b8031213200d400b81718436066482641298252005c2c34129802e00c484c941d1a7a142c84680cb1cba197c8c6405d802e00c484c9727006b16f484d40318ab2005c01a803100ba084a01ac0170252423401881711bea13240668fed1a7a063c01a44c9802e05c46fa8129211a032472e4171802e00c40f58fec8253005c7f680170062236c02ec18d209900d601f94e28063005c78e80310992) (q (ReplayFast.packedGroup 6 0x94059963a89cf0b8c51d4429884e547cae382f8884f073c30c951f0cae0d4421389532b022e3420e8d031c0a139c082926105da1e2c2ee80b90ac6127c30a88a32cfe46d423184330eca047c214880e89cf254c56d95751525109e0e78471236a177c993878d2abe47e417196170f0e0fc4543902904150e761f8820a85f32e6417c82e315210be65cc81cf1522120c17f820b0e3a40a48fc878716f1073e4a682f91722073c587888b084e19746a0951f029a139c86d9141109a08a41ce8c1701860f341e98b8703da0eb492b8b7489cf073c58784271682350410f82f91722253456a85fd0a122a32213c1cf161e2d0417c8b911726253423c8a8d0bf20b8c500912485f325342738ad501f22d0417c8b930c062a3417181cf161e510c17f92710e2a19344c291d70efe097c947867d029a52fc350842704ad139e5a082f917262a3417181cf161e498417680b905fe1c5437e84e7118a250453a814c89cf0b2c63187c10516084a10cc2e101f2086217cc1cf2d222c3a0e7ca8d1682073c5c986dd0d362e441628651052e0b6c17c8715130a20dc56a810505e6184c86d914118521f04a08946f09ce318c0c696b6906f4dd44a646dd96820b140e78b930ca20a5c8978d8f15aa088436e41cf9682073ca508b90839f2d044a6864f05ba2a341628ba1170e491423e80e5023e261c5a08297035e0b1c46a88db039e233a3eec49307811646072811e83db02c40f6439d915a5b7c20a86510b3e023c1ce859114cd0cb61968896873b1944456839d161e164619683c0873b15dc86d80b90ca222b410583ef07ca0f041968b131612585c3a487550e6e1b3c398432d85e6184c082884d1a7a25ec0ca85f3037e2fa441b84330ec9082e5bf820b17062cf4238832d16fa10741ce8cfb170210542ec8b19058a0b2c16b8b0b1b02131605a8a2111190e761058b83167a2e14a508b0b0cae0e74254c5df07810e7659e820b170611c42fc912505c62a22196c949041656045c1420b9292082c5be8b3d065a2c2c1ce8ad1115a2e845c2439d8416486c5be432d84162df4872874d23a2195c196921b15a10cb693082ed020a182c3c5816b028a0a1c14589c284172cf40119273170a2e041e28a8883870cb48ac4107911a13c40ca81050bbe04c405180452a2e02b40f581e7098a11ec8c5820b0616276424a89a907021e2c2c88107024e4f64418883518621a8c1c585cd038617d44d383e10fba12641ce84a88fbb58d44d58b3117762f44554864f0fb926ae15089ab294229bca219560935725c459982c52245269e2ef89a7055e4d9c1508b5714fe51fc5b54107820a041a2c8c1e709e2065444684c508f6082c4ec878b1352177c9f18591134e2d344d5847105ae58b23c5c2ed2be1164644684c5231611ec0f580ad2a2e01142788195020a04c42c88107824a041c4ad878b04ea44c41ab83590351164644684c509e2065423d820b13b226a40f59517020a04c49ec93e3106220d461886a30b2217341f08b17175a528458d4b17962e586416e82c524ce257258bca6909062c5a4d5c88d098a13c40ca847b041627644d493e303ce57c42ef8131134e2d3457d8471264e1e34aaf8831106a47e417486a30b222ddcb0b49a9a28251c486d44c5aa2e04142788131226617cc138971b0989269e27881950bbe2da44a1847323462d8c08f80a311e202d45a894b10e961d5439986cf263e2d1423d918b04160c2c4ec923f21c1269686c8097009e29324d1c519080a563a335c4570cd5096e14a825a934300ec01f8b8e8ddb1bb462b499193222382376c24d0dd9264612482471d9523867a08c7504963a1a157c2af07fa2d222c6c00f0b19224e05a8892851f269c4d1828f135226844709273134a43943aa871f0fb22642470c643134e26a44d08c4b1356101c4d182dd058a499c4704c4b851e269c4d191c700460b5c62549a9851e26a4b4889aa9353268c4d482130596360a625ca3b134926a64d1828f118a190c4d38991078b0b8c2bd82ff10121c7424292da851f269c4d189a908e20f14321828f0d8626ac62589a1236a177c4c8932705c6557a625c3c50c860a3c36189ab135252844d1428f8426268c14782cb10950f164d389a3135211c4ad087550e3e529c14789a7135211c4ad0874d23a21d5c2d383c511c2223407293070bbe225c9688672878b269c4d489a316320b5c20385a71322086c16d82e318963f644d089ab1b02515c4a09161078a5b626c1c28d1095319e0748c6691330c140f98045003a233c049812d131e014c05c807b022e319c6c180ed0dee212ca66817b113234fca174dad91d6171c0f94da98d424e7a4b1c96303e53686098813507d5367e9c3811e9b3b04941ec4d9b87064fe2431c3b904964b120abc8a70b2e218c8cf81569acf119421c841a897f386473b80c71acd077e20981de802f005c25f4c8b802e322a2b0c0170ac1303e00b8c0e8d27005c3494217802e085a422c01710892fde00b8bf697e3005c5f84241802e090233fc0170cfd279e00b89e68c2f005c30b4bf9802e2fe24e2c0171389293e00b8a4e945b005c5164863802e218a475c01711d52fd600b8bf497d3005c5f446d1802e1b42528c01714a127c600b89f097fb005c5fe48cb802e232a15ec0170579313e00b8c4e940f005c5034c69802e31a2526c0171499) (ReplayFast.packedGroup 6 0x2c540c58b9724e60b145c690e50eaa1c7c8be8a92816f082c0c580b3172e0e740c580b3016e0bc41058b96816f195c0c580b3016e254ca8f8078816f07e40c580b3016e10a45cb40b7816e45ec361969103f2073c0c58b95038a190ca63822b2b022e2460b8d03065902de05b818b85560bf42138419044219740c580f9039e06bc4bd821d01ca55040518486835f07e40c581cf05ae48d20c5c2ab04420bc40c5894707fe0bf40fc890505be169c0e78417163242b434d895083170aac20c82211a8206bc446935d031508860e78221124e07e417e90df0eaa1c7cb058a66898f047c250c0a3015a121e05895bb088b02e43ac442784420aac263883c88330aac6a182ab073a07e40e782fd04422c4c49381c514cd088611081ce87b748a495e422183f20bf416c82c50442484217ec1cf035e101c15585a714b20bf4559865d05e235048e3839d05221e6cae6897d082e3f6451583b5a6ba2fd21cecd3d0cba20cc44142fd83f20b6c0e781f9035e48d448b42ab839e02cc4a980b303f206bc56d90df0eaa1c7cb058a92835f07e405981af05562c5432b88950b4e04143c5926105da073c4a980b921be11cca1695bb0e9a272405185d90eae474408f82cb01ca06fc1638b990d4648bc98342c78516310c3dc91b4855702cc0d781cf03f22a4c4a990df054f1d5438f87d8835f073c2d390db0172101c0d78651115a45044a896170eaa1b3c1e080d10bbe028c08f80e5054e1de4ad59471129506be0e790df0e9a47443ab90db017256ec05185a70ca222b408f914101ca0f042ef82a70ef24c1cad594711715043e1f78a5f23b24af2059c1af016610648da40b3835e02cc05bc20b151d02ce0d781f9016602dc2148078816f07e405981af058e18640e7857f059602dc872858b031502de34a81f8816707e417181cf08e602dc059857b05fe2e9440440b3839e11cc0fc800f035e0b1c17f87150e321c748eb91d123f249d48728485088a043c072820b0c8602cc5c4420b885207e20d7c1f9035e0b14533892703f2073c171820b1622106486f857b0e92475c33d82578c960f02105c1f9058e49cc2738b0c835f07e40e782c7035e249c2398a6705c615fcb2c8b11092e49cc58641af83f2073c163864f05ba4c0c17e87150e3a1c248eb91f909421104b2c842d090e126415581af0416073c2038a8e84170f842bb86a10db6095c09283b5150e0f6c10541af87c207e416e864f058e06bc9fe82030416095c3508575016a48ca17cc0ef123d0b1e0fc842703f217741638b95039e254486f87550e3e529a163c1f9039e22442ee867505f22c4c16e82c712a2566423996590e3a125c24c91f917162de495e87c90739177633a81f9039e109c2ee8b1305f22e541e28a908bbb07e42138951039e193c16e82c5248a477c072888d16f115fe17191912dc6110424296588adb115c2478d9d191910662ef8419039e15b42bf80e50ef2162e4a885ed129515fe2b68419039e101c0fc811f12a2028c2f6894b092e28ec39a82d705c202e410a89168adb10640e7840703f211cc86f874d0eaa474438f86cf0afe162c2b680e5023e028c06a82ff19660b74a39458b839e437c3aa871f03f2177c2c5877901ca047c05195bb017217722c5c1cf21be1d5438f81f90b161776aa782148b17041420c81cf21be1d248eb81f9017256ec97680a30416047c06180c1024a1774ab687cd0b1517760fc85f50c164d1c548457f839e437c3a481f90bbe0d442bf82ed24c24a7405c82292b764bb4051820b2a82208407280f30ef2162e1e28a8a8aff10640e790df0eaa1c7c3a691d10ada039408f80a32b7602e40fc82ff05ae4a7487791d28adb11cc2ef877926e22b642f68ad28833109c0fcc1cf0bba2d1c20c8b3f126e11cc0fc8b432b421d343ab856d0bbe17b49938b448adb07e40e7893708e62d0cad0874923ae17745a38a7726121bf20fcc1cf0bba216c20c8b3f24e624dc0fc92bd0e9a1d5c5a28473168e4c9c2ef856d167612648da86dc8adb216c20c8b3f24e62d142ee8b47039e24dc23981f9257a1d343ab93270bc2178c2ef85f90c4247443a491d70b4e217442c83930f920f04105864b0cee13e42bf875b0d621dbc3b1856d0a4200745a5870283f307e43e4934a8833073c2338497084a43943a585250b16177c2f284188b17162c37ed1b515f1162e2c58b45039e43943a691d10e92475c23384970bba2d1c9318ac114ee4c245a186a1262e24dc0a289b48b17073c872874b0a4a162c94a46dd95f22e8c53b45dd839e33ecad785dd0416105436e8b45238e1a6c53b812529811b7667d85dd082a082c32881cf2b5e24dc95e87550d9e1d2439b8b430dba2b0486d96df017215dc1f28b3b0e6229da36ec1cf126e4af433ec74d0eae1936254927a8bbb073c67d95af126e350c5a285dd083a497459f45dd8ca225f42ee8af914ee073c67d95af126e4af43a4898517ce24dc56080f905ca488a2eec1cf19f656bc49b92bd0e9a1d5cb4896ff168a2b04500927a8ac736b40e94427a942186433a81cf084e169c3518563295a299a2b1c5630bf2437c3a68757245e43a22b1c4712b421d248eb8abb1209109e30c8427039e528457082e314cd109e33a84270d46109c0e78471241a177c993955f05c62a3a059d261020a182c5d480652b86561c3fd9451023e)))) (q (q (ReplayFast.packedGroup 6 0x263c65495d31a7e04940b8415382a6051a0c3c63d0251051e0f78128812b04a42828095028e293c0c34147825255740a341b18f7e0f020c3c2a50609054eaae8128828f55f402b4129945207cc42b8641171d03a620780b2810f054c64440038252000c2e38087022e03a444683a30cca293ca2b40e98006171c0438129060a025c60780030b8e16ec04381290b4e263c5f6801d01d231e48a78cd481d30c1404b801d15d2478c37486b30e8e24c44588341068e1d74b1d8c9c810f04a400185c7010e0e9c20780b3011b263c0dd8bec810f04a4001801d0b76171c2d39547010e0d044c78b2f17da233c64484d52cad021e05991730822021c07483b30aaa263c04681fd119d04a6001801d0b76171c2d3812914522cbc4c78bed1912051c103812518c5051e2aa84d50d4e12aa094c0030b8e04a4059898f0b8e16541a383a5195104a600e859509aa169c1a083a5165e13ec29087630e4a263c6c295ff195102a604e87bf1c09010e8a28b8e8007000c02b85050056011c04a8043026202a48b991fd277e11ecb1a97028153015c015801d0b4e0e4c0ab81e7131e2fb45978aa52222233a021c0030a0a00ac04a85cd060a010c42f80b4808700ac18285052822007402b8047093a4bcc0218bdd28ad010e5f68b2f154a434c574402b931e2a9406689c0800716f40218213003a02a41a083990086084c00e85a70556032c066800318f2332c66c89f9028e457496c80b503c604943b083fd07d206c465b87450402266a001c0cd000632040f58128800703340c380031992334c01591dd03c61b7c0ff88fa830f434c96c818707fa081c4cd42ab8426169c51c8c93181213548ae96570ec625b437082ab0a2a1b42054c043042602cc2b88a051472324c03a88df11c623941038ad68087015c2d3821102ae010c05991730152002c023801d0d221cb46b8834909a502a68b992bb044d010e02b821102ae010c1b8812506524d5423d831d2c6a535c090881b01160634054432986e20764025811e83b347f48cb84ef044d010e02b821102ae07648fe832929ba010a194d1fd0d222f5c06580c9146107661a0935508f6535c35580570422055c00e83290b7a1bec0c681d889bf2f1c46b432980ae169c194864909be35e2355c47b2362015c18e831b083a08440ab88a1076e1efc86c4649940a28e46498c0922ba13543b09657230e25b4a0b9299194115c61a0876d08060fb405a955b13a10e664f98bef190e28148ae92d90ec20e640ff8a3103c623020c3c0cb019a15c40c3812512e9061e26a81eb03c604a40c38c728ae332fc0f58c6c89bf032c06689f9131625d426a8187008e537c4b4432993e6321c50283291171134e02e8c6a872b01cc14a87e48623342c6e280c71c8105ce27d817327410c3e351823d8ca20f020ddc347195106d665789eb06862f320a9c5a917d903a66438c9d068e3212043c9f3194e0d1c665408599521d7c800407790ee015e1bc8c8b0165000e10981e103d636d40018d750126383c8a28e0309be0c0c2ab812d19a6134c6d281fb00ae192437b86ad228e021465a81b5005a003402486ab1afe03a4125823d062238446ec807723a609540a9408583d6334c08e803f1f46384411f824b1bb2379c6bf8bb9263a021c6a74003843607ac2d380031c0e171c709400383d645142698da51c1e380c26f81e11b6a155c1ca85710ed61dbc8b591471cfe32d401f80590e6202140dd834100060c3a398c1eb03c236d47078557299a384426e90f30ed645ac32487311ae9134e10981eb09a63764669875b1c22092c6f38d7f04c6540c25b8db68eb75334b0382631bcd134e669823f047a379c7088bff1afd06d610981eb19a60aac6da8e0f2336533425b84d31c22086c2d390f3049608fc3b58de71b6e37648c3916b04c609541308da5036a37f2398ccd3053604946fe470997ee3f8237ec65711051b761828a4f11051b6e0588820877328041dc46c385e6436c8a0882108464f62358c7d70f6e4f6434c451f8a3e323414d8c608d2b02d45c7467b80fa02ca33bc0b503e519c60e4808a8c430bcc06f8237187243dca3c91832281179619980b28a935a7405943ef87de15243a492bc8bc744040594163837e06f40b145e196024b0457f45dd82661766004801300c61d622c5ca1320c505065c781f3028220b22bfc19f052515063388d3a890f3384502823b1a3910a614b8bc2884f59ec9bd43a5aafa2e3a0abd57d074a022c45383ad074a022c5c788bb02ad0e96abe83a48833298460a43a5874a124431e83ea874b0e941d3804729a6448422b8423083a013c5278a4d026a025c1138213004a4b4c03e93b8809f1074027916e873b220c045432d892226340ca42fd8d4219cc00785eb0bda047c5049387189207240f9808b04221502155c21303c108861bc80b28417124c33741f98c4a18ac3f884f30c2d073e9d880b2838b4c2c05941af940a351c14c8d1c8317049443440b7880a53ca059c0b719f602ca05bc18b035e2e540fc80b3039e02dc32882ff0e3a47e48729617171215d49e795ee816f062c0fc80b716220b6c54741af83f2073c0c580b7162206bc321812b00f106be45680b3839e02cc4a981f9035e2e6423980b7162a062c5cb8a9305b60bfc38a871d0e1247e4a58961724ea2dec1f093c1112506be0fc80b3016e) (ReplayFast.packedGroup 6 0x1140a9866301120c1451781172d3d022604281530cc6035c02283050112194c158812d2afa26840418a25197608da044c08502a6198c329812d01ae0c14abe82b1008a00544ab8a25046e0c14044811703265a7a0a9c0d702a60c12096c0d7060a04b43288153981a0f02096c6a3010b035c3378657074a23d40fa4045808a035c1828a4f0dfa011406b8664808b035c0a9896302a6035c0f98045013604b2022c153008a021406b8a47038213b427984f12c8a0c3a0e0c15301ae291c042841703be0ccc31981f32216137c0a980d7148e0214022841702621a8c0ea957d2c89054e2c288f101ae1a4c016824b022e1aba022c04502a6025c33f4153808a035c33781db0aa1011606b8667008a23da042c0d70382021433786550cae071c0fa40858382035c0f781c104260ac406b802d0d761a8415584ed09e61fcc04284f10d2613cc276802d01660de40a983e105920b2c1258b01160a4acc57f42ab917e0702109c585038104b606b8b8f025a07ca0edc09b1a2d07666f28de3068a32b20b5c379016607640ed816b1a1d076e1a183491a1907661bc80b3200e34441a28ffe83ab1e9c351852f0f7d070606b8157971e07cc32088ec82a711ec46e40d782ae054c06b85632e4d055e4f2815301ae19bc0ab8a2d2e4d055e30781538382025c0ea81c102a65c9c0ab88a70751054e0e080970cfe23f401680d7076e551c02382ab02a6076a0eac8bb0cfd070610982ab01ae0ca457b81c103aa063c0ec80b322e60c0a1a3d0c3068e42d2194c21305560fac0c8818f073a02cc1f580d703aa55f4181c32900590aae155972685a30e9c8cb42ab8b8e0e8c33941d59f6e42fc0ea8c08838323ac9ea8af681af0aac06b80b3080a100c10983e1029a055c1d488a703820faa155c0d701660fb41fc840304260f845ce82ab005a0b440c7916311e62942155c0d7073107060c8818f005a0aac6808303068a07547da412d8c82070206bc0d707c20dc41ce83eb042604b431e844f08ae35b2096c12d01ad0dc606b83e106e20e7609684aa86e3035c1f08a2707d507669ea957d06f1035e1f082132e4e15141b8811f03b2063c2468d5301ae0e72246d1130b9107661f0802d06f2012c0ec93bf05960aba1b8d727042615141f08371091a0de44638047083a0762246c21300fe26941db437186e2045c65d97270426124c32b89e5091a0abc258818f09ae198c2a14371914232ec4ab82132e4e15149d583710aca4f72258c2cb005912ae109818f03220de2121cbfb198631b41218c34893b14b429c81b0885711dc36a842a887f47443c98a1b0215107eb6e86a320290cf619e91130e0910465ab857d14fd103e03c83db02990fa63a18b6516be2b1c5aa843f14f90ece5b58b0105cf24fc1738ac882e3037c0b88645220a596a156c8e113221bb20b8c47d01e9050e350837b0bd6003c1d982fd02e20fa415685d30b96163c05a866f10621044248814287d305c41d982fd0d420dec00785eb016a282462488311312173ca278c250b1e10420b8c3b305fa045c1bd800f0bd61a842f683b305fa078c0f58c490a5228242f3883107d653743378491028602cc10880891a6e456411980e102e218d413095832ded0ece350837b07460e9663481d2874723c4634854287330b2c258437b8d4219ca0a1c0b1015a003c3eb814284d30ff424c96c6810b0d1c042416782ce09a413989ee86533ecc0ea832883b70de40598ce30652076c4394329901642c2181cd5f068a42da155c349068635440ea8cfc8403107c11041ff820a5ba414941dd8f9e02ca0e8c4972591073651e86a28397395469680c71bd106ee82c87c1047e40820c3c29502e34184699416b9ffa0d1c803415988fa036637987cc80a721040c580c70fc900b60169727005a014c0ac8212813302644f44053805a014c0b5805701b222ec634416b805a084c0cd97270b861bea06cc0d9005a00740e888db117600740e8802d00a6236c02b81538b865c9a06cc02d01b25c9c2e1854281b3014c016805707c21b44b93405d852e5402029c0d900a655f4045405381b200b4109816f003a014c2d388a702b2165c2e385bd145a05ac0ee815300b905ae63880cd18d505660b78179031a064400186fa82a71ebc2e185c70b7a000c6698a370692051c05996a102d5051e06580cd12e901c650280711941036601680d9025b055cb934129812e154206cd57d008e127443f81cd177a032c57b802d1176150a06bc9e50115025617794c7023e138c6c440939442047a046c00f08f617b41e084c90f7d021e0388405194101c606580c7146d014eb93802c806f0dec059402d825202540a38c4d006e00b4aa388b70746515a01bc129028e31340a98aef02e202340598ca9003a2fb426a898f008a02544e380710726322404395ff0072072c27c91cb0c32566a016c8cf025a263c0b88ca9005a0c0c0948147189a054c577808d01662fb40228bf10c7e014c0498037072657fc01c87230d4a035c05781cb237e1f3a01bc8cf0c7e024c4c78053025a05c40948147189a054c5778957022e1abc0c3803702de19a201bc129131e233c0b88ca9005a0c0c0a38c4d02a62bbc0468bed113200dc42580d902b230420c3c98f195200b41818bed0d6e1ae4352872518ce476a0b8d57d028d054e0c3814702a655f45f68b2f003a)) (q (ReplayFast.packedGroup 6 0x1a8c022865712822a040df8281058e2d644dd83d100e62ea42608b6081b30e8c91d869b0746498469e809b0c26213403c814d10ea2db436b9581236a0b3c5b08433083a03621d1c3a314121a8c3218a3d16c201e490d814c874719741d18789105e43f422c85070e4e1b5a1d1c65d1a821a6c36b804507824d74167439d8bca0f620b1c2b302c50e662c5822083f327d40164021804207e21c7d5a50fc90df632e8c1682af0bac0ab41d188ce07421bcc60b0b110dde022898285a3011c1684375808a1a520a5c65b02950dce32f81e683af075c6ad4371808a22321b7c045110d0d061a0841486db0d04240432586820c92195c34106550c9e1a0832686d70d042a740b386fa02ca1b4c37501650d9e1bb80b2863b0c740594365881202ca1b1c40d01650d861b180b286bf0d940594315862a02ca18cc31901650d761b380b286b30d74059435786b202ca1aac35701650d3e1aa80b286931514059407f80fe02ca1a3c53301650d1629580b286370c6c0594317862e02ca18fc31f01650cde29b80b2866b14fc05943338a5e02ca194c35f01650c0e1b980b285fb14ec05942cb86da02ca158c36b01650aae1b080b284ff0dbc059427786d202ca128c47b016508de19b80b2845f0cd4059422588fe02ca109cda1100507d600e808b0b5206445f741df868e35720edc2251ee605dc67a41d58202561a0dbc4572a2906ce022857282ff151c0594175a8fa480a0abc5812d5d041e7008d4d1ccd02360468cb101923302046c0cb019a35ca042c085011a011417e845f08aa01f4188810706fa15d4094ce611bf6031c6a34107811a047c88996e9269a041c128800f0361041e02591a6811b13ac0469385023d0236275807d249a012c94892ab0119021625980850a5e46ac948924c810b011417e807d0622086c25e84b308aa038c0838085232e002c338410780fa0c440b78181025212cc022861900fa038c08f92910682055c66f8d4919e2352c65884e5020e50020abc157018e39947138e2f1cc6041c28a41579b1a368c6fe91e3020f4e9c0ba40e380fa0114098804d09e647f48b9847b01c645145b9817b031a041c2f68023249a27b40d980e502ae06c428583350a220f840bf941103ce0f04b6480f702460c440c4c2d505a64cba0bfd24d031a045c0f94157a3fa28f4083c0e3008a0a448fe804d09e645140c68b7322e611ec027813100fa05fc0ab91b1235a1efc24a83c1013e444c08381f282ff47f48b9847b09e6013c0988045106219cc0bf954a82af45cc1aa80e3008a0a448fe813102ae5afc187913d02ff444c008811e82af45cc1aa80e3008a0a442799145026216ec52187bf0782444c083811e81c701f4098917302ae06248a2854502fe14cc02291fd0bd213cc24f85ed13b220c40ea81e7036e0d5c0ed847b009e118c0ef90d922264434ab480e303ea5afc11941f5808a079c12c81ef84fe3d647cc90232cee4152071d1fd22e611ec1ab804f08c60134098868904ee038c0128125290d077e6b487772be1076e27989d9009e436402681310fad07568fe818922e6055c8a284f3008a14cc4ec85e901ae013c0f99129105a555a0e0c5ab1fbd055e0ab867322e613cc8fe813102ae20c419a804d08f6035c027807d222645140d4850d026207520abc13109e647f48b9847b02ae035c03e80450312444c8a281a903820df408f81072229070603e80d7031245148fe9113026213cc0269173009e0d540e0813108f60756022811f015a20620e0c1a908f607020e3ca231fb90706286883508c2198c0ab838f038259ec0ae827b12b507061c7850d08c201143438689038208bc306895a838333ec0319637276906268fe80d729660f048da86532a021c220abc5ed13da191206bd1fd22e611ec2798131008a07ac06b82fd0a0217b401189ed03aa191206bc04d09e6466c022821101ae444c0a9c30f0ce5035e02281eb023d02be308846281070cfc758407d808201f48cb84ef01060f048da8491015e4e1c08b80d6825b08442e685a3060902be020807d232e13bc193835906d2020c1e08491236a12dc69d82330112326203ec0831eb6010409680af222613bc95d85ed085e1e641ac807d24a60a5400a8d0522b2474c32b82bc80fb0114056807d001e00942f6841d008a03fc956881902a622f4418954b1b1d054e00780450cc6054c35196bf221e1844415962682a708442e683052bfa5032057c083078246d40a9915f015e45520a9c117025b020c5c78129078246d4329812d03323262096c083011604a48da841d1b26555a094d113023d035eaab808a815f005426b408984ce54da042c5ed1075020e88f808322e60d6402093ff23fa013c0988f5b008a021488991450bda01f40448657020e07b4b1392ac811317b402281310cde43640f681e708f604c40838819255a589caf88d3d039a59d42e64085a23e020c8fe81172965020e0f9917323fa13cc9ff8131228a211c03e811f0f9a026c525404581ae055c06b81ef01ae022404283c1025246d402289a1010655f41db884f069e47040c481930f024e1cb4f408592e60112041c0850782020cae2408581ae3032041c04501ae045c0448bf1010a0ac44d080af0fae194c331819313422fc40968083002a08dcb4f412d80fa06243c0895a8113022404b80d7181e1614044c08501ae) (q (ReplayFast.packedGroup 6 0x2d43a9830b020a103c08f892d08621074190821286df105420685a706ca0e142f283d9124a0504489836f044a182c233836706d20eac0bf8aca88cf0d942f2838507b21eac18c87c724be20821b7c6a306dd105e3518376882b103449a892b124a062c2418900881f011405a818b0b224b02206c9250282244c204d0db008a194411e888d22821dcca088a1d13f62ffc1f540ed81da1c3a1f8c5f10ce50efe9278afe877b13bc195437d828601e2114c31501d20ec20a0c2290316050403c837d126a0ef4499970b16310ef601191c7125a0e8e16b8a3a86fb062c1e289008453062c67d814306fa03e495083a5167208a4ad9437d828633ec0c5893512660b3e469890083a31de40e885df0616365a114c251031601140a18cfb167248f43a68787257a0b3c59041ad816a02aa0c5c92f03162c041148ab9035a24ba115ccfb00f108a611489af04562124082804519f61944b6f837d143a27ec0ae817b030209c40fb437da1b60bcc0828c390c4222349ec4229845624bc1148b3119f601e46aa8ab90c2605bc08282f321b65adcb6f42698e321c6c8e886cb02160e8c06a420d85be582c0a792410419095e10880788317062c598422b925e2c045998229166211e415085f9224a0bfc2ef871523ae095c9464229925e062e0a18b0104560bfc114871500da01d40398225135e05fc1348b330d36062c0678ab884d305fc112814300f24eec59185e5006e02cc1b280e306fa09a455c437dadea2c02134c60b0516041423191051872444c120422b85ae471c15042299602247c17c80e51809062e0a08229166229bcb05871923a2062a114c141035b0ef4b59418b80461fac594414d8bca0f720a0c04500f2101c1ed82d905be0b5c0a087f50941050603c80f90b22087206cc045098d01e606c814d035a01e423981410c86062c11487ef166d08a60a0864300f205341d280d88317062c8da81410c8606b403c80d9029a177c2f683a523462f2a0c5c1ad108505060d6818b108601e40c5804505da25040df929d045608a493080b91b2a04140a684730c160b1c10d81412a82223492680a301625364134873510420efa0a0c0450cae25ec94e80e5022e05648b380f52bb2031401e804b02820dd419c94d92d0a01d41128333006d056620e8158831706b403c814d01b2103c1be818b0d460f6c1fe83f117660dbc5e0418b835a0df40c58b3686fb103c2048079029a036420a841706fa0f6c20683e1080601b40bf842f844a10962f280b2882f10540c5c4090516103c03c80d9029a0b141ed840d0f82032c0c54415881e05340d6807901b21a8c20a94a1155a0a045df836f176227dc1ed4415829a036453888d31669103e20781ad082a0362204c1ad00f203642048073081a103c20acaaf05b62cda207c0d905ba5c12206c14d035a01e4239804501b20bfc1ed891f0e3a0ff407291f9111a49d45d984850f2d10260d6807901b2086c082814d133a26c44f096970502234c16283db13a6277c62685871096100c2f2860b2b910e9617091e486fb06b40a68b3714e20a0459241ad86fa06b41798643029a01e423980f9074a047c072937105a608f46a186b507e2177c3c794bb177d0e96328804500f20df40a680b50782350c2ef83a50f0e4af41dfc3f1173d0e960d682f30c8603643a687550eae1c7c93d960b15590df61be81ad05e6190c16b80d9029a01e409280f9254217941ee83e107b50df66a18651035a45c433741ad835a0df425190db008a19448a09411074a030c1e99419092a07b408f82bb01150e960d6837d21b619448a09411008a167c1d2841307d6223411e80b52a02558c0f983a982f227ea1d2c37d21b658d40d68651228250442bb80b9029a0e941d48b1d07ca2c921d4c37d21b619448a081ad282258d41d2946f075227dc28f43a9835a0df486d8651228250440a680d92c6a0e945cf8a9b28de0fc416d8c8c874b01141f5888d016a012451080f486fb0df406c80790c8606b48e392f116690df606c80790c8604ac0a6420d81f201cca9641ad80f203640d6865d228215dc86d80b9109a35040a684732d220e94224844b041a4af43a4874d0eaa1cdc3ab871f0d9e0efc18080d10146223c1d4837d0c3a177c11e406f89f601bc03a8bea86fb2efc1be8bc8875301e40a684252b02468caec8bbf04920f4c1e684b8841b01e40a68a1104190e9603c90db0172053423983a5227608321d2d2bd05a61d5407286cf243a5502106c84d07c2083426292a6841b05341f883fd109a436c3a18bb7016a46620d6cd3d035a350410f865d029a01e423980d90c8603e4b4883a505be1424b05840f2a5a17d438a80cb041a1a621d2c14d155a2a8c022814d01f24a84128923d0e9a1e1c95e8a9b059f0f8405a8315076103661d28b6f029a03645818079099a190c1d4860b08122d8407790e523461d243a685df23ae47440a289bb05162a0499f844b242a0b3a204c0d9074a01e426686430752182c082814d16de47049268ba906160394540828116b21fb42f243a9874a1a8c1bb86d6874b21d41d28b61083a011432880231c0a1b5c1c28387071202d41e0888d0f9a024c219883502060d0411780ae874b053403c86512b02468c5b685df0d3619b21d1c0a30b210b3e112817f0c89036650480d916de0e8c03c814d24c2041417688752d7e) (ReplayFast.packedGroup 6 0x62e15c803a8283555c0f9410d888627ba01dc14103d2084c0e8803b021a01cc147818b06a601e445689b3078a264a086c1e906fa084c0c5847303a2050410e828f0076437c20387490e9a1d5489391d723a21b3c05c80d50146436c4d98993268e112c2c8810c843b084c01d818b043a101c0a2421d86fa07a20a2c473257a0f6c3a6875505ae4744367877b0b3603dc8f9403b8076051457f403b8076087457d8213031611cca58874d23a20ff424c81d1135a01cc0f481411562182c23e94610e0603dc072843f28a20d3c5d441458316087457d821308e652c43a691d103a205144d6403b843a2bec109818b07fa07444d68073090e07a40e88213102e089410e8afb031611cca5887550d9e0ff44d6807302822ac4305803b15fa149c532403b845200f401d811e8453205c2f294e301020f642478794843b062c022821308e607444d68073043a205c20195e50e9a1d543a7872f0d9e1df41418a6517a62bf44598079043608a46874283abca1d5436780b92b1508a62d3851913460d0490985b2843b29940e889ad03d2084c10e942d00f222cc2c68afd05022c1a10ec0b90bc62bd20e8c1e9045201141a981d10516087457d888d05060ea4583428386a601e410e8a65008a08a457d888d01ca02d4109818b21be1d34203828115fa0e14919875326220d9210ec045043a22340f481d1020a0d4c03c818b080e0a2c305821307b60b5c00c82828753436c3108a1c843b07a40e888ad04520d4c03c818b14d20f1459041d1808a05041148ab5016a0d4c03c82130316437c3aa871f0e9a47440a08ab1102a07a417f8d4305ae2afc06c83c501ca07440858ab700ea17b410e4353828607a2114c1e904520d4c0bf83a9051607a411291050bbe084c0c583fd1e0617b44b58a9707b50ea60a08a55028208a4109818b08e652c43aa871f03d2450c6a18abe86a70d4c8e8874d07ea062a1a9c1e906fa0fe41098477031652c43a6874f0e5e1df41a985b107520c342bb821300ea07a4896928525ba2cb21d4c7e304250d4e109818b00ea15ac051839b0b221fb2114c1e90452144c0bf83f9042601d423b81e903161e1c3a6872f23a244b41a9830d15fd08a60f48213045201d41fc818b0f0e1d2c3a685250e5e474489687a315fd08a60f4814115620a2c30582250c8e19142ef81e904261a842f6818b13ee25ac57f414183d2050c0a08079031607a41098473080e4af43a691d111d20efc9b841e9842607a420b83a9045211fc40a8cfb0ca201e40c590df16321d3416b875723a2036407284a9260d11fe0a081e888f7028c05880ad088a1cd220bc3a903d2050455e43e5808a02d21d4c229081208a486d841700f25b7c97980450ca2125421083a883d308a441c847b008a19440f480b50162004457d90db2dbe1b0c0c580b90aee0f9457e41e9845233ec03c865108f60bcc86d96df0812041408f818b017215dc9ec947115f6039420383e50bc22bf418583cd03d111ee1098b05156217f423c8229082e01e40c5921f0ca211ec57f8251247a1d34ad0447b842619f4872441799f608a61098229160a2c1c23c85f9008a062c20b807914ca0a0457e88b315f612643c383fd0e9a474423d8ab105ea5a8c8f78a0f1e020d8c9c092eb215111ee0c5821304522c1423d958115fd11ee082818b042608a420b8079008a2c1c532828115fa22cc57d87870e9a4744397875707fa2c1423c883908ce4e349934467883a09441b185e508c60dbc19b8806882f169c351818b04522c1c582821321be1d248eb8a6507df15ec971864b0cdd08a6114818a86df0da403e80b28453084c2398141008a0fbc42a8b39157e119c08f80e508f601b40398075136608a49f194b126e61d34225875726c243a428985df06de08445c78673078204fc07187bf044208bc2dd90e286df1a8c3394229823e03941b78b2d0452105a23dc21308e6042cb4291d10932125c3a68b21165a5684af2822900f1119e1f78045016a4f8c109847329621d5438f80a305fe084c23994b10eaa1b3c1fe8141157e041416b812701720342221d14528ca10e21f7c3ef08862cac2738a7288870fbc428821314e65bbc1408b2708861f2420b444384262c7c1fe83da87df084c46985f908e6119c22190df16321d3416b8757264e177c10e959704250876109825123f64804007804b01ca03c410e80f7024e02e441083ef14d5119e10988d30bf20114239807908ce29b43ef8251045229a41fe93670bbe0f048fd86530caa038c5e18c9904220a52233d581042508a605a82288753095433a84cb05e6062c86d94110b4e084c250811f03e6022ca8083a9043510560208326881f08bc231440d881a1b24915859a881b1d5c8e8851682af2bb40ab44018b86086a1d5c31523810e5e24e807886df011405a81d0861333441ba42cf916601e2109c21300f20b3c0a18932859f24940c5821300f233ec16789348427084c494830912560e0c0c5849926a61d2439b93f912010c260c5821312520fec1b7892d26621d248eb89250282244c3d5890106120e5c2738934872f041402290db0d86450405c80b128de0f34970811f00960e5a1b7c2131252062c24c93530e92475c4928141122624041848213031626a41e28934861324943258651126a15ec1844213924a10541c2836f031605042008913008a))))) (q (q (q (ReplayFast.packedGroup 6 0x54c28786d901e21f340338615052206a452496211fb63f746e08fd71bb63f7a0a9c00f106a20148b385d50662118a09ec045016a2ff400b8753019202bc00780cb81d2032a070c045016a005c06480af001e0dd4070875317fa171c065c38506820e1c24791b91afa350409186a30196189420787b881c3005c27783a106e210d4461804b05560384331941901e903860be866e802f03243398017061246d41b991451b2d005e33983c10caa12448da87dd047a032402280b506e21d4c185804b01c2005c351840b0b8e00ecaab961100264a4c51482c5027a2d5c5b58a7f1b722da209ec7e31286251449d92fd1205005e07083710fba01143a9804b01ca02d41e08655047a46d40078017019202bc1f0837b0f9604f419083790362054c39080f70242040c091818925260c440f0824282a70ce41a0413d8782011405a8491236a03246cf955681c30dc43ee80450ea6012c33983c1047a003c07480cb062a0d3c18b830f234e27b4b6440c9808a0fac06480e1027a1f7435e8153027e0cac3a9415387d604f43ee8045030904f61f58045027a558c446413d87d613c407080c9008a04f419580b5008a07cc1088203075d038602280e103f6038423e8045047a19cc35185c70ced03861f5804501c208f41e0867323f619541d384f3228a07cc108818d032220ec35140e18bda032402280b506ee07cc2e38d1b086a0812064c0c907560ddc128831523f60fac0e79563083a01140078663016a148c3e681f3046e19ec0c88036819303a4064822502a6032415582cb04fe0894074836507d602bc00784f10db21efc33780cb001e0fac27886d90f7e17cc02284d1111a459c07040c9815e35a4074836507d602bc1b8804903fa13c40be80c91a8617cc36c81950baa469c231835b069e08dcb3c80e187d613c46a181952ac6012401d8079008a003c05a852303e606342cf80c50eb233dc0298d57082e16a42aa93e520b903261b883eb00920d9407481fd09e205f4337800f0d4603841b883eb00920d9407481fd09e2558c0be866f0d4618943d38045045e03220bec00f0ca61efc2f9822f0c1205f20fec3eb008a08f41e086730fba1a8c0c18185a28a1d4a0c1c049008a003c09f81b113da08bc0bed1a72d9103863dc85a12bd9032633b817928261442057c0af008a0612057c18301d20d9406485d7008a02bc22784530196089412885f322660fac33c9557011e0acc98740af808a02d40be80450192175c05783eb0cf2060c0748b8f075e0e1c18180e124fa07f48e98279043601fc0d3834711690c0e0be83af070e123c05783eb0192060c0748365008a003c181845d045e1ee435191b9091e0accad6930e8607118cb5f935d111907f600780e10f22474a0bec0af07d6032433181830bae011418a831909de0e842f98631092a57340b18c38815f0f940fe83e5009e0324278818301d20d942eb800f07420e1c1c4849f045e02bc6a186250c5a168401b851100ce00fc0be40af8d4644cc05793c308721e449ae41fd809e03243318494809f123c02783ae830701140fe8657030507f6064804503fa0ac6461888c83fb01140fe82058ea6080e1c2834083fb19bc06480450b8e07f42478889065907f633785bb0b8e17044c680c90bae011400780b5111a0dd4989877326ba44cc27895630f9a56dc40641fb886622320c2ca090307006444640cb844a03a435140c997ea0dc204bc1e303d60faa034c3e100f210141f983ff029a03240c1821b2e4e078c2268069012e06140cd8e570b5638ec0fe8e3080d301e41f983ff07c210140a680c903065c9c22681e30436032c03481fb040a16ac2d682031f7d08166b285af1ac107ee0c2819b1c1634ba0c1c0790306032c0348d150b56344a0c1c0791c8e16ac722409780f2025c2d585ad1cdd025e250807880d303241f08079080a05340c1806903d201e410d819920e216bc8364069948201e420283f307fe0ac41f0901b00d2025c0fd886b181d07ee62c82b120060ca418181e71dea4b1c0b79423091a3d441028ff91fbe09ac31c857e80d331647c3830500d2065c7a881fb0919060e06483e100f210141ff83f30b5616b40c1444d816a2a520c1c14d0306086c0f482b1091a508c226448d952a045c9d186bf0dba22320c1c18303d2067c7ee418382de5c9c0c1819d03c63dc42588fbe819301e424b848d093a032425585ab0b5a383c5208dcc896313f437a44ab8192373c10d81991bd5127603c8497091a1274723821b033a128673885af1ce9127603c8497091a16ac2d68e771cde39140ce8400892f01e41f080cd019624346bc821b0b5a35d40cd8d6e891b01e424685ad092e03245058cb50436066c656449780f216ac662448d9972032466344859462032445c4129807601c468e8be1053a12548dc8cfe811b0234094447fa13a104c11285e51031105e7cf829d204d0f26187800f00f245c420b847f213a104cb3e83c9089e00da23fc04503c6120423f44178ca2003c27794dd032a105a240c22104021014141855888ff194402b8d7709de537420bca330bd21f0a118c40518c1018661c801500ca018411880892a090c1e18385cb00f10fd62ef82e322490efe22a845f06d10ea61fc840316990d4e4a0803a85070b5c14d82299b1200ea10ec34900f1084ea0883d683d340440e8c5cd00f1) (ReplayFast.packedGroup 6 0x8841d4840307f2272c4ac8a992de22eba02bc5c30b8e022caf88ef10dde00ec11082c5075100b600f9167270e049c06281172e4e086c0b7802d092a28d4211811d17aa03d40258bdf02761b9c8e58bdf00f22f8c1d792e5213a10145f0402d80f2008404e801f024e0e141e983c7005600ec8bd80df02aa03d4202817500961e9c110402b80f206bc014c9f7080e0b145a64021803e459c9c3809d022e049c0148bdd00560314016849507a20f4c1e3838b190e281401080790b560072010d167270e03142e180f300ae05f4025802101e900b6016849300ee171c2de85c311660f5c02b85e500960c9a03bc49317ba01e410d815903ea022c6438191079a0f541d6807682b3195caab402b8052045c0158bdd003e459c9c38127018a0f1c24a865717ba00b401d955703ee576469a4029803e459c9c38117024e00a40158c4d018a0f1c24a86570281054e03384128053007c8b39387001e027408b812702a600a4062815902e6361c0be845107a20ce42f28075030a015c322804b0779061638884010a7a0a1c3d887b305a905f60be80570b8610040bf863700f208c4231417d809603d42118463044a48cc1934173824e045c04e801f22ce054c0148159270e03142e38cd10796005c84e822502fe00dc889864482b300b400786290c12182c312816d027a33440d38055827e27b2014c153005a007c8b39387013a045c09386390c5618ec0ac80c519a20f34b7d818d03022fcc6418c29185e31fc611802900aa081c0b94159805a007c8b39387024e015c02580f50846118c06285e502b20b3c193415987aa34e20a9c01f22ce4e1c007809d022e049c07986a300ce19440628153027a307c148805700961b0a0a9c3c7287e125422c96dc827b210406689ea81e700b400785c70b86084402b80c5228a0a5402588b31042444c30b409d81e6002c0068a0902a600e404e813d0ee619b20a9c03b0922490c09e9557188d04f601d95570197032c9f0409d807630e404e40f3824e045c00f80f30233282401d40f3852e03cc609811902a6311a079c29701e604f47d8829d2072054eaec808a827b323c08cc09b2aad03ce14b80f301364dbc04e955681e70a6414d936f1f25032609b81351a1200ec62380c901970a6c14c8f92819304dc09a8d0900764f8462340a980760b74531409d98ca0a64647406980f227dc203889e80cb3fec14c8fd0809b03d400fc127083a03c4079800f1042013400b801f0826096403490c7201a01e4032821a80d34f642d0865d21ee0fdc677803a80cb41a40cd94372189007e00b804d01e2049c00780f31042107408b801f086a10c404e87e7015601948a28ef10692085c03480a901921c8423182910c2a160a064c22f069e4daa054c3490dfe06a42e8850f187a0d3caa4849e80d31e641ab872b0ba10196007882119ba0194034409d89e6022c66e806581362d9caab401f809a049c0798117003e019425984b70a6a13a4620853909da114c8c68295050e27c200fc11701e203cc026801e812f22bc0ef83f91541007e093801f00cb1074034809b1412555a00fc41d012e024ca71809d23f6110c2f7808b030e007c0328036813b11f40c38250812f265c0e94093842204fc5c7406983e6074c045821123350136026869b012501360788127001e03cc410841d022e025c03c86a300ce194420980a91c0a51c44d4809d07220a443e684bd00d20164045854b01ae013204bc0f1024e003c0798821083a045c04b80c90116026c15280a914a6171c5c740c9812e03c4093800f01e6208420e8117008a005c054894103e600ec00c85c70b860844221919b052a094425981b5231a0b1415781ee8153026caab865717d1025e093841d022e10d404b808b1de207ca04bc09b236a555a049c127022e49cc00780f300ce47042f680e3012627b40558ba902b208bc05440939a06022c0e683f6810f01b42028087011a0a6472680c71bad013624080568087022411a4017802e0f94033814300860eb43ee80930db1010e00b800f008646d41e081b10caa46749d184f3012e2f0a021c017008a010c1f282b10761010e0338045001e013419b83490f7e19bc2e180b500850136033814319f6169c00b804507260324108809707620eb49198ef1062a0c6418b83871756169444680f5002a0a540b48081009a33ac08c838f25b2453c78640c980ce33ec00b804503d2174c06488b30b49032603380171b520c5497f40af858a00ea021c01700860ec204bc045012d01a67ee81c11fb1019e00b8045016a024c44683ad0fba0ec446180af22ce019c1bb86a304ee0d7436c838709de2eac2f98389246601a2057c045002e02d444683ad07121f741d888c3091e019c04984ef0be617541bb804b234e118c11b86d9246651b41aa838717561a8c034cd4108120a4403c80c50b3e01a40e584cf20c5019e00b8045001e02d41d683b10126123c1c3820b0fba22343dc862f0c4a012c461822f234e118a027cd0503d63512026cf0f003a08ec8124017802e011405a80e109e2013c03383a1009a02bc1558315111a05f424a40af80ce005c02282b080cf011405a8bfd111a1d4c00b80c9015e003c03384330c5e0db40654067827a038400b8045111a558c05a8bfd00921d4c1c38385262610ec02784f1019207840078393068226342e085bb0fae)) (q (ReplayFast.packedGroup 6 0x6ca026c0cb1a5201146838d330b8634b404e86a317b60fac209814b010a53ac02640cb808a341c69985c31a5a027403c86a30fca16ac6979171011a34941418cf8815f0d84050c0172139027603c8d0727aa07840c88771195a33e41b58d2f0f8a16ac69383611a51026e66d8d071a66170c02281b90275025e6948d2b1a4e0d0c110408589fe0212046c4ff0abe021666d87e504920e3c45a8d3080ef091c66640659a621f941248cda809b32f467c87291a5d01268a2816a803f00a401d801f020a116c94e945726ba1f72016c1150b7e208a014c01f02420a5c0148021003e041422f8049009a00b4046404d852e47dc026402d803e116c22f8103004200a408b82970092019408280dd00ee168c94d88670436002c15b81e102de00b4949835f010a025c14c8e011e5242bc3fb90a4812f31d46558561258d02166ee8f0520821fdc81d402d805a00e203bc2970042007c22f845b010a00a2032c13500ca345c04685bf01090126010801f08be116c0148117020a118407b8455009202342e3801f08be00840148077011b46e41ec40778052008400f845f08b601dc042d1072aad01de1f0801f08aa03dc22d845f08c204140108029022e012407285a32536219c341866303c21a8c9c380e100ee02142574049826a03945c7804910320454411912907c216ec34186630d463be44bf86452a0601dc0c9831080cb00f494983630229013603285868053008400f800f022e4fbc3eb804901150086014811701160084026801f08aa023422188dd0421023602491a6810f00ac62340578242007a010c01f0242013400b8413003e040c22f8455004200f4520929306dd008600b81170826096403c8029003e041422f84550042015c02583672d1623bc01d8087035d015e08b8029003e118422f845b08aa003c0504021811a01c42498c270252008401d404d822e07cc014c01f02064a6408b8017013e007c081810501ba118422f845b08aa125415b8057009a026c04e8107008a07841088165005216e46278697012e204c50b854d051e266417589ce812f444c50b89ee8053117c22a8097222600a204bc097006d027601e8081008a084204dc04d026a096420987a9215a383481f8e6d0532031c01d8d5d007a2064b9381bc809b04d42c38d171fa23fec01e8299009a206202bc01f08b6005c04f84950cc6015a033c5111009015e033801f022e040c04d803d0102015c5c781931495015e00f8103007a4a4c22a835f00ad026e04d8067003e0374082845b002e027c24a82b7022e117c22a809d115e170401b80e3171d027608b890d148e2fe204dc067003e116c00b809f092a045c0818259082624343318d0f007a02045c7846108aa064c0cb8645061d019e00f845b002e027c24a811701ca019c331821b08b6027c24a846108aa0c3c9578413020a03dc04682590ca201de8da818880cf007c0818017022e116c04f849500ce037408282b70b86171c03b82110cc60a344f7407788b60a94348822717ae002c88981f925260efa033c45500920784abe885300af47ec8d3404d807601140de402d820e0a647278ddd018e3482015c0cb031500a60ff89ee80430a6c6b5401f803e049c00c803d29c6045c0ce8197171d007e093801900b200f494994e3003e045c010818f005600b40608363005100ae00f80210032049c01e94e3031e0164949809d2602108c0158057009a1794b1a405780f2114c11286a3083e019c32893d8809b0da400b91fc805700f41ac827f0262006c211881902a60f1c02284950d0204fc351866313d900860938019007a045c0158057084658d41e384950042022a015c02b003200f4026402b824e006402c803d2526045c06f8423003658d42f2802a80af2924045402b811605648bd80568043124404d815880330064010801f022e01dc015803a80ef4a74aec8b8e80574e1c14b82c903ee0aec0a04029971e07cc2e695d9253a168a00cc021003e459c9c3809d022e049c01580290b8e170c062955b00ee00640a18045236a084488982950732088406681d8803300ec1628143008a08442e185c701ca0a5400c80af128624fc49e9377128902be02282110076169c03a8073044207c44df8ef105d20cf203bc69d013900a610d97270056007c9c3800f013a045c03380290922056432b86510ca6195433180190d46022c3e5804923fa06340bc813f050a20ec3f8822508fe01d416a82008053019c093802d0436027400f83d100520f1c1e6909d092a534ca0c845901ea1a6402586a302fe00da014c02d024e0f44033821b2e4e01e4015800f013a00a41e0911300ae45ec0df935d058e1a8cb7f96e10442101464b4057a372084a014c02d00ce086cb9380790056008400f9387001e027408b8941007600a428f93d9092a0e2c0458019009206448fe818d02f204fc35882212bd20a1402b4029805201e202bc07505a900b600f9167270e3c4a015c021003e4e1c04e8117005a124402b821b02b2195c01d802b002e427432886630d46022c11281828057005c0154057805a124c00f9167270e049c0628021013a045c2e385bd233a0f5c2f280570116576437782b9015e0ea202bc49102b100b600f9167270e049c0628021013a045c07283d1005a171c2de85c32a7e0f5c24780572aae23cc8bd821101be05540ba80f50096) (q (ReplayFast.packedGroup 6 0x10c88582f68087003c20e84130422163418281a5281e0c1c3158818805702b40158413018a08443a0402b815a003c3eb828b083a0f1c24a8063034a078c5d487210c0e18ac31386050cc200e490082c300860bd4015406383ca03fc61e40578032002c0168315063a10741b0834f06be0aac03b81a70356440c0f182110826015c05084bd2216443403181e52ad205b407f80e12d910286056800b005a0c7418d841d069e0aac17b4057805a002c18a835f00ee0d840d582110826440c0d38019015a0c7420e834f0556015c1e3806303ca12543e680ff255a5b2413d8c3c80af00b4005831506be01dc1b081ab0422104c88181a7003202b4155834f06360c7420e910b0fae1d6440c850f022e09f43db8426803301dc01682ab06be0d3c1b0800b06360c7418a841d171e022c10884130032069c064811f00ae444c00f830f236e337202bc11f2216444c41d4019805a002c18a8077171e0844209808b026a0d7c1a7831b083a015c00c811f2216007c091872080af002c016841d069e0d7c155829104d6011e00c8214804f005c889400b814200b41b0835f00ee02ac2d3800b096a13bc01391b5178616fc2e38f392196358c8a790cc804f00b4055800b063e13bc25a80a106c20d7c1558077004e011c5c7808b0b8e584402b82b3003e0ab202bcd3b00a3049402b404780ee00b4155835f06c20284055800b09de0c7c01384b506c603a40568391018a01440318047060a2f0c0d281250b4e007c69d88d1052a4b7c30c84ad0ec2461c06682552516302c60c824d1865011e03b802d05560d7c1b080a10156002c277831f004e0d8c05180b901d20f84185821101a21b1c36587330e9e05444e889cb22122752013c4bb096a009c0568759022e34ec46880930422171c0234093860a0acc5e140278966169c5c780930b7e171c06584bf004e05a40b385dc804f009c6d38e1b1af608240ad40278ece500c7ba400b805a0d8c07485a701420d841af807705a2465c5c780090016009c2df82110b8e031406b80cb256a1ba43a38c030182136c29084f9219d030626a852122ba13dc0b48f748157054c0168365018202aa065ce2b19ce031c6cc40c1819600b41af84bb063e0304211882101ba3174056821b154e060463b40c1819600b418f84ef097612dc1af8361069e0aac03b80c101e23be486d96db01e6006c11c8cdc81e72064347875881e301dc01682ab06be0d3c1b080cb09de0c7c06084bb10460f7c1568117011646e41598cdc818312ec25b83cd1042030418388190436038415690d519b9038607881a704fa09ec07040f184ce09b4070c01f2559032e0168365069e0aac03b80ab097613bc18f830f01965afc08296c90781032e066870b0c56032c23140cd8846573407a82408197469c3eb80ad023d006600c811e819304cc04c8820816b20d41e040aba70a0b4408f40a1805a0d841af807702de02ac0168361069e0d7c1558077014201dc016835f06c2046c0b7834f0556021c62a8c1d02ee2f62055ccd719a2076a050c16f0436171c3d68087194630ec5f2408784de53fa023c223052900b60168087008e033427791b4810f00b403b8087019a12d45e14087805a011e03b8b8e805b02d40168087008e13bc46180cd023d021e03b80af0196022a023c02d0142171c07080c90b7e02d44578077083a011c04580870156002caab4087896a0c8cb088822808f0284108802d0076171c07080770de2033404384b72a0203ca016c0a10b8e038406480b5115e01dc0788047015e033427781172b861504410802c81e3038400f888e81c302842df85c70b8a084405a88af00ee0384247838d01e2555c04580af019a13bc08b80f391a2570c14a40f18142171c03b80f10116047c15988c319b903c605080b5115e16fc2e385c501c2124c245838d07860f1c10880770de202bc06682bf096612dc277837f102e4fd4156806b0f990386108807701c233a406640e18116047c092804b118606dc1ef80ab056a4b0c25b8295193102d60508077113a171c05a811f118619ca06fc01f023d03766008be5018e301a06bce131ce6031c6b140cd808e06b2065c327064a002ca0f40af808e02d41934043808605c204ec1172401026e02c80c4813303c408f40198242049400c409182be20b42688273102101961b18078809b0bc401d40339a8200ea017c2ef007500063f28d07009a34c4022806503c207ac6968cf9195a13742ab80910066349c11f8d190132000401780a7199a15cc3b59145230e45ac0b7819102f2075c6958ced052e4a2c12a91f681330114683806503d632b469681e119f2155c0268d31012200cc69384dd0aae035c1c9868d0365025e0228d0700ca07ac6568d2d03c233e42ab809100663bc46934065809a0192042c5c700f101360228d071a5a01340f581e1195a33e404885570066349c03bc01701c50136696804d1a562f6c66d808501160fac699866300ee16a42d78d2f1a52026424a408da8ae00ea03bc04d1a0e1f9403c85c7012e444c03b40859a5a34cc66d8d07009a1f9404285c7012e091c00b9113199902165ed8663225201346958d0700f216a42d78d2f1a52157c0e4821b034e564c93c404d808a341c69985c30c5a198c696809d19b613840658d29015e349c04d86df0dd245ac359804d03c6023407d8d2f0aaa) (ReplayFast.packedGroup 6 0x256c116804504ae0c1409f8423185a03140cb81b10f7e2eac9ec956880d700ec00d8096807f045c162803b0846006c05a8045023e0264072801f05ae06d417d81f30e32095c8e88703040900ee1be803b052a00fc03582c50df601bc08f8b8f00a20214422406f80760df414a806b058a30ac01f8045015a045c0da88d103863412035c017007e0df401d8295001e0114074811b00be02c400881ed040e34140e1806301ea01842ee8287104211642ed405f840e03ea01fc03b007e046ca8b956301f500fe05a837d00760a54162810500be01b47d1803f07822d3ca7181d7024e30fc16b8245123d017e00b80b500760df414a82c501c60e5409e81172a2e10f4102403b808a095c035803b058a212a01dc06b008a017c09f8257140e03a40cd804504ae02d4007807900ea08740d48171007501ae00b805f01c6011412b8a0702de09540c9817b16e601bc16280e900c605dc035406f816a000c37c877519561c4c26c806e80d7005c022805f027e095c503800f06fa03a408d806301ea065441081ae80bf01140078257171e07b4008815d015a22c402f806b2e260164182800f008a00440568117024e03d408e8241036901ae00b8045001e095c5c781ed140e02d410e80a10182067c03a883101ba121c1fc840307da01ac4108b9c80bf005c0228257001e0df40b081a10346016402f80a10f7e20c40ca80dd01960f74108421386fa08ac578851b15e501ae00b804504ae2e3c0568bf1034a2a9c63d806b0142140c19d82118d3e1252102c37d083608ac10282ff0e3a47e410894a113ae43944ed4211802e52e44ee420980f237040638e3c82c3058406081a2840f014407a420585b6267a101c2910001061600b80b529b25a1205ac01706fa061405a82031272250c24c83fd08e212943a68757040a177c9934205802e02d4101893909320df44a183fd030a046c14f89028407005c0c280b5040617e446994a10236241c2ef94da8407005c05a837d030a25743c387550e3e450c4874201815a206421181ec8087118c5d4804283cb089433d823703ca002c0594185830a08ac4a24185802e02d40c2822b12be24440ffc2a70f0d06161158017030a018c00f8181016a257c24c83fd008a075623d80fa830b02d4115837d0236244449189770bbe0b7c2389363224902d61be80170f7625bc05a8105040210740c281ff011a018c23a81df03a9080620d81fe830b08ac4b8896f294224fa05ac22b12e225bc49f80b528ee1e8438f8203123902d600b891d127e08ac4b882e1008a25bc10089590f76046c074890b0bbe04444b081852dd611d49bf80650bca02d4015836e8407582c485420188ca07fe4b7893f03fe08ac4b885f902360fd448541ff927e5284115897083fb005c1be93e283f7005c54f413d80f21bec4258085027907e603281d083ef08ac5a941f5934251120f8c01701c20dba0f7c0b901e907a602b948c83330664834414780e60002038c071028e12120f2c17f046e00da04bc423036902462d38a188077024401d4079812e01e20f0c5a71001077e233807881530a5c05441db8b4e42720ecc5a70825075e14b924280d3169c03441d5984e00ea0e9c5a7079104b603c82970259073e19b8078839b169c0e6803a812b025401d416382c600ea0e5c3b90075072614b83b28383169c1874003800601e20dfc25b007506f62d3855a83730a5c20c4035806a00ea018c031007506d614b955683670a5c15041af97d200ea0d6c5a72b59069e2d3911a811f169c047419da2f600ea0cdc2bd0075065e522807883232b7401d418d83aa00ea0c5cc5f00750626442803a830f4a7401d418580f223e401d41838b4e1e920c0c351007505f614b8d8a82f301e414b898082ef25ec01d4175903a00ea0b9c811007505c639f803a82db35a401d416bada200ea0b4c2972acd059e2d38cce82b7169c77c41598b4e46920aac5a722e1054e2d387fc82a30a5cb08414b852e50420a1c5a70f4d05063ed8078826b5a4401d41319a7a00ea094cd230075047614b9648823746d401d4107a54e00ea081d2f500f103fe684803a81f7550401d40f7a49200ea07ad261007503ce14b877281e3169c93c40e98cae00ea070c5c300f103762e0807881af16f403c40cd8b7601e2065c5b700f103262c98078818314b403c40ab8b4e1672050c53900f1027eaf8803a813b0a5c11940898b4e1a8a043c29705e9018e176803a80c306fc01d4057837a00ea021c42301ea047a016cd392bd20a6c7dc8fb70b523eea015c34500f100663db8a148017003c00c800b005a0c5418e841d06c20d3c1558077005601e410d8305171e02b402181c70aba4e5c4e282b50eb1010e007828d052a021c044826b0c160044144402b828600b41b1801900160c5420e8077052a00ac021870b2c4e2824a2b85c70d3d010e03b800b00320a54015802d06c60c5418e831b083a010c0458099013e058c9218494808701dc005802b005a0aac04e80ad005a0d8c007800b063a0c6c20e834f0556175c40c827504f61854616881100c20312015c9ef086a341200cc00b005a0c5418d841d06c20d3c1af82ab00ee006402b802b001e0a44008804304220694b89826304e1010e00784132b06118cb5f88308057002c0078057003202b403b802d05560d7c1a7836106360c7418a841d0056)))) (q (q (ReplayFast.packedGroup 6 0x545af849b01de5cdc292878506fa2da49828436802b000c01f8b69002e00042f78045007602c405680150026000c43787d7022e5144311800b028100fe01d801300da000c43780010bbe02d423c81170c3e2b2453f822b16d617e4993878323ae4cfc07a818d0ac900ee009806d0002177c00180b506fa2da408f80e5003e014430f82d702162b2436990db01ea475c95b8b6a802b08ac0018b6b000602d401f80170076000c5ab8b4d00ba005453f403b8092011400980b12526016402d812700be00ec023405f802e0114001801301624a4c02c8b4d16ae01b4051846916be107407a812915922dac0ab8a7e80bb017401d806280bb005c00f801304a201f421c403b800600ea024c00316ae012402f811f003e00ee16b82f316d6193c01d403f96be03bc01f4049802e000c5a68ac914fe04441158b6a808f000c11581c8807f005c0018b4d093602d42368b5707060abc009806d0002177c9be84370e7a112439b83bb017e29fa00ac1111591004e1be800300262d7c20e80b516d211e443780010bbe011411585e90be22dac993878323ae005401f82d7008e02b405881b3002e01140748173030e0d4c0d78197052a058a01fc017008a4a3495b864b00be018c07a90d9022e02c40d780c3031a009200ac00316d200042ef822b16d602d423c93270f0626142fc804515920a4407c807914fe01d403982eb1372097c12b821d2679004e00b800316d22d3405a849b045625e45b5400d94ae489c4ca40058f5205447de4001816a08ac1be811b078219cc3ee864b000a004c000803f002a035c024805d05ae01ac0e2803b00ce01cc006406b8002004c002837d04a20a54086406780ce03940c2405d86fa0a5402e406782360f040028013000200fc00a8045023e07ac69d400d802e000c006405d8cd6539c0f8404982360f040028013000200fc00a865306fa08ac02280870526279c0f580de802b005c32a865304562fc421480e3002a012402e808700ce00ae0e7802b093d019e1df82211342020402c812680bb19ac02e4049947e07d4024405da9de0da408281cf0a0500ee00b8003007500fe009837d052a19cc04280050e11000600980b500ea205c000801586fa0a52009c017008a095c5f88a07000a0f0432a865302360df41158003016a05e4214880501c6004c0438291039206ec0dc801f2b0210f495683e9104203244114013802e011412b83c10caa046c21480e30ca605e440280050c9608ac001861502be065c0098015007729fc5a68b6b107e2d5a00ac01700060abc08d837d045602d495e87490e6e00545428b7103fa2d7492e83e316ca09448fd4015802e02d400182af257a1d248eb92b70021004e16b82c08023000c05a8a8305022d6a006c9bd137e26e4a6c8010800b005c08d837d0456000c05a800d00da01cc00289bd137e26e44db849900232e8c4ca4005807604dc1e086550ca6011412b8397000a06ac0d4813f02be2012006c3c10caa046c022801304ae10a400b803b026e011408d83c10ca6004c12b803f0022281c00680010caa1244001805d027e075c40280151886065c94982af045e09d413f90671d62092c4f5403f80ba047a009c00d00020f04248811b007e047c0b4803d0116020400981b4807f003400083c10ca6046c02280b1010200548a9400d86fa0a54002c005008a0f04329811b00ba047c056803b04ca09840938263026e195412b839703ae069400a813f100a065c0624005802e01141e086530236017408f80ad016200ec1328261024e099c13181370caa19cc03e805901020e5c0c9812d09ea03344fe80668007000c00680050077046c1e086530139001601f800d043e02d41be8003052208ac02285df1d0a0014037814700f2042401d825703c60a3c1a9821905ae5bac4f1403b802e02d41be8003052201bc03c8075001a3a1401d806b2b9a023402283050d3e018403281d1005622d2037c01700060034742803b00d6573404691d3002a011401f80b101024a4c12b821d03f21a7a01dc017000600348e98015008a00fc05883b5016a0df414880e303d644cc21c825100ea4a4c6834005802e000c00683b5016a0df4002813901c644cc01d84390e0209446799390800b000c00683b506fa0a4475a8e850232474c00a803f008a39f4270806b1d6e15542b7876b230e45ac74c825703c603840b28e930fa60014745406b802e000c006811901d2011401f80b1015a003c3eb95cd01ae232c04993d8807f000c00683b5023d00ee006821f049e094c162801d8bbe046a006c01706fa08ac00e82c50236177c05a80030522003408f801f05ae0144072804505fe247c38c871d00da01cc3ab91d123f208249838bb504ae276c1d2828e803b02d41be80030522003408f801f05ae039409e806d123d003600b80b506fa000c1488045022e341407181e71ace05b467b82c5186e30fc6578c5b11b203bc07582450aae0a8c109831307fa499a001c03b0006081c0c640038076108c00d837d058a01ac14a86fb000606d40374003816a0df4035829500760054006808100f201d40a382c50df6003c080801b007e256c116801d008a000c5e6827304f64bac61696b718f901be02280e1029101ae01d800f001a040400d8015007e256c162804504ae01ac0378261109501be00b800f00760034080801b002a) (ReplayFast.packedGroup 6 0xae06f96b305be017200ac01501be00540658015002200ac01780178ca20414b6f90db05e605e40a580170a3d00be01580cd008a004407b802f020e033c06b81a3246203940ea402b819a01ac015805f0906022401dc04501ea0144061803b01f500ae035804500225864067802b01ae4704926807d0016014408b82c500e100ae872874923ae047402f4015802a01240ec81d3008a002c015800f0c16470406b82250bca00440238065051605fc3238c21006e441403f85df0cc601b44b582f901b20b740cd4047915a01cc008814501b2011c02e4065801e01e41d1803e8057350c081802b00c900060488000805b00b40004017802e311400041df83c200020edc3ef0001076600b81db0001075e00b83b683a7000400b81d883a3366c00041cf802e0c9a0e6c0170829072600b836e80fb005c03e41c7839a00020e1c4110001070600b86b0837b070400041bba48e00020dccb19000106d60de800083630f1400040b7816e00020d7c4cf000106b600b81ae835706b400041a7834e0002047c08f0001060e0c18000835355e400041a3802e53620d0d5130001067e5e78000832f485c00041938a3a00020c3c017183506168d4800082f715e40004179802e4f620b9d71f000105c692d800082db2aec000416b974e00020b4c01702d5059e44d800082b7056c000415582aa00020a9c1530001058e00b93e28287050c0004161a77600020afc8ab0001044e08980008253005c094415dabf200020acc46b0001041e00b810682af0d2c0004149838e00020a3d4ab00010506a568000827b005ca374139a51e000209bd221000104b69a28000823b4c240004111a6a60002087c01725e503c60788000821b502c000410ba1be0002084c57b0001040e00b8ae4820315a400040eb8ace0002071c5a90001038600b8b5281bf005c4ac40dd802e2eb206cc017175d035e00b8742819f005c4ae40cd802e1ed2065c0171231032600b8b508183005c56140b5802e2d32055c01710c102861f3800081330fec000409787fe0002049c4070001022600b8954810b16c40004079802e272a037c017127101ae00b895e80d3022400040678b6a0002032c01714b5017e00b890680bb005c54c4059802e29e2024c01500b2012400b800103b2017454c94ad0cb24f8a02ec00116320b5c02dc00f007d012600b8001175a229401f8a9d05e6018c44d93e2807f01240004015802e00040088015007e4f8c02c82f30946007c02d80d91759016e000840d0002005cb6f90db25e60bcc00f84a3020a184c32892a501b250649ec811f1396314c2b296e103a5016600b8001103e2b7c5718b1905ae012600f80d8807f000400b8015007e2b8ca568a5a807f000400b80110cea022401f80491532586408c4049802e2a7201fc017000219d4044801105c652b48568bad1136018a00ac017002a1144232822508fa1d0c01f8017009200ac52d40498002005c03a804900b249440208b9c80b3005c0008a99152a449c08781ee8093005c0008011008e2a6421691270e9202e48eb80f507ba0b74253404785c60be2020c001113607bc8934015802a00fe00b8041007e04d401188ad05b61d0c51d8ade807f005c0008011175e22a401f8ae48083005c54f88ad14b5005600b80010022005454c8a5b0ffe00fe239842d0eaa1c7c4ff80f500c6014406c40158002004433a82e30af600ac3058105002a003c8d4900d18a63fd4805846303060564886820e8057005c00083c515bd0056000857b05c6004433a860b020a0a2ca45801500564414331803f281615b41e7403f800215ec832402b8c5a14f429881b0802b000464f90c7019e056488687ca802301140008017002a0044203840507fe0f8401582a900d22d3456f8959175a1794112860715320b7c10689cb02fe07941b480b3008201b41008591123d00ae0008017002a101c1ff8b4d15be2564aba8a98802b005c00080110c2610141f082a90bca19446a1802b05e64a94b048599002a0dbc0b381c080570bcc00080170ca2101415485e500d2184c1f09609002a0dbc19a87c3084204142314015802e113c22a93d8802702ac00040118002005c203840507fe0f841548069139a1794009836f00220224316833305fa06c2008c001002e2d340088ce5066620c2009c001002e0ffc2038b4d080a0894008cbad295a2a62001c251087100061be8013016a00042ef91a3002e0004001800f002a00441f083a9055e09442f281030bd200ac1b74011802e02d400984730002177c00192bd0e9a1d5c0088b51264e07da01dc18d03d900460098499016a4af43a691d1002a003c001803b007e00440238acd01f25a8c3a892a1137a01b410e825100ca1092023c017016a004c95e874923ae08ac0018b71008a1d3400a800f000204140ef8075087e2a0c219933f023e03d40c686da8023004c0078015007608ac001801116e100fe00b822b00062dc443e88790002005405a8013257a1d34397800f08e6112c22386030bfe1804a308acd137a041400881df032e01d441a8553069900ee00b822b0026126405a92bd0e9a1d5c3a5873308e600042ef8003297a03949b39327260a047ca4c92a10146041412881df0872287c5ae4015802e004c00085df00061d0c5b183fd04564d9c2fc8b648027005c009806d00062d3400085df016a)) (q (ReplayFast.packedGroup 6 0x540068b6b0f0e1d2439b81d11509008e0578022801b005401b800d127e1e1c3a491d7023a240a020c5eb078100de00a8181001a240c49f84990132057448a803b0fc224ea012c1852019008e025811e801b005404b800d00ea07642438015001a076401281cd006e0c3404b88170cea01d4011804100d20a2c82d40419aba073485a4037804a008c006807516be010453e4025802a19d404b800d03b201d4012804302e600da021c0250cea0432012c015083a008c082800d03b201d404b8675004a00dc0ad910d0026130c19c84ff0e4201a405b8b6900822a0a01bd0c71ab201a403e91c0804b0054006807508ee025c0848a7f279a1d3439791d1032e44b45414023802a003423b8023004a12640b3926314ad00961738023801a076402280750046005404b816f102e0122011c015004600340ec8075012e19d40128069006e01f42434037802a00340ec8097238200dc24d81cb061a21b44388a7f1592329473480bb017a03e416680ed085500de006847716be29f40d48ac6804b005404b8d5d102e01f485a80571e6a063c8064023801a01d402c400d80460094006806f00e61f4403d8994801b00540068015012e11cc9e6874923ae19d409c81670232046c0e385df12d62b1a012c02314fe26e40128ac90e0e04e2012c0150cea008c0c28a7f021200dc4dc807310de025c01d802505d2044c5b44037802a025c0e9810d2015009600a860b044a041408480970bca00ec2a496c9175204742478bd918a6061c3ce8c510d961df406a839b0109008e00a8045004a19d40218069012e008c2f28037001611941288071279a1d248eb80770cea01a4011887b150604e40b3803b159901de0ed925d14f901c600a8025008a19d402180690046179401b800b04a22da492b8b5e806f19d402180690046144c6728347006e01c44378a7f0272047401d8ac880e3005433a8069012e11cc9e6874d0e9e1d5c3be812d0ff22a0c3df85f925de186a01bc015012e1e743cf877d23f204b495e8a7e801702cc0058036808700540128097044a05fc022804300561e743cf81c9085e1cec8fc832f257a2d5c0e192968087005402182d702fe089401280970cea01140158221039210bc03b8457034e064c6ac84891926430479882cd0dc6478a021c17f004a007c022802b03ca047c2178071015a0312012c0150cea19ec036804300b201c4091804502de025c043801b03a6043401181731926326c0348e6b059a05a4112870d1f764edc89a8f6e803719ec0388087030201f4022807f014a045c0f4802501121794112817f008a006c211881922160242052c5e50cf601c40438181024601f4022811f03da108c885808902fe1524048c6090fe21ee409f84f4811301a408c4071808a007c8778071023d016600a80970242049402c86c50d96475c3a792bd159204e453f4043802a011433d806d012e01bc4378a7f008602e402880d3023e1b140f691d7023a0632021c01500da01bc53f8109020a01f4022807f012e19d409380f505ae193c08e883f0f3a2d5c365877d0bca035404280a30736010c0349005216a325485e818f04fe560c0a94043844a182c021406f802a041404b849908e64f343a4875523ae1b3c020805905ae04940318161256e12249d28a7b150615dc2fa85e5044a495202cc015012e47d2011c015012e19d40e98173021a431a00ac01500de02d4239802301c2022406081a900b1022600a802301c202d403780ab00b201ee0b38063007d008e00a80b500de02ac011807985e600fa011c01500de02d4085874d0126030407c88e92542035c1288023247a0322038c00f03d901ae68f8ec680cb5b94488404b8096073a001c1d90016000a015c1d90055017e0c7818480af1ea409d82490dca091c11d90c90dd63b1c81f80f3059901260c28d0e8057074c00585e503b9007600e802b04aa011402b805f0092021c50681410e361b2c466802880bf007402b82d90056011400a865100be17f450687150e321c6c93789850eae1b2c097817101fa04dc3dd80291b221a240aa81250246019405280a700d6028c2c880da80d71ef42fe813704aa1aa435c807b033e25842f2805d036e118c13f820280cb004406880bf12c217940db846308ca12a4b75405f92de0954b05871923a2017c0729371088236ac284405f808a2324b05871b0d9600a40088d9102aa1a2438c91d105b25af408f8125014602c405680d1017e2eec2f2805d0016359c9b881b7103209440778bc480bb05341ce868b041500a60088029023e028c05880ad088a034202bc02b155200ac00e82d9141a49bc48540498fd22f4200ec02b003a2aa40248aab2d6a242a024c181008a0044098804d003e015c4858aa901f6028c0588035023602e42ef80d10d9a49ea00ed60b0e2a475c09c801d05be03a412a804517a2013400f80fb0522062200ec2df0bfa0504b0587150e3226143ab804912e211e400e9124809317f4019821f04ba0074982402b802a004424c802b05ae0b64023c0ff008a007c0ea402f805211ec08f402ba4521e1a00ac011002a00ac0178049008e058c170805c80930b640958048808f011c16f805d87b601260dc80ce808f01340c0803f00bd00be00a802b1a86004401781fb05be0f6c035402f80220b841ed81b100bd00ae00a802b01ba350c06c81bb00b9) (q (ReplayFast.packedGroup 6 0x4400482690e361b2c38c91d10eae1c5c399805108f220944148061260e17ec2fb80e5023e028c06880bf01762b9c00285e507be000c1c08aeb005e039c0038034802b350c00e4013801a00e2000c0130046000448580151a8625c200ac91d02721e8438f803c8003004c0118d43000223fc02f89228003004c011802d02221d5438f80150002002200ac045005a04443aa86cf0e921cdc008805702ba00544738965000a0764025806d003602e40d040238026007448e88ff124200b4088874923ae01644918023005a004402680468027003c0098077007600cc0098077001e015401d4033801a00ca009c045001e019416b801f023e0124485801312e101de0228065021a074c007801100ee007c855811f009205ea03bc065021a074c008806300ee018c032817b00ab00b4006805480ef00346494065820a194425188ad2dbe0bcc89781790086023c0ca81bc80030194000401d803a0002038c0a9000100560e8801480df0f6c000406b93fe0002030d1250001017e0d8800080bb5bb4000405982da000202bcb9b000101560b5800080a72024000405182be0002020c141000100f6b058000806f051c00a4035873e0052017c49b002900b624c8014804f0b6c000402585be000200cc2dd0001004e171800080130bfc00040058026045c00a8025024a025c0028ff51fb2314c05c801301464b8402280b101860024249838b003205d40ce804f0321006600a8025024a025c0028ff5154a05447c04009892a023432881b2800b0054022801303d6025c03580250026002400281c5024a048402280c3001e07b41388423027a19440748653036a01a4a03809c800b005401281250026061402281e30012025c249838b021e027c0168005068e0cd40a1800f003100960098025008a02c2012c009073a0e3400981d7004a0e2c249848f029a003c08a87d7004e055402087f10a91009e00a8097201a3b1c0f58d1e804b045c009c0150012025c0138e0d002600bc73680c71aba19ec012402f802a025c0138e0d201a004c736811f018e357401e81990101009e004802700260532013c0090bca004c1ce848f023e007c091802702a9004e028811e801300540008045001e025c004807504d20c0417f82c505ae00ec00f8353031603ec0f3811b041646140414009802600540008045001e025c00482c500661264237894f005d00ce000890b22fa1c548eb811d12e2350c021801d12390026000841d001e03a401d808d1a060e341c58033123a00743ea847d0fe2002419d88188067005400080970932011c16b8ad680270054000800f0026259c24c81110eaa1c7c48480230076582c48d4023802a07fc0004013801e004c00a80010936011404b81cb14760b5c0174013802a00040ab830d008a003c04b896f1216350c4b8802302120b8c64890b5216642840c1910d0026048c3f8833908c618ec82d4027844a152431481c8801b0b14000c00d000200d45b54001802a00dc0c2809700660004006803511022514085803f004e1d34043807503b21cbc8e8828b1a5244b40c78b65067e4b12027c66f0c620f0201bc0011a8600345b58015001a00dc24c80270ed21d3439791d1128a005404c8001001a076403a8aa5225a218c5b24027802a003404c800102fe009c5b2924d0bda03944a2837905a603e45674027802a0264006888126621d2c2928053009e177c0134053802a0264000800d05162b3c4748944809f00040bf8225008a00cc882864500aa05f2025c1d902fe00aa01bc04b006e00341798b6b009600dc00a800d05e626fc02780a30d822512027c015001a0bcc4df811f01ca1e1c8bf8944809700040068045238e22045b5801f023e012600a8099093211ea01bc037006a012201bc033000200dc043804b0d363d4a025c00128564a1201bc037026617640b240378002471c01b4049801a2a144df814f159d00de019800d150a021c56782e51e9500ce0198001026a00345b540359a860002019c01501320004006811b1a86177c2f68b6526621d2c2928027ae6e2512000c00d00662dc432883c1002a0004019800d16e221ec5b48943007e02640858d910eaa1b3c0928043159a0114013811f0146280c02e800311d22d8a019c001008a00dc3288d91001e010c0248027023e02c405687d7009601340198131006a01840f18821084606440bc81c109d20522003c01501d60404003404b806e00046c8800f008601240138045023e3a14148804e804f045c00a801f0d160134013935d024a06dc342808b03e60a4402f81df00a633dca8580e3082d012601b81bd1b21010e00a8097002e00ea01bc015012e00040068b6b110201a424c961b0e9a251401b8043083a094491e8acf020a560c1f88830808700540068b6b128a025c92e8b64806f0054397800d00ea065c0ac8b648003005401b893f00022b245ab8b69001a2dac04b8a7f038602fc9c987391b224ce40de4037802a00dc3c387490e6e07443a68757000200345428a5712062a0c328864c806f00540008ac516b6010c16b8037012e1264b0d8749130a17f4875893a8087005401b809709320114432802e806f21940068b5d009a00fc49d4001801a000449d8b5d10ca01e45ab4001802a028401b82f321b65b7c0228651002e007c0bb8229037e03ec04a809b01e200040f381a4806f) (ReplayFast.packedGroup 4 0x8a000c003800100e2021c004871b0d96003c014400180020114008800d000603a400981190286046c31780150032005c004826900da01d4015800b000a31bc83181a7035d0066003800300ba2bcc0128aaa802b00040c080110029005e000804500220034001806f00121c6c134877d00da019c042851302f600ac002401381d2013c006c0070522000c03486fb001a00040088181003a004c00ac015007d004e003800315e629740208af0800f000400b80070025005e009802d0126018c0234013808a004c074806302ee0604001803b035a00440e9810d02f6326a009c0130006005c4ee80190c9e014c00189dd0212266a00bc0010022000c039826903660022009c003002600040228011020a000c305828b03660024134806d00ea012c112800518de06ac0bd9064802701a4009400782161d5438f806a8007000c0008011000e005616b806e800f016c00040038006471c00a8007003a2972003c0030022001a00ac00300220054003c017002206040034015808a00540018011104e007c08f80a3016202b43ac80b901a21b1436587370e3600dc0048ae7004e00141e683c70061001e0218129004202540e98c5280070bcc00a80031a862bc2001c2d7002a19446c88a5d024a1a2c25480450002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36106 : (runProg 6 (evenMask 217) (s36106,get4 s36106 0) p36106).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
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
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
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
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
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
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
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
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h24 h26 h28 h64 h78 h79 h80 h87 h90 h118 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u76 := (R u80 (R u79 (R u78 Z804 78) 79) 80)
  have u96 := (R u80 (R u79 (R u78 Z806 78) 79) 80)
  have u112 := (R u80 (R u79 (R u78 Z807 78) 79) 80)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u111 := (R u109 (R u107 (R u79 Z2421 79) 107) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have u77 := (R u109 (R u79 (R u78 Z648 78) 79) 109)
  have good : Claims4 f s36106 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4392 u87 87),(R (R Z7669 u24 24) u118 118),(R u1 Z3 1)⟩,⟨Z1163,(R Z5449 u112 112),Z1163,Z1163⟩,⟨Z2066,(R Z6098 u64 64),Z2066,Z2066⟩,⟨(R u43 Z3016 43),(R Z7015 u64 64),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),(R Z4586 u96 96),Z7776,(R (R Z188 u72 72) u76 76)⟩,⟨Z1408,(R (R Z5547 u87 87) u96 96),Z1408,Z1408⟩,⟨(R (R Z2294 u76 76) u112 112),(R Z6586 u118 118),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3238,Z7194,Z3238,Z3238⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4968 u76 76) u87 87),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R (R (R Z1651 u16 16) u24 24) u28 28) u64 64),(R (R Z5712 u96 96) u112 112),(R (R (R (R Z1651 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1651 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2603 113),Z6813,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3569,(R Z7440 u118 118),Z3569,Z3569⟩⟩,⟨⟨Z1020,Z5318,Z1020,Z1020⟩,⟨Z1890,Z5798,Z1890,Z1890⟩,⟨Z2807,(R Z6916 u64 64),Z2807,Z2807⟩,⟨Z3854,(R Z7572 u24 24),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4490,(R Z7689 u28 28),(R u65 Z31 65)⟩,⟨(R u26 Z1255 26),(R (R Z5468 u96 96) u112 112),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6310 u28 28),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R (R Z3077 u28 28) u64 64),(R Z7052 u64 64),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R Z244 u77 77),(R Z4632 u112 112),Z7797,(R Z244 u77 77)⟩,⟨Z1473,(R (R Z5567 u87 87) u112 112),Z1473,Z1473⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6674 u118 118),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u126 Z3301 126),(R (R Z7237 u24 24) u64 64),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u80 (R u79 Z755 79) 80),(R Z4999 u76 76),(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨Z1774,Z5731,Z1774,Z1774⟩,⟨Z2651,(R Z6838 u64 64),Z2651,Z2651⟩,⟨Z3620,Z7459,Z3620,Z3620⟩⟩,⟨⟨Z1036,Z5352,Z1036,Z1036⟩,⟨Z1970,Z5822,Z1970,Z1970⟩,⟨(R Z2837 u87 87),Z6950,(R Z2837 u87 87),(R Z2837 u87 87)⟩,⟨Z3886,(R (R Z7596 u28 28) u64 64),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4524,(R (R Z7729 u64 64) u118 118),(R u65 Z65 65)⟩,⟨(R u26 Z1315 26),Z5491,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u43 Z2213 43),Z6430,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3100,(R Z7110 u24 24),Z3100,Z3100⟩⟩,⟨⟨(R u79 Z341 79),Z4690,Z7834,(R u79 Z341 79)⟩,⟨(R Z1518 u77 77),(R Z5663 u96 96),(R Z1518 u77 77),(R Z1518 u77 77)⟩,⟨(R u113 Z2513 113),Z6740,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3378,Z7263,Z3378,Z3378⟩⟩,⟨⟨Z928,(R (R Z5017 u76 76) u96 96),Z928,Z928⟩,⟨Z1837,(R (R Z5756 u96 96) u112 112),Z1837,Z1837⟩,⟨Z2671,Z6854,Z2671,Z2671⟩,⟨Z3712,(R Z7488 u64 64),Z3712,Z3712⟩⟩,⟨⟨(R Z1089 u87 87),Z5382,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z2022,Z5849,Z2022,Z2022⟩,⟨Z2883,(R (R Z6972 u24 24) u28 28),Z2883,Z2883⟩,⟨(R Z4106 u76 76),(R Z7627 u118 118),(R Z4106 u76 76),(R Z4106 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4558 u96 96),(R (R Z7753 u28 28) u64 64),(R u65 Z125 65)⟩,⟨Z1387,(R Z5529 u87 87),Z1387,Z1387⟩,⟨(R u107 Z2240 107),Z6498,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u109 Z3151 109),Z7146,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4940 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1579,Z5683,Z1579,Z1579⟩,⟨(R u49 Z2529 49),Z6787,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3489,Z7418,Z3489,Z3489⟩⟩,⟨⟨Z972,(R (R Z5037 u76 76) u112 112),Z972,Z972⟩,⟨Z1874,(R Z5775 u96 96),Z1874,Z1874⟩,⟨(R u113 Z2725 113),Z6875,(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3793,Z7531,Z3793,Z3793⟩⟩,⟨⟨Z1122,Z5414,Z1122,Z1122⟩,⟨Z2049,Z6006,Z2049,Z2049⟩,⟨(R u26 Z2950 26),(R Z6993 u28 28),(R u26 Z2950 26),(R u26 Z2950 26)⟩,⟨Z4336,(R (R Z7650 u24 24) u28 28),Z4336,Z4336⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4404 u87 87) u112 112),(R (R Z7674 u24 24) u118 118),(R u65 Z19 65)⟩,⟨Z1167,(R Z5454 u96 96),Z1167,Z1167⟩,⟨Z2076,Z6174,Z2076,Z2076⟩,⟨(R u107 Z3033 107),(R Z7023 u118 118),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z4600,(R Z7781 u64 64),(R (R Z192 u72 72) u76 76)⟩,⟨Z1412,(R Z5552 u87 87),Z1412,Z1412⟩,⟨(R u45 Z2309 45),(R Z6598 u64 64),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3244,Z7204,Z3244,Z3244⟩⟩,⟨⟨Z580,(R (R Z4973 u76 76) u87 87),Z580,Z580⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5717,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2613 113),(R Z6820 u24 24),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3589,(R Z7445 u28 28),Z3589,Z3589⟩⟩,⟨⟨Z1024,(R Z5322 u112 112),Z1024,Z1024⟩,⟨(R u109 Z1925 109),Z5803,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2811,(R Z6936 u28 28),Z2811,Z2811⟩,⟨Z3861,(R Z7576 u24 24),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4495 u112 112),(R Z7695 u28 28),(R u1 Z36 1)⟩,⟨Z1292,Z5473,Z1292,Z1292⟩,⟨Z2176,Z6342,Z2176,Z2176⟩,⟨Z3083,(R Z7078 u118 118),Z3083,Z3083⟩⟩,⟨⟨(R u8 Z263 8),Z4646,(R Z7804 u118 118),(R u8 Z263 8)⟩,⟨Z1489,(R (R Z5578 u87 87) u112 112),Z1489,Z1489⟩,⟨(R (R Z2459 u16 16) u64 64),Z6716,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3319,Z7242,Z3319,Z3319⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5004 u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1780,(R Z5738 u112 112),Z1780,Z1780⟩,⟨Z2659,(R Z6842 u28 28),Z2659,Z2659⟩,⟨Z3639,(R Z7467 u64 64),Z3639,Z3639⟩⟩,⟨⟨Z1040,Z5360,Z1040,Z1040⟩,⟨(R (R Z1990 u110 110) u118 118),Z5827,(R (R Z1990 u110 110) u118 118),(R (R Z1990 u110 110) u118 118)⟩,⟨Z2841,(R Z6959 u24 24),Z2841,Z2841⟩,⟨(R Z4074 u76 76),(R Z7601 u118 118),(R Z4074 u76 76),(R Z4074 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4534 u112 112),(R Z7735 u28 28),(R u65 Z69 65)⟩,⟨(R u26 Z1325 26),Z5496,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u43 Z2223 43),(R Z6446 u64 64),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3104,(R (R Z7117 u24 24) u64 64),Z3104,Z3104⟩⟩,⟨⟨(R u8 Z357 8),(R Z4698 u112 112),(R Z7842 u64 64),(R u8 Z357 8)⟩,⟨(R u26 Z1524 26),(R (R Z5667 u96 96) u112 112),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u113 Z2517 113),Z6749,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3394,(R (R Z7289 u64 64) u118 118),Z3394,Z3394⟩⟩,⟨⟨(R Z933 u90 90),(R Z5022 u76 76),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1856,(R Z5761 u96 96),Z1856,Z1856⟩,⟨Z2675,Z6858,Z2675,Z2675⟩,⟨Z3758,(R Z7503 u24 24),Z3758,Z3758⟩⟩,⟨⟨(R Z1094 u87 87),Z5389,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2028,Z5857,Z2028,Z2028⟩,⟨(R Z2887 u118 118),(R Z6976 u24 24),(R Z2887 u118 118),(R Z2887 u118 118)⟩,⟨(R Z4118 u76 76),(R (R Z7633 u24 24) u28 28),(R Z4118 u76 76),(R Z4118 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4566 u96 96),(R (R Z7758 u28 28) u64 64),(R u65 Z130 65)⟩,⟨Z1391,(R Z5534 u87 87),Z1391,Z1391⟩,⟨(R u43 Z2244 43),(R Z6538 u28 28),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u126 Z3197 126),Z7152,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u26 Z469 26),(R (R Z4952 u76 76) u87 87),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1587,Z5689,Z1587,Z1587⟩,⟨(R u113 Z2550 113),Z6793,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3496,(R Z7422 u64 64),Z3496,Z3496⟩⟩,⟨⟨(R Z985 u87 87),(R Z5043 u76 76),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1878,(R (R Z5780 u96 96) u112 112),Z1878,Z1878⟩,⟨Z2746,Z6886,Z2746,Z2746⟩,⟨Z3800,(R Z7535 u118 118),Z3800,Z3800⟩⟩,⟨⟨Z1132,(R (R Z5421 u87 87) u96 96),Z1132,Z1132⟩,⟨(R u8 Z2053 8),Z6046,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R u126 Z2978 126),(R (R Z6997 u28 28) u118 118),(R u126 Z2978 126),(R u126 Z2978 126)⟩,⟨(R Z4352 u112 112),(R Z7654 u24 24),(R Z4352 u112 112),(R Z4352 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4418 u87 87),(R Z7679 u24 24),(R u65 Z23 65)⟩,⟨Z1240,(R Z5459 u112 112),Z1240,Z1240⟩,⟨(R (R Z2097 u72 72) u112 112),Z6190,(R (R Z2097 u72 72) u112 112),(R (R Z2097 u72 72) u112 112)⟩,⟨(R u107 Z3042 107),Z7029,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u1 Z200 1),Z4610,(R Z7786 u64 64),(R u1 Z200 1)⟩,⟨(R (R (R Z1462 u76 76) u90 90) u96 96),(R Z5556 u87 87),(R (R (R Z1462 u76 76) u90 90) u96 96),(R (R (R Z1462 u76 76) u90 90) u96 96)⟩,⟨(R u109 Z2323 109),Z6630,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3258 u111 111),Z7216,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R Z4978 u76 76) u87 87),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1755,Z5721,Z1755,Z1755⟩,⟨Z2626,(R Z6824 u24 24),Z2626,Z2626⟩,⟨Z3602,(R Z7450 u28 28),Z3602,Z3602⟩⟩,⟨⟨Z1028,(R Z5328 u87 87),Z1028,Z1028⟩,⟨Z1939,(R Z5808 u112 112),Z1939,Z1939⟩,⟨Z2818,Z6941,Z2818,Z2818⟩,⟨Z3866,(R Z7584 u118 118),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4502,Z7702,(R u1 Z41 1)⟩,⟨(R Z1301 u90 90),Z5480,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2196,(R Z6386 u118 118),Z2196,Z2196⟩,⟨Z3091,(R Z7091 u118 118),Z3091,Z3091⟩⟩,⟨⟨(R u78 Z290 78),Z4664,(R Z7819 u118 118),(R u78 Z290 78)⟩,⟨Z1499,(R Z5653 u96 96),Z1499,Z1499⟩,⟨(R u49 Z2505 49),Z6723,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3327,(R Z7251 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5008 u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u43 Z1789 43),(R Z5744 u112 112),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2663,(R Z6846 u28 28),Z2663,Z2663⟩,⟨Z3656,Z7476,Z3656,Z3656⟩⟩,⟨⟨Z1045,Z5369,Z1045,Z1045⟩,⟨(R (R Z1995 u110 110) u118 118),Z5832,(R (R Z1995 u110 110) u118 118),(R (R Z1995 u110 110) u118 118)⟩,⟨(R (R Z2864 u24 24) u64 64),Z6963,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩,⟨(R (R Z4084 u76 76) u96 96),(R Z7611 u64 64),(R (R Z4084 u76 76) u96 96),(R (R Z4084 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨Z88,Z4542,(R Z7739 u28 28),Z88⟩,⟨(R (R u26 Z1329 26) u28 28),(R Z5502 u112 112),(R (R u26 Z1329 26) u28 28),(R (R u26 Z1329 26) u28 28)⟩,⟨(R u107 Z2228 107),(R Z6466 u24 24),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 (R u109 Z3134 109) 126),(R Z7128 u28 28),(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),Z4710,(R (R Z7851 u64 64) u118 118),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨(R u126 Z1554 126),Z5673,(R u126 Z1554 126),(R u126 Z1554 126)⟩,⟨(R u113 Z2521 113),Z6762,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3405,Z7402,Z3405,Z3405⟩⟩,⟨⟨Z953,(R Z5026 u76 76),Z953,Z953⟩,⟨Z1862,(R Z5765 u96 96),Z1862,Z1862⟩,⟨Z2680,(R Z6865 u118 118),Z2680,Z2680⟩,⟨Z3762,(R Z7509 u24 24),Z3762,Z3762⟩⟩,⟨⟨Z1102,(R Z5398 u112 112),Z1102,Z1102⟩,⟨Z2035,(R Z5867 u112 112),Z2035,Z2035⟩,⟨Z2891,(R Z6980 u24 24),Z2891,Z2891⟩,⟨(R Z4274 u96 96),(R (R Z7642 u24 24) u64 64),(R Z4274 u96 96),(R Z4274 u96 96)⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),(R (R Z4571 u96 96) u112 112),(R (R Z7763 u28 28) u118 118),(R u8 Z152 8)⟩,⟨Z1395,(R Z5538 u87 87),Z1395,Z1395⟩,⟨(R u43 Z2248 43),(R Z6550 u28 28),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u126 (R (R Z3209 u110 110) u118 118) 126),Z7164,(R u126 (R (R Z3209 u110 110) u118 118) 126),(R u126 (R (R Z3209 u110 110) u118 118) 126)⟩⟩,⟨⟨(R u78 Z492 78),(R Z4957 u76 76),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u79 Z1614 79),(R Z5699 u112 112),(R u79 Z1614 79),(R u79 Z1614 79)⟩,⟨(R u113 Z2557 113),Z6798,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3506,(R Z7429 u24 24),Z3506,Z3506⟩⟩,⟨⟨Z992,(R (R Z5050 u76 76) u112 112),Z992,Z992⟩,⟨Z1882,(R Z5787 u96 96),Z1882,Z1882⟩,⟨Z2757,Z6892,Z2757,Z2757⟩,⟨Z3816,(R Z7557 u118 118),Z3816,Z3816⟩⟩,⟨⟨(R Z1144 u118 118),(R Z5427 u87 87),(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨(R u8 Z2058 8),(R Z6062 u28 28),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R u126 Z2989 126),Z7003,(R u126 Z2989 126),(R u126 Z2989 126)⟩,⟨(R Z4374 u87 87),(R Z7658 u24 24),(R Z4374 u87 87),(R Z4374 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4474 u96 96),(R (R (R Z7684 u24 24) u64 64) u118 118),(R u65 Z27 65)⟩,⟨(R (R (R Z1251 u72 72) u87 87) u96 96),(R Z5464 u96 96),(R (R (R Z1251 u72 72) u87 87) u96 96),(R (R (R Z1251 u72 72) u87 87) u96 96)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6294,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z3052,(R (R Z7033 u64 64) u118 118),Z3052,Z3052⟩⟩,⟨⟨(R u65 Z227 65),Z4624,(R Z7791 u118 118),(R u65 Z227 65)⟩,⟨Z1467,(R (R Z5561 u87 87) u112 112),Z1467,Z1467⟩,⟨(R u45 Z2331 45),(R Z6658 u118 118),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3263 u111 111),(R (R Z7228 u24 24) u28 28),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R Z4994 u76 76),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨Z1770,Z5726,Z1770,Z1770⟩,⟨Z2647,(R Z6829 u28 28),Z2647,Z2647⟩,⟨Z3616,Z7455,Z3616,Z3616⟩⟩,⟨⟨Z1032,(R Z5332 u87 87),Z1032,Z1032⟩,⟨Z1959,Z5815,Z1959,Z1959⟩,⟨Z2830,(R Z6945 u64 64),Z2830,Z2830⟩,⟨Z3881,(R Z7591 u28 28),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4514 u96 96),(R Z7711 u64 64),(R u1 Z45 1)⟩,⟨Z1306,Z5487,Z1306,Z1306⟩,⟨(R Z2203 u110 110),(R Z6410 u28 28),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z3096,Z7101,Z3096,Z3096⟩⟩,⟨⟨Z300,Z4678,(R Z7828 u118 118),Z300⟩,⟨(R Z1513 u77 77),(R Z5658 u112 112),(R Z1513 u77 77),(R Z1513 u77 77)⟩,⟨(R u113 Z2509 113),Z6728,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3352,(R Z7255 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z883,(R (R Z5013 u76 76) u96 96),Z883,Z883⟩,⟨(R u107 Z1827 107),Z5751,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2667,Z6850,Z2667,Z2667⟩,⟨Z3683,(R Z7482 u64 64),Z3683,Z3683⟩⟩,⟨⟨Z1065,(R (R Z5377 u96 96) u112 112),Z1065,Z1065⟩,⟨Z2017,(R Z5843 u112 112),Z2017,Z2017⟩,⟨Z2873,Z6968,Z2873,Z2873⟩,⟨(R Z4100 u76 76),(R Z7619 u118 118),(R Z4100 u76 76),(R Z4100 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4553 u96 96),(R Z7746 u28 28),(R u65 Z115 65)⟩,⟨(R Z1381 u28 28),(R Z5523 u87 87),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u107 Z2233 107),(R Z6482 u24 24),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u109 Z3143 109),Z7139,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u1 Z414 1),Z4726,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1573,Z5677,Z1573,Z1573⟩,⟨(R u49 Z2525 49),Z6782,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3436,(R Z7413 u28 28),Z3436,Z3436⟩⟩,⟨⟨Z960,(R (R Z5031 u76 76) u112 112),Z960,Z960⟩,⟨Z1867,(R Z5770 u96 96),Z1867,Z1867⟩,⟨(R u49 Z2694 49),Z6871,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3767,(R Z7525 u28 28),Z3767,Z3767⟩⟩,⟨⟨Z1112,(R Z5408 u112 112),Z1112,Z1112⟩,⟨(R Z2044 u111 111),(R Z5982 u24 24),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R u113 Z2934 113),Z6987,(R u113 Z2934 113),(R u113 Z2934 113)⟩,⟨(R Z4316 u87 87),(R (R Z7646 u24 24) u28 28),(R Z4316 u87 87),(R Z4316 u87 87)⟩⟩⟩,⟨⟨⟨Z161,(R Z4577 u96 96),Z7770,Z161⟩,⟨Z1400,(R (R Z5543 u87 87) u96 96),Z1400,Z1400⟩,⟨(R u43 Z2252 43),Z6570,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R Z3234 u64 64),(R Z7190 u24 24),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4962 u76 76),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R (R (R Z1647 u24 24) u28 28) u64 64),(R Z5708 u96 96),(R (R (R Z1647 u24 24) u28 28) u64 64),(R (R (R Z1647 u24 24) u28 28) u64 64)⟩,⟨(R u49 Z2576 49),(R Z6808 u28 28),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3524,(R Z7434 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z1016,(R Z5313 u87 87),Z1016,Z1016⟩,⟨Z1886,Z5793,Z1886,Z1886⟩,⟨Z2795,Z6898,Z2795,Z2795⟩,⟨Z3825,(R (R Z7568 u24 24) u28 28),Z3825,Z3825⟩⟩,⟨⟨Z1159,(R Z5444 u96 96),Z1159,Z1159⟩,⟨(R u8 Z2062 8),Z6078,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R u43 Z3005 43),(R Z7008 u64 64),(R u43 Z3005 43),(R u43 Z3005 43)⟩,⟨(R (R Z4382 u87 87) u96 96),(R Z7664 u24 24),(R (R Z4382 u87 87) u96 96),(R (R Z4382 u87 87) u96 96)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4398 u87 87),(R Z7670 u24 24),(R u1 Z4 1)⟩,⟨Z1164,Z5450,Z1164,Z1164⟩,⟨(R u8 Z2067 8),Z6118,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R u43 Z3018 43),Z7017,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R Z4588 u96 96),Z7777,(R (R Z189 u72 72) u76 76)⟩,⟨Z1409,(R (R Z5548 u87 87) u96 96),Z1409,Z1409⟩,⟨(R u45 Z2299 45),Z6590,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3239,Z7196,Z3239,Z3239⟩⟩,⟨⟨(R u107 (R u79 Z556 79) 107),(R (R (R Z4969 u76 76) u87 87) u96 96),(R u107 (R u79 Z556 79) 107),(R u107 (R u79 Z556 79) 107)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5713 u96 96),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2604 113),(R Z6814 u118 118),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3572,Z7442,Z3572,Z3572⟩⟩,⟨⟨Z1021,Z5319,Z1021,Z1021⟩,⟨(R u45 Z1892 45),Z5799,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2808,Z6933,Z2808,Z2808⟩,⟨Z3858,(R Z7573 u24 24),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4492,(R Z7691 u28 28),(R u65 Z32 65)⟩,⟨(R u26 Z1257 26),(R Z5469 u96 96),(R u26 Z1257 26),(R u26 Z1257 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6314,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R Z3078 u28 28) u64 64),Z7069,(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨Z247,Z4636,Z7798,Z247⟩,⟨Z1477,(R Z5573 u87 87),Z1477,Z1477⟩,⟨(R Z2456 u64 64),(R Z6686 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R (R Z3315 u96 96) u112 112),(R Z7238 u28 28),(R (R Z3315 u96 96) u112 112),(R (R Z3315 u96 96) u112 112)⟩⟩,⟨⟨(R u80 (R u79 Z756 79) 80),(R Z5001 u76 76),(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,⟨Z1777,(R Z5733 u112 112),Z1777,Z1777⟩,⟨Z2652,(R Z6839 u28 28),Z2652,Z2652⟩,⟨Z3632,(R Z7460 u64 64),Z3632,Z3632⟩⟩,⟨⟨Z1037,(R Z5353 u96 96),Z1037,Z1037⟩,⟨Z1973,(R Z5823 u112 112),Z1973,Z1973⟩,⟨(R Z2838 u87 87),Z6951,(R Z2838 u87 87),(R Z2838 u87 87)⟩,⟨(R Z4062 u76 76),Z7597,(R Z4062 u76 76),(R Z4062 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4528,(R Z7732 u64 64),(R u65 Z66 65)⟩,⟨(R u26 Z1316 26),Z5493,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u43 Z2214 43),(R Z6434 u118 118),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3101,(R Z7112 u24 24),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z344 79),Z4692,(R Z7836 u64 64),(R u79 Z344 79)⟩,⟨Z1519,(R Z5664 u96 96),Z1519,Z1519⟩,⟨(R u113 Z2514 113),Z6742,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3380,(R Z7264 u64 64),Z3380,Z3380⟩⟩,⟨⟨(R Z930 u90 90),(R (R Z5018 u76 76) u96 96),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1849,(R Z5757 u96 96),Z1849,Z1849⟩,⟨Z2672,(R Z6855 u64 64),Z2672,Z2672⟩,⟨Z3716,(R Z7489 u24 24),Z3716,Z3716⟩⟩,⟨⟨(R Z1090 u87 87),Z5383,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z2023,(R Z5853 u112 112),Z2023,Z2023⟩,⟨Z2884,(R Z6973 u24 24),Z2884,Z2884⟩,⟨(R Z4108 u76 76),(R Z7628 u118 118),(R Z4108 u76 76),(R Z4108 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4560 u96 96),(R Z7754 u28 28),(R u65 Z126 65)⟩,⟨Z1388,(R Z5531 u87 87),Z1388,Z1388⟩,⟨(R (R u107 Z2241 107) u111 111),(R Z6518 u118 118),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨(R u126 Z3185 126),Z7147,(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩,⟨⟨(R Z455 u77 77),(R (R Z4942 u76 76) u96 96),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1581,Z5684,Z1581,Z1581⟩,⟨(R u49 Z2530 49),(R Z6789 u118 118),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3491,(R Z7419 u118 118),Z3491,Z3491⟩⟩,⟨⟨Z982,(R Z5038 u76 76),Z982,Z982⟩,⟨Z1875,(R Z5776 u96 96),Z1875,Z1875⟩,⟨(R u113 Z2726 113),(R Z6877 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3794,Z7532,Z3794,Z3794⟩⟩,⟨⟨Z1124,Z5416,Z1124,Z1124⟩,⟨Z2050,(R Z6014 u118 118),Z2050,Z2050⟩,⟨(R u26 Z2961 26),(R Z6994 u28 28),(R u26 Z2961 26),(R u26 Z2961 26)⟩,⟨Z4346,(R (R (R Z7651 u24 24) u28 28) u64 64),Z4346,Z4346⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4408 u87 87),(R Z7675 u24 24),(R u65 Z20 65)⟩,⟨(R Z1169 u24 24),Z5455,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2078,Z6178,Z2078,Z2078⟩,⟨(R u107 Z3035 107),Z7024,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),(R Z4602 u112 112),Z7782,(R (R Z193 u72 72) u76 76)⟩,⟨Z1448,(R Z5553 u87 87),Z1448,Z1448⟩,⟨(R u45 Z2311 45),(R Z6599 u64 64),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3246,(R Z7205 u28 28),Z3246,Z3246⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R (R Z4974 u76 76) u87 87) u112 112),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1731,Z5718,Z1731,Z1731⟩,⟨(R u113 Z2614 113),(R Z6821 u24 24),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3591,(R Z7447 u28 28),Z3591,Z3591⟩⟩,⟨⟨Z1025,Z5323,Z1025,Z1025⟩,⟨(R u109 Z1930 109),Z5804,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2812,Z6937,Z2812,Z2812⟩,⟨Z3862,(R (R Z7577 u24 24) u64 64),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4496 u112 112),(R (R Z7696 u28 28) u64 64),(R u1 Z38 1)⟩,⟨Z1293,Z5475,Z1293,Z1293⟩,⟨Z2177,(R Z6346 u64 64),Z2177,Z2177⟩,⟨Z3085,(R Z7081 u64 64),Z3085,Z3085⟩⟩,⟨⟨(R Z272 u14 14),Z4648,Z7805,(R Z272 u14 14)⟩,⟨Z1490,(R (R Z5580 u87 87) u112 112),Z1490,Z1490⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6719 u24 24),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3321,Z7246,Z3321,Z3321⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5005 u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1781,Z5740,Z1781,Z1781⟩,⟨Z2660,(R Z6843 u28 28),Z2660,Z2660⟩,⟨Z3641,Z7468,Z3641,Z3641⟩⟩,⟨⟨Z1041,Z5362,Z1041,Z1041⟩,⟨(R Z1991 u110 110),(R Z5828 u112 112),(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨Z2843,Z6960,Z2843,Z2843⟩,⟨(R Z4078 u76 76),Z7602,(R Z4078 u76 76),(R Z4078 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4536 u112 112),(R Z7736 u28 28),(R u65 Z70 65)⟩,⟨(R u26 Z1326 26),Z5498,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u43 Z2224 43),(R (R Z6454 u24 24) u28 28),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3105,Z7119,Z3105,Z3105⟩⟩,⟨⟨(R u8 Z360 8),(R Z4700 u112 112),(R (R Z7845 u64 64) u118 118),(R u8 Z360 8)⟩,⟨(R u26 Z1530 26),(R Z5668 u96 96),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u113 Z2518 113),Z6753,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3395,(R Z7292 u64 64),Z3395,Z3395⟩⟩,⟨⟨(R Z934 u90 90),(R Z5023 u76 76),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1858,(R Z5762 u96 96),Z1858,Z1858⟩,⟨Z2676,Z6861,Z2676,Z2676⟩,⟨Z3759,(R Z7504 u24 24),Z3759,Z3759⟩⟩,⟨⟨Z1095,(R Z5392 u112 112),Z1095,Z1095⟩,⟨Z2029,Z5859,Z2029,Z2029⟩,⟨(R Z2888 u118 118),(R Z6977 u24 24),(R Z2888 u118 118),(R Z2888 u118 118)⟩,⟨(R Z4120 u76 76),(R Z7634 u24 24),(R Z4120 u76 76),(R Z4120 u76 76)⟩⟩⟩,⟨⟨⟨Z139,(R Z4568 u96 96),(R (R Z7759 u28 28) u118 118),Z139⟩,⟨Z1392,(R Z5535 u87 87),Z1392,Z1392⟩,⟨(R u43 Z2245 43),(R Z6542 u28 28),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u126 (R (R Z3205 u110 110) u118 118) 126),Z7160,(R u126 (R (R Z3205 u110 110) u118 118) 126),(R u126 (R (R Z3205 u110 110) u118 118) 126)⟩⟩,⟨⟨(R u26 Z473 26),(R Z4954 u76 76),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1590,(R Z5693 u112 112),Z1590,Z1590⟩,⟨(R u113 Z2551 113),(R Z6794 u24 24),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3498,(R Z7423 u24 24),Z3498,Z3498⟩⟩,⟨⟨Z986,(R Z5044 u76 76),Z986,Z986⟩,⟨Z1879,(R (R Z5782 u96 96) u112 112),Z1879,Z1879⟩,⟨Z2750,Z6888,Z2750,Z2750⟩,⟨Z3810,Z7536,Z3810,Z3810⟩⟩,⟨⟨Z1133,(R Z5423 u87 87),Z1133,Z1133⟩,⟨Z2054,Z6050,Z2054,Z2054⟩,⟨(R u126 Z2983 126),(R Z6998 u28 28),(R u126 Z2983 126),(R u126 Z2983 126)⟩,⟨Z4358,(R Z7655 u24 24),Z4358,Z4358⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4420 u87 87),(R (R Z7681 u24 24) u64 64),(R u65 Z24 65)⟩,⟨(R (R (R Z1248 u72 72) u87 87) u96 96),Z5460,(R (R (R Z1248 u72 72) u87 87) u96 96),(R (R (R Z1248 u72 72) u87 87) u96 96)⟩,⟨(R (R Z2099 u72 72) u112 112),(R Z6194 u28 28),(R (R Z2099 u72 72) u112 112),(R (R Z2099 u72 72) u112 112)⟩,⟨(R u107 Z3044 107),(R Z7030 u64 64),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u1 Z206 1),Z4612,(R Z7787 u118 118),(R u1 Z206 1)⟩,⟨(R (R Z1464 u76 76) u96 96),(R Z5558 u87 87),(R (R Z1464 u76 76) u96 96),(R (R Z1464 u76 76) u96 96)⟩,⟨(R u109 Z2325 109),(R Z6638 u118 118),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3260 u111 111),(R Z7217 u28 28),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z4991 u76 76),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1756,Z5722,Z1756,Z1756⟩,⟨Z2628,(R (R Z6825 u24 24) u118 118),Z2628,Z2628⟩,⟨Z3613,(R Z7451 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z1029,(R Z5329 u87 87),Z1029,Z1029⟩,⟨Z1943,(R Z5810 u112 112),Z1943,Z1943⟩,⟨Z2819,(R Z6942 u118 118),Z2819,Z2819⟩,⟨Z3868,(R Z7587 u64 64),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4504,Z7703,(R u1 Z42 1)⟩,⟨(R Z1302 u90 90),Z5482,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2197,Z6394,Z2197,Z2197⟩,⟨Z3093,(R Z7095 u24 24),Z3093,Z3093⟩⟩,⟨⟨(R u78 Z291 78),Z4672,Z7820,(R u78 Z291 78)⟩,⟨Z1503,Z5654,Z1503,Z1503⟩,⟨(R u113 Z2506 113),Z6725,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3328,(R Z7252 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5009 u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1815 107),(R Z5746 u112 112),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2664,(R (R Z6847 u28 28) u64 64),Z2664,Z2664⟩,⟨Z3672,Z7477,Z3672,Z3672⟩⟩,⟨⟨Z1046,Z5372,Z1046,Z1046⟩,⟨Z1996,Z5834,Z1996,Z1996⟩,⟨(R (R Z2865 u24 24) u64 64),Z6965,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩,⟨(R Z4086 u76 76),Z7612,(R Z4086 u76 76),(R Z4086 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4544,(R (R Z7740 u28 28) u64 64),(R u1 Z89 1)⟩,⟨(R (R u26 Z1331 26) u28 28),Z5507,(R (R u26 Z1331 26) u28 28),(R (R u26 Z1331 26) u28 28)⟩,⟨(R u107 Z2229 107),(R Z6470 u24 24),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R Z7131 u28 28),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),Z4712,(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨(R u126 (R u78 Z1555 78) 126),Z5674,(R u126 (R u78 Z1555 78) 126),(R u126 (R u78 Z1555 78) 126)⟩,⟨Z2522,(R Z6763 u64 64),Z2522,Z2522⟩,⟨Z3432,(R Z7410 u64 64),Z3432,Z3432⟩⟩,⟨⟨Z957,(R Z5028 u76 76),Z957,Z957⟩,⟨Z1863,(R Z5767 u96 96),Z1863,Z1863⟩,⟨Z2681,(R Z6868 u64 64),Z2681,Z2681⟩,⟨Z3763,(R (R Z7511 u24 24) u64 64),Z3763,Z3763⟩⟩,⟨⟨Z1103,Z5399,Z1103,Z1103⟩,⟨Z2038,Z5954,Z2038,Z2038⟩,⟨(R Z2892 u118 118),(R (R Z6981 u24 24) u64 64),(R Z2892 u118 118),(R Z2892 u118 118)⟩,⟨(R Z4276 u96 96),(R (R Z7643 u24 24) u28 28),(R Z4276 u96 96),(R Z4276 u96 96)⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),(R (R Z4572 u96 96) u112 112),(R (R Z7764 u28 28) u118 118),(R u8 Z158 8)⟩,⟨Z1397,(R Z5539 u87 87),Z1397,Z1397⟩,⟨(R u43 Z2249 43),(R (R Z6554 u28 28) u118 118),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u126 (R (R Z3210 u110 110) u118 118) 126),(R Z7166 u64 64),(R u126 (R (R Z3210 u110 110) u118 118) 126),(R u126 (R (R Z3210 u110 110) u118 118) 126)⟩⟩,⟨⟨(R u78 Z503 78),(R Z4958 u76 76),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u79 Z1617 79),(R Z5701 u112 112),(R u79 Z1617 79),(R u79 Z1617 79)⟩,⟨(R u113 Z2558 113),Z6800,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3517,(R (R Z7430 u24 24) u118 118),Z3517,Z3517⟩⟩,⟨⟨Z993,(R Z5051 u76 76),Z993,Z993⟩,⟨Z1883,Z5790,Z1883,Z1883⟩,⟨(R Z2759 u62 62),Z6893,(R Z2759 u62 62),(R Z2759 u62 62)⟩,⟨Z3817,(R Z7560 u64 64),Z3817,Z3817⟩⟩,⟨⟨(R Z1145 u118 118),(R Z5428 u87 87),(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨(R u8 Z2059 8),Z6066,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨(R Z2996 u90 90),Z7004,(R Z2996 u90 90),(R Z2996 u90 90)⟩,⟨(R Z4376 u87 87),(R (R Z7659 u24 24) u64 64),(R Z4376 u87 87),(R Z4376 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4476 u96 96),(R (R Z7686 u24 24) u64 64),(R u65 Z28 65)⟩,⟨(R (R (R Z1252 u72 72) u87 87) u96 96),(R Z5465 u96 96),(R (R (R Z1252 u72 72) u87 87) u96 96),(R (R (R Z1252 u72 72) u87 87) u96 96)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6298,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R Z3073 u64 64),(R Z7035 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u65 Z232 65),Z4626,(R (R Z7793 u64 64) u118 118),(R u65 Z232 65)⟩,⟨Z1468,(R Z5562 u87 87),Z1468,Z1468⟩,⟨(R u45 Z2334 45),Z6662,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u126 Z3291 126),(R Z7229 u24 24),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),(R Z4996 u76 76),(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨Z1771,(R Z5727 u112 112),Z1771,Z1771⟩,⟨Z2648,Z6830,Z2648,Z2648⟩,⟨Z3617,Z7456,Z3617,Z3617⟩⟩,⟨⟨Z1033,(R (R Z5335 u87 87) u112 112),Z1033,Z1033⟩,⟨Z1962,Z5817,Z1962,Z1962⟩,⟨Z2834,Z6946,Z2834,Z2834⟩,⟨Z3883,(R Z7592 u28 28),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4516 u96 96),(R Z7717 u64 64),(R u65 Z62 65)⟩,⟨(R u26 Z1312 26),Z5488,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R Z2204 u110 110),Z6414,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z3097,(R Z7103 u118 118),Z3097,Z3097⟩⟩,⟨⟨(R u8 Z303 8),Z4680,(R (R Z7829 u64 64) u118 118),(R u8 Z303 8)⟩,⟨(R Z1515 u77 77),Z5659,(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨(R u113 Z2510 113),(R Z6736 u24 24),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3357,(R (R Z7256 u28 28) u64 64),Z3357,Z3357⟩⟩,⟨⟨Z906,(R (R Z5014 u76 76) u96 96),Z906,Z906⟩,⟨(R u107 Z1828 107),(R Z5753 u96 96),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2668,Z6851,Z2668,Z2668⟩,⟨Z3684,(R Z7483 u118 118),Z3684,Z3684⟩⟩,⟨⟨Z1067,(R Z5378 u96 96),Z1067,Z1067⟩,⟨Z2018,(R Z5844 u112 112),Z2018,Z2018⟩,⟨Z2874,Z6969,Z2874,Z2874⟩,⟨(R (R Z4102 u76 76) u112 112),Z7620,(R (R Z4102 u76 76) u112 112),(R (R Z4102 u76 76) u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4554 u96 96),(R Z7748 u28 28),(R u65 Z116 65)⟩,⟨(R Z1382 u28 28),(R Z5524 u87 87),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u107 Z2234 107),(R Z6486 u24 24),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u109 Z3145 109),Z7140,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z429,Z4728,Z429,Z429⟩,⟨Z1574,Z5679,Z1574,Z1574⟩,⟨(R u49 Z2526 49),(R Z6783 u28 28),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3437,Z7414,Z3437,Z3437⟩⟩,⟨⟨Z962,(R Z5032 u76 76),Z962,Z962⟩,⟨Z1869,(R Z5771 u96 96),Z1869,Z1869⟩,⟨(R u113 Z2718 113),Z6872,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3769,(R Z7526 u28 28),Z3769,Z3769⟩⟩,⟨⟨Z1113,(R Z5409 u112 112),Z1113,Z1113⟩,⟨(R Z2046 u111 111),(R Z5990 u28 28),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R u113 Z2937 113),(R Z6988 u118 118),(R u113 Z2937 113),(R u113 Z2937 113)⟩,⟨Z4326,(R (R Z7647 u24 24) u28 28),Z4326,Z4326⟩⟩⟩,⟨⟨⟨Z165,(R Z4578 u96 96),(R Z7772 u118 118),Z165⟩,⟨Z1401,(R (R Z5544 u87 87) u96 96),Z1401,Z1401⟩,⟨(R u107 Z2270 107),Z6574,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z3235 u64 64),Z7191,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u43 Z528 43),(R Z4963 u76 76),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),(R Z5709 u96 96),(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2579 49),Z6809,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3525,Z7435,Z3525,Z3525⟩⟩,⟨⟨Z1017,Z5315,Z1017,Z1017⟩,⟨Z1887,Z5795,Z1887,Z1887⟩,⟨Z2796,(R Z6900 u64 64),Z2796,Z2796⟩,⟨Z3826,(R Z7569 u24 24),Z3826,Z3826⟩⟩,⟨⟨Z1160,Z5446,Z1160,Z1160⟩,⟨Z2063,Z6082,Z2063,Z2063⟩,⟨(R u43 Z3007 43),Z7010,(R u43 Z3007 43),(R u43 Z3007 43)⟩,⟨(R (R Z4384 u87 87) u96 96),(R (R Z7666 u24 24) u64 64),(R (R Z4384 u87 87) u96 96),(R (R Z4384 u87 87) u96 96)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4400 u87 87),(R (R Z7672 u24 24) u64 64),(R u1 Z8 1)⟩,⟨Z1165,Z5451,Z1165,Z1165⟩,⟨(R u8 Z2068 8),(R Z6122 u24 24),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R u107 Z3028 107),(R Z7021 u64 64),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R Z190 u72 72),Z4592,(R Z7778 u118 118),(R Z190 u72 72)⟩,⟨Z1410,(R (R Z5550 u87 87) u96 96),Z1410,Z1410⟩,⟨(R u45 Z2300 45),Z6594,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3241,Z7200,Z3241,Z3241⟩⟩,⟨⟨(R u107 (R u79 Z557 79) 107),(R (R Z4970 u76 76) u87 87),(R u107 (R u79 Z557 79) 107),(R u107 (R u79 Z557 79) 107)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5714 u96 96),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2605 113),(R Z6817 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3575,(R Z7443 u64 64),Z3575,Z3575⟩⟩,⟨⟨Z1022,Z5320,Z1022,Z1022⟩,⟨(R u109 Z1918 109),Z5801,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2809,(R Z6934 u24 24),Z2809,Z2809⟩,⟨Z3859,(R (R Z7574 u24 24) u118 118),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4493 u112 112),(R (R Z7693 u28 28) u118 118),(R u65 Z34 65)⟩,⟨(R u26 Z1258 26),(R Z5470 u96 96),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2155,Z6326,Z2155,Z2155⟩,⟨Z3079,Z7073,Z3079,Z3079⟩⟩,⟨⟨(R u8 Z251 8),Z4638,(R Z7802 u64 64),(R u8 Z251 8)⟩,⟨Z1487,(R Z5576 u87 87),Z1487,Z1487⟩,⟨(R Z2457 u16 16),(R Z6694 u118 118),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3317,Z7239,Z3317,Z3317⟩⟩,⟨⟨(R u80 (R u79 Z758 79) 80),(R (R Z5002 u76 76) u96 96),(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,⟨Z1778,Z5734,Z1778,Z1778⟩,⟨Z2653,(R Z6840 u28 28),Z2653,Z2653⟩,⟨Z3633,(R Z7464 u118 118),Z3633,Z3633⟩⟩,⟨⟨Z1038,Z5357,Z1038,Z1038⟩,⟨Z1976,Z5824,Z1976,Z1976⟩,⟨(R Z2839 u87 87),Z6954,(R Z2839 u87 87),(R Z2839 u87 87)⟩,⟨(R Z4064 u76 76),Z7599,(R Z4064 u76 76),(R Z4064 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4530,(R Z7733 u28 28),(R u65 Z67 65)⟩,⟨(R u26 Z1317 26),(R Z5494 u112 112),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u43 Z2221 43),Z6438,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z3102,(R (R Z7114 u24 24) u118 118),Z3102,Z3102⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4694 u112 112),(R (R Z7839 u64 64) u118 118),(R (R Z349 u72 72) u87 87)⟩,⟨(R u26 Z1520 26),(R Z5665 u96 96),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u113 Z2515 113),(R Z6744 u118 118),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3392,Z7281,Z3392,Z3392⟩⟩,⟨⟨(R Z931 u90 90),(R (R Z5020 u76 76) u96 96),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1850,(R Z5758 u96 96),Z1850,Z1850⟩,⟨Z2673,Z6856,Z2673,Z2673⟩,⟨Z3733,(R Z7491 u28 28),Z3733,Z3733⟩⟩,⟨⟨(R Z1091 u87 87),Z5384,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2025,(R Z5854 u112 112),Z2025,Z2025⟩,⟨Z2885,(R Z6974 u24 24),Z2885,Z2885⟩,⟨(R Z4110 u76 76),(R (R Z7629 u64 64) u118 118),(R Z4110 u76 76),(R Z4110 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4562 u96 96),(R Z7756 u28 28),(R u65 Z127 65)⟩,⟨Z1389,(R (R Z5532 u87 87) u96 96),Z1389,Z1389⟩,⟨Z2242,(R Z6530 u64 64),Z2242,Z2242⟩,⟨(R u126 Z3188 126),(R Z7148 u118 118),(R u126 Z3188 126),(R u126 Z3188 126)⟩⟩,⟨⟨Z459,(R (R Z4947 u76 76) u112 112),Z459,Z459⟩,⟨Z1583,Z5686,Z1583,Z1583⟩,⟨(R u49 Z2531 49),Z6791,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3493,Z7420,Z3493,Z3493⟩⟩,⟨⟨(R Z983 u87 87),(R Z5041 u76 76),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1876,(R Z5778 u96 96),Z1876,Z1876⟩,⟨(R Z2731 u118 118),(R Z6878 u118 118),(R Z2731 u118 118),(R Z2731 u118 118)⟩,⟨Z3795,Z7533,Z3795,Z3795⟩⟩,⟨⟨Z1126,(R Z5419 u87 87),Z1126,Z1126⟩,⟨Z2051,(R Z6026 u64 64),Z2051,Z2051⟩,⟨(R u26 Z2962 26),(R Z6995 u28 28),(R u26 Z2962 26),(R u26 Z2962 26)⟩,⟨Z4348,(R Z7652 u24 24),Z4348,Z4348⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4410 u87 87),(R (R Z7677 u24 24) u64 64),(R u65 Z21 65)⟩,⟨(R Z1172 u24 24),Z5456,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2081,Z6182,Z2081,Z2081⟩,⟨(R u107 Z3037 107),(R Z7026 u64 64),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z194,(R Z4604 u112 112),(R Z7783 u118 118),Z194⟩,⟨(R (R (R Z1460 u76 76) u90 90) u96 96),(R (R Z5554 u87 87) u112 112),(R (R (R Z1460 u76 76) u90 90) u96 96),(R (R (R Z1460 u76 76) u90 90) u96 96)⟩,⟨(R u45 Z2312 45),Z6606,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3252,(R Z7214 u64 64),Z3252,Z3252⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4975 u76 76) u87 87),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1742,Z5719,Z1742,Z1742⟩,⟨(R u113 Z2616 113),(R Z6822 u24 24),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3598,(R Z7448 u28 28),Z3598,Z3598⟩⟩,⟨⟨Z1026,Z5324,Z1026,Z1026⟩,⟨(R u109 Z1931 109),Z5806,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2815,Z6938,Z2815,Z2815⟩,⟨Z3863,(R Z7578 u28 28),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4498,Z7697,(R u1 Z39 1)⟩,⟨Z1296,(R Z5476 u112 112),Z1296,Z1296⟩,⟨Z2178,Z6350,Z2178,Z2178⟩,⟨Z3089,Z7086,Z3089,Z3089⟩⟩,⟨⟨(R u78 Z281 78),Z4652,(R Z7807 u64 64),(R u78 Z281 78)⟩,⟨Z1493,(R Z5581 u87 87),Z1493,Z1493⟩,⟨(R u49 Z2490 49),(R Z6721 u28 28),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3322,(R Z7247 u64 64),Z3322,Z3322⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5006 u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1782,Z5742,Z1782,Z1782⟩,⟨Z2661,(R (R Z6844 u28 28) u118 118),Z2661,Z2661⟩,⟨Z3653,Z7474,Z3653,Z3653⟩⟩,⟨⟨Z1042,(R Z5363 u96 96),Z1042,Z1042⟩,⟨(R (R Z1993 u110 110) u118 118),(R Z5829 u112 112),(R (R Z1993 u110 110) u118 118),(R (R Z1993 u110 110) u118 118)⟩,⟨Z2846,(R Z6961 u28 28),Z2846,Z2846⟩,⟨(R Z4080 u76 76),(R Z7604 u64 64),(R Z4080 u76 76),(R Z4080 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4538,(R (R Z7737 u28 28) u118 118),(R u65 Z71 65)⟩,⟨(R u26 Z1327 26),(R Z5499 u112 112),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u43 Z2225 43),(R Z6458 u24 24),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u45 Z3119 45),Z7122,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u8 Z366 8),(R Z4706 u112 112),(R Z7847 u64 64),(R u8 Z366 8)⟩,⟨(R (R Z1543 u14 14) u62 62),(R Z5669 u96 96),(R (R Z1543 u14 14) u62 62),(R (R Z1543 u14 14) u62 62)⟩,⟨(R u113 Z2519 113),(R Z6754 u28 28),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3397,(R Z7399 u24 24),Z3397,Z3397⟩⟩,⟨⟨Z936,(R (R Z5024 u76 76) u112 112),Z936,Z936⟩,⟨Z1859,(R (R Z5763 u96 96) u112 112),Z1859,Z1859⟩,⟨Z2677,(R Z6862 u64 64),Z2677,Z2677⟩,⟨Z3760,(R Z7507 u24 24),Z3760,Z3760⟩⟩,⟨⟨Z1100,Z5393,Z1100,Z1100⟩,⟨Z2032,(R Z5863 u112 112),Z2032,Z2032⟩,⟨(R Z2889 u118 118),(R (R Z6978 u24 24) u118 118),(R Z2889 u118 118),(R Z2889 u118 118)⟩,⟨Z4254,(R (R Z7639 u24 24) u118 118),Z4254,Z4254⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4569 u96 96) u112 112),(R Z7760 u28 28),Z141⟩,⟨Z1393,(R Z5536 u87 87),Z1393,Z1393⟩,⟨(R u43 Z2246 43),(R Z6545 u28 28),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u126 (R Z3207 u110 110) 126),(R Z7162 u64 64),(R u126 (R Z3207 u110 110) 126),(R u126 (R Z3207 u110 110) 126)⟩⟩,⟨⟨Z474,(R Z4955 u76 76),Z474,Z474⟩,⟨(R u79 Z1610 79),Z5694,(R u79 Z1610 79),(R u79 Z1610 79)⟩,⟨(R u113 Z2552 113),(R Z6796 u28 28),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3500,(R (R Z7424 u24 24) u28 28),Z3500,Z3500⟩⟩,⟨⟨(R Z988 u87 87),(R (R Z5047 u76 76) u112 112),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1880,(R Z5783 u96 96),Z1880,Z1880⟩,⟨(R Z2755 u62 62),(R Z6889 u24 24),(R Z2755 u62 62),(R Z2755 u62 62)⟩,⟨Z3811,(R Z7538 u64 64),Z3811,Z3811⟩⟩,⟨⟨Z1138,(R Z5425 u87 87),Z1138,Z1138⟩,⟨(R u8 Z2056 8),(R Z6054 u24 24),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R u126 Z2984 126),(R (R Z7000 u28 28) u64 64),(R u126 Z2984 126),(R u126 Z2984 126)⟩,⟨Z4360,(R (R Z7656 u24 24) u118 118),Z4360,Z4360⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4470,(R (R Z7682 u24 24) u118 118),(R u65 Z25 65)⟩,⟨(R (R Z1249 u87 87) u96 96),Z5461,(R (R Z1249 u87 87) u96 96),(R (R Z1249 u87 87) u96 96)⟩,⟨(R (R Z2100 u72 72) u112 112),Z6198,(R (R Z2100 u72 72) u112 112),(R (R Z2100 u72 72) u112 112)⟩,⟨(R u107 Z3045 107),(R Z7031 u118 118),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u65 Z221 65),Z4618,Z7788,(R u65 Z221 65)⟩,⟨(R (R (R Z1465 u76 76) u90 90) u96 96),(R Z5559 u87 87),(R (R (R Z1465 u76 76) u90 90) u96 96),(R (R (R Z1465 u76 76) u90 90) u96 96)⟩,⟨(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u111 111),(R Z6650 u64 64),(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u111 111),(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u111 111)⟩,⟨(R Z3261 u111 111),(R Z7226 u64 64),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R u45 Z637 45),(R (R Z4992 u76 76) u96 96),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1768,Z5724,Z1768,Z1768⟩,⟨Z2645,(R Z6826 u24 24),Z2645,Z2645⟩,⟨Z3614,(R (R Z7452 u28 28) u64 64),Z3614,Z3614⟩⟩,⟨⟨Z1030,(R (R Z5330 u87 87) u96 96),Z1030,Z1030⟩,⟨Z1955,Z5811,Z1955,Z1955⟩,⟨Z2821,Z6943,Z2821,Z2821⟩,⟨Z3875,(R Z7588 u28 28),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4510,(R Z7704 u64 64),(R u1 Z43 1)⟩,⟨(R Z1304 u90 90),Z5484,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2201,(R Z6402 u24 24),Z2201,Z2201⟩,⟨Z3094,(R Z7097 u28 28),Z3094,Z3094⟩⟩,⟨⟨(R u78 Z293 78),(R Z4674 u112 112),(R Z7822 u64 64),(R u78 Z293 78)⟩,⟨Z1507,Z5655,Z1507,Z1507⟩,⟨(R u113 Z2507 113),Z6726,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3339,(R (R Z7253 u28 28) u118 118),Z3339,Z3339⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5011 u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z1818 107),Z5747,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2665,Z6848,Z2665,Z2665⟩,⟨Z3675,(R Z7478 u64 64),Z3675,Z3675⟩⟩,⟨⟨Z1063,(R Z5373 u96 96),Z1063,Z1063⟩,⟨Z2006,Z5836,Z2006,Z2006⟩,⟨(R (R Z2866 u24 24) u64 64),Z6966,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩,⟨(R Z4090 u76 76),Z7613,(R Z4090 u76 76),(R Z4090 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4550,(R Z7742 u28 28),(R u1 Z91 1)⟩,⟨Z1360,(R Z5521 u87 87),Z1360,Z1360⟩,⟨(R u107 Z2230 107),(R Z6474 u24 24),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R (R Z7133 u28 28) u118 118),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),Z4718,(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨(R u126 (R u78 Z1565 78) 126),(R Z5675 u112 112),(R u126 (R u78 Z1565 78) 126),(R u126 (R u78 Z1565 78) 126)⟩,⟨(R u49 Z2523 49),Z6780,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3433,(R Z7411 u24 24),Z3433,Z3433⟩⟩,⟨⟨Z958,(R Z5029 u76 76),Z958,Z958⟩,⟨Z1864,(R Z5768 u96 96),Z1864,Z1864⟩,⟨(R u49 Z2682 49),Z6869,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3764,Z7513,Z3764,Z3764⟩⟩,⟨⟨Z1104,(R Z5403 u112 112),Z1104,Z1104⟩,⟨Z2041,Z5970,Z2041,Z2041⟩,⟨(R u113 Z2921 113),(R Z6982 u28 28),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z4284,(R (R Z7644 u24 24) u28 28),Z4284,Z4284⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),(R Z4574 u96 96),(R (R (R Z7765 u28 28) u64 64) u118 118),(R u8 Z159 8)⟩,⟨Z1398,(R Z5541 u87 87),Z1398,Z1398⟩,⟨(R u43 Z2250 43),(R Z6562 u28 28),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3211,(R Z7167 u118 118),Z3211,Z3211⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4960 u76 76),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R (R Z1620 u87 87) u96 96),Z5702,(R (R Z1620 u87 87) u96 96),(R (R Z1620 u87 87) u96 96)⟩,⟨(R Z2574 u118 118),(R Z6805 u64 64),(R Z2574 u118 118),(R Z2574 u118 118)⟩,⟨Z3519,(R Z7431 u24 24),Z3519,Z3519⟩⟩,⟨⟨Z999,(R Z5053 u76 76),Z999,Z999⟩,⟨Z1884,(R Z5791 u112 112),Z1884,Z1884⟩,⟨(R Z2760 u62 62),Z6896,(R Z2760 u62 62),(R Z2760 u62 62)⟩,⟨Z3818,(R Z7565 u64 64),Z3818,Z3818⟩⟩,⟨⟨(R Z1146 u118 118),(R Z5430 u87 87),(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨Z2060,Z6070,Z2060,Z2060⟩,⟨Z2999,(R Z7005 u118 118),Z2999,Z2999⟩,⟨(R Z4378 u87 87),(R Z7661 u24 24),(R Z4378 u87 87),(R Z4378 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4478,(R (R Z7687 u24 24) u64 64),(R u65 Z29 65)⟩,⟨(R (R Z1253 u72 72) u96 96),(R Z5466 u96 96),(R (R Z1253 u72 72) u96 96),(R (R Z1253 u72 72) u96 96)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6302 u24 24),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R (R Z3075 u28 28) u64 64),(R Z7036 u64 64),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z233 65),Z4628,(R Z7795 u64 64),(R u65 Z233 65)⟩,⟨Z1471,(R Z5563 u87 87),Z1471,Z1471⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6669 u64 64),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u126 Z3292 126),(R (R Z7234 u24 24) u118 118),(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨(R u78 Z714 78),(R (R Z4997 u76 76) u112 112),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1772,Z5728,Z1772,Z1772⟩,⟨Z2649,Z6833,Z2649,Z2649⟩,⟨Z3618,(R Z7457 u118 118),Z3618,Z3618⟩⟩,⟨⟨Z1034,(R Z5336 u87 87),Z1034,Z1034⟩,⟨Z1965,(R Z5818 u112 112),Z1965,Z1965⟩,⟨(R Z2835 u87 87),(R Z6947 u24 24),(R Z2835 u87 87),(R Z2835 u87 87)⟩,⟨Z3884,(R (R Z7593 u28 28) u118 118),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4518,Z7721,(R u65 Z63 65)⟩,⟨(R u26 Z1313 26),(R Z5489 u112 112),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R Z2206 u110 110),Z6422,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z3098,(R (R Z7108 u24 24) u28 28),Z3098,Z3098⟩⟩,⟨⟨(R u8 Z306 8),Z4682,(R Z7831 u64 64),(R u8 Z306 8)⟩,⟨(R Z1516 u77 77),Z5660,(R Z1516 u77 77),(R Z1516 u77 77)⟩,⟨(R u113 Z2511 113),(R Z6738 u28 28),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3372,Z7257,Z3372,Z3372⟩⟩,⟨⟨Z921,(R (R Z5015 u76 76) u96 96),Z921,Z921⟩,⟨(R u107 Z1830 107),(R Z5754 u96 96),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2669,(R Z6852 u118 118),Z2669,Z2669⟩,⟨Z3707,(R Z7484 u118 118),Z3707,Z3707⟩⟩,⟨⟨Z1076,(R Z5379 u96 96),Z1076,Z1076⟩,⟨Z2020,(R Z5846 u112 112),Z2020,Z2020⟩,⟨Z2875,(R Z6970 u64 64),Z2875,Z2875⟩,⟨(R (R Z4103 u76 76) u112 112),(R Z7622 u64 64),(R (R Z4103 u76 76) u112 112),(R (R Z4103 u76 76) u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4555 u96 96),(R Z7749 u28 28),(R u65 Z117 65)⟩,⟨(R Z1383 u28 28),(R (R Z5527 u87 87) u112 112),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u107 Z2238 107),(R (R Z6490 u24 24) u64 64),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u109 Z3147 109),(R Z7141 u118 118),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4937 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1576,Z5681,Z1576,Z1576⟩,⟨(R u49 Z2527 49),Z6784,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3439,Z7415,Z3439,Z3439⟩⟩,⟨⟨Z970,(R Z5033 u76 76),Z970,Z970⟩,⟨Z1870,(R Z5773 u96 96),Z1870,Z1870⟩,⟨(R u113 Z2719 113),(R Z6873 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3773,(R (R Z7527 u28 28) u118 118),Z3773,Z3773⟩⟩,⟨⟨Z1114,(R Z5411 u112 112),Z1114,Z1114⟩,⟨(R Z2047 u111 111),Z5994,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2942,(R Z6991 u64 64),Z2942,Z2942⟩,⟨(R Z4330 u96 96),(R (R (R Z7648 u24 24) u28 28) u118 118),(R Z4330 u96 96),(R Z4330 u96 96)⟩⟩⟩,⟨⟨⟨Z177,(R Z4579 u96 96),Z7774,Z177⟩,⟨Z1404,(R (R Z5545 u87 87) u96 96),Z1404,Z1404⟩,⟨(R u107 Z2271 107),Z6578,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R Z3236 u64 64),(R Z7192 u28 28),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u43 Z532 43),(R Z4965 u76 76),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),(R Z5710 u96 96),(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2588 49),Z6811,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3536,Z7436,Z3536,Z3536⟩⟩,⟨⟨Z1018,Z5316,Z1018,Z1018⟩,⟨Z1888,Z5796,Z1888,Z1888⟩,⟨Z2797,(R Z6905 u24 24),Z2797,Z2797⟩,⟨Z3829,(R Z7570 u24 24),Z3829,Z3829⟩⟩,⟨⟨Z1161,Z5447,Z1161,Z1161⟩,⟨(R u8 Z2064 8),(R Z6086 u118 118),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R u43 Z3009 43),Z7011,(R u43 Z3009 43),(R u43 Z3009 43)⟩,⟨(R Z4388 u87 87),(R Z7667 u24 24),(R Z4388 u87 87),(R Z4388 u87 87)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4402 u87 87) u112 112),(R Z7673 u24 24),(R u1 Z18 1)⟩,⟨Z1166,Z5453,Z1166,Z1166⟩,⟨(R u8 Z2069 8),(R Z6166 u64 64),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R u107 Z3031 107),Z7022,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R Z191 u76 76),Z4596,Z7779,(R Z191 u76 76)⟩,⟨Z1411,(R Z5551 u87 87),Z1411,Z1411⟩,⟨(R u45 Z2301 45),(R Z6597 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3242,(R Z7201 u64 64),Z3242,Z3242⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4971 u76 76) u87 87),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5716 u96 96),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2612 113),(R (R Z6819 u24 24) u28 28),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3579,(R Z7444 u28 28),Z3579,Z3579⟩⟩,⟨⟨Z1023,Z5321,Z1023,Z1023⟩,⟨(R u109 Z1924 109),(R Z5802 u112 112),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2810,Z6935,Z2810,Z2810⟩,⟨Z3860,(R Z7575 u24 24),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z35,(R Z4494 u112 112),(R Z7694 u28 28),Z35⟩,⟨Z1266,(R Z5472 u96 96),Z1266,Z1266⟩,⟨Z2175,(R Z6334 u118 118),Z2175,Z2175⟩,⟨Z3082,Z7074,Z3082,Z3082⟩⟩,⟨⟨(R u8 Z260 8),Z4640,Z7803,(R u8 Z260 8)⟩,⟨Z1488,(R (R Z5577 u87 87) u112 112),Z1488,Z1488⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6698 u64 64) u118 118),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3318,Z7240,Z3318,Z3318⟩⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),(R Z5003 u76 76),(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨Z1779,Z5735,Z1779,Z1779⟩,⟨Z2654,(R Z6841 u28 28),Z2654,Z2654⟩,⟨Z3635,Z7466,Z3635,Z3635⟩⟩,⟨⟨Z1039,(R Z5358 u112 112),Z1039,Z1039⟩,⟨Z1982,Z5825,Z1982,Z1982⟩,⟨Z2840,(R Z6958 u64 64),Z2840,Z2840⟩,⟨(R (R Z4068 u76 76) u87 87),Z7600,(R (R Z4068 u76 76) u87 87),(R (R Z4068 u76 76) u87 87)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4532,(R Z7734 u28 28),(R u65 Z68 65)⟩,⟨(R u26 Z1324 26),Z5495,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u43 Z2222 43),Z6442,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3103,(R Z7115 u24 24),Z3103,Z3103⟩⟩,⟨⟨(R u8 Z354 8),(R Z4696 u112 112),(R Z7841 u64 64),(R u8 Z354 8)⟩,⟨Z1521,(R Z5666 u96 96),Z1521,Z1521⟩,⟨(R u113 Z2516 113),Z6745,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3393,(R Z7282 u64 64),Z3393,Z3393⟩⟩,⟨⟨Z932,(R Z5021 u76 76),Z932,Z932⟩,⟨Z1853,(R Z5760 u96 96),Z1853,Z1853⟩,⟨Z2674,Z6857,Z2674,Z2674⟩,⟨Z3756,(R Z7497 u118 118),Z3756,Z3756⟩⟩,⟨⟨Z1093,(R Z5385 u112 112),Z1093,Z1093⟩,⟨Z2026,(R Z5856 u112 112),Z2026,Z2026⟩,⟨Z2886,(R Z6975 u24 24),Z2886,Z2886⟩,⟨(R Z4112 u76 76),(R Z7632 u64 64),(R Z4112 u76 76),(R Z4112 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4564 u96 96),(R Z7757 u28 28),(R u65 Z128 65)⟩,⟨Z1390,(R Z5533 u87 87),Z1390,Z1390⟩,⟨(R u43 Z2243 43),(R Z6534 u28 28),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u126 Z3191 126),(R Z7151 u64 64),(R u126 Z3191 126),(R u126 Z3191 126)⟩⟩,⟨⟨Z463,(R Z4951 u76 76),Z463,Z463⟩,⟨Z1585,(R Z5688 u112 112),Z1585,Z1585⟩,⟨(R u49 Z2532 49),(R Z6792 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3495,Z7421,Z3495,Z3495⟩⟩,⟨⟨(R Z984 u87 87),(R (R Z5042 u76 76) u112 112),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1877,(R (R Z5779 u96 96) u112 112),Z1877,Z1877⟩,⟨Z2737,(R (R Z6880 u64 64) u118 118),Z2737,Z2737⟩,⟨Z3799,Z7534,Z3799,Z3799⟩⟩,⟨⟨Z1127,(R Z5420 u87 87),Z1127,Z1127⟩,⟨Z2052,Z6034,Z2052,Z2052⟩,⟨(R u126 Z2973 126),(R Z6996 u28 28),(R u126 Z2973 126),(R u126 Z2973 126)⟩,⟨(R Z4350 u112 112),(R Z7653 u24 24),(R Z4350 u112 112),(R Z4350 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4412 u87 87),(R (R Z7678 u24 24) u118 118),(R u65 Z22 65)⟩,⟨(R Z1173 u24 24),Z5458,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2087,(R Z6186 u24 24),Z2087,Z2087⟩,⟨(R u107 Z3041 107),(R Z7027 u118 118),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u1 Z195 1),Z4608,Z7784,(R u1 Z195 1)⟩,⟨(R (R Z1461 u90 90) u96 96),(R Z5555 u87 87),(R (R Z1461 u90 90) u96 96),(R (R Z1461 u90 90) u96 96)⟩,⟨(R u109 Z2322 109),(R Z6626 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3255,(R Z7215 u24 24),Z3255,Z3255⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R Z4976 u76 76) u87 87),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1754,(R Z5720 u112 112),Z1754,Z1754⟩,⟨(R u113 Z2617 113),(R Z6823 u24 24),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3601,(R (R Z7449 u28 28) u118 118),Z3601,Z3601⟩⟩,⟨⟨Z1027,Z5326,Z1027,Z1027⟩,⟨(R u109 Z1936 109),(R Z5807 u112 112),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2816,Z6940,Z2816,Z2816⟩,⟨Z3864,Z7579,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4500,(R Z7701 u118 118),(R u1 Z40 1)⟩,⟨Z1299,Z5478,Z1299,Z1299⟩,⟨Z2195,Z6366,Z2195,Z2195⟩,⟨Z3090,Z7087,Z3090,Z3090⟩⟩,⟨⟨(R u78 Z282 78),(R Z4656 u112 112),(R (R Z7814 u64 64) u118 118),(R u78 Z282 78)⟩,⟨Z1497,(R Z5583 u87 87),Z1497,Z1497⟩,⟨(R u49 Z2495 49),Z6722,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3325,(R Z7248 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5007 u76 76) u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1784,(R Z5743 u112 112),Z1784,Z1784⟩,⟨Z2662,(R Z6845 u28 28),Z2662,Z2662⟩,⟨Z3654,(R Z7475 u118 118),Z3654,Z3654⟩⟩,⟨⟨Z1044,(R Z5368 u112 112),Z1044,Z1044⟩,⟨(R (R Z1994 u110 110) u118 118),(R Z5831 u112 112),(R (R Z1994 u110 110) u118 118),(R (R Z1994 u110 110) u118 118)⟩,⟨Z2852,Z6962,Z2852,Z2852⟩,⟨(R (R Z4082 u76 76) u96 96),(R Z7608 u118 118),(R (R Z4082 u76 76) u96 96),(R (R Z4082 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨Z87,Z4540,(R Z7738 u28 28),Z87⟩,⟨(R (R u26 Z1328 26) u28 28),(R Z5500 u112 112),(R (R u26 Z1328 26) u28 28),(R (R u26 Z1328 26) u28 28)⟩,⟨(R u107 Z2226 107),(R Z6462 u24 24),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u45 Z3121 45),(R Z7127 u64 64),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R Z4708 u112 112),(R (R Z7850 u64 64) u118 118),(R (R u8 Z375 8) u16 16)⟩,⟨(R u78 Z1553 78),(R Z5671 u96 96),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u113 Z2520 113),Z6758,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3399,(R Z7401 u28 28),Z3399,Z3399⟩⟩,⟨⟨Z941,(R Z5025 u76 76),Z941,Z941⟩,⟨Z1861,(R Z5764 u96 96),Z1861,Z1861⟩,⟨Z2679,Z6863,Z2679,Z2679⟩,⟨Z3761,(R (R Z7508 u24 24) u118 118),Z3761,Z3761⟩⟩,⟨⟨Z1101,Z5396,Z1101,Z1101⟩,⟨Z2034,(R Z5865 u112 112),Z2034,Z2034⟩,⟨(R Z2890 u118 118),(R Z6979 u24 24),(R Z2890 u118 118),(R Z2890 u118 118)⟩,⟨Z4272,(R Z7641 u24 24),Z4272,Z4272⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),(R (R Z4570 u96 96) u112 112),(R (R Z7762 u28 28) u64 64),(R u8 Z146 8)⟩,⟨Z1394,(R (R Z5537 u87 87) u112 112),Z1394,Z1394⟩,⟨(R u43 Z2247 43),(R Z6546 u28 28),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u126 (R (R Z3208 u110 110) u118 118) 126),(R Z7163 u118 118),(R u126 (R (R Z3208 u110 110) u118 118) 126),(R u126 (R (R Z3208 u110 110) u118 118) 126)⟩⟩,⟨⟨(R u26 Z475 26),(R (R Z4956 u76 76) u96 96),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1611,(R Z5698 u112 112),Z1611,Z1611⟩,⟨(R u113 Z2556 113),Z6797,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3501,(R Z7425 u24 24),Z3501,Z3501⟩⟩,⟨⟨Z989,(R (R Z5048 u76 76) u112 112),Z989,Z989⟩,⟨Z1881,(R Z5785 u96 96),Z1881,Z1881⟩,⟨(R Z2756 u62 62),(R Z6891 u28 28),(R Z2756 u62 62),(R Z2756 u62 62)⟩,⟨Z3813,Z7554,Z3813,Z3813⟩⟩,⟨⟨(R Z1143 u118 118),(R (R Z5426 u87 87) u112 112),(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨Z2057,Z6058,Z2057,Z2057⟩,⟨Z2986,Z7001,Z2986,Z2986⟩,⟨Z4368,(R Z7657 u24 24),Z4368,Z4368⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4472,(R (R Z7683 u24 24) u118 118),(R u65 Z26 65)⟩,⟨(R (R Z1250 u72 72) u87 87),Z5463,(R (R Z1250 u72 72) u87 87),(R (R Z1250 u72 72) u87 87)⟩,⟨(R (R Z2101 u72 72) u112 112),(R Z6218 u118 118),(R (R Z2101 u72 72) u112 112),(R (R Z2101 u72 72) u112 112)⟩,⟨Z3047,(R Z7032 u118 118),Z3047,Z3047⟩⟩,⟨⟨(R u65 Z226 65),Z4620,(R Z7790 u64 64),(R u65 Z226 65)⟩,⟨Z1466,(R Z5560 u87 87),Z1466,Z1466⟩,⟨(R u45 Z2330 45),Z6654,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3262 u111 111),(R Z7227 u24 24),(R Z3262 u111 111),(R Z3262 u111 111)⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R Z4993 u76 76),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨Z1769,Z5725,Z1769,Z1769⟩,⟨Z2646,(R (R Z6828 u24 24) u64 64),Z2646,Z2646⟩,⟨Z3615,Z7453,Z3615,Z3615⟩⟩,⟨⟨Z1031,(R Z5331 u87 87),Z1031,Z1031⟩,⟨Z1956,Z5813,Z1956,Z1956⟩,⟨Z2827,Z6944,Z2827,Z2827⟩,⟨Z3880,(R Z7590 u28 28),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4512,Z7710,(R u1 Z44 1)⟩,⟨(R Z1305 u90 90),Z5485,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R Z2202 u110 110),Z6406,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z3095,Z7098,Z3095,Z3095⟩⟩,⟨⟨(R Z296 u72 72),(R Z4676 u112 112),(R Z7823 u118 118),(R Z296 u72 72)⟩,⟨Z1510,Z5657,Z1510,Z1510⟩,⟨(R u113 Z2508 113),(R Z6727 u118 118),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3351,(R Z7254 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5012 u76 76) u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z1819 107),Z5749,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2666,Z6849,Z2666,Z2666⟩,⟨Z3680,(R Z7479 u118 118),Z3680,Z3680⟩⟩,⟨⟨Z1064,(R Z5374 u96 96),Z1064,Z1064⟩,⟨Z2015,Z5839,Z2015,Z2015⟩,⟨Z2871,(R Z6967 u118 118),Z2871,Z2871⟩,⟨(R Z4098 u76 76),Z7618,(R Z4098 u76 76),(R Z4098 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4552,(R Z7743 u28 28),(R u1 Z100 1)⟩,⟨Z1371,(R (R Z5522 u87 87) u96 96),Z1371,Z1371⟩,⟨(R u107 Z2232 107),(R (R Z6478 u24 24) u118 118),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 (R u109 Z3141 109) 126),(R Z7134 u28 28),(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨Z406,Z4720,Z406,Z406⟩,⟨Z1572,Z5676,Z1572,Z1572⟩,⟨(R u49 Z2524 49),(R Z6781 u24 24),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3434,Z7412,Z3434,Z3434⟩⟩,⟨⟨Z959,(R Z5030 u76 76),Z959,Z959⟩,⟨Z1866,(R (R Z5769 u96 96) u112 112),Z1866,Z1866⟩,⟨(R u49 Z2688 49),(R Z6870 u118 118),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3765,(R Z7522 u28 28),Z3765,Z3765⟩⟩,⟨⟨Z1105,Z5405,Z1105,Z1105⟩,⟨(R Z2043 u111 111),Z5978,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R u113 Z2928 113),Z6986,(R u113 Z2928 113),(R u113 Z2928 113)⟩,⟨Z4310,(R (R Z7645 u24 24) u28 28),Z4310,Z4310⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),(R Z4576 u96 96),(R (R Z7768 u28 28) u64 64),(R u8 Z160 8)⟩,⟨Z1399,(R (R Z5542 u87 87) u96 96),Z1399,Z1399⟩,⟨(R u43 Z2251 43),(R (R Z6566 u28 28) u64 64),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z3232 u64 64),(R (R Z7169 u64 64) u118 118),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z512,(R (R Z4961 u76 76) u112 112),Z512,Z512⟩,⟨(R (R (R Z1646 u16 16) u24 24) u28 28),Z5704,(R (R (R Z1646 u16 16) u24 24) u28 28),(R (R (R Z1646 u16 16) u24 24) u28 28)⟩,⟨Z2575,(R Z6806 u24 24),Z2575,Z2575⟩,⟨Z3521,(R Z7432 u24 24),Z3521,Z3521⟩⟩,⟨⟨Z1005,(R Z5055 u76 76),Z1005,Z1005⟩,⟨Z1885,Z5792,Z1885,Z1885⟩,⟨Z2787,(R Z6897 u118 118),Z2787,Z2787⟩,⟨Z3823,(R Z7567 u24 24),Z3823,Z3823⟩⟩,⟨⟨(R Z1147 u118 118),Z5443,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z2061,Z6074,Z2061,Z2061⟩,⟨(R u43 Z3002 43),Z7006,(R u43 Z3002 43),(R u43 Z3002 43)⟩,⟨(R Z4380 u87 87),(R (R Z7663 u24 24) u118 118),(R Z4380 u87 87),(R Z4380 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4482,(R Z7688 u28 28),(R u65 Z30 65)⟩,⟨Z1254,(R Z5467 u96 96),Z1254,Z1254⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6306,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z3076 u28 28),Z7042,(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4630 u112 112),(R Z7796 u64 64),(R u65 Z239 65)⟩,⟨Z1472,(R Z5565 u87 87),Z1472,Z1472⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6670 u64 64),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3295,(R Z7236 u24 24),Z3295,Z3295⟩⟩,⟨⟨(R (R u78 (R Z722 u77 77) 78) u110 110),(R Z4998 u76 76),(R (R u78 (R Z722 u77 77) 78) u110 110),(R (R u78 (R Z722 u77 77) 78) u110 110)⟩,⟨Z1773,Z5729,Z1773,Z1773⟩,⟨Z2650,Z6837,Z2650,Z2650⟩,⟨Z3619,Z7458,Z3619,Z3619⟩⟩,⟨⟨Z1035,(R Z5339 u87 87),Z1035,Z1035⟩,⟨Z1967,Z5819,Z1967,Z1967⟩,⟨(R Z2836 u87 87),(R Z6949 u28 28),(R Z2836 u87 87),(R Z2836 u87 87)⟩,⟨Z3885,(R Z7594 u28 28),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4520,(R Z7722 u64 64),(R u65 Z64 65)⟩,⟨(R u26 Z1314 26),Z5490,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u43 Z2212 43),Z6426,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3099,(R Z7109 u24 24),Z3099,Z3099⟩⟩,⟨⟨(R u8 Z310 8),Z4684,(R Z7833 u118 118),(R u8 Z310 8)⟩,⟨(R Z1517 u77 77),Z5662,(R Z1517 u77 77),(R Z1517 u77 77)⟩,⟨(R u113 Z2512 113),Z6739,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3375,(R Z7261 u118 118),Z3375,Z3375⟩⟩,⟨⟨Z922,(R (R (R Z5016 u76 76) u96 96) u112 112),Z922,Z922⟩,⟨Z1833,(R Z5755 u96 96),Z1833,Z1833⟩,⟨Z2670,Z6853,Z2670,Z2670⟩,⟨Z3708,(R (R Z7485 u64 64) u118 118),Z3708,Z3708⟩⟩,⟨⟨Z1077,(R Z5381 u96 96),Z1077,Z1077⟩,⟨Z2021,Z5847,Z2021,Z2021⟩,⟨Z2876,(R Z6971 u24 24),Z2876,Z2876⟩,⟨(R (R Z4104 u76 76) u112 112),(R Z7623 u118 118),(R (R Z4104 u76 76) u112 112),(R (R Z4104 u76 76) u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4556 u96 96),(R (R Z7750 u28 28) u118 118),(R u65 Z118 65)⟩,⟨(R Z1385 u28 28),(R Z5528 u87 87),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u107 Z2239 107),(R Z6494 u28 28),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u109 Z3150 109),(R Z7144 u64 64),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4938 u76 76) u87 87),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1577,(R Z5682 u112 112),Z1577,Z1577⟩,⟨(R u49 Z2528 49),Z6785,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3488,Z7417,Z3488,Z3488⟩⟩,⟨⟨Z971,(R Z5035 u76 76),Z971,Z971⟩,⟨Z1873,(R (R Z5774 u96 96) u112 112),Z1873,Z1873⟩,⟨(R u113 Z2720 113),(R Z6874 u118 118),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3774,(R (R Z7530 u28 28) u64 64),Z3774,Z3774⟩⟩,⟨⟨Z1115,Z5412,Z1115,Z1115⟩,⟨(R Z2048 u111 111),Z6002,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2946,(R Z6992 u28 28),Z2946,Z2946⟩,⟨(R Z4332 u96 96),(R (R Z7649 u24 24) u28 28),(R Z4332 u96 96),(R Z4332 u96 96)⟩⟩⟩,⟨⟨⟨Z183,(R Z4580 u96 96),(R Z7775 u64 64),Z183⟩,⟨Z1407,(R (R (R Z5546 u87 87) u96 96) u112 112),Z1407,Z1407⟩,⟨(R u107 Z2276 107),Z6582,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3237,Z7193,Z3237,Z3237⟩⟩,⟨⟨(R u107 (R u79 Z551 79) 107),(R (R Z4967 u76 76) u87 87),(R u107 (R u79 Z551 79) 107),(R u107 (R u79 Z551 79) 107)⟩,⟨(R (R (R (R Z1650 u16 16) u24 24) u28 28) u64 64),(R Z5711 u96 96),(R (R (R (R Z1650 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1650 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2602 113),Z6812,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3563,Z7438,Z3563,Z3563⟩⟩,⟨⟨Z1019,(R Z5317 u96 96),Z1019,Z1019⟩,⟨Z1889,(R Z5797 u112 112),Z1889,Z1889⟩,⟨Z2801,Z6912,Z2801,Z2801⟩,⟨Z3830,(R Z7571 u24 24),Z3830,Z3830⟩⟩,⟨⟨Z1162,Z5448,Z1162,Z1162⟩,⟨(R u8 Z2065 8),Z6094,(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨(R u43 Z3011 43),(R Z7012 u118 118),(R u43 Z3011 43),(R u43 Z3011 43)⟩,⟨(R Z4390 u87 87),(R Z7668 u24 24),(R Z4390 u87 87),(R Z4390 u87 87)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36106 ok36106)
