import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1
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
private def s39443 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408193) (lf 882809991307231294) (lf 57349)) (node (lf 12483649698) (lf 9150341748868272947224) (lf 12483649698) (lf 12483649698)) (node (lf 13893165191) (lf 900822188377571386) (lf 13893165191) (lf 13893165191)) (node (lf 108807751488355205487591464) (lf 1044951125986181200) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 13825597574) (lf 3309941) (lf 6494019617145101828134) (lf 13825597574)) (node (lf 11289920815357227327522) (lf 9150341752166807830558) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 53331750412361) (lf 1117009264142909524) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856716849) (lf 765686707470549000) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 88520954912905) (lf 878304193193394216) (lf 1153051258388316202) (lf 88520954912905)) (node (lf 66524816023577) (lf 7084369471799921393704) (lf 66524816023577) (lf 66524816023577)) (node (lf 1777753) (lf 116011631378500) (lf 1777753) (lf 1777753)) (node (lf 974951) (lf 1153011674090078222) (lf 974951) (lf 974951))) (node (node (lf 125355601207458) (lf 1008913531800387648) (lf 140750239547452) (lf 125355601207458)) (node (lf 4228341815) (lf 954873077803057198) (lf 4228341815) (lf 4228341815)) (node (lf 942187) (lf 116010288382000) (lf 942187) (lf 942187)) (node (lf 3285391) (lf 1062930883168141332) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1105927) (lf 3359055) (lf 140753327358060) (lf 1105927)) (node (lf 26941189349415) (lf 7822239225953552613400) (lf 26941189349415) (lf 26941189349415)) (node (lf 110514274869385) (lf 7822320312737077985344) (lf 110514274869385) (lf 110514274869385)) (node (lf 8855486620552901755048) (lf 140753327775852) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10134659219) (lf 3359103) (lf 140748628918310) (lf 10134659219)) (node (lf 12013838485) (lf 8264961087021922041886) (lf 12013838485) (lf 12013838485)) (node (lf 15101206729) (lf 74772361216008) (lf 15101206729) (lf 15101206729)) (node (lf 141303419347177) (lf 801715504489578504) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1269907) (lf 109955994992675) (lf 1071953475719888944) (lf 1269907)) (node (lf 12953526441) (lf 7600923341861002149928) (lf 12953526441) (lf 12953526441)) (node (lf 16711950553) (lf 116009483075620) (lf 16711950553) (lf 16711950553)) (node (lf 141303956300021) (lf 792711603769704462) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 1035927981061849222) (lf 1117002669690388552) (lf 140753326932028) (lf 1035927981061849222)) (node (lf 105565935550622) (lf 123153624596526) (lf 105565935550622) (lf 105565935550622)) (node (lf 8929278100447367282850) (lf 140751649767472) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195157) (lf 1098968479770247204) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1677795335) (lf 3375457) (lf 8781415881189735350308) (lf 1677795335)) (node (lf 34637770711055) (lf 8265006119719660945432) (lf 34637770711055) (lf 34637770711055)) (node (lf 1695947) (lf 1008911877969543232) (lf 1695947) (lf 1695947)) (node (lf 16846250155) (lf 1153002877594271752) (lf 16846250155) (lf 16846250155))) (node (node (lf 14295441557) (lf 900827138058944536) (lf 9002803834970951778346) (lf 14295441557)) (node (lf 34638441930791) (lf 864777998195752990) (lf 34638441930791) (lf 34638441930791)) (node (lf 102762974708232082422267924) (lf 950352989393338382) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7986896947) (lf 7674728314962298044424) (lf 7986896947) (lf 7986896947))) (node (node (lf 88521357582479) (lf 878307492667850806) (lf 8781695110963702595632) (lf 88521357582479)) (node (lf 94905178124558541550665754) (lf 9150539916047970631720) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1826971) (lf 1004407181648838694) (lf 1826971) (lf 1826971)) (node (lf 8389615675) (lf 140747018305550) (lf 8389615675) (lf 8389615675))) (node (node (lf 57728185999397) (lf 1117009268907638868) (lf 1153052359644790852) (lf 57728185999397)) (node (lf 141300197744817) (lf 9150449851752004452406) (lf 141300197744817) (lf 141300197744817)) (node (lf 16443613413) (lf 140752455139384) (lf 16443613413) (lf 16443613413)) (node (lf 3178789) (lf 1071950180540858410) (lf 3178789) (lf 3178789)))) (node (node (node (lf 109962438189190) (lf 3342697) (lf 1044925280483246116) (lf 109962438189190)) (node (lf 7583703081) (lf 9150539907251877609496) (lf 7583703081) (lf 7583703081)) (node (lf 12322920481182758551622) (lf 9150666034429723279432) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 7449731119) (lf 7231862342004387381256) (lf 7449731119) (lf 7449731119))) (node (node (lf 12282224791) (lf 878301993499017246) (lf 140748897353770) (lf 12282224791)) (node (lf 135802505322663) (lf 9150593953745941037086) (lf 135802505322663) (lf 135802505322663)) (node (lf 12618104419557378146326) (lf 116008409333780) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 13724936103172250681444) (lf 738678309348737038) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 12953329817) (lf 927848738104918074) (lf 1044936275599523896) (lf 12953329817)) (node (lf 8389107771) (lf 864793387331960878) (lf 8389107771) (lf 8389107771)) (node (lf 1585320401323098192) (lf 1004407181917274154) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 210014640652350) (lf 1153012774004375572) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 97318121808009) (lf 6862900447727854010392) (lf 97318121808009) (lf 97318121808009)) (node (lf 1613893) (lf 1008906380411404342) (lf 1613893) (lf 1613893)) (node (lf 15638257831) (lf 134155384815676) (lf 15638257831) (lf 15638257831)) (node (lf 3309875) (lf 1062947379332612146) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522881) (lf 936856485370658884) (lf 77978150488493595035746308)) (node (lf 128655344099490) (lf 864774695634190360) (lf 128655344099490) (lf 128655344099490)) (node (lf 57729259987013) (lf 9150512904345811009594) (lf 57729259987013) (lf 57729259987013)) (node (lf 136904835915977) (lf 1071979320820219984) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 5435940873) (lf 3449251) (lf 792724797909237798) (lf 5435940873)) (node (lf 12282388627) (lf 864777994169073694) (lf 12282388627) (lf 12282388627)) (node (lf 6510223439) (lf 1117024657305698416) (lf 6510223439) (lf 6510223439)) (node (lf 62129454063665) (lf 8560054936911655288840) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 119309428007049) (lf 927848736896958504) (lf 7010564485504485965872) (lf 119309428007049)) (node (lf 11511308765289750265880) (lf 8264961092519480180776) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 5973385241) (lf 129756533358700) (lf 5973385241) (lf 5973385241)) (node (lf 16712130743) (lf 8707610878401625505806) (lf 16712130743) (lf 16712130743))) (node (node (lf 88859811120685952419553314) (lf 1080971125838446656) (lf 1071964470836232252) (lf 88859811120685952419553314)) (node (lf 34638307647519) (lf 109959484866606) (lf 34638307647519) (lf 34638307647519)) (node (lf 1990885) (lf 1004410480854859824) (lf 1990885) (lf 1990885)) (node (lf 3514795) (lf 1153049057888632852) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4765048839) (lf 3539279) (lf 6494001601647080685604) (lf 4765048839)) (node (lf 34637904994343) (lf 819738703387082776) (lf 34637904994343) (lf 34637904994343)) (node (lf 128107132035269) (lf 900825486912454720) (lf 128107132035269) (lf 128107132035269)) (node (lf 1925227) (lf 140753864646772) (lf 1925227) (lf 1925227))) (node (node (lf 1220629) (lf 3473791) (lf 8707908129171172032550) (lf 1220629)) (node (lf 16443187365) (lf 7084387480700872769566) (lf 16443187365) (lf 16443187365)) (node (lf 1080987069898670280) (lf 950373879711924232) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132507057660081) (lf 8560117987306438590472) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12550627475) (lf 116561319460910) (lf 9002866888664269963312) (lf 12550627475)) (node (lf 16711622825) (lf 9150449844055423057960) (lf 16711622825) (lf 16711622825)) (node (lf 16711884953) (lf 1004417077119418404) (lf 16711884953) (lf 16711884953)) (node (lf 141303956283577) (lf 9002803819577788989454) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 22542605918217) (lf 109959484866627) (lf 8781587032269226901566) (lf 22542605918217)) (node (lf 35738356260913) (lf 7084387493895012302902) (lf 35738356260913) (lf 35738356260913)) (node (lf 7047258181) (lf 1044951123972915250) (lf 7047258181) (lf 7047258181)) (node (lf 3277079) (lf 91270203015206) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4899020805) (lf 3490145) (lf 7231916400593078714404) (lf 4899020805)) (node (lf 91277957943850287122169870) (lf 7600959361861928157208) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1663173) (lf 7822347338732888768584) (lf 1663173) (lf 1663173)) (node (lf 8389533805) (lf 828750301493657608) (lf 8389533805) (lf 8389533805))) (node (node (lf 2080579607) (lf 1008913529116033048) (lf 1153019372550635562) (lf 2080579607)) (node (lf 93696104703966975552176150) (lf 8855337962174994251806) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 972894631594852500) (lf 1004403881503293454) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16443662515) (lf 8707800026287440527368) (lf 16443662515) (lf 16443662515))) (node (node (lf 105014031999119) (lf 954870335600754742) (lf 9003074054247129382960) (lf 105014031999119)) (node (lf 138001528610995) (lf 9150666016837537234984) (lf 138001528610995) (lf 138001528610995)) (node (lf 2056395) (lf 1062965521677123622) (lf 2056395) (lf 2056395)) (node (lf 16846315707) (lf 1153035863346249742) (lf 16846315707) (lf 16846315707))) (node (node (lf 57727649128457) (lf 1080987068958376032) (lf 8781713142954398154832) (lf 57727649128457)) (node (lf 141300197695649) (lf 8265042165009354391606) (lf 141300197695649) (lf 141300197695649)) (node (lf 16443547813) (lf 122608700391484) (lf 16443547813) (lf 16443547813)) (node (lf 3326245) (lf 828759099197292592) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1171471) (lf 3342703) (lf 140748494700580) (lf 1171471)) (node (lf 4362477609) (lf 1008889887736987672) (lf 4362477609) (lf 4362477609)) (node (lf 12322920480632667160590) (lf 9150539936938691559502) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1080995317913796814) (lf 1153011673687425032) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 31337759301653) (lf 900809546275553310) (lf 7674728333653995716650) (lf 31337759301653)) (node (lf 9076626847213796245654) (lf 1116979577328959518) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2023641) (lf 140751649538068) (lf 2023641) (lf 2023641)) (node (lf 16712114419) (lf 87970460172302) (lf 16712114419) (lf 16712114419))) (node (node (lf 1008911880453079192) (lf 1008913531397734458) (lf 140749836877880) (lf 1008911880453079192)) (node (lf 35738356244535) (lf 1008908577555300398) (lf 35738356244535) (lf 35738356244535)) (node (lf 141302345441489) (lf 1044951123436044330) (lf 141302345441489) (lf 141302345441489)) (node (lf 141303956119745) (lf 8707628896098669903892) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 128104447385737) (lf 7822131139562495524888) (lf 128104447385737) (lf 128104447385737)) (node (lf 11953940565910645915652) (lf 7379562422871689527354) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577781927) (lf 1044957721847988286) (lf 16577781927) (lf 16577781927)) (node (lf 3506487) (lf 936849888300892216) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1597587) (lf 3260741) (lf 1044949473497514064) (lf 1597587)) (node (lf 4093992997) (lf 1008889885857529880) (lf 4093992997) (lf 4093992997)) (node (lf 48933166948361) (lf 954865383906115642) (lf 48933166948361) (lf 48933166948361)) (node (lf 136904835899561) (lf 1062977070374420584) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 149538950201352) (lf 3187075) (lf 828753594928267302) (lf 149538950201352)) (node (lf 16308920467) (lf 1008893184392413214) (lf 16308920467) (lf 16308920467)) (node (lf 7583965257) (lf 950350789967396872) (lf 7583965257) (lf 7583965257)) (node (lf 132507192107241) (lf 6789194527430081380360) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7969822186296669536392) (lf 92367298560035) (lf 8560118009296671146032) (lf 7969822186296669536392)) (node (lf 12416639129) (lf 7084387486198430908456) (lf 12416639129) (lf 12416639129)) (node (lf 8120901705) (lf 17181597856) (lf 8120901705) (lf 8120901705)) (node (lf 2039929) (lf 7010528438015769264142) (lf 2039929) (lf 2039929))) (node (node (lf 100616656707719) (lf 107215269625920) (lf 1071971067906097212) (lf 100616656707719)) (node (lf 106115691405495) (lf 1117005965339246638) (lf 106115691405495) (lf 106115691405495)) (node (lf 1990887) (lf 1044951123838697520) (lf 1990887) (lf 1990887)) (node (lf 3293449) (lf 828752502127525924) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13355786375) (lf 3359063) (lf 8707610890496253411364) (lf 13355786375)) (node (lf 61027123601455) (lf 7822257240352062128152) (lf 61027123601455) (lf 61027123601455)) (node (lf 128107132035209) (lf 9150512907644345892928) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449960491) (lf 639585917903945736) (lf 7449960491) (lf 7449960491))) (node (node (lf 1243039678253408274) (lf 89620398587928) (lf 6789194546121779052586) (lf 1243039678253408274)) (node (lf 134152768077988) (lf 8855274911780210950174) (lf 134152768077988) (lf 134152768077988)) (node (lf 1728707) (lf 1062965519663857672) (lf 1728707) (lf 1728707)) (node (lf 141303419117745) (lf 936823494652952584) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10738679956) (lf 136352529055790) (lf 8707746005082144538672) (lf 10738679956)) (node (lf 136902151184537) (lf 8265042157312772997160) (lf 136902151184537) (lf 136902151184537)) (node (lf 680011) (lf 1071979317867429924) (lf 680011) (lf 680011)) (node (lf 9445854497302812360888) (lf 7010591488410552565774) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 57727649128487) (lf 1080977173353726030) (lf 1153052359242137662) (lf 57727649128487)) (node (lf 1441187619047702584) (lf 8855274924974350483510) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7315693605) (lf 122607895019576) (lf 7315693605) (lf 7315693605)) (node (lf 3490073) (lf 801734202898137130) (lf 3490073) (lf 3490073)))) (node (node (node (lf 40134926082057) (lf 3195235) (lf 8781442902787499622436) (lf 40134926082057)) (node (lf 7583703087) (lf 9150485864056349065240) (lf 7583703087) (lf 7583703087)) (node (lf 1941713) (lf 927851482723237960) (lf 1941713) (lf 1941713)) (node (lf 16175177957) (lf 1062937482117349384) (lf 16175177957) (lf 16175177957))) (node (node (lf 84022336846697872777953286) (lf 1116999920173121560) (lf 1153022671085568042) (lf 84022336846697872777953286)) (node (lf 105015777091735) (lf 8855364983772758523934) (lf 105015777091735) (lf 105015777091735)) (node (lf 729159) (lf 1004417075643023374) (lf 729159) (lf 729159)) (node (lf 2007157) (lf 8707908112678497615880) (lf 2007157) (lf 2007157))) (node (node (lf 8191210140627843072142) (lf 1080963973643788342) (lf 1153055656837546032) (lf 8191210140627843072142)) (node (lf 138001260109995) (lf 864791188308672558) (lf 138001260109995) (lf 138001260109995)) (node (lf 6510321749) (lf 950356289807319082) (lf 6510321749) (lf 6510321749)) (node (lf 14020088513050675347548) (lf 1153052356020912142) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 92919941079177) (lf 1117024659922944112) (lf 9003074085033454960744) (lf 92919941079177)) (node (lf 1153027620231119008) (lf 7822347328837284118582) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7047274567) (lf 127557509644348) (lf 7047274567) (lf 7047274567)) (node (lf 3309863) (lf 1044931881311469616) (lf 3309863) (lf 3309863)))) (node (node (node (lf 5301854223) (lf 3506545) (lf 8560226089090658467876) (lf 5301854223)) (node (lf 12886352040) (lf 756691601904173086) (lf 12886352040) (lf 12886352040)) (node (lf 113813078204559) (lf 9150666037728258162766) (lf 113813078204559) (lf 113813078204559)) (node (lf 131957436235982) (lf 747672308961034248) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 10330428896601853558792) (lf 1008913529518686238) (lf 8560226092389193351210) (lf 10330428896601853558792)) (node (lf 35737953558569) (lf 900812289283047464) (lf 35737953558569) (lf 35737953558569)) (node (lf 1728663) (lf 122606956314666) (lf 1728663) (lf 1728663)) (node (lf 16443547861) (lf 1071944681774759950) (lf 16443547861) (lf 16443547861))) (node (node (lf 417827) (lf 107214866972730) (lf 8707908139066776682552) (lf 417827)) (node (lf 35738356211759) (lf 900825483422728238) (lf 35738356211759) (lf 35738356211759)) (node (lf 1153045214564909264) (lf 1071972721200316458) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 141303889002688) (lf 8560081965106489327636) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 8560118009301034123428) (lf 756688303369289752) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1026937276696404162) (lf 8855301948771138011194) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 66528037642313) (lf 1099000917376532542) (lf 66528037642313) (lf 66528037642313)) (node (lf 3277113) (lf 104464342564924) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 4630585349) (lf 3293511) (lf 1062977066146562152) (lf 4630585349)) (node (lf 7315267621) (lf 6863008534118911098904) (lf 7315267621) (lf 7315267621)) (node (lf 99135164195684672269221896) (lf 9150666026733141884986) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 132506789159081) (lf 1071986467847127148) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 149538950479880) (lf 3416479) (lf 936839987327369254) (lf 149538950479880)) (node (lf 8929061901273685835922) (lf 6863008537417445982238) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16174948559) (lf 1004399483054063624) (lf 16174948559) (lf 16174948559)) (node (lf 132507192074417) (lf 7674638242969750470664) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 2080595987) (lf 102265520603182) (lf 882802288551755824) (lf 2080595987)) (node (lf 136902151184567) (lf 8264979106917989695528) (lf 136902151184567) (lf 136902151184567)) (node (lf 14564368585) (lf 1004396186398179364) (lf 14564368585) (lf 14564368585)) (node (lf 66527500640313) (lf 8707628892800135020558) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 819747502366670982) (lf 954873077803057219) (lf 1071984262045827132) (lf 819747502366670982)) (node (lf 864796144299327646) (lf 1117009263874179118) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1925315) (lf 1071972721602969648) (lf 1925315) (lf 1925315)) (node (lf 3457297) (lf 936838893184614436) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11208417415) (lf 3359067) (lf 7010528450110397169700) (lf 11208417415)) (node (lf 61026049810471) (lf 837753101896597528) (lf 61026049810471) (lf 61026049810471)) (node (lf 8560262138234951729288) (lf 9150539929242110165056) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906726059) (lf 1152999579059339272) (lf 15906726059) (lf 15906726059))) (node (node (lf 10268876947) (lf 837759151089598488) (lf 7674638261661448142890) (lf 10268876947)) (node (lf 134152767963284) (lf 7600923336363444011038) (lf 134152767963284) (lf 134152767963284)) (node (lf 64327135043605) (lf 122606285078542) (lf 64327135043605) (lf 64327135043605)) (node (lf 9445818464107209818288) (lf 1098953083654209544) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1288063580369010710) (lf 878304194132918326) (lf 8781587024572645507120) (lf 1288063580369010710)) (node (lf 34638710399027) (lf 9150512894450206359592) (lf 34638710399027) (lf 34638710399027)) (node (lf 614427) (lf 950356289538883622) (lf 614427) (lf 614427)) (node (lf 9445854496202495295672) (lf 1044913185855340558) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 31339370061861) (lf 1008922877850550356) (lf 1153035866970128452) (lf 31339370061861)) (node (lf 106115691389105) (lf 7600923349557583544374) (lf 106115691389105) (lf 106115691389105)) (node (lf 15906709733) (lf 1044957721445335096) (lf 15906709733) (lf 15906709733)) (node (lf 3440927) (lf 882798996190953514) (lf 3440927) (lf 3440927)))) (node (node (node (lf 110512261111943) (lf 3178857) (lf 8707691955289546227748) (lf 110512261111943)) (node (lf 62126769446959) (lf 9150512885654113337368) (lf 62126769446959) (lf 62126769446959)) (node (lf 61028331806735) (lf 954873080487510088) (lf 61028331806735) (lf 61028331806735)) (node (lf 7584210991) (lf 6272631650169745866760) (lf 7584210991) (lf 7584210991))) (node (node (lf 12282175639) (lf 107212585271320) (lf 1044928579018129450) (lf 12282175639)) (node (lf 105015642841255) (lf 8855392005370522796062) (lf 105015642841255) (lf 105015642841255)) (node (lf 679959) (lf 1071979316391034894) (lf 679959) (lf 679959)) (node (lf 68727597867109) (lf 1153055654153191432) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 15100813471) (lf 107214598537270) (lf 8707718984583891894322) (lf 15100813471)) (node (lf 1126004372998013082) (lf 1008906378532012078) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1827023) (lf 1004403883382341674) (lf 1827023) (lf 1827023)) (node (lf 14020088509751603462204) (lf 936836693356052500) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 128104984289447) (lf 136350381604984) (lf 1153055660595642472) (lf 128104984289447)) (node (lf 581699) (lf 8855392018564662329398) (lf 581699) (lf 581699)) (node (lf 6912794663) (lf 129757338239036) (lf 6912794663) (lf 6912794663)) (node (lf 3457327) (lf 140749300826160) (lf 3457327) (lf 3457327)))) (node (node (node (lf 43433863667727) (lf 3178869) (lf 8781695104366632828964) (lf 43433863667727)) (node (lf 131954281685160) (lf 7379454321087469649950) (lf 131954281685160) (lf 131954281685160)) (node (lf 8781650092566125297806) (lf 9150593983432754987092) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129856946257) (lf 8707610875103090622472) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10330573028832560988168) (lf 89620801880094) (lf 8781695107665167712298) (lf 10330573028832560988168)) (node (lf 66524279136297) (lf 1080956277062221864) (lf 66524279136297) (lf 66524279136297)) (node (lf 2023623) (lf 122607895838776) (lf 2023623) (lf 2023623)) (node (lf 991351) (lf 7674584203072756809742) (lf 991351) (lf 991351))) (node (node (lf 1466531) (lf 927848738507571264) (lf 1153055657374416952) (lf 1466531)) (node (lf 4362592303) (lf 1080969471201902638) (lf 4362592303) (lf 4362592303)) (node (lf 9445746397715736690848) (lf 140752455024682) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3162371) (lf 855765297222090772) (lf 3162371) (lf 3162371))) (node (node (lf 8560118009301034107016) (lf 7379454317788934766616) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 13893181639) (lf 7822320309438543102010) (lf 13893181639) (lf 13893181639)) (node (lf 108807751488355205487820872) (lf 1062965523690389572) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3506491) (lf 129753110380604) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 155653) (lf 3440961) (lf 1062953976402378814) (lf 155653)) (node (lf 128655344099490) (lf 756688308603781144) (lf 128655344099490) (lf 128655344099490)) (node (lf 15503777927) (lf 7822347331036307374138) (lf 15503777927) (lf 15503777927)) (node (lf 108807751488355205353373736) (lf 1062965524495695952) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 13825720463) (lf 3375481) (lf 765703200144965670) (lf 13825720463)) (node (lf 11289920813158002606098) (lf 756691607138664478) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 62127843434569) (lf 9150666047623862812768) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129722695761) (lf 7010528434717234380808) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 101715631349909) (lf 900812289282998307) (lf 9003083058147849257002) (lf 101715631349909)) (node (lf 66524279021593) (lf 7379517376979811090472) (lf 66524279021593) (lf 66524279021593)) (node (lf 6510288981) (lf 116012436684880) (lf 6510288981) (lf 6510288981)) (node (lf 974903) (lf 6494001589552452780046) (lf 974903) (lf 974903))) (node (node (lf 1368103) (lf 1080969471201902627) (lf 936856480001851452) (lf 1368103)) (node (lf 34638576082975) (lf 1008916274136809518) (lf 34638576082975) (lf 34638576082975)) (node (lf 106994141370981130044981282) (lf 122607358148656) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293443) (lf 140747420958740) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617319431) (lf 3440975) (lf 1099009161700474990) (lf 2617319431)) (node (lf 34637904994347) (lf 8264961083723387158552) (lf 34637904994347) (lf 34637904994347)) (node (lf 128107132035271) (lf 8265042170506912530496) (lf 128107132035271) (lf 128107132035271)) (node (lf 9150634525732254580904) (lf 140753327874156) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 12013707411) (lf 3383707) (lf 1153025969352065062) (lf 12013707411)) (node (lf 16443138213) (lf 8855256897381701435422) (lf 16443138213) (lf 16443138213)) (node (lf 16174948553) (lf 116007604027400) (lf 16174948553) (lf 16174948553)) (node (lf 132507057856689) (lf 7674647250169005228040) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1532059) (lf 109964249595950) (lf 1098975073886765104) (lf 1532059)) (node (lf 12953526425) (lf 7822284270745919422504) (lf 12953526425) (lf 12953526425)) (node (lf 15101272217) (lf 122606552842276) (lf 15101272217) (lf 15101272217)) (node (lf 141303956300009) (lf 7231916388498450808846) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1384489) (lf 1117002671837872200) (lf 1099009158747635772) (lf 1384489)) (node (lf 105015844192414) (lf 1117024657037197358) (lf 105015844192414) (lf 105015844192414)) (node (lf 1876069) (lf 140752455073840) (lf 1876069) (lf 1876069)) (node (lf 3277077) (lf 140748495519780) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4899020807) (lf 3408225) (lf 1153014974101405732) (lf 4899020807)) (node (lf 61027123585063) (lf 8855301930079440338968) (lf 61027123585063) (lf 61027123585063)) (node (lf 1925323) (lf 9150666030031676768320) (lf 1925323) (lf 1925323)) (node (lf 15772246187) (lf 738678308946083848) (lf 15772246187) (lf 15772246187))) (node (node (lf 14295441557) (lf 927848735823216664) (lf 1153018273038991402) (lf 14295441557)) (node (lf 34638441930775) (lf 7600959365160463040542) (lf 34638441930775) (lf 34638441930775)) (node (lf 134704738771141) (lf 1004396184921784334) (lf 134704738771141) (lf 134704738771141)) (node (lf 8255332403) (lf 8707745983091911983112) (lf 8255332403) (lf 8255332403))) (node (node (lf 105014166282391) (lf 900827140072210486) (lf 9003056039848619868208) (lf 105014166282391)) (node (lf 94905178124558541550600218) (lf 954855488301465640) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1728715) (lf 950367284655325222) (lf 1728715) (lf 1728715)) (node (lf 1007731) (lf 8781505941087655018510) (lf 1007731) (lf 1007731))) (node (node (lf 57727112224777) (lf 116559172304980) (lf 8707908152260916215888) (lf 57727112224777)) (node (lf 141300197744801) (lf 864791192335286326) (lf 141300197744801) (lf 141300197744801)) (node (lf 15906676933) (lf 116011227922492) (lf 15906676933) (lf 15906676933)) (node (lf 3195173) (lf 1098971778305130538) (lf 3195173) (lf 3195173)))) (node (node (node (lf 900812294652502150) (lf 3195245) (lf 1062939679261163556) (lf 900812294652502150)) (node (lf 532529) (lf 954846692208443416) (lf 532529) (lf 532529)) (node (lf 12322785372643846045710) (lf 1080973870054113352) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 110620845065368920025317422) (lf 7674584199774221926408) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12282159239) (lf 878304192522305566) (lf 8707718980185845383210) (lf 12282159239)) (node (lf 7010591510958326464662) (lf 1008893186271871006) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777875) (lf 122605479100436) (lf 1777875) (lf 1777875)) (node (lf 13724918087124272316500) (lf 747685508603494414) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 15100813465) (lf 954865386523361338) (lf 1062950674377441336) (lf 15100813465)) (node (lf 8389140541) (lf 900822184887795758) (lf 8389140541) (lf 8389140541)) (node (lf 193520556802136) (lf 950367284923760682) (lf 193520556802136) (lf 193520556802136)) (node (lf 1720442135784570942) (lf 6494019607249497178132) (lf 1720442135784570942) (lf 1720442135784570942))) (node (node (lf 128104984289445) (lf 7084261376612771282968) (lf 128104984289445) (lf 128104984289445)) (node (lf 55531042021381) (lf 9150666024534118629430) (lf 55531042021381) (lf 55531042021381)) (node (lf 16577847527) (lf 17181597756) (lf 16577847527) (lf 16577847527)) (node (lf 3326259) (lf 140749435043890) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 1062957274937262148) (lf 1204359)) (node (lf 3288686629) (lf 900803493190025240) (lf 3288686629) (lf 3288686629)) (node (lf 57729259986953) (lf 927843786141843514) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835915945) (lf 140751650029648) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 5436219407) (lf 3473785) (lf 8560081975002093977638) (lf 5436219407)) (node (lf 16308953267) (lf 900806791724908574) (lf 16308953267) (lf 16308953267)) (node (lf 7583965263) (lf 1004380791356112904) (lf 7583965263) (lf 7583965263)) (node (lf 13577312605488510795824) (lf 8707628889501600137224) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 6789122479188201341064) (lf 1008898686447255592) (lf 828759092486406192) (lf 6789122479188201341064)) (node (lf 11511308769138242289688) (lf 8855256902879259574312) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 6510288969) (lf 129757338665068) (lf 6510288969) (lf 6510288969)) (node (lf 16577880247) (lf 8781397854696597929998) (lf 16577880247) (lf 16577880247))) (node (node (lf 88859811084653856798556166) (lf 1116998271643877440) (lf 140750642249788) (lf 88859811084653856798556166)) (node (lf 4228309039) (lf 954876376337989678) (lf 4228309039) (lf 4228309039)) (node (lf 1876163) (lf 936845485086998576) (lf 1876163) (lf 1876163)) (node (lf 3547567) (lf 1153051256911921172) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9597689991) (lf 3375445) (lf 6789149506826970382372) (lf 9597689991)) (node (lf 26941189316623) (lf 7084387477402337886232) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912455598217) (lf 7822347334334842257472) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449976939) (lf 140753864745076) (lf 7449976939) (lf 7449976939))) (node (node (lf 46730922074131) (lf 3506559) (lf 1153049059096592422) (lf 46730922074131)) (node (lf 16443187349) (lf 7379535385880762466334) (lf 16443187349) (lf 16443187349)) (node (lf 696403) (lf 1004417075240370184) (lf 696403) (lf 696403)) (node (lf 141303419314385) (lf 8707691939896383438856) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1319067) (lf 123158389325870) (lf 1153025970023153712) (lf 1319067)) (node (lf 16711622809) (lf 864783495753891880) (lf 16711622809) (lf 16711622809)) (node (lf 761931) (lf 1044957720103157796) (lf 761931) (lf 761931)) (node (lf 141303956185273) (lf 1153018271159943182) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 57727112241189) (lf 109964250021960) (lf 1153049060707205182) (lf 57727112241189)) (node (lf 35738356228145) (lf 7379535399074901999670) (lf 35738356228145) (lf 35738356228145)) (node (lf 7047258149) (lf 1062965522482430002) (lf 7047258149) (lf 7047258149)) (node (lf 3375385) (lf 1062940782262845478) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2751668233) (lf 3514795) (lf 7674638258362913259556) (lf 2751668233)) (node (lf 1450033) (lf 7822320290746845429784) (lf 1450033) (lf 1450033)) (node (lf 1941707) (lf 8265069196502723313736) (lf 1941707) (lf 1941707)) (node (lf 8389501029) (lf 87970057519112) (lf 8389501029) (lf 8389501029))) (node (node (lf 3691192343) (lf 1080953530968047640) (lf 828755793951522858) (lf 3691192343)) (node (lf 93696104730989123407757334) (lf 9150485867354883948574) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1098997070630109332) (lf 116008006680590) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16577880243) (lf 8781587002582412951560) (lf 16577880243) (lf 16577880243))) (node (node (lf 8191075032088930599054) (lf 1008913531129298998) (lf 1153051258790969392) (lf 8191075032088930599054)) (node (lf 105015911211163) (lf 1080956277868068904) (lf 105015911211163) (lf 105015911211163)) (node (lf 1663131) (lf 1071979318001647654) (lf 1663131) (lf 1663131)) (node (lf 16846250171) (lf 8781695092272004923406) (lf 16846250171) (lf 16846250171))) (node (node (lf 57728185999369) (lf 1117015865977405536) (lf 9003074071839315427408) (lf 57728185999369)) (node (lf 141300197630113) (lf 8855337975369133785142) (lf 141300197630113) (lf 141300197630113)) (node (lf 15369543845) (lf 114354779979836) (lf 15369543845) (lf 15369543845)) (node (lf 3162407) (lf 96767761154096) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2080497675) (lf 3375473) (lf 8707718976887310499876) (lf 2080497675)) (node (lf 7583703081) (lf 9150666008041444212760) (lf 7583703081) (lf 7583703081)) (node (lf 114912858300559) (lf 954876379022393422) (lf 114912858300559) (lf 114912858300559)) (node (lf 131957436268774) (lf 6272640657369000624136) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 31337759301641) (lf 900827138461597726) (lf 8560172049193664806954) (lf 31337759301641)) (node (lf 9076653869361651826838) (lf 819747494782418984) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777815) (lf 116009483894820) (lf 1777815) (lf 1777815)) (node (lf 16443662549) (lf 936836692953399310) (lf 16443662549) (lf 16443662549))) (node (node (lf 303139) (lf 1080971125435793466) (lf 1153025970560024632) (lf 303139)) (node (lf 35738356244527) (lf 1080966172666970158) (lf 35738356244527) (lf 35738356244527)) (node (lf 123709622460577) (lf 1044957720505810986) (lf 123709622460577) (lf 123709622460577)) (node (lf 141303419248833) (lf 1153014973027663892) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 101716705222793) (lf 8855148807692109463576) (lf 101716705222793) (lf 101716705222793)) (node (lf 14295834821) (lf 7600923351756606799930) (lf 14295834821) (lf 14295834821)) (node (lf 15503777959) (lf 1062965523287736382) (lf 15503777959) (lf 15503777959)) (node (lf 3522871) (lf 1044936279357980728) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 106663500726406) (lf 3293509) (lf 1062963872007028816) (lf 106663500726406)) (node (lf 7315218469) (lf 1080947480969199640) (lf 7315218469) (lf 7315218469)) (node (lf 57729259970569) (lf 8855446063959214129210) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108474212521) (lf 1071984268823871592) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1225023082331226120) (lf 3219847) (lf 8560118003799113007142) (lf 1225023082331226120)) (node (lf 102816619585683) (lf 1080950779504082974) (lf 102816619585683) (lf 102816619585683)) (node (lf 7584096337) (lf 950352988990685192) (lf 7584096337) (lf 7584096337)) (node (lf 141303419363565) (lf 792708305234821128) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 7969822190145161576584) (lf 92367298781224) (lf 8707691961886615994416) (lf 7969822190145161576584)) (node (lf 16711622839) (lf 7379535391378320605224) (lf 16711622839) (lf 16711622839)) (node (lf 5973286937) (lf 17181696160) (lf 5973286937) (lf 5973286937)) (node (lf 66528440393785) (lf 7231889366900686536718) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 127005875314855) (lf 927851479636181027) (lf 1098992666072973372) (lf 127005875314855)) (node (lf 106115691405471) (lf 113258019799086) (lf 106115691405471) (lf 106115691405471)) (node (lf 1892547) (lf 1044957720908464176) (lf 1892547) (lf 1892547)) (node (lf 3326217) (lf 90170691387428) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10134610055) (lf 3424599) (lf 6494019616045590200356) (lf 10134610055)) (node (lf 61026184060943) (lf 8264979098121896673304) (lf 61026184060943) (lf 61026184060943)) (node (lf 8560262142083443769540) (lf 927847084676726848) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040960235) (lf 7010402333927667777544) (lf 16040960235) (lf 16040960235))) (node (node (lf 10182981044251920580612) (lf 107212584632344) (lf 792726996932493354) (lf 10182981044251920580612)) (node (lf 134152768077972) (lf 9150422816960100646942) (lf 134152768077972) (lf 134152768077972)) (node (lf 1990867) (lf 1098994316682887176) (lf 1990867) (lf 1990867)) (node (lf 9445818464107210014928) (lf 1044909887320457224) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1302559) (lf 10939760686) (lf 1153029268558086192) (lf 1302559)) (node (lf 136901614182553) (lf 9150485872852442087464) (lf 136901614182553) (lf 136901614182553)) (node (lf 1007699) (lf 140751649669156) (lf 1007699) (lf 1007699)) (node (lf 9445854497302812229816) (lf 8781478919489890746382) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 31338833174537) (lf 1117005970372755534) (lf 1153055657777070142) (lf 31338833174537)) (node (lf 1441187619047702576) (lf 9150422830154240180278) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7852564549) (lf 1004407182856798264) (lf 7852564549) (lf 7852564549)) (node (lf 3522841) (lf 828755800662409258) (lf 3522841) (lf 3522841)))) (node (node (node (lf 79791760605869319544422404) (lf 3260771) (lf 1153018272636338212) (lf 79791760605869319544422404)) (node (lf 35737416622121) (lf 900803496679899160) (lf 35737416622121) (lf 35737416622121)) (node (lf 1941701) (lf 8265096218100487585864) (lf 1941701) (lf 1941701)) (node (lf 131957302051044) (lf 1071944681372106760) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 10268893331) (lf 83571205496856) (lf 855777391849996330) (lf 10268893331)) (node (lf 135802505339063) (lf 9150512888952648220702) (lf 135802505339063) (lf 135802505339063)) (node (lf 974937) (lf 1044957718626762766) (lf 974937) (lf 974937)) (node (lf 68727597867123) (lf 1153049057083326472) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 8191210140077751713934) (lf 1080971125167358006) (lf 1044932977064640562) (lf 8191210140077751713934)) (node (lf 855786745484361882) (lf 900819985864507438) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 8389402717) (lf 1004399485335765034) (lf 8389402717) (lf 8389402717)) (node (lf 14020088513050675347516) (lf 1153055654555844622) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 128104447402149) (lf 1117024662070427760) (lf 1153051262549065832) (lf 128104447402149)) (node (lf 1153027620231053472) (lf 8855364996966898057270) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 7047274535) (lf 127558314950716) (lf 7047274535) (lf 7047274535)) (node (lf 3326247) (lf 1062946279820984368) (lf 3326247) (lf 3326247)))) (node (node (node (lf 5301985295) (lf 3539313) (lf 8707800041680603316260) (lf 5301985295)) (node (lf 131954281685160) (lf 6715371534432717832222) (lf 131954281685160) (lf 131954281685160)) (node (lf 131405532717199) (lf 1080977168588996686) (lf 131405532717199) (lf 131405532717199)) (node (lf 131407344877774) (lf 7010510420318724866056) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 10330573011789929414664) (lf 1080953531370700830) (lf 8707800044979138199594) (lf 10330573011789929414664)) (node (lf 35737953558553) (lf 927833887449923624) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827015) (lf 116010289201200) (lf 1827015) (lf 1827015)) (node (lf 1117027414004498644) (lf 140748226936846) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1351843) (lf 900825489529700416) (lf 1153049060304551992) (lf 1351843)) (node (lf 35738356211743) (lf 927847081589604398) (lf 35738356211743) (lf 35738356211743)) (node (lf 1013431976446263456) (lf 1071979318270083114) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 141303352131776) (lf 8707655917696434176020) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 8560081976655523119240) (lf 6715371531134182948888) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1630279) (lf 9150449853951027707962) (lf 1630279) (lf 1630279)) (node (lf 66528037642281) (lf 140752455188542) (lf 66528037642281) (lf 66528037642281)) (node (lf 3309881) (lf 107762877497404) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 2483200005) (lf 3375433) (lf 140753058922600) (lf 2483200005)) (node (lf 7315365937) (lf 7084369463003828371480) (lf 7315365937) (lf 7315365937)) (node (lf 99135754527523827993837576) (lf 1080966173472718906) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 136904835670185) (lf 1071986468652433516) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1204243) (lf 3441021) (lf 1044926379994873894) (lf 1204243)) (node (lf 12416606373) (lf 7084369466302363254814) (lf 12416606373) (lf 12416606373)) (node (lf 123709085573321) (lf 950357387037261832) (lf 123709085573321) (lf 123709085573321)) (node (lf 141303419363537) (lf 8560081958509419560968) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 2080595979) (lf 107214866432046) (lf 936845484885508144) (lf 2080595979)) (node (lf 101717107875993) (lf 9150422822457658785832) (lf 101717107875993) (lf 101717107875993)) (node (lf 16711885013) (lf 950356289404665892) (lf 16711885013) (lf 16711885013)) (node (lf 13872496543863466164312) (lf 8781415869095107444750) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1035927981128999074) (lf 954873085252239432) (lf 140753058463804) (lf 1035927981128999074)) (node (lf 105565935583414) (lf 116556554731566) (lf 105565935583414) (lf 105565935583414)) (node (lf 1925283) (lf 1071979318672736304) (lf 1925283) (lf 1925283)) (node (lf 3490065) (lf 1044925284241702948) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13356032135) (lf 3391835) (lf 7674611236765148987428) (lf 13356032135)) (node (lf 34637770743823) (lf 7379562404179991855128) (lf 34637770743823) (lf 34637770743823)) (node (lf 8560262142083443769480) (lf 954868682440998976) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16846282987) (lf 720657313366704136) (lf 16846282987) (lf 16846282987))) (node (node (lf 10268876947) (lf 837753098071392280) (lf 8560081977201117233194) (lf 10268876947)) (node (lf 1499191) (lf 7822284265248361283614) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632900) (lf 950349690858405902) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9445818464106941382832) (lf 140746615652360) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1288063580369010702) (lf 864791188308672547) (lf 9002947953457562779696) (lf 1288063580369010702)) (node (lf 34638710399019) (lf 927833890537193512) (lf 34638710399019) (lf 34638710399019)) (node (lf 1007643) (lf 1004399485067329574) (lf 1007643) (lf 1007643)) (node (lf 2056315) (lf 1062927584633257998) (lf 2056315) (lf 2056315))) (node (node (lf 26940786647049) (lf 1080980469741125716) (lf 8707908145663846449220) (lf 26940786647049)) (node (lf 106115691389089) (lf 7822284278442500816950) (lf 106115691389089) (lf 106115691389089)) (node (lf 16443580645) (lf 1062965522885083192) (lf 16443580645) (lf 16443580645)) (node (lf 3473695) (lf 936842191719497770) (lf 3473695) (lf 3473695)))) (node (node (node (lf 110512261243017) (lf 3211625) (lf 1153022670682914852) (lf 110512261243017)) (node (lf 7583703087) (lf 927825094444171288) (lf 7583703087) (lf 7583703087)) (node (lf 61028197556295) (lf 8855446071655795523656) (lf 61028197556295) (lf 61028197556295)) (node (lf 62129856700463) (lf 6493992579054663139336) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 10671546515) (lf 878294296917508126) (lf 1062942977796046890) (lf 10671546515)) (node (lf 135802505322675) (lf 9150539910550412492830) (lf 135802505322675) (lf 135802505322675)) (node (lf 974919) (lf 140752454795278) (lf 974919) (lf 974919)) (node (lf 68727597867093) (lf 6272559595874242691086) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 106113677910169) (lf 864793393975787578) (lf 1153051258925187122) (lf 106113677910169)) (node (lf 1126002723126591642) (lf 1080963973643681838) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1826975) (lf 116009885728810) (lf 1826975) (lf 1826975)) (node (lf 210014909153390) (lf 1062937482922655764) (lf 210014909153390) (lf 210014909153390))) (node (node (lf 101716168335497) (lf 136352529088632) (lf 1153052362329145452) (lf 101716168335497)) (node (lf 1614019) (lf 954863184882860086) (lf 1614019) (lf 1614019)) (node (lf 16040927463) (lf 130856044576828) (lf 16040927463) (lf 16040927463)) (node (lf 3162419) (lf 97867272781874) (lf 3162419) (lf 3162419)))) (node (node (node (lf 113810124955783) (lf 3195253) (lf 1153049058962374692) (lf 113810124955783)) (node (lf 131954281685160) (lf 7822176178857304195102) (lf 131954281685160) (lf 131954281685160)) (node (lf 8781650092566125265038) (lf 1008922873085821012) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129856946225) (lf 9002758780282980319240) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10330573028832560971784) (lf 107212987924510) (lf 1153049059365027882) (lf 10330573028832560971784)) (node (lf 66524279136281) (lf 1116985074618056744) (lf 66524279136281) (lf 66524279136281)) (node (lf 1630359) (lf 14161281084) (lf 1630359) (lf 1630359)) (node (lf 8121147495) (lf 8560027918612425900046) (lf 8121147495) (lf 8121147495))) (node (node (lf 1351717) (lf 954868685058244672) (lf 882809985133166652) (lf 1351717)) (node (lf 4362592287) (lf 1116998268757737518) (lf 4362592287) (lf 4362592287)) (node (lf 843877) (lf 950357389721616432) (lf 843877) (lf 843877)) (node (lf 3187075) (lf 882786895388966932) (lf 3187075) (lf 3187075))) (node (node (lf 1400875) (lf 7600815246673852039192) (lf 1400875) (lf 1400875)) (node (lf 15503794375) (lf 8265042167208377647162) (lf 15503794375) (lf 15503794375)) (node (lf 108807751488355205487820840) (lf 1098994320709419076) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3244349) (lf 130852622024764) (lf 3244349) (lf 3244349)))))) (node (node (node (node (node (lf 155655) (lf 3473729) (lf 1071961175657136190) (lf 155655)) (node (lf 15704875170) (lf 819738698689396760) (lf 15704875170) (lf 15704875170)) (node (lf 8486430125394151096454) (lf 8265069188806141919290) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136905372803303) (lf 1062972121565462608) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 113260302033030) (lf 3408249) (lf 1153014974235623462) (lf 113260302033030)) (node (lf 11289920815357025861650) (lf 819741997224280094) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 5436465225) (lf 1080987064193646688) (lf 5436465225) (lf 5436465225)) (node (lf 62129722695729) (lf 7231889363602151653384) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 101715631349897) (lf 900812295390167080) (lf 1153055656434892842) (lf 101715631349897)) (node (lf 11511056563710617518104) (lf 7600878305864728363048) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 5973385289) (lf 122609506451536) (lf 5973385289) (lf 5973385289)) (node (lf 16712130803) (lf 747675607495917582) (lf 16712130803) (lf 16712130803))) (node (node (lf 30239724216359) (lf 1080969474624847936) (lf 1044942872669356092) (lf 30239724216359)) (node (lf 4228341807) (lf 1080973869248479278) (lf 4228341807) (lf 4228341807)) (node (lf 1892581) (lf 1004407182319927344) (lf 1892581) (lf 1892581)) (node (lf 3318163) (lf 1153025968144105492) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4764803079) (lf 3457359) (lf 140753864228980) (lf 4764803079)) (node (lf 26941189349391) (lf 8855256894083166552088) (lf 26941189349391) (lf 26941189349391)) (node (lf 114912455614601) (lf 8855337980866691924032) (lf 114912455614601) (lf 114912455614601)) (node (lf 9150666052579047833768) (lf 1099009165123027054) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 12013756563) (lf 3408255) (lf 8707745999584586399782) (lf 12013756563)) (node (lf 16443138197) (lf 9150404802561591132190) (lf 16443138197) (lf 16443138197)) (node (lf 16175079633) (lf 122604673794056) (lf 16175079633) (lf 16175079633)) (node (lf 141303419347153) (lf 828737102253850632) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10671579283) (lf 113262784528430) (lf 140749300006960) (lf 10671579283)) (node (lf 16711688377) (lf 8265006128515753967656) (lf 16711688377) (lf 16711688377)) (node (lf 16711885001) (lf 1004407181514620964) (lf 16711885001) (lf 16711885001)) (node (lf 141303956283625) (lf 8707655914397899292686) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 26940786663461) (lf 109959484866595) (lf 140753461166140) (lf 26940786663461)) (node (lf 1581121) (lf 131949717749806) (lf 1581121) (lf 1581121)) (node (lf 7315726437) (lf 116010422599730) (lf 7315726437) (lf 7315726437)) (node (lf 3293461) (lf 765703206855852070) (lf 3293461) (lf 3293461)))) (node (node (node (lf 22541666164743) (lf 3440993) (lf 6789194542823244169252) (lf 22541666164743)) (node (lf 61026049777679) (lf 9150449835259330035736) (lf 61026049777679) (lf 61026049777679)) (node (lf 15772278987) (lf 1080969472007602240) (lf 15772278987) (lf 15772278987)) (node (lf 1941613) (lf 765699906710355976) (lf 1941613) (lf 1941613))) (node (node (lf 1745045) (lf 954852741401444376) (lf 801734196187250730) (lf 1745045)) (node (lf 34638307680295) (lf 7822320294045380313118) (lf 34638307680295) (lf 34638307680295)) (node (lf 134704470204565) (lf 950356287928270862) (lf 134704470204565) (lf 134704470204565)) (node (lf 111830139851395719213236274) (lf 8781532959386884407304) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 105014166282383) (lf 927848737836482614) (lf 1153049059767681072) (lf 105014166282383)) (node (lf 105015911276715) (lf 9150593959243499175976) (lf 105015911276715) (lf 105015911276715)) (node (lf 2056403) (lf 1044951123167608870) (lf 2056403) (lf 2056403)) (node (lf 1007723) (lf 8781587005880947834894) (lf 1007723) (lf 1007723))) (node (node (lf 31339370061833) (lf 116561319788628) (lf 8781695128555888640080) (lf 31339370061833)) (node (lf 106115288670369) (lf 7600959378354602573878) (lf 106115288670369) (lf 106115288670369)) (node (lf 15906676901) (lf 122608297689148) (lf 15906676901) (lf 15906676901)) (node (lf 3260709) (lf 140748898172970) (lf 3260709) (lf 3260709)))) (node (node (node (lf 109962438312073) (lf 3162479) (lf 1071946878650122276) (lf 109962438312073)) (node (lf 7583834161) (lf 8855446045267516456984) (lf 7583834161) (lf 7583834161)) (node (lf 12322920481182758551566) (lf 1117002667073142856) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 132507192090831) (lf 8560027915313891016712) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 6715326495144419672198) (lf 864780749256523806) (lf 9002866885365735079978) (lf 6715326495144419672198)) (node (lf 9076653869361651925158) (lf 9150666011339979096094) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827033) (lf 1004407180440879124) (lf 1827033) (lf 1827033)) (node (lf 13724936101522781798484) (lf 792721504877281294) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 15101075617) (lf 954870335869190202) (lf 1071957873766400056) (lf 15101075617)) (node (lf 1423205656265465914) (lf 927843783054671918) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 193520556802128) (lf 950373881993625642) (lf 193520556802128) (lf 193520556802128)) (node (lf 141303956250849) (lf 765693304540315668) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 101716168319113) (lf 7379409281792660979736) (lf 101716168319113) (lf 101716168319113)) (node (lf 11953940559313576148996) (lf 1080963974449463350) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040911047) (lf 17181696060) (lf 16040911047) (lf 16040911047)) (node (lf 3359031) (lf 101165807665208) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1335431) (lf 3178821) (lf 1071964474192019524) (lf 1335431)) (node (lf 4094042155) (lf 927825091356901400) (lf 4094042155) (lf 4094042155)) (node (lf 57729796874309) (lf 8855392020763685584954) (lf 57729796874309) (lf 57729796874309)) (node (lf 128108608430249) (lf 140752455336016) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 5436219401) (lf 3506553) (lf 8707655927592038826022) (lf 5436219401)) (node (lf 12550824083) (lf 927828389891784734) (lf 12550824083) (lf 12550824083)) (node (lf 62128917192777) (lf 116009215262728) (lf 62128917192777) (lf 62128917192777)) (node (lf 13577312605488242360368) (lf 8781415865796572561416) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 7969714099905612644488) (lf 1008913530189774888) (lf 7231952435987167510576) (lf 7969714099905612644488)) (node (lf 12953526455) (lf 9150404808059149271080) (lf 12953526455) (lf 12953526455)) (node (lf 8120967257) (lf 130856044986478) (lf 8120967257) (lf 8120967257)) (node (lf 16577781943) (lf 6494019603950962294798) (lf 16577781943) (lf 16577781943))) (node (node (lf 88859811120682653817520134) (lf 1116999922857476160) (lf 1044949469739221052) (lf 88859811120682653817520134)) (node (lf 4228309023) (lf 1008919572671741998) (lf 4228309023) (lf 4228309023)) (node (lf 1876131) (lf 950373882396278832) (lf 1876131) (lf 1876131)) (node (lf 3178761) (lf 765702107344224292) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10134560903) (lf 3391829) (lf 747687702123823140) (lf 10134560903)) (node (lf 61026184060967) (lf 7379535382582227583000) (lf 61026184060967) (lf 61026184060967)) (node (lf 128106595131529) (lf 8265069192104676802624) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315742763) (lf 720654014831771656) (lf 7315742763) (lf 7315742763))) (node (node (lf 46730922074117) (lf 3539327) (lf 8781713119864653971494) (lf 46730922074117)) (node (lf 16443023509) (lf 7822257243650597011486) (lf 16443023509) (lf 16443023509)) (node (lf 942163) (lf 1044951121154342920) (lf 942163) (lf 942163)) (node (lf 141303419314353) (lf 1153022668803866632) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1269909) (lf 131952334995502) (lf 7674728336952530599984) (lf 1269909)) (node (lf 106115288604825) (lf 7600959370658021179432) (lf 106115288604825) (lf 106115288604825)) (node (lf 1007709) (lf 1062965521542905892) (lf 1007709) (lf 1007709)) (node (lf 141303956054201) (lf 8781451897892126474254) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 31339370061863) (lf 954876383787122766) (lf 1153051259730493502) (lf 31339370061863)) (node (lf 35738222010417) (lf 7822257256844736544822) (lf 35738222010417) (lf 35738222010417)) (node (lf 7852630117) (lf 140751649783858) (lf 7852630117) (lf 7852630117)) (node (lf 3408153) (lf 1071947981517602854) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4899151881) (lf 3539297) (lf 8560081973902582349860) (lf 4899151881)) (node (lf 4362477615) (lf 8265042148516679974936) (lf 4362477615) (lf 4362477615)) (node (lf 15906513093) (lf 8855365006862502707272) (lf 15906513093) (lf 15906513093)) (node (lf 13429788193594314408036) (lf 936836692550746120) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 2080563219) (lf 1080971123154092056) (lf 7674674290458467172394) (lf 2080563219)) (node (lf 101717107957927) (lf 900806795214782494) (lf 101717107957927) (lf 101717107957927)) (node (lf 9002984002601856041108) (lf 122605076447246) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16846315699) (lf 9002947931467330224136) (lf 16846315699) (lf 16846315699))) (node (node (lf 8191210140627843104918) (lf 1080963973643681827) (lf 9003083061446384140336) (lf 8191210140627843104918)) (node (lf 138001528610987) (lf 1116985074887098408) (lf 138001528610987) (lf 138001528610987)) (node (lf 2056347) (lf 1098994318696153126) (lf 2056347) (lf 2056347)) (node (lf 138004951548090) (lf 8781713106670514438158) (lf 138004951548090) (lf 138004951548090))) (node (node (lf 97318121824421) (lf 123156242071648) (lf 1153051260938453072) (lf 97318121824421)) (node (lf 869299194036617376) (lf 9150485880549023481910) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 9003074085041038983332) (lf 116012436029500) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3211559) (lf 882802294725836848) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2080497671) (lf 3457393) (lf 7674728330355460833316) (lf 2080497671)) (node (lf 7583834161) (lf 1080947481775046680) (lf 7583834161) (lf 7583834161)) (node (lf 114912858267791) (lf 8855446074954330406990) (lf 114912858267791) (lf 114912858267791)) (node (lf 1080995317913796814) (lf 6494001586253917896712) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 31337759285257) (lf 927848736225869854) (lf 8707746001783609655338) (lf 31337759285257)) (node (lf 9076653868811560468630) (lf 837761893560336424) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728711) (lf 122606553661476) (lf 1728711) (lf 1728711)) (node (lf 16712114405) (lf 1044923084010487822) (lf 16712114405) (lf 16712114405))) (node (node (lf 319523) (lf 1116999922454822970) (lf 1153029269094957112) (lf 319523)) (node (lf 35738356244511) (lf 1116994970222805038) (lf 35738356244511) (lf 35738356244511)) (node (lf 141302345441441) (lf 1062965521945559082) (lf 141302345441441) (lf 141302345441441)) (node (lf 141303889133792) (lf 792714902304587796) (lf 141303889133792) (lf 141303889133792))) (node (node (lf 128105521225897) (lf 9150296712871999160344) (lf 128105521225897) (lf 128105521225897)) (node (lf 15369576645) (lf 7822284280641524072506) (lf 15369576645) (lf 15369576645)) (node (lf 9076870068535266164902) (lf 1062972120357503038) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178809) (lf 1062950677867495480) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1409359877) (lf 3342661) (lf 1071971071261786192) (lf 1409359877)) (node (lf 7315365931) (lf 1116976278525034520) (lf 7315365931) (lf 7315365931)) (node (lf 57729796874249) (lf 9150593969139103825978) (lf 57729796874249) (lf 57729796874249)) (node (lf 136905372803273) (lf 1099005866588143720) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 149538950479886) (lf 3375485) (lf 8707691956389057855526) (lf 149538950479886)) (node (lf 133603213631667) (lf 1116979577059917854) (lf 133603213631667) (lf 133603213631667)) (node (lf 14027448521) (lf 1004396184519131144) (lf 14027448521) (lf 14027448521)) (node (lf 132507192107185) (lf 7010555456314998652936) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 7969822190145161560200) (lf 107213659013160) (lf 1153022671488221232) (lf 7969822190145161560200)) (node (lf 106115288719529) (lf 7600896320263237877800) (lf 106115288719529) (lf 106115288719529)) (node (lf 8120901657) (lf 1004393987374891044) (lf 8120901657) (lf 8120901657)) (node (lf 66528440295481) (lf 7674611224670521081870) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 127004935774343) (lf 927851485340483656) (lf 140751447654460) (lf 127004935774343)) (node (lf 106115691372703) (lf 1008922871206674478) (lf 106115691372703) (lf 106115691372703)) (node (lf 1892515) (lf 1062965522348212272) (lf 1892515) (lf 1892515)) (node (lf 3375377) (lf 855774099891798052) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11208351879) (lf 3490135) (lf 6789167521225479897124) (lf 11208351879)) (node (lf 34637770743847) (lf 8855274908481676066840) (lf 34637770743847) (lf 34637770743847)) (node (lf 7969930299079227113608) (lf 8265096213702441074752) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16846266603) (lf 7674485120582419595272) (lf 16846266603) (lf 16846266603))) (node (node (lf 1243039678052057092) (lf 878301993096364056) (lf 7010555475006696325162) (lf 1243039678052057092)) (node (lf 1098979476094877844) (lf 837756400431480862) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 1728659) (lf 140751649439752) (lf 1728659) (lf 1728659)) (node (lf 9445818464107210014896) (lf 1062924286098374664) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 34636696870935) (lf 13087244334) (lf 8560226095687728234544) (lf 34636696870935)) (node (lf 9150449853405433495704) (lf 900812292772921384) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 679963) (lf 140752454975524) (lf 679963) (lf 679963)) (node (lf 9187586568371679461560) (lf 882783596854083598) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 57728185999399) (lf 113260637421646) (lf 8707800059272789360708) (lf 57728185999399)) (node (lf 1441187619047669808) (lf 837769594571014198) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7852564517) (lf 950367285863284792) (lf 7852564517) (lf 7852564517)) (node (lf 3359007) (lf 93469226270762) (lf 3359007) (lf 3359007)))) (node (node (node (lf 92919001325703) (lf 3309923) (lf 828752495416639524) (lf 92919001325703)) (node (lf 3288719401) (lf 7822347312344609701912) (lf 3288719401) (lf 3288719401)) (node (lf 129756332376260) (lf 8855392028460266979400) (lf 129756332376260) (lf 129756332376260)) (node (lf 1957999) (lf 140748226887688) (lf 1957999) (lf 1957999))) (node (node (lf 10671562903) (lf 89620399226904) (lf 882798990016872490) (lf 10671562903)) (node (lf 101717107859607) (lf 927828392979054622) (lf 101717107859607) (lf 101717107859607)) (node (lf 729111) (lf 1062965520066510862) (lf 729111) (lf 729111)) (node (lf 66528306159701) (lf 1153051256106614792) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10805829785) (lf 1116999922186387510) (lf 1062947375842558002) (lf 10805829785)) (node (lf 1126004372998078634) (lf 927841584031383598) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 8389369941) (lf 950357389318963242) (lf 8389369941) (lf 8389369941)) (node (lf 14020088513050675216444) (lf 765699907515662356) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 101716705222823) (lf 131952335093872) (lf 9003083092232709718120) (lf 101716705222823)) (node (lf 1153027619828400288) (lf 927841587118587958) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 7449927751) (lf 129749620514876) (lf 7449927751) (lf 7449927751)) (node (lf 3195179) (lf 1071953479075741744) (lf 3195179) (lf 3195179)))) (node (node (node (lf 25840603750411) (lf 3391859) (lf 1153035864822644772) (lf 25840603750411)) (node (lf 16107577512) (lf 6862945487022662680606) (lf 16107577512) (lf 16107577512)) (node (lf 8781650092566125297862) (lf 1117005965608026190) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1974385) (lf 7674593206973476683784) (lf 1974385) (lf 1974385))) (node (node (lf 10330573028832560988180) (lf 1080971123556745246) (lf 1153035865225297962) (lf 10330573028832560988180)) (node (lf 66524816023607) (lf 954855485616799784) (lf 66524816023607) (lf 66524816023607)) (node (lf 2023647) (lf 122607358967856) (lf 2023647) (lf 2023647)) (node (lf 2023543) (lf 6272631653468280750094) (lf 2023543) (lf 2023543))) (node (node (lf 1368227) (lf 900827140743299136) (lf 1153051259327840312) (lf 1368227)) (node (lf 4362592311) (lf 954868679756480558) (lf 4362592311) (lf 4362592311)) (node (lf 1153045214564909216) (lf 1098994318964588586) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 1157561459784024256) (lf 828743699323617300) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 8560118005452542083208) (lf 6862945483724127797272) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 5302198343) (lf 864793391358541882) (lf 5302198343) (lf 5302198343)) (node (lf 62129453998121) (lf 950373883738456132) (lf 62129453998121) (lf 62129453998121)) (node (lf 3359035) (lf 114359947362364) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 4630683653) (lf 3424585) (lf 1071986464424575084) (lf 4630683653)) (node (lf 7315365925) (lf 7379517368183718068248) (lf 7315365925) (lf 7315365925)) (node (lf 99135754527527676485877768) (lf 1116994970491748410) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 9150666052579048063176) (lf 1099008065611399276) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 3422724115) (lf 3506557) (lf 1062940778772791334) (lf 3422724115)) (node (lf 12416606357) (lf 7379517371482252951582) (lf 12416606357) (lf 12416606357)) (node (lf 132505178595529) (lf 950360685572194312) (lf 132505178595529) (lf 132505178595529)) (node (lf 141303419363505) (lf 8707655911099364409352) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 3959676955) (lf 105564055535662) (lf 1044931877553012784) (lf 3959676955)) (node (lf 136901614297257) (lf 837761897989619752) (lf 136901614297257) (lf 136901614297257)) (node (lf 14564368537) (lf 1004399484933111844) (lf 14564368537) (lf 14564368537)) (node (lf 13872496543863466033208) (lf 9002776797980024717326) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1035920284480454790) (lf 1008916280780783688) (lf 1071986461069115452) (lf 1035920284480454790)) (node (lf 864796144299327646) (lf 1080987063388209198) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1990851) (lf 1098994319367241776) (lf 1990851) (lf 1990851)) (node (lf 3522833) (lf 1062939682751217700) (lf 3522833) (lf 3522833)))) (node (node (node (lf 7305658333200028598407) (lf 3440987) (lf 8560054952304818077732) (lf 7305658333200028598407)) (node (lf 61027123585067) (lf 7600923333064909127704) (lf 61027123585067) (lf 61027123585067)) (node (lf 8560262142083443753096) (lf 8855446067257749012544) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040943819) (lf 666607515668217864) (lf 16040943819) (lf 16040943819))) (node (node (lf 1220755) (lf 878304192119652376) (lf 8707655929791062081578) (lf 1220755)) (node (lf 34638441930803) (lf 8855301933377975222302) (lf 34638441930803) (lf 34638441930803)) (node (lf 102762089264516544363790356) (lf 1004392886386851854) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9445818463007429755056) (lf 7674701293364533772296) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1288063580368977934) (lf 864791194952532022) (lf 1153035865627951152) (lf 1288063580368977934)) (node (lf 33539064487979) (lf 8265096200508301541416) (lf 33539064487979) (lf 33539064487979)) (node (lf 12765696388744587329562) (lf 116009617293350) (lf 12765696388744587329562) (lf 12765696388744587329562)) (node (lf 1024123) (lf 1071934784022216718) (lf 1024123) (lf 1024123))) (node (node (lf 57727649128485) (lf 1080980471888609364) (lf 9003074065242245660740) (lf 57727649128485)) (node (lf 141300197744825) (lf 8265006136212335362102) (lf 141300197744825) (lf 141300197744825)) (node (lf 15638241477) (lf 1071972722139840568) (lf 15638241477) (lf 15638241477)) (node (lf 3490079) (lf 1044928582776586282) (lf 3490079) (lf 3490079)))) (node (node (node (lf 92369178402950) (lf 3260777) (lf 855774093315112996) (lf 92369178402950)) (node (lf 4362477609) (lf 8265096191712208519192) (lf 4362477609) (lf 4362477609)) (node (lf 61028197556239) (lf 9150593976835685220424) (lf 61028197556239) (lf 61028197556239)) (node (lf 7449960495) (lf 6789140484234552836104) (lf 7449960495) (lf 7449960495))) (node (node (lf 12282159251) (lf 107212987285534) (lf 1071950177185005610) (lf 12282159251)) (node (lf 135801968418983) (lf 954849990743326750) (lf 135801968418983) (lf 135801968418983)) (node (lf 581655) (lf 950352989795991572) (lf 581655) (lf 581655)) (node (lf 66528306045013) (lf 6493920524759159963662) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 123705863954585) (lf 878307492936286266) (lf 882806686598266936) (lf 123705863954585)) (node (lf 4362575931) (lf 1116992771199516718) (lf 4362575931) (lf 4362575931)) (node (lf 1843297) (lf 122606955495466) (lf 1843297) (lf 1843297)) (node (lf 210014909153342) (lf 140748226986004) (lf 210014909153342) (lf 210014909153342))) (node (node (lf 128104447402121) (lf 6198817661073102192664) (lf 1153055660864077932) (lf 128104447402121)) (node (lf 1630403) (lf 8855446061760190873654) (lf 1630403) (lf 1630403)) (node (lf 16577798375) (lf 130856849883196) (lf 16577798375) (lf 16577798375)) (node (lf 3195187) (lf 855781796473192498) (lf 3195187) (lf 3195187)))) (node (node (node (lf 10604372102) (lf 3228021) (lf 8781713118765142343716) (lf 10604372102)) (node (lf 1466419) (lf 8264898036627138740254) (lf 1466419) (lf 1466419)) (node (lf 8781650092016033906830) (lf 9150666041026793046100) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129856913489) (lf 1153012773199069192) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 88520954929289) (lf 107213658374184) (lf 8781713122063677227050) (lf 88520954929289)) (node (lf 35737953443865) (lf 92367298609192) (lf 35737953443865) (lf 35737953443865)) (node (lf 2023575) (lf 14966587452) (lf 2023575) (lf 2023575)) (node (lf 8121147447) (lf 8707601871202370748430) (lf 8121147447) (lf 8121147447))) (node (node (lf 10773348921001831055364) (lf 954870336271843392) (lf 1062953972912341052) (lf 10773348921001831055364)) (node (lf 34638576148527) (lf 105561438289966) (lf 34638576148527) (lf 34638576148527)) (node (lf 942181) (lf 950360688256548912) (lf 942181) (lf 942181)) (node (lf 3219847) (lf 936830091722719252) (lf 3219847) (lf 3219847))) (node (node (lf 3959808043) (lf 7822176175558769311768) (lf 3959808043) (lf 3959808043)) (node (lf 13490512007) (lf 8855337977568157040698) (lf 13490512007) (lf 13490512007)) (node (lf 108807456308923179341512744) (lf 140751649931332) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3350935) (lf 134151156957244) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 286739) (lf 3506497) (lf 140750240350270) (lf 286739)) (node (lf 128655344099490) (lf 837753097467314200) (lf 128655344099490) (lf 128655344099490)) (node (lf 1646665) (lf 8855364999165921312826) (lf 1646665) (lf 1646665)) (node (lf 132506789404841) (lf 1071972723750453328) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 3288457225) (lf 3424633) (lf 6789194543922755797030) (lf 3288457225)) (node (lf 12550856883) (lf 837756396002197534) (lf 12550856883) (lf 12550856883)) (node (lf 62128917192783) (lf 1117015861212676192) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129722499121) (lf 7674611221371986198536) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 119307817394313) (lf 900827139132686376) (lf 801737494722134064) (lf 119307817394313)) (node (lf 11511308769138242404392) (lf 7822239234749645635624) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 8120901717) (lf 127557510103144) (lf 8120901717) (lf 8120901717)) (node (lf 16712130791) (lf 7010510423617259749390) (lf 16712130791) (lf 16712130791))) (node (node (lf 56628540203047) (lf 1080969471201927232) (lf 1062957271447273532) (lf 56628540203047)) (node (lf 4228341791) (lf 1117002666804314158) (lf 4228341791) (lf 4228341791)) (node (lf 1925349) (lf 950367285326413872) (lf 1925349) (lf 1925349)) (node (lf 3350935) (lf 1153029266679037972) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617368583) (lf 3490127) (lf 6272640672762163413028) (lf 2617368583)) (node (lf 61026184060971) (lf 9150404799263056248856) (lf 61026184060971) (lf 61026184060971)) (node (lf 128106595147913) (lf 9150485886046581620800) (lf 128106595147913) (lf 128106595147913)) (node (lf 9150666052578913616040) (lf 140753462091886) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 7748434236364146507923) (lf 3441023) (lf 1153029267886997542) (lf 7748434236364146507923)) (node (lf 12416491669) (lf 819742001921966110) (lf 12416491669) (lf 12416491669)) (node (lf 132506252353737) (lf 1004407179635572744) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303419347121) (lf 7674674271766769500168) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 12550660251) (lf 116559171977262) (lf 8707718983484380266544) (lf 12550660251)) (node (lf 12416524441) (lf 8855301938875533361192) (lf 12416524441) (lf 12416524441)) (node (lf 14564270233) (lf 950373881590972452) (lf 14564270233) (lf 14564270233)) (node (lf 141303956283609) (lf 8781442890692871716878) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 31338833174565) (lf 109962102538312) (lf 140753863868476) (lf 31338833174565)) (node (lf 35738356260921) (lf 136347764326446) (lf 35738356260921) (lf 35738356260921)) (node (lf 7852597349) (lf 950367285460631602) (lf 7852597349) (lf 7852597349)) (node (lf 3326229) (lf 792724804620124198) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1677795333) (lf 3473761) (lf 792723698397610020) (lf 1677795333)) (node (lf 61027123585039) (lf 864774699660869656) (lf 61027123585039) (lf 61027123585039)) (node (lf 1712331) (lf 1116998269026631744) (lf 1712331) (lf 1712331)) (node (lf 8389501035) (lf 792721504474628104) (lf 8389501035) (lf 8389501035))) (node (node (lf 1237015) (lf 954870333587488792) (lf 8707664936990316838954) (lf 1237015)) (node (lf 93696104730989123407855638) (lf 8265042151815214858270) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098997070630109380) (lf 1004399483456716814) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16846332147) (lf 8560226073697495678984) (lf 16846332147) (lf 16846332147))) (node (node (lf 105014032031887) (lf 954863187500105782) (lf 8781713125362212110384) (lf 105014032031887)) (node (lf 105015911276699) (lf 1008898683830009896) (lf 105015911276699) (lf 105015911276699)) (node (lf 1728667) (lf 1044957720237375526) (lf 1728667) (lf 1728667)) (node (lf 1007675) (lf 9002947934765865107470) (lf 1007675) (lf 1007675))) (node (node (lf 57728186064937) (lf 1080987066810892384) (lf 1153049061915164752) (lf 57728186064937)) (node (lf 141300197695665) (lf 7822320307239519846454) (lf 141300197695665) (lf 141300197695665)) (node (lf 16443547845) (lf 116011630624828) (lf 16443547845) (lf 16443547845)) (node (lf 3309861) (lf 801737501433020464) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2885804043) (lf 3285391) (lf 1098968476816998436) (lf 2885804043)) (node (lf 925745) (lf 9150593950447406153752) (lf 925745) (lf 925745)) (node (lf 12322920481182758518798) (lf 8855392031758801862734) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 132507192058063) (lf 8707601867903835865096) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1253401) (lf 878307491057238046) (lf 1153025969620500522) (lf 1253401)) (node (lf 9076653869361651925142) (lf 1080950780309930014) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777863) (lf 1062965520469164052) (lf 1777863) (lf 1777863)) (node (lf 13724936103172250566740) (lf 828750301896310798) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 123708011454617) (lf 1008908582051905594) (lf 1098979471933276216) (lf 123708011454617)) (node (lf 1564735) (lf 954865381221548078) (lf 1564735) (lf 1564735)) (node (lf 193520556769360) (lf 1004417077522071594) (lf 193520556769360) (lf 193520556769360)) (node (lf 141303956250817) (lf 7674611227969055965204) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 128105521160357) (lf 7600770210677578252312) (lf 128105521160357) (lf 128105521160357)) (node (lf 97926681115941660810297348) (lf 1116992771468492854) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040911015) (lf 1004410481794383934) (lf 16040911015) (lf 16040911015)) (node (lf 3424567) (lf 855785095008075832) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1597575) (lf 3195205) (lf 140750643003460) (lf 1597575)) (node (lf 7315267627) (lf 954846689523777560) (lf 7315267627) (lf 7315267627)) (node (lf 44535120437257) (lf 9150539925943575281722) (lf 44535120437257) (lf 44535120437257)) (node (lf 136905372803301) (lf 1062977069569114216) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 149536802717704) (lf 3539321) (lf 8781442903887011250214) (lf 149536802717704)) (node (lf 16308986035) (lf 954849988058660894) (lf 16308986035) (lf 16308986035)) (node (lf 6510223433) (lf 1004392885984198664) (lf 6510223433) (lf 6510223433)) (node (lf 13577312604388730732592) (lf 1153014972222357512) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 7969822190145161576596) (lf 1116985077504344104) (lf 7674674293757002055728) (lf 7969822190145161576596)) (node (lf 12416639145) (lf 819747499480105000) (lf 12416639145) (lf 12416639145)) (node (lf 6510288921) (lf 130856850292846) (lf 6510288921) (lf 6510288921)) (node (lf 1117028513516142774) (lf 765690006005432334) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 88859811120685952352403462) (lf 105564056027200) (lf 1062963868517138492) (lf 88859811120685952352403462)) (node (lf 4228243487) (lf 1080977167783411758) (lf 4228243487) (lf 4228243487)) (node (lf 1925351) (lf 1004417077924724784) (lf 1925351) (lf 1925351)) (node (lf 3211529) (lf 792723705108496420) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208302727) (lf 3490133) (lf 8560036937906308562980) (lf 11208302727)) (node (lf 34637904994319) (lf 7600896311467144855576) (lf 34637904994319) (lf 34637904994319)) (node (lf 119311039013001) (lf 8855365002464456196160) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449960523) (lf 6272532570977943535624) (lf 7449960523) (lf 7449960523))) (node (node (lf 1243006692703223812) (lf 878288798956634136) (lf 1153051258119880742) (lf 1243006692703223812)) (node (lf 101167016476820) (lf 8264979101420431556638) (lf 101167016476820) (lf 101167016476820)) (node (lf 1745107) (lf 1044957718224109576) (lf 1745107) (lf 1745107)) (node (lf 132506789224625) (lf 882780298319200264) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1319061) (lf 131954482479150) (lf 8560172052492199690288) (lf 1319061)) (node (lf 136902151184553) (lf 7822320299542938452008) (lf 136902151184553) (lf 136902151184553)) (node (lf 761883) (lf 1062972118612672548) (lf 761883) (lf 761883)) (node (lf 136904835801273) (lf 828740400788733966) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 26940786663433) (lf 1008919579315667022) (lf 9003083069142965534782) (lf 26940786663433)) (node (lf 11806208975238779568176) (lf 8264979114614571089974) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7315693637) (lf 116010825252920) (lf 7315693637) (lf 7315693637)) (node (lf 3424537) (lf 792727003643379754) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4899282953) (lf 3162467) (lf 8707655926492527198244) (lf 4899282953)) (node (lf 401455) (lf 8855337958876459368472) (lf 401455) (lf 401455)) (node (lf 1712325) (lf 9150512912042392404040) (lf 1712325) (lf 1712325)) (node (lf 16175177963) (lf 1044923083607834632) (lf 16175177963) (lf 16175177963))) (node (node (lf 3691241495) (lf 1116982327987077144) (lf 8707691958588081111082) (lf 3691241495)) (node (lf 105015777091751) (lf 8265069173412979130398) (lf 105015777091751) (lf 105015777091751)) (node (lf 1098995421161226388) (lf 1004407180038225934) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9224480056519836713138) (lf 1153035862943596552) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 8191210140627843104910) (lf 1080963977066709046) (lf 1153052358302613552) (lf 8191210140627843104910)) (node (lf 102816351084699) (lf 837769590141796398) (lf 102816351084699) (lf 102816351084699)) (node (lf 1126021966727823514) (lf 140752454991910) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 68727329366077) (lf 9003083042754686468110) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 101716168335525) (lf 123158389555296) (lf 8781713156148537688168) (lf 101716168335525)) (node (lf 1153027620231119024) (lf 900819989354315830) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7449944167) (lf 122609505796156) (lf 7449944167) (lf 7449944167)) (node (lf 3260711) (lf 936845490254381104) (lf 3260711) (lf 3260711)))) (node (node (node (lf 3154370575) (lf 3482023) (lf 8560172045895129923620) (lf 3154370575)) (node (lf 132504104607913) (lf 1116976278794076184) (lf 132504104607913) (lf 132504104607913)) (node (lf 131405666967695) (lf 1008919574550937678) (lf 131405666967695) (lf 131405666967695)) (node (lf 131957436268750) (lf 6789149491433807593480) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 48932092846101) (lf 954870333990141982) (lf 1153029268155433002) (lf 48932092846101)) (node (lf 1515577) (lf 864783491727212584) (lf 1515577) (lf 1515577)) (node (lf 2023635) (lf 116009886548010) (lf 2023635) (lf 2023635)) (node (lf 16712114389) (lf 1062937482520002574) (lf 16712114389) (lf 16712114389))) (node (node (lf 352291) (lf 102265521143866) (lf 1153035866164822072) (lf 352291)) (node (lf 4362592315) (lf 102262903357486) (lf 4362592315) (lf 4362592315)) (node (lf 141302345375905) (lf 1062972119015325738) (lf 141302345375905) (lf 141302345375905)) (node (lf 141303889133760) (lf 7674638249566820237332) (lf 141303889133760) (lf 141303889133760))) (node (node (lf 128104984289417) (lf 711652312329994264) (lf 128104984289417) (lf 128104984289417)) (node (lf 15369674949) (lf 8265006138411358617658) (lf 15369674949) (lf 15369674949)) (node (lf 1908841) (lf 1071979319612260414) (lf 1908841) (lf 1908841)) (node (lf 3211577) (lf 140749837697080) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 2483101701) (lf 3162439) (lf 140751448309840) (lf 2483101701)) (node (lf 4094042149) (lf 83571205586968) (lf 4094042149) (lf 4094042149)) (node (lf 99135754527527676485877828) (lf 1008908579434659898) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 136905372803241) (lf 140753059438696) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1225023082331226120) (lf 3391869) (lf 882796790993616934) (lf 1225023082331226120)) (node (lf 133602945163411) (lf 86869740470302) (lf 133602945163411) (lf 133602945163411)) (node (lf 15101206735) (lf 950356287525617672) (lf 15101206735) (lf 15101206735)) (node (lf 141303419363561) (lf 7231916385199915925512) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1269787) (lf 107214597963822) (lf 855780690384879664) (lf 1269787)) (node (lf 106115288719513) (lf 7822257249148155150376) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101272277) (lf 950352990869733412) (lf 15101272277) (lf 15101272277)) (node (lf 66528306077753) (lf 8560054940210190172174) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 127005875298439) (lf 954873077803057187) (lf 1062977062656868412) (lf 127005875298439)) (node (lf 105015911309471) (lf 1080980466318344238) (lf 105015911309471) (lf 105015911309471)) (node (lf 1990891) (lf 1062972119417978928) (lf 1990891) (lf 1990891)) (node (lf 3440913) (lf 882795697656070180) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13355835527) (lf 3539287) (lf 765702100633337892) (lf 13355835527)) (node (lf 25841409253391) (lf 9150422813661565763608) (lf 25841409253391) (lf 25841409253391)) (node (lf 8560226109437932765320) (lf 8855392024062220468288) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906726091) (lf 8781289765007005958152) (lf 15906726091) (lf 15906726091))) (node (node (lf 1243039678253408260) (lf 837753097467224088) (lf 7231916403891613597738) (lf 1243039678253408260)) (node (lf 134152365310100) (lf 7379562407478526738462) (lf 134152365310100) (lf 134152365310100)) (node (lf 1744981) (lf 140752454746120) (lf 1744981) (lf 1744981)) (node (lf 8892402629997261095088) (lf 1071931485487333384) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1288046537603203086) (lf 837769597188259894) (lf 8707800048277673082928) (lf 1288046537603203086)) (node (lf 1531963) (lf 8855364989270316662824) (lf 1531963) (lf 1531963)) (node (lf 1007691) (lf 950352991003951142) (lf 1007691) (lf 1007691)) (node (lf 9445854497302006923448) (lf 936826793187835918) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 57727112241161) (lf 113262784905294) (lf 8781587035567761784900) (lf 57727112241161)) (node (lf 1441187618913452080) (lf 7379562420672666271798) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 6778560549) (lf 1044951124375568440) (lf 6778560549) (lf 6778560549)) (node (lf 3408159) (lf 855777398426681386) (lf 3408159) (lf 3408159)))) (node (node (node (lf 110511187370119) (lf 3342691) (lf 8560118002699601379364) (lf 110511187370119)) (node (lf 4362477615) (lf 8855364980474223640600) (lf 4362477615) (lf 4362477615)) (node (lf 1695823) (lf 9150539933640156676168) (lf 1695823) (lf 1695823)) (node (lf 7584211023) (lf 6125057697579801018376) (lf 7584211023) (lf 7584211023))) (node (node (lf 10268893319) (lf 83571205759000) (lf 936842186350624810) (lf 10268893319)) (node (lf 135802102669479) (lf 8265096195010743402526) (lf 135802102669479) (lf 135802102669479)) (node (lf 680007) (lf 1062972117136277518) (lf 680007) (lf 680007)) (node (lf 68727329415253) (lf 1153052355618258952) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 12953329823) (lf 100066497888310) (lf 140749434224690) (lf 12953329823)) (node (lf 1126004372998078618) (lf 954863182198259758) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1843423) (lf 950360687853895722) (lf 1843423) (lf 1843423)) (node (lf 14020088513050138345532) (lf 87970862825492) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 97318121824393) (lf 131954482577520) (lf 1153052362060709992) (lf 97318121824393)) (node (lf 565315) (lf 8265096208204882935862) (lf 565315) (lf 565315)) (node (lf 7449927719) (lf 129756532932668) (lf 7449927719) (lf 7449927719)) (node (lf 3375405) (lf 1098975076840013872) (lf 3375405) (lf 3375405)))) (node (node (node (lf 25840603750407) (lf 3506547) (lf 8707908128071660404772) (lf 25840603750407)) (node (lf 16107700401) (lf 7084306415907579953182) (lf 16107700401) (lf 16107700401)) (node (lf 8191291231262545068174) (lf 8855446078252865290324) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129856946281) (lf 8560036922513145774088) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 84628054252196339615170568) (lf 1116999920575774750) (lf 8707908131370195288106) (lf 84628054252196339615170568)) (node (lf 31339772715033) (lf 1008898681950552104) (lf 31339772715033) (lf 31339772715033)) (node (lf 1826967) (lf 116010826072120) (lf 1826967) (lf 1826967)) (node (lf 8121147507) (lf 738668408241160206) (lf 8121147507) (lf 8121147507))) (node (node (lf 1400995) (lf 927847087293972544) (lf 1153052358839484472) (lf 1400995)) (node (lf 35738356146207) (lf 1008911876090232878) (lf 35738356146207) (lf 35738356146207)) (node (lf 1153045214564843680) (lf 140751649718314) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 1157561459784024256) (lf 1153022669609173012) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 8560118009301034123400) (lf 7084306412609045069848) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 98531217785703672605851654) (lf 7600959380553625829434) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500509225) (lf 1044951125180874820) (lf 66527500509225) (lf 66527500509225)) (node (lf 3391803) (lf 127554087092284) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 4630814725) (lf 3457353) (lf 1099008062188847212) (lf 4630814725)) (node (lf 1351139265865924644) (lf 7600878297068635340824) (lf 1351139265865924644) (lf 1351139265865924644)) (node (lf 99135754527527676485861384) (lf 7600959383852160712768) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 9150666052579048063144) (lf 1099008066416705644) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 3422740499) (lf 3539325) (lf 1098969576328626214) (lf 3422740499)) (node (lf 16443187379) (lf 7822239229252087496734) (lf 16443187379) (lf 16443187379)) (node (lf 132506252353743) (lf 1004403881100640264) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507191877809) (lf 1153018270757289992) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1302683) (lf 107215269134382) (lf 1062946276330930224) (lf 1302683)) (node (lf 136901614297241) (lf 7379562412976084877352) (lf 136901614297241) (lf 136901614297241)) (node (lf 15101272265) (lf 1004403882979688484) (lf 15101272265) (lf 15101272265)) (node (lf 13872496543862660726840) (lf 1153014972625010702) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 8486322021408760414342) (lf 1080973874818842696) (lf 1099008059235991612) (lf 8486322021408760414342)) (node (lf 105565935583390) (lf 1117015860944044078) (lf 105565935583390) (lf 105565935583390)) (node (lf 1990819) (lf 1099000916437008432) (lf 1990819) (lf 1990819)) (node (lf 3178773) (lf 1071946882005975076) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1122313) (lf 3318163) (lf 8707628904894762926116) (lf 1122313)) (node (lf 61026049810447) (lf 7822284261949826400280) (lf 61026049810447) (lf 61026049810447)) (node (lf 1663051) (lf 9150593972437638709312) (lf 1663051) (lf 1663051)) (node (lf 16040943787) (lf 7674512142180183867400) (lf 16040943787) (lf 16040943787))) (node (node (lf 1253525) (lf 878307490654584856) (lf 8781442906086034505770) (lf 1253525)) (node (lf 31339772796967) (lf 9150449838557864919070) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762974726248130400632852) (lf 1004393985898496014) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7852679219) (lf 8781505937789120135176) (lf 7852679219) (lf 7852679219))) (node (node (lf 10551816850382935736334) (lf 864791188510081078) (lf 8707908134668730171440) (lf 10551816850382935736334)) (node (lf 34638576115755) (lf 8855392010868080934952) (lf 34638576115755) (lf 34638576115755)) (node (lf 2056415) (lf 122606687060006) (lf 2056415) (lf 2056415)) (node (lf 8389615723) (lf 1098956382189092878) (lf 8389615723) (lf 8389615723))) (node (node (lf 31338833158153) (lf 1117009266760155220) (lf 1153051260133146692) (lf 31338833158153)) (node (lf 106115691323553) (lf 8855301946572114755638) (lf 106115691323553) (lf 106115691323553)) (node (lf 15638241445) (lf 140751649833016) (lf 15638241445) (lf 15638241445)) (node (lf 3522847) (lf 1062942981286101034) (lf 3522847) (lf 3522847)))) (node (node (node (lf 109961364447366) (lf 3309929) (lf 936838887815741476) (lf 109961364447366)) (node (lf 401449) (lf 8855392002071987912728) (lf 401449) (lf 401449)) (node (lf 61028197523471) (lf 1008916276016054344) (lf 61028197523471) (lf 61028197523471)) (node (lf 7449927727) (lf 738665109706276872) (lf 7449927727) (lf 7449927727))) (node (node (lf 10671546503) (lf 819744752982736926) (lf 1098971775351881770) (lf 10671546503)) (node (lf 105015642742935) (lf 8855446048566051340318) (lf 105015642742935) (lf 105015642742935)) (node (lf 974871) (lf 950356288330924052) (lf 974871) (lf 974871)) (node (lf 68727329300565) (lf 666610814203101198) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 123708011454623) (lf 900827140340645946) (lf 936849882932019256) (lf 123708011454623)) (node (lf 68723839311931) (lf 100063880069166) (lf 68723839311931) (lf 68723839311931)) (node (lf 1585320401323098192) (lf 950363986388828202) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 210014909087806) (lf 747678906030800916) (lf 210014909087806) (lf 210014909087806))) (node (node (lf 101716705222821) (lf 711652307095502872) (lf 1153055660998295662) (lf 101716705222821)) (node (lf 1663171) (lf 9150593966940080570422) (lf 1663171) (lf 1663171)) (node (lf 15638257863) (lf 134154579509308) (lf 15638257863) (lf 15638257863)) (node (lf 3277107) (lf 936846589766008882) (lf 3277107) (lf 3277107)))) (node (node (node (lf 113260302033030) (lf 3277173) (lf 1153051257985663012) (lf 113260302033030)) (node (lf 11289668611578869858322) (lf 8855193846986918133790) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1712209) (lf 1080980467123880020) (lf 1712209) (lf 1712209)) (node (lf 62129856913457) (lf 6494019600652427411464) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 101715094462601) (lf 878301994170105896) (lf 9003074050948594499626) (lf 101715094462601)) (node (lf 66524816023593) (lf 6863008542915004121128) (lf 66524816023593) (lf 66524816023593)) (node (lf 9076798002143725928598) (lf 122608298491966) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 974963) (lf 8781388847497343172622) (lf 974963) (lf 974963))) (node (node (lf 15369314469) (lf 1008911880586788928) (lf 1098982770468175932) (lf 15369314469)) (node (lf 34638576148511) (lf 927851479636181038) (lf 34638576148511) (lf 34638576148511)) (node (lf 942183) (lf 1004403883784994864) (lf 942183) (lf 942183)) (node (lf 3252619) (lf 1044916484390223892) (lf 3252619) (lf 3252619))) (node (node (lf 90068884532267569981440010) (lf 8264898033328603856920) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 15503843527) (lf 9150485882748046737466) (lf 15503843527) (lf 15503843527)) (node (lf 108807751456828358694338600) (lf 140752455237700) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3375425) (lf 17181179964) (lf 3375425) (lf 3375425)))))))
set_option maxRecDepth 524288 in
private def p39443 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x220271fc03709fd38d601d84fe90ff204443ec86710fd215e01a819c8f9722443e547fb8d263b3a3c3c5830f0e215a3eac6350c6e153a3bfc6330cd5065e2d08013032e1684009870d087b038c175436591261f52101c43d039a05cc0c092471c7e1724766843d039a48f42df843724ae48fc7538ec70e2e168c2c28cab1d0e080c760801d07ae05cc0cd819d004200d471a806706ca21f475e82d91d46027435f80090dc61dfc3bc43658576491c71f85c91d9a10f40e6923d0b7e10dc92b923f1d4e3b1c38b85a304060d9475e82d90ff532ae0e68ca982e606042c38204840707340b9816f02e23a1c75181810b0a161c0cd8287040521f619d8eb086cb491c21e81cd247a3b046548ecd247e3a9c0b981810b7e17147638ec90e2e0d9475847fb9d461afc3bd86e30fb61dfe448887886cb38fc25c85b31d4e0e9c3a786e710fa1dfc3fd8364995310f40e687df82e617240c0477d8c72081221ec43d1d611dee04e827e887b10f43be8e870ef632a476647818f021f7a654c1730402488c15187dd82460d5a3bed23f1d4e10f475e8e7505821dec76685c902da491c71f8173046a0cec0c081a303c60a8c7638ea30ba602740c4924b04fd10f67628ec91d6210f410a8e86887b1dec76685c91cea491c91f8ea702e606040d181e305463b1c75182bf1c7e3a8c04e85d302da32a4655820504021664321863f066e0d2c765827f0fba1df43e68189087a09140108e350026029c27d814908ea02123bdce7502e61dec9268ec703c64942139c3c104e5493691f8ea705823af4758924d0e9e3b24762cecf07823b12926d23f1d4e1c5c2d392471c7e06d42e9924d0bfe101c92b86e710fe1e0440885fb0da2491c71f92591d820f5c00e83e8a4b348fc75382c11d7a491c65483db0b960fc4265851b0a2e19d476783c10ee9495e25b84b91d8249561ed85cb07e1493691f8ea70e2e169c1608ebd249a3a8c9238e3f02e6216c3be886310f61b9c37084b90b023b0475884531d92193410a86771d0e3b2c1a286709d8b1a9c13b477b9cea491c71f923f1d4e49540d181e31d8e169c38b85d30ef612dc25c8ec107b6172c1f884070bfe3ac442d885d0efa1e0443187f11d9e496433a86a70d3a3b24765874f0c5619323bdce7524aa078c76385d3247e3a9c38b85a703461b449238e3f19523b1476083db0b961dec2fd85ff0cea101c1f884cb0a36145c7678e4d07961dda3bdc16d10b2216c3bd877d0f961e8421e800124ad3b1692a81e31d8e174c91f8ea70e2e169c0d1816d248e38fc00e8ec50cea17ec42c885b0ef61df43e587a1087a495e00280b49d8b491c71f801d07c20f5c92a81e31d8e174c91f8ea70e2e169c0d1816d24ae1dec3e5818924b21fbc3be880f10f60f9c76286e6a4b33a9c18383a504ed3b167628ec90e9e3ac2762c5c50ca618cc31c8ec4a4af0f5c2d3880d07d1495691f8ea7247a3b042d992531d8e1c5c75381b50ba609d433a85fb10ba1e043f883070f4b0e9413847858f0a1e92929c17324a316fc0c0524f8c72194a926c16d248e38fc91f8ea7013a1afc15f82830fb61dec4068879249a48f476083d70b66007425c86e307ce1c4438b84071d8e3b3c3568624a49b48fc75382bf02da1afc9238e3f013a0a0c3ed877b10b21fb40d181e31d8e169c38b85d3060e17ec1d2867504ed492e3e6924991261f72922c171036a0afc9225247825e3932922c43d000a0a0a921c4eb0e69490627582eaa47f077c91e8ec102e60604153829b0552161c2d185c51c7e3a8c7668eb11d92027425c81710d7e1d3c37288790ef61f6c1428337067a080c743523d82e6172c0c0523b8c86081a91cc63f040948de28b8572a46b05bc0138237031548ce3ca91d991461ed28bbc4e10f7222244194ebf85fe0bd418089f294370be41818a1a9ce739cc8ec4e8da3ae1c5c8bb4e838046174c0c54b3f96962d2436d8b3e9ce7477433b91de9cd739cc7358e7f04523a0a739ce8d1ce6088c7364e8d846a088474a4e3786420f52104c639041138ce7198ebf1c6e08ec7464ebf848e08f47174e339d0638cc11f8ebea4631be438f922f876a221c44488028c4f189c53c8acb0be62b2240fc86f103d3b1691782391d961034762522f9d0e103474246278c4e2a042f88a7e8c4f17d42fb8ae48c4b189c2c28624a45b1ac413c522b8362069473252298aae14843b28574a44f155c24b844108ed489608f814aa4471904102522186b6487e3a587490b4148761fd83fd034110f62e9818c886f10f42738436a43301bc90c463d8c7a18ec2a7521b8a4e044290cc9df00e6279a90bc121002548562938112a427210c301c89910591806301857b0c01484644c8842904f05cc0ba81f48f131e24413520f864e030c088520d89be1d72905c55907f2110424a847688f7155c24d83f908f548262ab84a10ae1481e2208454a40b39b474881b51d3519c631f82088cdf19c42c7866ea40703e4900c7b511461eaa8ffc529022547f608e8747027647ee3ae83558f7a212c45541158402081409186410c86153a085c11509d6042a1a9c3550a9a0d4a8fcc5cf0c62198a8fbc0db024a054a8fac127029947ce02d8438a3e3145417d871ca3df19f433c9196a3db0c9c08851eb8a0615442b151e9823e05328f3c0cf0271479624991e38a1e159a8f0c50f0abd) (ReplayFast.packedGroup 6 0x32494f53c58a2a0c0c02885f701f249d438f53c3892e11529e0c31126e54efe0648138a77b12049cd53bba5020ed29dcc7ff07652076444881ca76f4c5c07853b58a2603e29b3c74726cd228645188a10eb94ece1778732a7631d1c1c087030eb94b8697093af89aa134c9ba53ad8e120c7c39b53ab896a13fa9d4c50d0e8e0e1c97053a785f24e9637e871ea747128c35953a1812a071404844bd895612f29cfc04f01314e76435868ca7370fd420e53998efa1e529cbc17305611e0e0c082b08013002441f8782a47305dc91c5395819203d29c9c04b01f14e461c691e69cd3072c734482f895602a425f482189f60432405c84b105d1e76405879c8efb228c41040fb82ee1df2078c0fb09aa03c29c3c38b270d4e3e07a938d8f5e200a263c4af098d49f6257927ca11f213440483b690db21bc4364f03a1023c0c11f908ea717094c1bc83b4a7131ffc1da5205a116072c9025387830a0b2a9c2c8a90fb321bc3ec529f8e821be49c048978e3a0b961728896a5070db406483b125064a7a9c1c25700de4c1698283b2a7030e1c9ba535ba6b61c723dec0bd00251ed61c7806f0f6a04f445187bd1082212c2b188ab0a5a1d729bfc55b01c2049c0a9537d8be210729bdc4fb09f20b9a9bcc4410a9d4dde15c82cd056d4cfe2a9873d267d1ed63da88a102724b6629d875c910b4b6415985c9055d20b62aa882c85cb226444242e385c613f4172482d8e7a1be425585070db620b2998d3310e354dd68fd8138a6e7030406c93718a3a043a9b7c4ab0db612fa95ac55b25694db61af83b0a6d7148c9b4c0d906224cb29b3c6f906de4aba9b2c13926c74a0c1da5361a5020eca9afc28706220aca416c4bf105a20bc44c884b110a229444e935d8e361d6c33b8750a6b7180c44252998df24a629acc50d251f154c94747f791321fda3f2c8a30fc94d5e442871ca5d3047c2ad80d50a4647a49128575077a4ba40985355a592220a9a9c3f51063228c41884e0a6a314ec95b534f895e030428e84caa69b155c253851f0ae14be639e92f9269520264058808a6971eac96080f4a693095c1da5347915220964378824a68b013407c5323871a4c8a9a1c32302154d0637e874707024cfe3ae933da596158a99dc5110be21c7a99cc38f25d54cde1c883cca5c7047c971455f8a1612342af53358966153a999c5e10c414cc626d841ca65f14a439984fd265b02fc087532b8e121cca994c73d256d4c9e2528570a64b0134079531d8ab64c72991c73d26274c4c8f353218a16123c2b0531f89ea13f498ec39323e94be645188a1258521263ff88071146212c3da884925f204e298dd2b10192213409c87bf90161efa98cc2c70fcf22243f35317908a1ebe44487aea62b1c1c38285a0a6270d5495b53119132225c3ab530f8ffe201c451884b0f6a212409c930d8a5e158a956c375255a4b0a940d28111414b9608e85611082228c064838325c94b9e97387b4a5a31ef496883b2a61708fc8905309895e132a263c3eb098d4c1e7ea8faf04723e9a982c807251204ea981c5b90ca54c0625784c6a5ff212c4245201a40203d297ec0c9253d4bee17983b4a5f313542b152f78dd21bb42d052f584b20ed2979c28706a54bc63a0835f0ea94bbe1438356a5db14a408752eb8cb21d7a974c11300564a92973c8a310814b963da8138a5c7156c1ca80e102994b862b1884125bf228c3da88a125254b76294928ca5b7058c09847ad8a1212ac3d652d983020aba3f5c80b0fd54b5e8f592d587624b4e42492d19096201a967c5250c2a1cda94ad29510594a762ab852125394b3639e91eb256e4b2e42092c991462282963c70901c24b16143831305cd4b0e38183750eb94b060548130a57f21048f552bd817e04c295dc3d30e520f3295cc0c102614ade381838d0eb94ad61cb80e123e94a760b2929ca56714bc3aa52b18a1e158a957c75d255b228445187ff07614aae1bd92a98aa649fc94c889709a62264953c8430ac54a9605c8012a5470fe421d52a19132225a94fc36d023a04e294ec7690ae94a6e2558503097e484c8f552998e7a49fc3ae9297912e4a5644c88a48f5b12fc07a882d11321eb2949d20d02714a4606a810ea51f1d542b19211a422225a946c0d9021d4a2e14382e6a513212c3de52878e3a4a16424884b11194a0e3da928191461ffa7f3c37305ea3f9a93fc73d0ea948de2ab9236a4fb0fac264527b8602145407c45eb8bd617a427f52798c7e19aa39cc1750bd61ce293bc59b0b1e00bc0ce5275911a1ec642587b0a4e716e430f420782ee081a931c2c10bae498a926c5e70cd53b061018e631d62084474381790406398c758821d1d811b2e29284fe85bb05e436582dd249a067a938c4fd022149be2f081d910ad49b603e926b806613fa139c69d04e549a63d188670f89499e38492658a4a186c39a526382d6069c1218188902720fc40952618f961f0292fc44b0a9d4976224854ea4b7174c2ff5259877209e292bc3fd002549461eb84b907cd493600582988e7300ec0cf47318e6213a439c52478c66194a91fc12900253b362ed86330d2219aa3bcc77900113b1e09483569d8b1714329420384063a640b98eb1041a086c7438ec18efa3b2275ec67f0bf53a9e320854e9d470f5c2d984b907d11f6e44887da8f6703e43c5c78b0f6539d637280b50f0a)) (q (ReplayFast.packedGroup 6 0x52f694291f0a9770b8c15894b999560d4aa5bc83910260f929aec73d0df24d72a36c07128da1192a5ac61b0e6d50bea1780f8a96701c404854b180e204da164c8450f5e21043f280cb01ea03e4054803f056607dc13e8183059151a608e9468a95f110c22a812b0fa9224e0258892a95b20543e454ab8c2e1cc2202c40509fd4ea606793a8a95322543a854a78e06529640c88a6a9474bfc2b154a1864e042aa4fc0d700c152760388eeaa93713e421d549987f211d2a4bc05501ae0432a4ad2ff0ac9524e02a80d728ed524627484fd0219523e27e810ea91b171c1f8548b80e204eaa44c5290c2e0ccc39b52a7a54e12eaa43c7171fd94e9e2fb93a6a90b485c098545787ea515a903c499240d4cc602785f72661520e23380870d19520627384fb022151fe38193f4a8fb18442d0547b8ee61cdaa3cc44108f951de2948333022151d606a8112a8e70dfc08e91e6a7c3035c9f054718cae51be233846509ba51b629c8136a8d700bc0f8535ba6b612eaa34c387277d519e0be880b0ea151960658703102e22ac3ad5437a86e22a2a31c0c900e203cca30c7af2851517e03d9224a83b1274a0e545d894e147c2b9542387ea01c4a14881d0839107e28986d1099e0f8420f94230831516e3848736a75304749d454598056017aa25c73d0df2512aa2bc07127b9515645380cb1031514e41287ba905f1b4441754518e7a1d6aa27c519018a49f2a26c4df0e39512e32b875aa89301a4048544789f21cdaa22c3f108a9510e385828b0d9d510629b875aa87f1eac9c8d1d925924d469a89390a87b145c2b8543b8b421116222866508e950e61ab83530e960812a1bc82508c950d639e94338df21d6a8fdc06f071e47ec09e5431a56e4d548f85275a82e49d49d2542f8f1622b2a16c5910de550ae3b79208a7d303749f454298f72208c9ee5427a82e49d48f85425871a501c95b542389ba1c5c07c54218e8e507e37c875ca74b0bec9d2541d87f211daa0dc65b283301cc7a2541781960bec07c54158df24cfaa09c3f508c550462fd940f906e216aa06c5f12661502e2e08652a813110c2a7488981c62222a03c8ab280b4a2409e54038a421d942b854018e7a1d42909c5510db647ac909817ca54f180c95353ff88ce4d1c3af53fd897a180c42185608f131e2443853fb818a1bca9bec3f526f94fe606d8012a7ef1be49fac73d0eb94fce0a5812707354fc62759224a7df149430d8e8308714fb640c88a70ec54fae2f78734a7d30a2405353e7888211d29abc5090db6155425d87ad0c06137c9ab53d98a4215ca9d4c74706fe4dd29c3c561242612ea9a0c0db014d4ba600488389d833b0410182b0887b064421e52e58db647c294fc0f90f5e21142b3529ba3b248ae4208566a41f0a840e982e8a3fb0a1c1714e8389f21cd250dc65907161d82451c73d26712266384873491270bdc9ec4891806213fa444c0dd002504560bb8114910f047494f487b823a4ea243bc703270d21d628792e490df154494d48698a1a4d02433c16125d121961c391fc90c70bfc50d4861835e48aa3bdc1710ef5212e0db8e8289831474907428382e20a0a140c17105010a160b8828484ff05c413f418b82da062a0c7c16d031d06260b6818883ff05bc0ff43e587ae0f921f3c3d707cd0fa61eb83e8897f12ac26044bb895612fa0bec4ab097505ae0b5817c902f212c40b479b90961e6a41bc893106d2156449887a901f224c40747a191261e823e1c8930f85214e44988628f3321bc3cc481991122062428c889110d20f644c883c906722644194835914620d23fac8a30fe91ff63fe8868907f1ff443048158ffa20523d4c83f0f511e4641f879081a3219c06847f190ce1fc23d1c8670f4520ee448883a87ef22441fb477991221de2427c89110c91b1643b86c4907b21d4362458390a6160a41dc84f0b0520e642a8582906f21442c1453d907a14f241ac8390a7920ce41d853c89c320dc27048199066138240bc83509c10fde40b83f68f5320641fb40d18f5203429f2c6f927031d1c08e9380a7c7174c0c6c16d0319131e28c84c6a75b047c0aa80d5029947c637e91f0a6d714a49d652dd82c64daa2f4c31f25b90b762f482dc9d4700747515267863a499a42bc17510ad48962ad9224a43b05d490e522382ee488a338c1770ce10fc61ed83f08d9f12cc36740a7896a029a0c0c1730301067e0ba819e834305d40d0420182ee08022bbc5570aed15d62ab85748ae7155c2b945718aae15c20cec1750339066e0ba819a833305d40cc44cf895e133a264c4af0991133625784cc88ef156423b45798aae15e2202c3dd080908160bb820488f3156423c44758ab211d223ec55908f9398e1018e62853305e414c41518ab605428f4c55b23d1052e2ad814aa3eb156c8fa414d8ab605320a7c55b029d4f2e28f93caa6ff0e5c9bf52e382ae4b8a104c177041149be0ba926ea47705dc91d52098a3e48228fbc55b23ed4f8600992a501a604320a9c55b02a5106e2f7841a8997146c25780c509954f7e1fd84fea7bb04dc9edc53908c5132e37784caa7b3032c9ebc50f01f24c5c8f047b38a1e47ac3d9884ca7ab4d5438e53d38fee1eda9e8c39701c20b9a9e7c2f701961eb29e6c4b91b394f2e2ab84a10ae54f26135868c9017202c44e53278aae4c9a9e3c0d902210b961728754a53f) (q (ReplayFast.packedGroup 6 0x58ae0178198ac530efc689552d805e351e2f0819c9a7754b46f24d159a7658a468a81bd1a8d58a60d881a51a5534ee68e8d93035634eab13c6590cae2bcab12caf90cc22cdab11c38f071629caaf4d5e9071e156c1c28a74847b08f466182471ae508f611e823b19b14ea638193a8ac431394930c2a105464c22894c7250de535fe93095ec87530ea46c183a71afd35062ad8345073d33e61d38cf8846358846a08231225135066a08d84ac4333646f7822f1b35587e2858c20ac3b154ca64561b8d7e1b82b0cc55b2c2f0dec1ba836f153158562ab855b017e05a2b09ccfd19ea0eb467c56118a1653eab07c5410a7e13d427b855b06ae0ba41d0560d833a003c2d0560b85460ba2b04c551299157962ad95e50ab60dbc1c38a76ac0f0e341c08aa8ac0b156c5b083871511580e01195e0a253091c1218cc7225234ea6a0c233045a333c8948d40ac031cd43b855ff83ae00bcafec5e703390af619f82bd050157ee1608188abf3156c1cf55f780460632afac32106460192af9c7cb03110eae18783a087530ea41d58db0abe319fcaf7c5cf0bf957b601382452bc157ae0418cceabbf156caef83a08d8700bc009409f8d86027c08c9374abd3156caf3caed070e29c2af2cb1106f629d2af1c5590d2a19baaf0c5d70315577eae7839eabbb156caa155db8ab2156c543807116c957661938168abaf0c3417555d58d3619baae9c0bf0221573e2a0853f2b9d574639b87330c0a4bdaa71c50329c5573e143835aab9b12242b34b158ab2156c53a80711629572e2ac855b0105572641f87d2ab8f00ac03f51af8cea19ba8a6c5e710ad44a62ac855b006a0212881c5230ae9439629487368447088c89490c1047a4532111c223235e089c8724223844608c488155c58562131415755c3807600d423b55c180e2122494d813aab7f19843af55bd8a46059c08755bb8cce0ffc23a43ef8882126432883ef08a956e621695b78b7a0fc2adac16328b956ce28584810ac155de2859576ab63142c2b354dd8e8e5372ad7c8a91156209497f846109a21582ad6c6110e6955b637c956cab5703042645057ab56415c81781b31cc956aead581a7037e39daad5cea90352424aabcc50d2af2159aad4c86d108d55e6abc8846ab23101c30e4e6d9cda06f40d881c91cad39b6ac881c3035639b2ac8d5911cb5569ead390d920c2082c88e55a7ab4e083410b903cab4f413410890baab4b0ae40518298ab47272c2f8899cab43040402e559f8b8a0602acec9c9133a120c4d753878a064e1aacdc26f06420f3aaccc0992b2f1e744265595892e15c2ac9c055002556460db9028ab1f145c2ba55418df25502ac6c1272871562e2868562ab131194ac3c52b0ac1561603d8012ab07143c247804d0ace4c5ca0b558187b217443d4957f90be17f2a07d40f0bf955f60ba817303e555ee2c985990cd9549e06786fd0a1a0e34a9394fba9f6158aabcc86d0d1555de2a98560816b1e8c05a45318f7620943dc807107ea20642988462aaeb145407a52758a2a49d2ab9c53708c155c630c843aaadf1cf4ab6c71d26aa1d6a93ec51924f955ae1158facaad3163c30e5567849e07f48595565a3d2036c06f8012aac71d043aa556182d617f441f87c8aabf1d1ca89555d8a921152aadc127029d556627584fb0871555e2498a34a95b1c0c99f52a78aa24a9a9a0d4ad07c904960929340aaab0e4c0a740db81b647a2aa9c11f02614a1e9438562aaa31e4442f51b3871a46ca9fcc0df27f1553e3308ef0aa9b1b6c812554b8be2406a2bcc51f094e15e2900c12302611eb62aa87aca3cf033c90091e6a8c70fd4a3155498dfa5492aa3c20b0432085c86d55458422084c88f5543aa8655141c78385153155165428387169d550e1c58381071a2a1a2efc50d0bbd55063818a26a7db0fd49f65463809a518aa9fc52d0ac554f696585608bbf141c28a8a5c8bbb177c2ee84feaa7729842878c78aa73084410b90c2aa6f15442499512aa6b1c0ca89d5130ac154ce06580f4aa632f6c1c68adcaa5f1be4a92552d9c461d3c715480b901649faa95c38d071e2d5a9eac73d27aa1d72a94c71d250a1582a93c52f0a5a4dd23f5c7eb1159549628395238db615549ad5521894a15daa8fc51f0ae954768f8935527614c663819319114d546e1fc849d087554662498564aa2f0dcc067930f0761545618c870929d1544e4508840aa231b6c38e550f8a4a1854219532b86324caaa86c25b0cb21a32a85c25b012d54161c89504aa1320ec40655078c723b12a82c70906324a2c143873505c60ac4a81c5bf03a60602a80d45308cd4e4e1819392a9ff1b4442891f0a9fb47aca7dd391108153e624c8478a9ef00bc02e54f587be153aa79c2af0e9253c62e486f2862b0c5413783cea9df4b9494291eaa9db013c04b54eb80e2119aa74c767259d539e1c794d4a9cb1bb439854e38aa21582a70c3550ec1537e3088730a84f1b6ca135275809a17c493a54dd870a4baaa6dc2b30512004aa6cc31902460e44143835705c60acc442874b03264bdaa6bc38929ab01bc09e54d3a3d60dfc08e884123b2479aa68c64304094a2e27584e907224a2aa67c383027553363f487e72512532e4539350a99304741c3874725c1531e37c871ca98b161c10254c380b2004aa60c17f03e1184e30686130b4152fe2e086330b41) (ReplayFast.packedGroup 6 0x572c0ba84f509ee0b9c14595e9048e322c11d8d591a3206fc6b781c1192a35ac93b96508477150429f836706b257a411d8cbf162a00bc0ce85e1191e0cecaed4c8f9b62374c0e08d22962b323c58a8211194a06fc6d84b158ab2348c6988215067634bc5b286a30cae2daa123c2430a8214fc120836706b24bbcaee830d2bae572c27a84f705ce091c15082a3047a06042e28cd31a760f2c09842438486090458a95df077e597258ac5590ab657aa121c241162a090c687823f1ac23324aef4243962a090c12095e3199d343e6b98ddd046e084410a8d4b1a62386c66dc1cd2b3d090e1208cdb1ac2090c2ac8cff8d3a19ba66dc2410782577a58ac241197e2c5466d8cff08b2195cb1a86a70d6238146b382151b9d33fe1d4855916e60f04b1b4cdb848237ccb1495de926724cc49a85a099b301c45c64cbf8ab219bcaf1869d199d2c561208def2bbe0efc68743ab839a494a123c5590bce37a43394243847e37ba120c0fb162a379458a8e232b960eac67f853f162a150410e824119a634ec1b08d3519b60a8c1ab95da8483090465e8cab247232fc1218cd88483091c12092391a6232ac6a54cd38ab6334c54b8caf070e2dba67fcb15075637ca58ac3ab162a0f2c2a081310a7e08041ab82a10f492c561d58b152472572c1d48cff1a1e32e4123960499f319846184b1582ee155c27b855b09ca05a4b0a8271064e0444100820500aa353cb3043ab8ab62c541df839f1a8233e4b0783ab04e133e658a83bf1a82156c1cf8cab2cb258541574b1581f62c5465587a499db01cc56a4b159a26156c1e0839f1a8259942ad83a10626583a442ce231bca087469a43a98ab60e9458a8d152ca60ea44428ced19f20e84aef82872c82064410282af0b321ef267cccf919f933b668a83a91a26584c1d2964d110a34541d49613039a2c541d282a32c1d22161d28d15075209c4b0947a599fa342c10e8cec87532c54b298d15074a156c3d283a92cb6327c442565bacb6166458a85410a7e59b4b37c20506b559b668a87a507522c541d2855b193d596e58a96531a2a0e94b0a8d4f2cb5594e2a0853f02f205dc1ad47a5962a34541d2961509ca13dc2ab855b02d204443d281e1055e0a1c0bc8d4f0a8214fc1d08359040a1664b2d4d6f9ade35741098dd89adf084410e8d6e909705b44254e758d7e39d26a7c54109ee0a340534d15962a3454193830f074a150429f85570ab60e841ab829d02d204c268ac7a51a9e0cac68a8b15074a596414e83a50aae156c0b485410261353eb298d4eacd3163c10256598a8214fc2ad965906ad594e58a85410a7e0a6c0c094c506b5353e1d285570ee234fe6d18d35042e379268acd4f1a7e06946a78d3f06262c541d285410a7e156c3958d150536594a69fc31306560bbcb34872b0e5234fab35c3b525021d8269fc3a50aae156c3b986751a7e360c1b18a83168e280c1bd850f0192599e98783b49a7f1c442ab855b049a34fc1b18a83168e280c58784cb0a1e2d0c2a894fa9a7f34fc6e98de10ba6169c2fd88590f96062c01395cb1999353e6a796672cd3368c6f2824d06c62bf2b33c3a52ccb155c3b84d4f874a155c3b881a59a9e368c0d281af036234d465b96451c2d2c561d2855b073e2c52b31c177040e59862cc8012acbf082c691565b874a155c27b855b09ca58540b49593022137b66ec8d830432348a442d615110936e66ae8dd9041e360a667cde51af208547114b15999e2c540d18db91a4b596c6f682091ac20844acf8d24acb7085410e8d611a4a57961038de98b0e06026dcc3a525dd333e58a83a50aae156c6e2960704ba360c667831102d233f2667c1a3074a13d427b8db91b620b9c13d86ad1ba658040e082a31a452c561d28b1525de371258acb15199e33e667c8cfe999f2c541d28ccf19fd2c561d285570ab62c546678dc52bb237a2934c21b041a597a6f4c36306ba2c72667d607061e579258ac3a509ea155c27b855b09ca0ea40b4961501ce0444ae58b152c0e57940eb82ea962b0ea427a84f71b8a333c58a81d703de0bac6f481e119ca349415c82af00361b2414c85ab013605ac93480ae962b0d7458a43a98752596a847d08f23d5597e6f682091ac15976ae58cb8acb737146c283ad1b65596616783a0acaf17840cd56558d7e0a12b29c3a106ad0eae2ad83aaaca317842dc960cac9f04749df56458b7e07a40c0560189ea155c27296009a3f0774b224c9f850e0e82647cc8f193e347a6e0c7a10f1d36e66e08df2993f327c0e18db8ac9b13d42ab84e50ee21dcc3568734ac9707bc357827a9b8337041d38de4ac9310c4030561980e232e2b03c55b2c32581cb0c855b15360e1c5d456478afa0a0ab22c5e12c8700bc0cf564189ea13dc17582e91a82577ab1fcb7d0cc230cab18c65717254bbe9779631070a5812b1ec5e70335334e2ad8a97071a2d7a664c3bf19e1322e0d18cc9197a07040df8cd32a5a322aaebc4f509ee575ab1dc035033158c6b1892ef86f24bbab18c55b2c0a0e3c55456058ab658146579630ac73195c5465637879633fab1ac5590ab62a4c0388b8eac6701c45b95631ac5e2a241ba8a84ac5f0dec1c68b50a5df156c1b7837b150d34ae22c91f8845f34ac11782251ac134ae6c2823b1aa532be2a0853f25dd323e64781cb037e34aa647ccaf0382323ab16c02f0339)))) (q (q (ReplayFast.packedGroup 6 0xdf454856c386c23ffab60c5c10de5532e3dc94caad7f0bec37e88510fce47c416386d104fa0acab5ed0e12186085c82156bb880211f29e2c6f927895ae61278b68ad6f03249f256b58322004aabfd1fb16d11ea63d4957ea8d751ac0fc56b3a8d23002b58c3832c9d5abe0268bcead470e1cb5156ad871e281ab55c38513bd49062749240a8d751ac02f56a9838e072c04b56a785460b8ab52c12127d15906b2090f6ad471be4a0f93f72cf21d1c51c56a1870e5082b4fc25f01315a76037824f01295a6e1c78b6ead33465487a82152399535606494d4ad2f0314b4ac1572aa5028605091e8ad27253c4a98012ad231cf4a89534382c202fc9a1568f8a4e0f3417581d72d1b00bc03052878df24a1ab45c6f90e7a47ec5ce5689a5924fdab43c38f14255a16026841ea9730c341c88287079e0b8ca5c82aead0700bc0d0568182e60abab3fc0ed012159f60fe8342acf714ec037813aacf3330c3ae555f870e557a98bd395262e4ac2b3bc413013159d65058b632ce703249c05383823a0d7c9c1567186f24eec9fb566d84b21be432c83792cd54a8e28f849b25454d8e037837726c604f2b28c37b2cca135491852b7aca23f928f3c0cb01ea479c3d5853b25924adab32c6f906f60ed49b287ff0a762282b30d41f0a764efab2fc36f2776568ab2ec0950f2a596e8ec92c9027614eca0f56598a2e4bbab29c51506021c7ab28d15f0ade45a2b26c11d06da0d74982560da09e54ec85e5159817e583278ccd951c1e19fc70c4efd9e763bf41088f18a18f431c8719159067a45f2863d64d21b60ce4863564d867e0cec8aa5641a19e1c5c87f563987ba12c427f53e189d64f82b1bc28d291f034c053517f89c613c4087517b89d2523a8bcc17902ea0ba28b6d119224612e47b64f799ef245ec25c917e9043139c4104f77a2f23ddc25c916cac5f0ff401e562980560182b0ac12102f20a642ce9216ac271b7436a82850f02160a470c2b9055e1b2414c48df91be238400948f991f223ec009560f82464af2b06c05b2941581e0919605818a04c2b00c51f093615caafcc4e70ae557ae28b95e9818a4c22af1c26306ba0ebaaefd2c9106214cca0f40a181be028400955d982ea5832ab7c6f92add4e4e28a9392a84b033ca12538386ee4e0aaa2c38f2c5d286e3818a1aa70f15449c3553b84165512a6bc5df2a75505e06794d6a427140c90953a58a2a4e92362c515282d12b625686c4907b12b441e43f787b20fda3d4c3d90f51343e2e38d0eabaf1cf496155cf83ae53da945c30d25154ff6281855127f9542e06a950aab97145c26455ab82c6440aad1c74706de507a6d8c6572ae61d7a3fcc73d06f64b821a0c3410ff21fdc94488a51b6155d608f81550261157e2af848d108e21b43474d19850e05fc68c550f82ce563aa85c15b2639225e37c889724fd4a460aa9290a9170ae415786c90de551f6093814aa7af0134a8553c387b64bbe06284c8a5370dfc93bc383122d3fa68799137041a463a7accf5901da3fa2934d3a9129548fe2878509137147ce19183cca3a318746f791d0a38b02fc2f4508b87b60f7c9e1504d8a2e4c02817c3db1ab13d2e3a6854e9cdb470c89a867b238938ae335847c9c3707840c04e058cae01c47a54df38cae19844974defab4627226a7c5512a2521867368d4f10c240bc0dd8e769bdb0f6c1ee8527087137a6aac92149b6304746cbc3872525361626f81389adf012c9eb4d6b84de0f521a5c34b0a9d358629383db07ba18648f94d5d870e522a6acc51d2b55354e08f854e9a9f39b474d904d0352422a6a5c3db07ba543a3c1c1e30f0535060f192529a77146c2644d318a5212c41ee870901b213fa697c0d506624bb2692c0fb06b5347618095749a330b8c0c88193247e345690f83569a1f13141f84d0b8c1651f267ec5db0c7616823acc26719e11d4e3a9852d0eb133c6324868a99a74a6c09e4ccf80e204f2664c50d2b81330e296853b263532fe3df88ad0ebd32f611d8c9501f6322a64acc95197a357410b8d18997b0834b2f4c959b0634741088d52991f16ec3928622991737b46458217043a365a645cd1d043634ba0d2c23b034a322c6c18d1d042208746a980fb1b2d322e0d28c8b1a46083410d8d1901f634ba645c23b034a085c1058ded01f635720d2c5570ab6069464595d90a8214fc2ad8c95191e573c1d08358991f069464a8c8b191e08ecafc8cbd2c0e37146b0820d1b0932f627a855709ee156c27282eb03a232f264acc95040132f60888168992b06946458c8f02e6353c64a80130b32081264ac55709ee156c272816900aa0442647c12f191708ec67a8cfd041a086c67880fb1a152cae9348d84964736149348dc4834b32a40d24b1599ea090667e821b1a1506960d281810b9216fcb0085c5199d06962a0853f05360d6c0d292ef04810696272923d054e132429f82a9053615041ad85570ab60e7416783130ee208ec1d481a51c562ca459186db1655091e6b382111b9d090e6bc82111bc909066e285410a7e0d64692423d807e026211dc5590a8214fc120824306ce0d6497795dd2bae572c11d826f039a19bc11e8247162a33341088cbc962b1564337855b2c6a576c19d83872c723772123c5590cde08f42ad8cc31ae658d4aed8657070e2a3211dc2430a8214fc120836706b24bbcaee830d2bae) (q (ReplayFast.packedGroup 6 0x580a94ac1912c5d49ae034920a9fcf05e40bb83528f13196c3c4482990521efc09b4fe3871e2dc27efc6f9071e59e2603c58f0ca52d0e5a1848d0902301a5a1cbf7090e2ff2501c8a710a21c6a489d3f712234a54bc248d38b36194a3f1c3610ead00de01b926a8fc3154c98d47818e820d843aa47438aa64c5a1f1c02b00250a162839510813f14449d34009813e583cbca80092ed65d5404fc09f074a1c443a180092f2a5dac14293a92d6e28a204fc09f00130f8c96e80088e87148cbc0400980120f8c18783a50e221dc43a182631fb20a1c05f935f055e5c1408541ff847e07fa3a1c37b0e220e943b897ab200d0f8e1bd87812f2a0f8c18080090fc228e450b806f2cb61e54143874311b20c3c90080bd012a5ad423f85728fc31e041bd95a3115a20241ae83b28f030f8c18097952f711d0e1f1830106f65e541d287110ee229a480397ad142e1d0c420806f2cb51d0e8f5960714c50f8ebca83e304c65994064974e87c71c441d28009061e3fbc3b787710a465e5a004d79500125eec004979507c62c3c9d48b1d2c1e5e540048b0f074a1c44099833507423f9a1f1c3e300120dec37c979504d20ed4b3296510ffe033c2fb92c9179e1d84b928bd50cc22d7a2c1d53f283d11ee5879527168d0f8e004809f874a04cc1bd87110ee25ed203ac1292c6d0026bca847b05fe0c0450192dd2f2a11ec17f830114064f045a185071226244415d837b0df20e943888771168e47ac2a88841108621ec8ec92c92cb6180c58e941f0ec20a1c29d87450e863f8c57e8139013e01d403b865f019a1f843f180092c261e1c1f1817c88f75ef41bd86f92f2a0e9438883b52cbe5994bb296510ffe201c26a80c9019a169c964965b25fe507c3b0852d0e8a1d0c2b1847b06223fbc96e877088f7173c32a8069057629a45018a3911a6235c2f985f7050e160c5368a530f02129c23d827f1fbe116452d57bdaf2a5ef204fc27f013e0a02bdec24d04ba2bf2bddc2ff05ea2c3ab95c2572e555ee612b8a16aee320ec43c5755aee25e5490080a92eaa14549ca87af10065ede13183b4850b5e545da8a39019e4d8c1318284af6b0e8480357b380de2d7abb8d7952ee15ec60388b92af5f02342b357ad874a5eae099839e81631dec04e87e10f0a02c4057801d24255ea612b8096af4f2c4cbd2c48f01315e8e36d8ffcaf430d8c13183b6a4f71eac93d579f86c63ffabcec44f2b955e6e40483b2af3309b41d95797894a15ca946c3112519357608e8d5caf2b5d2445688092f270decbc8c3632e895e3e034813aaf1b02a4900578b81525492bc4c03500f94b469688138a61b21049869374af0f1434bb957858aaa5b82bc1c3eb1ab15e068818573094a1dbabbfc4ed0a9d5df62aa92f0aef70c0494155f9892e57e49f3530584da01c49825779a5a65dcabbbc4970ae55dd624795b0aee7154c2b155298a1a54a2bb8c37706e62d7a3c4c68d0f12119aa26c4d528995dbe1328cf0aedb0dec99f576b85ea0c0451457698a1a0bd4a8b576586f65d92bb3c1632c1d5d9637c966509aa48ba9afc0bf26bd5d8e037838f2cb55d8606c831b02215d7e91c8358aebb036402d831b24355d6e060975981b20c44088575780de5d5a9c2d38504915d5e0388a0cae4b1be4964965b2e4a1d82baaca29019e4d8c50b57538a5e14b409d975186aa507aba7ca1706f6095c03783b52cb61ffa917d22f0e395d3612b8a06ae97487c2a7574986f64fda20bc81d082d59c612b9670ae8f2024ba2c2630765500636d9400ae8701c404a57418df22192b9fc5ef27495cf628b9308ae77377c6ce821b1c395cb618080c92e59495e1ee9256ae6b0a1cb9a573984c60262b9bc795012d3d167a2856f1de15cd618782b2ae6701bc12d97318f2a0252b97c30f08795cb61319664850b0c040648284ae5709b45d2572984da318a142c6fd06e60a14b93c80307695be618085150df20decb7c572580d2195423d572384ce0262b90c8330f6d5c7e30c86b6ae3b082c834524b8dfa0bd438e47e78b721872142c30110a21ebc3f393a523e2347493d82c705961afc04e82852496212ab8dc3012e3303249b1571785721704a4557158db61d52988c8010a764c4264fc35b193e0d62378c6f126115c4e00487d0ae23100c2f6536384ae4d8ab30d1d925925982b87c77d08d15c362f5819eae17164c2ce870f2c713d2e2ce859907be3d2ab84c58b0b261872715c59307ba16641ef8e2aa6b7141c9ad570788fa1a6c23b570583c21f7ab81c0d905d55c06015807cadff013c4fe56fd809a395229ec8190a795beea66838d058d5be638e888323b24b2496c93beadef53442a755a5ab4a0ac2b7ac5870b121d320fcd46b00b207e2b79c0c923f55bc60cc819b007217aab77c12d0a9d5bb60bc8293032d5bae1c3838d175d5ba627484eb05d15b9e1e08feeadcb4d5499d56e38eda0f52b70c50726dd5b7e33a876cadbb08447df4b2f809a012c59754bb87224cdc14394baad6b13ac27482e922f25ad2b6dc6c70e995b661fe805908715b5e0388462adab00ac02e4f5b9eb63fb2b69c5870b2e1bca7adcf5b01da3942b41c1f12d0607e2b44c21720fd5006b44889528015b46272854ead9f0a8c86356cd86c228cab65c3fd08754e1e3689386a3cf0e348f356c98df259e41c78b5ead8f0e1c1c78b68ad8b) (ReplayFast.packedGroup 6 0x35c26c8bbb26de484c36d801d0e3a1c6c2d48409019a02bc3cf87a70f0a1de440a87f300d60f94182848f2741102649e8941024619d420481cb0bee54ac5db97c11771136649e894102462074428850d0a3a35649a7927d07de0f843688bb717721c7424783f505de106401f8110895b01042ae813301ce05a223dcbc31876534c5fa4135891e159a023ca072c12283a020c04102c211ec2568713008e28e4b048a62808f033426c95270df214342a997730e7a4cfca6488411086211497f8135116e22ec51892c90c064a84428883526de484c36d875b0c5e011a389c50d018a49f43da871314a622ac24792ff0acd1ed637c850d0aa63ddc99f44ad8df214349f287b5140d11ee0b080412cea549c37c850d14524cfc1c78a04808f02c400e87510e3612b405785a50b9e20e2020c1610082011c09196ad221a11ec0629392ad0b12641f783dd27cd4e4e93e80c90a1a1be439e87b52a4e2d4c2869773109a1e7442287af103a210c9508553091e0134b42809926b2086c3a8447b8192549c286855d12ae25641f78bd5091201c42b38841108a47643be87af28ae4f749c98bcf07e611ec25183eb0a325ace30c8432a21b032437c850d0f6a549c33a910d2d662d5a886c0c90df2143488656ad82c201040239675872251c29c3d3872d59011e06486f90cea1434b6497732d6621048ec92c9008e1be439e850d2ee62104964875b0caa0324426879d0efa47643da93e5018a49f4b3a848f009a515c0488b652ea701a4a7cc44129f15b2606486f90a1a1ed49f28b6ead671434bb9884510a2210c30188410db61c6c38e830308110fbe257855908821264add83eea6f315649bc56ad850e0abcb51c7df056545d68b49175042a4342aafc55908821264add92070ca2193c99a552b891252caa38c287272b0d4c091922306ad4e1e1438d19253f04bc157404182c21434020929f142601bc1c7976310825d4c2b1529f80821434064929f0df2549c3da8b5aa53f1574020850d0e224a7c2a997730eda210442192c90c06221c7ef8b6b297202a49b780c5172d4a7e02080c90df214343da8ba4a39b123c026929e898f01c4a38424984b601bc1c78659049101060b0850d0e22157402084c7270e154cbb9876d1082210c42292c90c064a84428939509264d7436d952b018a4732a95d52714414e56a5c80a9018a4dbc4518a0ea70f131c02081610e224e1c9ca546d803a203c1f25395aa4e28a29c3c55d07220a1c186876d06a60b8ca5c83cf092632ac05480c505624e1c531510daa4e1ed45af44c7898e1434388855d221a154cbb9876d1082210c42292c9254221449ca80c509264d748e6c6d1099e114c22791950e9e47329cac50d2ee62114428884325422104964855326ba1434bb9884125921b6ca9593f6a21b124c286856710824b2426395272d911756228844b08e9131e02087110aba1db409794b887ef1b449ae404182c201042a983f7092644321fbc50d00825dcc42287af103a214442192a110824b248ec855307ee124c9ae86db0baa031493e84c687ef14340209773108a214442192a110824b24388855d0eda154c249935d061a1434bb9884107ee0f3c06488450f5e4e4c40e92c923b21b4436d8047018a49f49849685057213a427582eb039a221c58940418082058428684930ace21049648712a21b14342b388412592557c7bbd4c92d591c4eb518a388083143402091e5108a20742498851281a4794420877d23b2124c06496b328d25f3ca3644c7ad0a51a4a938baa808301048f284c710811756a9394691759131e8ec850d0df20324263811d0f6a2dba263c1332a864efa020c6d100820314263849323ca210442291d9103a1ebcb4296b280834794420804107ef0d9cb304041a3ca210496491d90082011e7ef946916cd01068f2884d0f3a124c18686d104ce010405484b9013203b41fb83cb04ea011c1ed8f7687ef443c227910c808f092c15982b902f207340f094db012a222421e806909f200f2020c6dd09564794423886d108a1ebc4208493019214349ca80f327fa1c5c389804d0082011c1f2868d106220342ea865707ed10262a9850d09564dbc9098831003a16a42e884092fab17f41f297d3901e216a41cc785107151be038946ead4b02f4b5257d180de2dbaa06c04d281959feb3f80f2af9f14342498567109a1e7490597c500d21954be78b6f04b60252be7c50d0926159c42397cd90da1d62a36cc0b16de196ca3657cb8c92099c34757c9818a5a12be3c6db0e35533e08e94ceaf8b110424a9498ab0f013404b44638f76476441288412b0e118abe1c5592b764cd2ba5c13b04921f643dd43ef87de5d2abe0c499088256ec2ac83f9088a4cd432883ed240d4cd62d0921f26695efe2978560af7b04bc93e57bb849e07f412457b9826e51b4297877d10824782ac4c7bb23b220944209588a99f01bca6757b589324f9aaafc50d0df21d84aaf8659140d0a4e14980a6af5b17c42af5755aeaa2292bd5c0d700255e063308b78aed70c4405f810aaeab1fdc1a1574f84263ed2b92d5111fdd5ad601f841c94470bd41808a22acf30ddc5ad565186ba5e62b1bc8490765584e2468566aa233f641d68ffea9471ff43e953a7a946201a03ac0bb00e9160e28687ff100e4b2497f8582a63705e40ba82ec84a7094c1da5317835e))) (q (ReplayFast.packedGroup 6 0x21143d7804b2cfe35bab3ac1330aba59d40b456ad80e25092a27c38f2b7d287e00381330aba05a40918a1f23d6513c3b3832509965a0423f84892e861104b6496b52d5a270cb3b88c4ae872e2c52a8bd1071201bc6619424ad0347ac2b385650a1e154c531544fa3d6048cb2e847f0912123cb4084412d6a5b844df944f13415b86be083ef18ad287e099855d02d2048c0038841109a1e74b4e8767064a287c22084992d6a5b24b56812f07ed5b263a5866529e95ad600783dd00fa11dab56d5bb2f864bdc3078730943f4764099855d02d25ab4244939116aa0e3c50f56ada59247649a896ad06ce596cb5a838f16a95ad6125847aad5b47649ed8a1f96aa535450f53db8efa4764038813d027613749ed569da3b24e445ae8a27071e5352b42c0c902795a0663a8a592cef143cbb9565d8ace1594287855314dd596e3b38325079d53d62ac844109325dfc9f344ad89c612b2986ccc30192143437c9661261912b627296f6864f0c9c25654f387062ea2129c2ff04a51e1617a8784a9030d9cbc849a7871e4fda4abd77323d6304209cc35d019904d625894f4819b09341d94007934e255c00380cd026a0dec28686f9267e570442091d92592507c29d813909ba1d8432a965b00d2568c422881d0e2202fc18894f12cba53ccb408c1b088211f424696b52901597696495a329e617c460d55c1a3d6159c2498c7ea9e70dec964965b2b4601a4b40920b180104d6388855d00821dc44d38957000e04d406654f1862202fcae0935f050e53caa0ed4f1055d04d628686f906f64cfca0e813506f61be438888412592596ca0f95a30ec201a439d865529f25a04ae0c12326be0a1cb69966ea83b143437c837b267e57042b191eb0ace14bc2968c5909121d7463588ab08825974a0e55c186f6143437c933f10822114964965b10a2507cad1876100d214ec32a94f92b8259dc368935f2d0301c4605567789461954388871d0e360bbc2f786b30ca202fcb8b975d03015706ae08c50934f03344ab8007134e35641f0934f0da25e0c060851d2ced484e18896a51ab20f6c060851d050e571491e8173242559de28686f906f64cfcb3b8567091e124c63156778a1a1be41bd933f01b2210442291d92592214440e941f0ec21c7429d82ef0272044426e803f2cee318c32c8b88934f255c00380cd1ab20f849a786d10182147406c850d06f6269c09a850d0df2210442291d92592214440e941f0e3a14ec17781390222137401f9677891e10624d3c50d0df20dec99f8d5907b64d3c36897830182147406c89a72cee220c38e82ef05fe044459a80552d4a004ab3bc9a706f61be4964965b2b461d840388c010caa31440919684acbb4a24bc755799876123ca95cd5907d630a2a69c48f092630929d0c49318894e4e2448c2aa70f37341088d64a427484c009536fa33e437c1079122a4270154bb046f18aa649fa204c4a308a902c6091975e800f14340038135016221343ce80070082123cb4e8b7c816302c442092c92d4102c600380cd12ae010405843f782f25a02058c1a502560c4405f850d0df24cfc1b383f7270e02c47f3895a87ef1cf437c8553109a1e74422885110864a8428686db242649fc3a8871b04361034b3b40b18a1a1be499f83670e7a154c426879d108a214442192a1080e0c4406c80bf2d4a4d3c28e86f1205e102437586d10222065c009927f0ea21c6c01f874b00aa086c2fb97a6800f255c05f80410a1a001cbb991eb185249f461d400790824b24b508007108a214442192a110824b244ab80cd0082143405885530622036405f96a527260fdc9af400790824b24b5080cd12ae010400380b18622036405f96a5185226444c780b0800f1574388936f062202fc0738006a72725744ad80b117d120f602b921a8163486c02b8012800f154c422885110864a84301884125920aec28686f9267e1cf43ad8367270e5b8436d921301621c6c3a883d7003a16bc41e85cf0c8e0f94406881110761e8c00380aea70f25ec4be938717d94dbe18880d9017e4d3c28e8d5924fa04446128be9050e1dc4ae28453089e5c1491e81e90d7948462208478a21b09941da40cdaa4e03327bbc4930acd255e020855d026605a249fc0c91a3924f63a0893b8aa65dcc908875691771e8c40848b78aa205f2432c4b509660a62389c4412efe11f2066c0cd00821c4a41cc27722a120d62a987f3aee6210c95087e38e8219243f147a78f3a08f408847138f4e1c4a3dac3630c9246823d3c50d0df20dec99f8be504da124cbd9965c8e2714345e18bbf0aa65dcc249864904ce2134bd695790f3a2edc32a80952f8a01c45dc44d986ba5d1223dc4892e85033637c81330aba01040b480bf0a1a033426c847b0f4e2ed4bd9886488f72f0c5fa847b28e649f48ec8c29108204d226cc0cd026615740208169017e143426c87130f4f033c17a83730f0b4c3cbdb4713824625644ab82630e262f6c8f5884d0f3a5ecc04a8489091e2f54be08bce8e27255c4ac812324fa0fbc5e78bd5091e01c41bd965c89b30104a938bc2881312bc92e8d58819b010406684092a4e1434bb9884123b22ea4a678b50819b102406644ad80b6486a204c50d2ee621049649748819b0104099855d02d212b4a9380bf00ea1434bb9884d0f3a211442888430c0621042a98941127e24ec49e80130042) (q (ReplayFast.packedGroup 6 0x115c4a3847b137e53d426589d90a5201d405f832b07ee1e9c9c88795108247acae08c7f0a16124c1368c5924d602523d3cbe512b2098c5ed8493002647ac06b87a71099276663594fd17a926fe62293a1137e2104423939110da2f0c9b585ef2a1a2df24dfd1eb137e5e0c61d447b8aba1dcca7a89d9099614a49d9873d0aa611ecc04951926422f6462a926b284911ee2a98c6708f62f424ecc4cb0e7a154c4ec91eb259a60124eccc372ffe124cbf34947928e322424989d910824e445dc8be693b347acad88c812f0631924a3cbb9128d270ebcd884c928f154c4a389c3301247acbf1856493874d3c36892aa928f310c5e0847b89264e44bf344578aba1dcc0998457128e11ec4e180d90e120c7c9b589d9050e0ba4041972b177601c47954bbb83b209e24ecc31f0e1203642658c3b050e154490949c3afba54c44209783137e0dec5e3852d2ea526fe9d095b1185111ee23d831f0e1203642a9949288f7154c5dd84cb08f5251e4df8bb9300d118e1fa8462816330e4058894700d60584091800713b6276463a83ef29e2270a61cc94700d6058400389bf016301ac294894701620584bd980d90e120c7c9b594890c0a0a1c174819d005e574a4dfcc4709120dec5e398032ec62104bc195b118c9251e03589bf01b202c40b08123026659d461c85290e120c7c9b584cb29124b3c8bc87330c0a1b4414382e9033a5d0c01797fb128e0444bb99611015221ba61cc00700d605844df9675187253c2b3ac0d90aa62ee4384831f29270a1c909c2e706ce2f1a5dcd21329e126fe058806b02c2048c0039493137e14a42658bb906f61cf4b3a977309a61d74b70d7fd115959d6b0893b38a060d8c9d94bb98e7a2ee24dfd493024630e4b3a980923d65dcc4e089bf18d2142cb70580986f62134bfec8092f2130e609184b7269e40bc3688c3925570d8c9555493a926601a23dc4570aa65ff4420884d27221e7403a80bf06560fdc23d58078aa6601c1c68bc6b00f2f045ddc37b178d02c603581610aba1dc405897b300d604bc5dd52df86f64b7abd9c1230996270ea9897b3108247ac4e189c518d65f04bba8c58af674764964939117865ecc1bd97e9827604f429d920caa6304ccbee884123d62f6ca9897e8afbb4e445e1848906f64f6abb6d77518a15d4e0388489284a56c45e7561186f61cf442091d9259248343af97dd027a1954ba940b180d605842ae8771016253d605f8bba978f12242b293db10812eee29480d9063e0444384935f050e1bb415782e903a206024a3c553183e2dcc990873d2fda2102058c06b02c215743b8812301621cec26594f517720dec4a3939116ab1ffcbc8494786f6251c28191eb2eda210426f91d9259204f43af80690caa53e45aa494786f6048c4a4894717a25f045e3850b2fde5e425dcc55317722eec966897b12fa5f04b084bbb977647acc02c8412fda2d42a7ac06b02c215743b89493899653d223dc94108f6004c12f9493160102c603581610aba1dc409984cb074202c4a7a8b558e7a60148f592cd10825fb45aa580597a22e2c0379424a9eb1cf4aa297d729ea5ab6c0291eaa9eb5ab45ab40b1824602c4a7a58059082600e24493dab0030ecc9ed87feafff4e445dd57fda3d64e4c2b257fb8a16140c6244bb998564b345dc56119776584461057f9889e1322bbfc50f01920e3c33080792efd5fde24480710a164c841fa93dd9082118c3be93dcafeb121cbb757f38c2e1cda450c8a10ffd5fc68ec92c90ebe1d8429d8d84a7674aac368837b267e5fbc37a93b307615fbe1bd87ff100e4c3c96492ff2a7e48322afc5f50abd5fb696491d9071e4834a7357eb8e0e1cda50fc0070e7a5d8442092c9143d5fa60388489284a4f6c29697e790821592bf2c6090e6d5f8e2498c7cab33124c133959923c95f863a4874b1a16487c3838734addb0a54b7657df8e7a1d5a61cc98b18720fbc61857dda9ce2e2abebc38f2fad5f6e9ba8be6afb30134599579986c65e62bdbc2f1076936c63b084db1b61483e189920e80d75edc03557d78e7a56fca0288ab09aa5f3e97f9772a80b5014adf55178a1e0bcca8b57b7826615741d28168af5b142c5255405915601e4a0257a78e7a1d7abc7c3e1116d21de17b8876ad771104b5d577fab1204f2bb1c5530aa232023bcc04b0ef1224e2498892aebf0e3c32c8cc30ebe22acb4ed2ff25124ac429793bea6eb143c064838d0e0653ec661852f26e95a0697391e4a667146c984520f8e120ac439887330b7e13ac29282e9241e4ccab3acbc1188e4b3461c5495a92a22aa035d67500d5287e50a933914d501ae50f80072d0221048ec92c900d64d445128a2911462812035c007143e5a0442092c923b20324035849326a2539c5ad406b8a1e001c50f968110825a7406484cb10824b243be91d926a201ac01f804d0096539c5ad8b5315d6131c292861b16aa0fe424a843aad0347acbaf976109965a042498a5eaec359742498a6aaebf143c8f297732b82132c644569f9b0e153a3bcc2f701f101ae064884d0f3a21143d7967f00da01acb4f80f901e60c1c3f6809904ce25444a68bd9015a02ac3bc567f819221343ce88450f5e59fc07c575d80e2122442091d9019235bc2978136943f59d450f57438ab2110424c95bb2d925ad499a860f0ca21cc42e384549adf143c064884d0f3a) (ReplayFast.packedGroup 6 0x484ab91c55b023e04d2b6bd67b2596568ab3fc4df114159ee2868566aceb1df49648464acd71b6cb7c565d8a2a0c0438e537382c20c5c9b956158a3a03040b083232c2304c408795cd82425eaaae0c5210ae1562631c863506b1561e23a84792af3100403e55318a521ccaa95c0270456062a7c8cf8f1f22071c7cd5441823e053a7f5d441037a06e47f554419fa207047e444058bd61012165c70305954f5e320820690e303540ad921489a3482c034826d0129118643588710efa4bfc2b285670a56134423052f589224f5a419c48f2b0d135e1b892f488b7135c22d883288cb119c23284db288145de8bb875d114e22ac40c92890a6a04fa8bbc53b0a6645dc09f551b8ec24d1c234447b8cc20de412b966a88af1224a37884108f6115aa78c13d0276137426f85390a7611a49a38762a9b71224c018c6929072104a4154d382ca15d2a49c15923d106661678198a8a7104c1f24199839e06626b5c32f1ad5511ea698c23092230f2a0ec37526c2575a9b6c36926d94e4ea0e82b298074d54aeb4bbb8ede563a3d3c37b29b5011e3d3804702c201acbba91eb177653242a991eb2af2514a5ddcbe92f062fb23d3c841177201ac0238161288e2102058d49323d601ac02387a70912123c9c98bbb023a1fe40584bbb89122eecbc191eb1805524e3d380470912123c9c9949306da2134a76c80909b1524e426880900d61e9c244804702c2524a9c9c16100d62fac60f97832c124e4aa29d4e30aca5dd42a9952b18751e9e023816100d61e9ca2994ed29c653c49d7c11d0e8e4ebc2b354f198065e0cbba8bf6a9db21045dc884d101201ac02381610f4e524ea2994931815536e96491d92fd1524e035804702c25e445f55453870e0dec5f548298cae2fc23d3d45310520e1c3d34829a8a6538c0238161105201ac3d384cb06f62fb2a41c13d02761354bdf5453908247646ae806b008e0584420945327b551be3be91d928dd514e1bd9447928e2d8296fc26929d931a63dd9589104a134423344578aca159c29584569813154c2b24829808e058403580071812511c003804702c201ac6048387023a30c43a392e125be15444208c692eea20a2a23c387288e514a604cbf3181251ce1bd848928af4f6ca29c8410f4d511e8ec8d5ca84f039c02353b3801a01f29d0c1232c2922de28188b6a7030fdca6d53758916520a68cc1731a314cc628893308ff3154c3fc4531890a14c2955c507284d49ae2429456a427124c2478c4c9adf0c94a7444638aa64c8218ac50b06290c6626d8762862b123c0388462808f011c18a831929921d1c1c38bb90aa6154442087a71ade5ef45314d6fad3a4794455875f0caa5f146394319862a011c18c4bc790864a8450fc5530fc50c66a648bb90aa62104bba8a5317722104bba94c90aa647946314315808e287c18c831496cb00fc30d8438863301acbde8319146247ac909884086335ef40358319092630348f58841128e2daa18cc50f00d6159c4208947063221048ec80c9241601a409b852f092a0fe428785252cfe35bc01f843b0c362bb218cc06b0a1e159c42091d90efa251c5b584c716c90c560358047062a2f1c42083192427281c4a3c38f128d365e0258b12863301ac0238315178e365c0358315009a210406491d929ce0c645b54d97908203248ec8d96863321343ce9722862b124c2478bfc808f287c099855d02d2011c4208315063249aca8a921324f313542699380a42747acbb993a917b50c6602388412eea47ac50f84cb1496143cbb98c58862b011c42091eb143e04cc2ae816900d60c54935951514624dd45d64315aeea28b428797731801011e5dc9279143e04cc03580470c2a149418a920b2e02546a18ac31523d628c4601850f2b990c5625181330aba05a43b38315145e01c424480831e910c5606493910a1e21143d788430c060c54177832f063203e40258afe862b149430a876729d21cc427c87090da210ccbc78bac808f49e4035804723d65dd45fc404780d649e418a8a390e7a5fb4023431580d604cc2ae8169143e0c5424c84410a1e03243b39213091e01348e6967f1d9e0bbc034806508ee185c5d5c4e7288d0c565d591d90192539c9c88bbb178e1d9c18a8b64a4f3132c50f526b8a361d9c251861507d649f421b843309f200c439b832f2b41484e8ec8a2d0192365ea738b62978f5dd42b3850f14592eee244848f17ed2eae5178a392fae281a18ac0c90efa4764c0194572eba0d9c5d5831516252ee608e92c923b21d1c6cb4a1f800e2ee45dd9763143e210495897609777001c5dc97bd143e2104bb0977523ca318250fc00700d62ee48ec8bbb28d2001c50f8a6e977301ac0038bb92ec62f1c42091eb256229825e3d4c91777307439e97ed16d92ee6003806b17765ef45dc81330aba05a45e38559095e15347a58499061a5a9406283f7002610042228c39adb61d345e8c6cd05652f1e257812b26f12ee65dc811d178e47644209775179a4c8c6324bc7a8e651a45134bbb80d6001c5dd84892cba21048ec8d5d146e5dfc5b64bbb9812587463a4bb9946e4dd45d949d980e201bc5c849bf8bce49e24a3d1d92cf65fb2414d783189d1e9e0388489178e159c297852b09a204eca2996d688af135422b447b8a5e159222bc07110521192058d76d2f0631aa035c06b02c2001c058855d0ee6))))) (q (q (q (ReplayFast.packedGroup 6 0x253c4a9956506ce2eec5ee92d52f0d61263b795aab05761245ad561590e260aa3cdc79b100d56f626a9772a6634f4cc264871a2ee2a8c4388a2526620594a138bdca66345dc5518871144a0324ade8bdd253a2f8c28a93e517624f2c9008bcb0152013407993310f5556f68bb8aa310e228942878be52ee62104998c94716b545de4a9894f22ee055cab2517796b60e4c5d881fd02ae093c1008faf07823f12501c11f0726613a438c94f12a658545f28bd930de2a8c0b0887117c61b6c2838a0317ba60cc9e5849717962f4c1fa807122ee02a4bc2882b2592269c5ad51778df205849008bb12d420e1c453917710a2031ca2682ef2b79280e5ec887117c6141c36d8161129e254cbb992a7108a02a4428881d26860c8ca428a0300aa2f2c585848f266121c60b0894f12a64bb405f8870b0df0584ba1586da1660f04870586ba69e2f62c34c3850cc21d1c3b158678a4a10eac32c46f0cdd618e1c2838f14e9617e0bc817505c5514e2d494528c4315fc0c6442789e6139c27d84ed0bba07bc2138620af57055491251c1831657242fd4ed79dae475c20991c0a1d31be43b04e87a1d2104c743506d882641b2baed1a521c208e485047138ab21c4a94cc5550db64a62b73c73d06c64d84a0f53db864a4f6a90ac05b2429517e06b945e82730dac09c53b7a76e158a9e4c5f327914cb60b0932cad870034040478980e61e22b47c2572eb95846131825f04ce2c9aa50c0bf2941573608f88e711ca485a603c585180d54eeb69940aa9532d84544837f16a10b1619f8235058a2d3aa4fc0d32f554f3e3588276a65f048c1a696f68c47144c31152c7872e4b1a365c7652b55187e310861f0e121b2a8f7d32f23de463433b918ea65f46448cc8683233940de81b95472a7642ca81bd04720c6083c81b532d81b20c8c9b4934309d25a3a25fd6c316d20e445ac84bf173e4cbc36883bf07820ee49968ba10dde2e542aa8af727b62844bc693cea7b714a405f949f22f61cda996d6c316d20e445ac839315224cbc1378b9d0da22e8439e864926464e4429794a8a40745a483481a7214137a602585092406593a501c5272c2121c6ae68130897f12fcb7344c5817e4d0cb8282ae897f12fc50882fb16b20e541c88a912d6e2da225fca03077212fc548839516b20be457b826f173a17c45c1805b10e112fe501932f077e0ee41b384bf173a09bc57b82f90bee2d645c180d90a4e4cb225fc7190bde1b442f985f115ee2e0c02d8de90a4e042c90a83e1098a02a427d8b95097e10ec415847f092a4f6c5c64a03a65e1b44501985f1421280e28a82fb16b20e541c88a9114062da2c2fc3bf2d86583c5b456c3877e0f04b618ba094071be450196a0a65f5b9c997985eb0c3469c38b919ab0bf0efc1e08ffeb0bb06fc0d9902cadcf0ee41df96e6a65f2e841e083b930ba2e7c39883bf06c22da41c88b59265e284417b8af70c3607bcb7e8b82b0bb0ee4c2e8b5905f20bec57b8a11017e4d0c0f082b8b0bb0e445b483611741616e0a28082b0b31fc442e43e7802a169c20984b907ce5f4c2ff555582be5552bdfc0d502ba51f2a1bc66100e650dc3ad544b8cae5efca25584f82be613ac2bc50f267d34561c8832523fa1c24143928b26561cdc37681230bc23452c2ac39302ae0f42a4fc529064a058405f934307aa45ec0f7949f29d209d2be7d7cf113915e63b58578b0a70bec99d58518ed65482c27c0a102610d063a3811d070e0d02c26c74106c259f2975c73d25d550562869414aee34e9c1d946e3aee21b8ac25c4db08d161261af836b0761611e0b18008808b01149745845a8121682c21c497242161060ac92b4a58b1c24962583f8eca60e2c1ec03b033960ee290983982b215d2c1bc5530a1e4e9c9b6583580d6583ac19c5230ae560c606a92ed817e0cac976582facea2102bf7c00700114b663ff97ef10924b2426992d8b05b0e5c9d6582b87364eb2c14c0e12925609e06582fb01e94ab617992acb04b1be418092aeb04746848349821842643829d7d3af303f2ee4420581d86f65fc49dc51ed89e2138c8f644458932481c22295bb303719442d058198dda16e439854b787ae52dab7fc453099d215e2f0885690ff16cc43f4b2f965e5bfc525487f8972494443f86e6b02f12e4928887f0dc56056c098ff106720cfc7da56ddadba3fe2c09c339067a3edaab5c739033e00e427f45bd885a16f26bfcd7f02d54fce9f983a09dc73b8c7ea956b1de13b8e7718233048a3e9a771cee5045a3b8ac08c09d01655f8e35f82828b6b16d400d816aaa6716ac0b551b1857e5f8a8d4c1a702d540168d490050ade46c29b6c2f326d9188e17995328b7b16f431153458a264d12c07c84125925372c06c02b0101602e08f8152ae6301c4a379730b013059c881549f821e527c08556fb8e065beac03c0b311760fa2057c09d015d601675d841323155ffe134826b16f15ff60058080afdb19fc34291daafd3195cb3a4febab2e02527c8cfeb1f215f8e3e587db2bee15fc14157dda28a1c5c8a857bfa68e119abd9c11d019e0dfc09f40a1825e0282bcdc5a50ba6105434185fcaf1f16a4425977f87ca203c3e6576d83d65d8e082805caec31224604575d84da2d6aba9c4d509ba1072075c51309ba03ac20e5743817e554ab95c11f2c0934661c88d18abf706b4afd52138912) (q (ReplayFast.packedGroup 6 0x21543ef8fc31f6a494c3a781811f7a161438b86e51eaa0a847d886bf0dc221e444087cb0fb6204c9228fa507ca000c00c97e31c8a0aecb2146e5a4a63ef400e86e490ab496c7dc9333080e5d3c7c681a31f6a086c7d781e1039a39147d28019004661e4ba78f8d1f6a086c7d781e31f7a07347d285d324b63ee40f08e45034621547e15251803a494292dd74f1f1a172c92d8e451c3661d292dd8111f665d3c7c6923d03464ccc203925b1f860ab41518f551f6a3ec400a80ed043602747d781cd1f4a008cb0d5811ae9e3e3491e81df30e9496eba78f8d247a496c7d281cd30e9496e2d6974f1f1a48f40d19333080e008cc088f55002a03b40298793107e3ed410d8faf03c63ef438b925aa36302748d858118b5a5d3c7c6923d03464ccc20382a11f6a3ec410d82bf1f5e078c7de87170ba6610c9f15333ae9e3e34c398e4530ea61dc0d181e3039a077c7de8fa51f6616942e9987b1f72172c1f884b730223f0c38b933305423ed47d8874f057e1b9cafb987d8f9621e2999c5cb30223f0c38b83f1269e3d5499980ed14a210542278fbab023172c1f884b71a1e0a8c7aa8fb1002a03b404e981123621e7ac3dd8752e9e3e34c3b81e31f7a07347d285d330e6391401181df1f66068c00c84131f6a21547e19879855a0a8c7aa8fb101da0274b0dc05323621e3242ac4130b4a1c5c3a783e70bfe3d5442d82a110aa586c7d85877ae9e3e34c3b92531f7961dec398e452e9e3e3491e8fb9082661dc1568fc3054e3ed47d9874f03962cd2c3bd8731c8a5d3c7c6923d1f72104c00c8f550dcb48f47dc85af0fbe3f0c25c9251102221f47da874f0dce1b9438b86bf1f660a6c7d85873b0e661d67d7821b1f6961ceba78f8d1c3607842e485cb1f863ee403280e7017e3d5445dcea3003a12e445d587183d609c207fc02d01fe0172b2ac09d2ca961ae40a879300a5613e7c68f9d042a3e4ab6ed6dd2e9f0874ba7584b8ba64702aa8c5ff2aa2014ac21d5c90bfd521e0ef8730a03f407ca439018b067409480d87171fdd60bebe98600917722ec05b582b880e017ac0ed81d30563efc1068ff8b057086c1078fb4b03b3ebc7e982151f9539d625c801d013a39d2bdbc2692f6d5d4eba99344acfb0d74b3e580186f65fc28dbcecb082646dabd2c163306511963df88ad0f762094038865708c95e0e5dd835526715df62928709063a52d2bbcc3f527fd5d1e26980f8ae8b146403257278602597ab73d3f909fd5a3e1bd96e6acf30dec5dc835f2771599608e835f25a152f629494bcac2b0fd42428466a7ff19849ff55afb05e538aa88c4890cc250dc3b0852d2b5d53b629b984aa97b0ccc08952dfab2e4b7aa3dc50d0df214dc2959512a8270304aba53d584ae0bd42c183b4a73f0d7cbbc83b2a71b48940078080a5ab141c953c6db0df24f526bdcd7d1af60afc69c4de98cf61a147094d1d8cb23f525f2d4bd2b152f8e36d92a697bb0c04a268d1c97b34e340784bd38dde4cca5e5c61b30cd15d62429412883f1da4290857481d7107c05480f101e61c5c0754bbf84be4e7a5ddc06f16b52ec6377934e96b70e3c09d4b0b9fd61592551c04d2f4928960aa9830876f0edc5f2494d86de568ca7688ac90e3032418096649093214414243b7876e2f744a6884d101221c45df8b5b2f210ede4248a25076e21c45df815915460324131836306f66074bc886550ffe476409e806900e2610c5e94849876e058c5ee8155154621240358bb0876f21c45df8bbb17b20edc5f1877716163fbc1808a2501aa37a2585c87117b22efc5ee894d109a202417797a0876f0edc58583291bd24b544388bd917760edc58584eb09fa03545129511009a2f2c30d947aaa2321c45ec87731ca94b564388bd9076e2c2c6f484fd09d62efc3b98fef0e6e07bca884de990e22efc5ec8bdd129a21344048bbb10922ec4091948102992f664388bbf17b22d6e1bc8b5a97b31cf41b1826307661ffc964875f0caa57e45e9866116b52eee4388bbf154600245f1826306c62eec5ee85210ae611fc24b837b30022f4a5ddc871177e253442688092cf25e421dbc871177e0d8c1db49538f5e5c9a1dbc871177e09a44248bb112a62f745dd8a2505fa012c1db88030f5e03c40548de917b2142407c9201019205645514de9834621c45df8269144a0bf413c84cb066a442a5ddc8492ece2ec24a9c871177e09a44a6884d10120ecc1db836705fa28949d69679154525362a9977323d64c842878bd917965e0c512484990e22efc5dd894d10e22efc1af884902b205545ee8a250aa6143c4a8c5632e8e2132424c8491545253e17e8de8909304744a68871177e0d7c4a78a2502c62f742a988492e89253e08e8871177e0d7c064826325a125364388bbf06de253455184d997721ffc26c494d90e22efc4a78be312a62f74290857308fe132c5ec83372c2a2894284836f0aaa0d7c3a08951129a5e443ff880110064b24950881d0f5e4fd43af87550eae137c26d86ff0e0218ac36f883b279621645e5804d083a4d1417e85fa92a7253c5f184cb17b215544388bbf06be140c2b1884d1012254c5ddc36b16b5254e4388bbf2d1e0eca4a7c871177e0d7c3a08711129e2894c248bdd26b21b4436d986a929f21c45df8301129e2f6436d977d113e2024438982b177d253e4388bbf06020024551871106be) (ReplayFast.packedGroup 6 0x1f8e1b389270f7a0b1c5ce839516b21c0c9fa88a525420e4c3f18b68897f1ef438887f32e8612fa3f9c92d124e0e4c1ca83670a1a154c3f98b4f09261c0cb4847f3924e154c28687f3125b1ef4163892706ce2e7437c98572e86284a493d697058e2e941c9839506ce249c5b78b5f17361d1c38185032a6d249e3de8ba090d34b2c8f247bd90d24f2c5c483670f7a21a49e5892d058e2e14a1088a5254228144938b80940b0d9c3de8869279624b41638b85284222a4436923708fe125c5bf86570eb124b643493cb083e2e1a434c869058e0e541b3892d076e2d7c502929d16b928169fb86f926aa2832496c2c7140a2e941638a05125e24b43de93b1114e2144434929d17461b6c8f88867142528163de93b1114e21443818afd30a6281494e8ba695fb1ef49d888a7103a214438188690a0a2bf46b585f126760bbc50b852328ea00fc248939b2eee2e4a6b5c41f174d2bf63de8a052761283628285f12f8d28163de8869114a4a84493c5550fc522c69ba939a90d35a5c3de82c7072a2e5c5ab8929124e21a44338a0e90d31c0c9d888a710a2614c94e8b988f7b0b1c1c9839506ce2d3c5b587030f7a0ef43b48b6f16da4fd4453885127962d8c2f88511274a1c6c50386db01aa030c5b347bd87260e545a782c716d6534c29185210a3e281c5b6927516c50b1e163815f82be6142163c15707260b1c3de8b692d2e0e4c1ca836716ce15445b6850d169e1c0c5b7873d30ae244c9539513140e02a4177848f2522149c5b147bdae861ef2061c0c326e11ef6163839506ce12fc4348a17116622c450a95410e8e154c28695130912123c5068a0b2416554c03d87bc90d30e545028ba716be21a42a89697173528161ca836713e261cc5ae49f186ce505225fc39506ce2d645cf8a1130ee2e82163c4bf058e27c41c98b6e858f60c44f88393072a0d9c3b38d6b064a2d7c57e8a170e06032c69282f70f563f943f282c704020cf47d949f187260e541b389f1169e1c0cc2b9831140d27c63b38d6b072a0d9cc188a050e0651fcc2b88a513e24a841b086f10da21d9c6b583250e62595c9299202940b1d9c6b58a0515d6615c02586f51caa35bc03255dfaee6134c9fa44bf8ece12fcaef58778a2a0bec9539875ad2e2e52c39c50f29595d4e1918ffcabbf0c941ea55af890e195cad7425984b257229c4c0cb271155ce1ba80cb268a577c3d55389809a144c179895392a603e292bc26d06ea36c49c4488da4ae10ea445c3f50906195cab99432903f01342f884912676222c446881f0f625d4ac21c4470a9d5f8e38497e2aef301ccbbc57e3863a5f8ac0bc0e102b24892b72c6f906025b94874566d860259b249fc0a9127d60462a58454899b030c26652bfb0024afac03c5230ed6534aa66c0cf299a0b2abf9c37527220bcc9c457e38a421d94bf953b997724ee2bc7c48b2f1d36c6964877d0cae122c6d8578f86f65a0aba7c0d52f555a0e32b846500e253c2b1ec2771fb14d9e1af9366a5f3032c97c561b8e7a0d7c1b795c9a6c21d7aa07c6dd0daa503aa5dc30d297554061fa865700e25404a5845318a62206429a94b0a8c314d440c53258a264c92919c071090a0fd40649461268904fe064806f246604faa11c485284552fe289804d284550ee0ba817303e1138625584e09c6b13e4382943a880b38d420254838e1213faa29c0d9054a0ba218ac071062a600ca4153b58e0e1c1435e94bf0d754bd613794892956185c38382ad2d0521de06588768f071e0c1585233a4664bd29ccc01928a54cce007801101ca58e292dc04d07ea01cc24280972732119a922d85d1ce13ff605f83f680a301449da4f57a1123c8411b90b29eab0b3cb1e4d258a1e2206065877890ff055c1e9487d8246349215ad6db0e9a1b3415a45f98b52103433e83e52fa617e243cc6330d2a502a0a3c1471023561c0414003ae9e000c322984e816b174c0da8027046e4702001c811016a000c10782151fe63f2c7f285cb247a386c0d181e3039a392c7fb8fa90ba6008c2278ff5082a5e6c42c885f0f961e440c682bf1fb60a847ab885581da00540294811816a000c10782152e9e1914c278ff31f96077c91e46e589fe0b5cb86457f8ba615fa370c5cf0bfa21643e58239109515fe2fe95c924690af625c85af013a601a05ac5af0006083c10a974f0c8a613c7e580b50346077c0f081e3039a3f947258ff71f52006420980230ba6514c4068813102a1f2c42f87932bee17fc17d805284e7104c00c978e816b1914ba7984f000608541078fcb24a61f7c7fb8ffd04e63d5c15e8fe505363f6c04e8fe5003a12e42d78fff078e15fc92880b5102115fe206922d1fe90af67fe84b90e2e15fc2038413057a392a2bfc01d0b5e494443f9817102619242bf885f0bf10af67fe871700c20194016802f25da4d3c7d481b5168109ce10a87df1ffa06042c292531fee0a9c1508fe51fb609cc20384131c9602fc03242738d7e1c5c10a820f1f9616bc3728e4b04e6215433a864904f61b847ff83c110f23fc43ed82bc90ab18040da962d1f5109ce35f85af07ae18b40b788590fb620ec15e85cf1fe23fec1398ffe8dcb1c5c2d7801903960f94408881310fa217c37086490c01000eba78f8d2666101c92d8fb900063ecc7da821b1f5e077c37282a71ea9000eba78f8d2666101c92d8fb90b5e))) (q (ReplayFast.packedGroup 6 0x514c08849ad8a521b2c0c289ad1392252c2458b57136623c41b39682935b0cc429481850022003c4d689b3076e23fc245826b13e2237c0ad80d528ea054401f80690cae59d4b9b49f1a4ee515a4d9c3310b3216742c9858b01b21c24aec82ea935b0cc429481850b26003c1b389ad02b60f0c4d980d91a621c24995819d05d20a8c65e49b38022003c1db88df0916515a4d6c367030a16640088593001e26b41db848b28ae237c16386690102195c0398ef0935b0cc42c9800f01b234c438485e9033a0ba41508cbc922b004400788f88d9703940c286cb253a0cdc48a89910e82155c698894100e25ecc4d789890633122c18c46cb81ca1b2c94e8337122b26c447346cb823a03940c28071135e4a7445f8989132203242458741063252c21b4c04d1c710c663df88ad0f76209432b83870632119a072c0e5122a23641b489150d96155c698895886d325e49d48368922b1b2c4bc836901ca061448a835f023a0db44d7930511992456365897906d2061448a835f023a0db42ab8d312b561d9498283b6922b25e41b4811d26451b2e48a80e5119225e41b4920324d10da60c2891511e2039445786cb11ea003c00885571a62237c1b483a5066e16642c997a508fe19a41ce8657200924560c28979135a26cc48a88fa936f0dbc492491586da06144bc89ad13664ebc243891513ad26ce3a0855313660db408e92e093670044007976110824b249d8920311bd26b64bc80e5030a22bc4d68553136e1596ad989b30ac926de08e836d1082476409d8079116526b60728979115e0db44d693ae9367230423f84871a9623324d8c5990b3a4d524d6c185090e2454466496181c24e3248ac185090211fc6a589aa81cb061448a897906de0d7c3a092ad01ca26b44b080c9023a50143f0892a92c31d041b788f10a1e2584bb949ad922a06144bc89ac81cb004400780e511be1bd4b3949ad9136031c4d689af8a424e6a4d6c9ad11ea195c136961a935b0dbc131966492f3167419b859926a9245619b85990b3a24549aa88fa92c3210496495bf11b9253e06594a7276125162549418924b1d1c32b875e922b4bf48ec8841099624544e791eb138924560c285210aae132c97e87bf115a0db409980e70e8e1d7c4928657266627141b680c913ae5f8c4a78914924b1bd41b7875c81cb039c008800f01ca3fac49288df306e23c2492c35f06da047494187e105e6252a484c3db07be1152476c557024604d20c2c185136d230e040922491371c247f54185935e27c4461818512f224249ba89ad12c2225444d889f23b24b2442888092bae4cec4a289b30e1214847f58afd018e23b41bd9801027a0ed4119892492c306144bc89f1118624244b088ed2e3224924b0d375135a1cf42aa927f13621d4436d89b3030a25e44f888c3135e0d7c4b081230a122424963815925f225124d8c18512f227c44619375135a142448489af0e9e26c44d992a72df20d9c1ba88ed3052251293fd375135a155493f97df0db626cc4d8c9af0a4219244d8939b8eca4c9a9bac3db2cb226ba484c9f1118606144bc89af060226cc29082f3128a1c2457e88ed1fd6031c17e89092fc626c4492937191464b0645592b1a512539a4d7c9f1118606144bc85990b3a26bc28789b72ee6210442292c910a2575c4a292b1135a4b04476933b13664b1c9aac74d2e454cee18086f905094b0649289b713e2230c4d7850f2ee6251c42052b193e2230c0c28979135e4ac4476837b261a132c4d952b1830a25e41d489b713e2230c4d7850f2ee6210496495d7128a1cf407092b11366507c1bc8924a563146c384963893e327c44d781632582251495888ed2752583c4b052c193e24b744d752b193e226bc948c15d16bb03549c649f1936e2d744d9818512f25fbc47689f127592d764db818512f22d744a29203875234c25aec3db1ab226b42818b5c970314742644a0d8ab6049c09a4185936e480c4d78b81136628340c29607240626bc5c089b3141a061409192c1170226cc4d69203135e49d62868be2a40706145c089b307b616742c58165240202a49fd86f9209a26b4a928913105a0bbc1b389b11cf71dac1e84185936e2e044d99203128a1bf4008859d05324a4446182fb24ea23b40ab972b135a5e2c4db8b81136626b436d859d0b161bcc901894500220a6494888c30b26003c9c983211212067c02e804b030a39ea948c3db0b3a0c8c6ac80bf272549d69018945019e25845c093e51365480e90189b6899b14742665203a40626bc4b0855325c653244765203a5ba25845c089b311864b8c4768887136d06160c289249fd7155c29096389adf0204bd54b81936e132c4d6929d135e15445c089611ade23b49668945072232bc69888c3256221044a389249adf2e044b0929d135e4b1ca85894511861c0cc2b838b124935aeb6e984e970312c419b8b8111da2f1e2ad8b99823e3d2a5c0d29d2c3a26ba5aec92516b30e2ca564b578e122bf62ad80e12c712836020815711d928162a2853f09fd24b628593bc924f3fac2b047f3819252fa3f1c7d526051ef60a29700858f055c1638393072a249c3de96970fc60edc5a78b5709262f1ca7147e386ce249c3de9697097e0b1ca3f870311564bfc49687f330622e8c3f18b98925b1ef4493836730ad1fce5098a0f0fc7124ca7147bd924e1ef43f1855530e9) (q (ReplayFast.packedGroup 6 0x45644759709095217c48084467830a052447888f50e8e195c4349432829304e40ab800f09c216642ad813902ae4b8c46180e5113e164c007819f08ce5c2c33484bf02920ee4771489f913e04e2461c1390642227e97183370022167414c800f0102055c971818528820d9c25f88c30912227a461c9251295227e37c947b2a21119e09c8157001e230a09cc4671a9e06146ae8b5d113e119c09c8d4f121a147c6b0896111ea09b4b2f830126d222ba6b0c90d113e119c6a7815902c623d46b088ae921b2d74486889f08ce353c4e488f104da25840aa972711912d762338d4f030a357444f84671a9e00440078b5d076e237c26288b51ac309b4b934b5d921a227c2338d4f05ea2d7447a89c9023e056426288cd0a2a032c785934a96bb353c23382f524ae06124dbc2f50769227e44f890d9a9e119c0c284892dad227e2338d4f113e04e43ab88c90602061437c88b188f624aa44fc4670272353cada8d61121a0bfc134965e8eaf0f6c1ee800f0a3e1b2c2538d6e88cf03946a784671396061409c8d2f138247ac42092c90e8e0dbcadf893088cf03940c28d4f0272119c46895b513a64a44bc788f688cf353c07281391a5e27044ed855508ce225444f91d910124bf447b815912c24db44aa446793b60d7c3a083db07be1d5c32284a108a904e609c90051a9e38145ae88b102b203940c289a307ea120c4db8657114e22a43d7882508ce01a491289612522031c4aa88d105e64d12458cb5d02b206144b0929106de568c32b88a711522074412886d22ee22c446051778cae0c04b72925712852d76072899f13a61be4288818507ea05644b083b705ea55cc5ae88cc9c0b40146a780e5030a381447a89d31abb568c45592891ab938166a780e5030a38144d188f707ea120c4db865711522094a754e059a9e061470288eb2b46195c45388a9103a209443688b09c0b353c2cc90050b2619a40729709030a45dc2f88185001e01fc7025177ab4622a44558825251251a446097a508fe131a802cd4f027203942ce83370b321d34b9184b10aae3d2c66884a52f4a04ac80288d1001222ba802c35d200a276c47b82632cf14016bbd88fb11de0dbc94c48c389d6230a09ccd4f01ca04e44a689a29fe30f6c79689489fbb01cc498479b81c2602a09cc79b030a12042858d4f01ca159c426880902725b5c4984f338d621a9c4844f31a1c2449410791a09e5b03142674e0986d659f23cdc0e5139606146a7879b1c121ffc785d2c92b45382607289cb001e24ac040836b2bc60bd44a580d91c125eac4784e09a706273a3cdc48513962324180804d12560dac12b80732f521e6c1da4d6f80ba10d26a7c97901ca26340c288e700e25d02697c5192785334628b93c29163122c28885f107ea22c2365c3db07ba147c25396b288b70134025890682a3149419794b481cb03940a888d901ca061422d8489066e143c2b38841177226c447d40e581ca1b2c0a8818508b6154ca64859d066e16643a684890022003cb9188af23c223fc42088df25923344a8a88f529ba2372668c18509125c8c45791e1108a207400783df0962017c475804d125a33443b38e55025632dc2a74cd191d606141ed85990b2619a447a84a90cae46da072c45b01ca0cdc2cc859d13221d342a994c92e46239a57ed2e322ed27c646c804d1355116e36589cf0d9627c42ce83370b321d34b91845a928b3fc4c098fdc924b06142cc8593001e0b1c03986610ce602040d0894488b7054436588c901ca26040c2800f00fe23c40388d5d08b61efc4a588ad124a0c644e4951500be0da44ce431980e21d1c18c49f18aaa132c4dc49b3819226b6a02892a89c30204a20445b8e0603241c3811d0e8e51a43db87bf115a1d8c22d84cb247e13844dc4925870e1d9ca648925139125167968f33057e3c2a262c0d5135905464a28151098a02fc0b08331066e00442ce82bb0532042cb2282ae898b25140b08331066e00442ce815105760a6429489b309fa035439a84c507464aea4d9c94502c24bb24d6c00f1add25160a886cb01ca06141ed898109121d1c38183811ab225f42818d4e91ff52549d841518a521b2c0728185001e05444c089411a622d5c473807f008e58620a8c5290d960cdc0c285990b26003c47f8151128a34c43848b57135a01fc103867313e212a44d984892b3927c602d861b1bd926ce7048cd11ace195c11f9634928b0d9c19881850b3200442c9800f129612244d983b728ae237c0ad80d5058e19a490a80810cae25124d9c18509120d9c1988011001e1d9c6b08943062a237c0ad92f51a5d054647f86cb030a0044007932d129612244d98d6102a2250c46f8387062926ce0c286cb11fe4cb44a58489066216640088593001e0edc4f888df02b6035433492150cae12a480a49ad8ece522247fc3310a52003c4d687671366054447f80d90e12545499582e700c20a9408848ff8b26003c47f819f15f90546007815b01aa02040a84afd8d96252c0c28011001e01fc46f929b00e212247988f07300606cc0d69736936726b43b383310d960614008800f06ce26cc4a5848915fa13f406a92cf11be0c544a14afd935a26cc365894b06ce06140078afd00c23fae2518d4a95fb122419885290022003c089815b11be0c544a186151bd926ce3b383310a52164c00780d90e1254549958061033a) (ReplayFast.packedGroup 6 0x23ac285830311ba1984b0a877d10825dcc48a4315801e240403f8185060632e46988185062a0c0c007807f10f50c5618188dd122e12241c694db062a195c4918feb125d0c0e038830292030b0c46dc00f01aa05543bcc08128f9159618c8779030a122416188db118e538c420877d23b2154400789610aca01fc45780713006131c77987a706ce2334799965b117d15960c282c311b6231c2a88961258e24042b28907117d258603588af02ae4b1c2b288be91b70f6c46d477986320f6c4b0877911b7031469d477991b65c8c39d82c3001e06143bc8139030a0fd416188db173231a4bba4b9991b62e644804c69909a2024287890718d225644a0979106f2245a634c8450f5e2104065934518d20bcc255897c98d3032c3818830920f1d9c19298548ef3143c244899b1356538c420884525921ebc963894301961de4a5692c316b6241c1b38975133e09bcb2d49618632236c2928feb16ae25845ccc50f030a12242ae85990b26162cb9181570cd21cec3b9856710824b243298bc71732195c8ed4bc7876e4b0c4c44b9996b619244ac496191b63fac480d7230586003c480895587262436040955a9203162c2cc86530aba1dcc8108003069a0d44ac648db801e01fc0c284890aba240402f890d12aa12a4a4e88da92ab12244aa80711c5a01344d597d712452556475804d1c9a39543b386b111ce098c723490d801e017c161807f030a12242ae806b02d223ac026890d0ece0c0c71c490d830a16642c98669095223d432b8eca92030b0c287818509123fac480806b11ea3ddc32b8841060659d2480c59905863fac091800f00fe06141ed858b11b601c43298eef02623ba410d821d1dca3b841568181054e386c9f748db891223d432b84610eb223ea161c0e5030a1224161896b12aa257c4b088450f5e2e6445e890111c6243446d49018a1e14941ed83dd16ae24e40658d251202186c21c803f01e603e405482f32d2a25725ccc18501ca0b0c4b5848912c221043be91d9098e36c44718b5d86ce4eb25adc6570e061d6a4b0cc0912e125562ae81850912101c25480e512d60614007891b010255eca0d42c381ca0614258800f1fd6257c4aa895d058622f402f804d178e03940c2800f00fe238c03880b11c590b0e0c280e509120f6c0078331098a35640b0807f11c62594b0c8071062a15446988ee72fee0b0c49c49559fd6257c13189610a16122426589650aa2255445e852912f2238c9d6972316ae0d9c39d9535127125e64b0884100e21e9a4b0d76112e12556426879d106601cc48d490d8cb6246a47fc07916b5159646c8565116a210496495d688af12e47c043198632115c0b281850b32164c0078931010219cc039954e88af0c642ce858b19a21bcc4ed81850b32164c007898d1262020433980730cc2095c79e8f511e9e3c9c3b7874f0d4e3d3218cc1851fba003c040845711ee0c6446889cb030a1224072896d13b6154c8f08841259223fc32a967491ff276c9bf895511fe055caeb898c91ff23fc7784457830a115c4e548db819201c42448c692f71115e47f8456863306141ed831911ee236c4e584891ab22704a71884128de23fe330893091b70c6447b800f00fe058c498818500e221ee2cc85930ce6553a18cc0e512da003c18c89cb01025efa18cc0e512da542c4c680d50ab60c644aa970b06ea1404a5689da863303944b68149801e04e6040937e81cb052409c80e5030a276c18c89cb0aa621ec47b92e312aa122447f487b8292039418c89cb13b604e40c2811d10f623443f08383126121ee1ed8d5909122704a71884d26861e7401f94b28633052409c80e5066e06142cc859d0962155c43d980713a61d347a59723022e23dc0388319070e04ea43dc14901ca23440c280e5029221ec4e9813902ca4f2c4d184830aae0cdc2cc859d09621d347a59723022e23dc064950090f71c7c09c48698db626e20a4c13910d2052438fc16530a1052638f887b1192052443d81850df251a43df88ad30d224aa43dc1490e3e236c2a9887a91b723641c3930c90d31c7c0a4890d030a21a42438149303e59ea434c86902921c7c46d492580fe01c4779490dad6e233246dd6b7119121a60a480e519a21c7c2ce858b0de621a437c9673118e1b6c46c48c3937a1b6c4eb406399a216742c586f302ca0f6c007900f2a3e5c24c19901b0642018c72a8b2f0826227e36d89aa90d304e438f814902ca06142cc85930cd2408c37c86572ce6233238fc71f029204cc09c81850b32164c007807f0cd201c40b08df31de11c7e09c8149023a04cc0728185001e0e1c03f8cc900e2601c1ed8d590b3a162c4dc86f3139e1b6c1b08f3e829304e40c2814912f21c7cc0388f109120f6c6ac88ef300e23c42a885070e8e1be4a89838511b91c7e4bc88af11f623744bc86f9029204e40c285990b26003c1c280850ce6198403998571ea21dac47844bfa1ba42fc10b904088cf435c85c82172075052619b84b10292155c5cc80e50272052466881850b3216742c9858b11ea23bc47d86f30db6119c47597090be219a432b91d488cf05949e5430380e623720a4c185029223c447a848708ce236c25f88af2cf60c0c2f9850d108a2144270c6f90e3d12fe24383db1ab223bca71884710da195c9e44467829212fc23388ae897f06140a488f111ea121c09c80e502c2)))) (q (q (ReplayFast.packedGroup 6 0x21403180e4847b1214a31406382661c442ce85930b163344379816529761c3c2ab933307b60f7c2cc98510ca611542b480632049059e09c8133010a1c440c2859d0b16003c0b3823d1322260466886f312fa1b6c03f80711ea61dbc25297a51e8e1d5c2428974847b059c09c8085047a5e544e742c3adc25d2211ec139010a611c09c80852f2a5cb446c4167810a1c442ae813902660614007800700fe01c43b88ef281cb02140b3823d05861c4407281650ed90396072897102ce08f409c831503090b0e07281850272059c11e897105860c563b589692fae246a161c59901ca059c0428711030a164c4b5876d0cd2195c66889710e2216742c589650de61b6c811423d81ca257409c8085030a08f44bc8968847b257416188bd060248cc4af875704790b0e29181632f2e08f6bc7896a82cf039411e8167027202140c2896912ba56ac45e8301241248cc4af423d810a04e4003831482cf04e404280e506320b0c11e81390266021438880e5030a16742c5800f00fe0da4a87816712ca25c4379954c86d3257c038800f117a017c1b44319863225a2262c51f29a50b0e16180e5010a25a409c831980820c5609c8133030a003c49242c381ca25ac042871129a6059428f895f2e12552a09cc319027226c20a4c4b11e9504e636582c30632021409c88c9139e05240ab92e3263a252c27586fd05f64f0c4dc978b06325a540a4c1390586273c04286cb119214544c083010292252c37e8315098a26e46018284898b273c1ed84cf0da2300c92543159192252c37e89810602273c0549525018a26e20a4c149063104e618c800f02720c6409386cb010a1c440c2831509d60564262983911da4f0c2b9873b08fe1dbcaaa920100d202a441188d912b2275c4e285150cae12aca3283f5279626aa411c8231162227c41688c6916320b44a4489f8a2a0bec32b944b2ada0fd49e5856090471be41db88c3137a233417d855526b515e636d956e898b0c6418a815909d65e5a18ac31902b20c5418c44a79046229c44542c38632129c262808501ca15e416188bd12be4b8cac1893891371bf4065883090934c0415684c88ec70a8415184ce8af30b0c04280e5117a25c4697896525c653bc49c44a78632129c072895d030a021428687630ac6210496485788ec7154c4b846cb898a0c622bcc6f90aca246a253c4a72e461cec04293c309d614340c2800f091202042b3980b10820d9c964941e894f021428681850b3216742c9858b141a1cec37c85790d9627142a884a712651b2e04286f9141a1cec28681850aa61b2c49484a786f2129a365ca0d0e761b2a2bcc0850b3a1c442c586f30aba1dc44be89910db615e448f46cb810a1b6c2a986f90a1a158ca0a9359108a0e9c4244579830a16642c986610ce6477a2b2c66106f21d822b0c89f1335129e24495128633021418c88f10a1a061447d85530912158442092c9120250d2230c287061a4e4a18cc8fb19a2021418c88e701ca238c0c288ef0db6141c2ce87110b161bcc476873b08c22404ab644618022003c17a830111be4d7c457431981ca238c0428cd102ca23bc90088fb0a0e02a448986f9105a0d9ca9188f505de39ea11ec51f07b60f7400785790d96129c21a816700b9021618c823d253a0214230823d030a0c642cc89af0b2619a447d88f511ce195c1b188fb11ea16642c586530c924672042c085047a118418c81850b32164c00785650ec61d944c486690cae01fc038848b1e891d8e2b28185010a01c4007846100fe08f418c89af030a16642c989890cd2195c7a8456586324a7411e4085863208f42b28085135e275a042c73d06f608f418c80851136031c0c28071027a1efc456875f135e37ca2b2d78f0309021618c823d030a00440078085135e5e3cb4943a989165a0a042c373019e061404289352bae22ac9448cce810b003c2c981a108c202141b983a5030a166403c83a90732081c7838f11047219cc7a143a9830a01e41b983a5001e164c0d08461010a08f42cc867307423d0c783823911da488c788423d916208f41d4898101ca25a42b2873d08c223c40c288b506ce0e44495894b00f2033c38194070ec522d611e88b108c223c40c285990b26003c03f8071125619cc1c78f42916308f40c286611255159611e89ce875308f423088f1063206142b289cf06f61cf41d48d31136623222b2c8f11296033c1bd89cf0e7a26b2232c48b08c9118611e80e508c225a42b288db119115962b2823d08c203944b48319030a4b1c4a5870305e622c2230c1590aca0c644d8852116ae06142cc8593024e118448a86750cd2003c9e5805f0cae09b424583db201a394c4b088b511820dd42098db127392586026894312ab0bcc92b4915922a48a44eb4915874a1cf491483b7119a2f1c17980cb25924d2c26585091379159618c8565253a24542908b5701ca06144ae89411312122c4c888ed0e762d6c32b97cd11512456290983e8acb08f44c08157047a03942b28968921b59d4bf34907838e070472d49018cc2237243dc84d0f3a02423bcc5a928211596007895488c3035418ac00f0ef10c0e1b892fa8587003c1c98157121908f618c82c30aca0c540358901062a061418188f50cae05840c284890aba23d423083db11ce09b46ac868d0d1623bc2f7864529c6242442684a90f3a08f46f643039fd6) (q (ReplayFast.packedGroup 6 0x35946778d51077e1a7c13b462183de09c2140c7c9107e1f1c3c881a7095e113c6b286211ad256e4adb8c93080e005c01187570501188625784531ada174c34185fd0bf6101c38b948d1ae915ee2d8857a800b00142d8c5b70b62358c2298d6c800b00143e687c30af746a400d828199ba09fe0978cee800b357c16081a7095e00143ed87c104fe4f8c0c68d690af646a400f80171ac656e4649427f834e12bc0008023235254cc64985b71ad256e46b140059ab6357c16084ef05de13c40c182eb034e151c2a284b3096a0d6414c8d55067209fc14080050c4125961e58d7687c712c425a83e292c309c413b81ef1ad216ac0d38d7f1ae21a746bb495d926a34b410a8d16926b08741088d6c926733840768ca29263337c0768c969253138cb6849238bae57b4331d4a30cc511c68d8878c88db47ac56e431b88ea051c2384103877e05141d08103028a616c236831b0ade23f434e89230a92561a491c103024623f434e814530b60efc2388c9f29a211d2235c5850b0e19aa18dc103028a0efc0b487710a520c7c05f80d9028a24c2169cdf508263802081c145077e0e84c2d892302060efc16942d1895e153a081c2d1028a0efc0b4831b020624a492c42d1877e051449182d102d203641cf812330b611ac2ac854f09c624ca168c3bf05a209c2236c145077e0e7a168c145077e0b440ef81cd08da13a427582e906920e7a236c2d103be0514491985b077e09dc24f816901b211b248fc00f00f911b6499816885a3616c491846d123e257449a82d103ea0b7c1708a04926b051449183bf09d213ac2b58169063624d41cf495d924605141df985b00562574083814530b60efc491802b12ba040406c976d126125760b4849b00bd0b4e24f827685a30b441698a0492571e9c4204929828a0efc1d0985b1246127c0b480d9073e11ac2ac8271063624c409184e309d224d42a74923828a0efc1cf83a1124624ac0b4857109d213ac1438928926b0d24494492b828a0efc1d0839f050e24aa238c55909da11c42a7492b828a0efc1d0892312560364499c0bf12635c04088492b81b205142748929af120ba2491c3bf028a0e841878270923f0514c2d88fd0d5e1a6448dc4412b0d245e005807c91fb0efc13b48dd9ed63a3c07690d086970d341a5482d80de5ec206ac04101aa1264416892b01aa237447e89311a96123c49148fd8b3216742c9858b126620b4495850d00820f741ef84750caa24a246ec5990b3a164c2c5893301aa20b449588fd123e01041ee83df08ea195423b80690e7a24bc4988d4b124655dc42092c90f4e575c3af88dd122e0d9c1b780e1258a246a497c5530a1a54f4a1a48fd81aa01041ee83df08ea1954416892b11fa248c6a589310a1a24d4494d773259650d247ec82d125623f406a804107ba0f7c23a8655091e5dd480b88410ece4b2449a9435126123f60ab88c6905b035441688c1808222ce24f9402905b010406a893107ba0f7c24f84750caa24d439e9435114a4a8441689290db615543a8864511dd20b602080d512620f741ef849f08ea195449a9435114e1ebc42883db287a4134ae5902f0ed61b4405488b317ba247a06ac04101aa0f741ef85990b2619ac24b8474829b104c76440d581aa1344497892b029a248c460884d0f3a23c403482c7275a22cc133883289a3003c03e88f0829b24bc13380d5125e003c0a6893111e201f4292892b09260f6c1ee82c725c6055ca2093ad122e01a445991e5108a21343d7879d1a4a025c5b288fc829b0354495892f092659ec422884d10a21e7447883db001e01a403e8097058e4b8c08f8157007e4eb40a689172ab25cfc45940d5925624bc24980d512ba24c206ac0d5125224bc49584d112462304426879d12960f6c6ac88f1116601a441940d5925e24ac48f84d112462304426879d1296124c06a44d19256247c49784cb125247ac426879d1256124c268804081ab1544478800f00d201f404b882d106600fc47e88b301aa0554a5e495d925659ec426879d129623c403480949297252c4c4825b123d252e1368257125d25261bd92d89273585ca5449258a26473248ac515304d24062d98e74847b144c11e487f872621fa47dc15528bd23d62d99250918f0f7c46348b581c622d2478ce2b008123be845804091db1444a0648e781965afa46dc30f2701065ec2f8196898f122c26348cd819e5bea463d6b5008123062859612916b016494a475b8eb622c69a39614913f0474a67886987064cc2416d2df2641208e08e855306be58da3abc0ed00a51d0e33c83b68d971b2c3a19205038e071473b47438d9639bc84381c921251b2e3658743035e06c475447438d963a440db91108d9706b40da81b31d3515a6384876c86d30da485682331e110da6116822b1e990c668469147048a3c9218ac3151f5a089c7d24315845a08847e04185a0063f847df82c51f55059e5608abb0db62afa09cc37925d5039627c9866810b0e3ca02406390d2273a020c16701ca04e40998085030a003c031831500fe01044e788c901921be439e91fb125501062868041240202a418c8be306d2581c4634369af0e21143d78041240202a42868be30e2216742c593fb0e86609c1778ff1266e0e441e88f330ed90c66286871111b201c4244823d1dd63bcc4d584a30ed90c5607281612c1d018e07297670272) (ReplayFast.packedGroup 6 0x26b61c18ba6933714342818c80932305748814989804e174c11591c092fb4224122912092f3125c220944492e336149fa496992d219ec3438e0692d338643408e0292cb0ca4ad64961871a29c249ac4b3095e1bca480c4b3095e44a247ac10500c9062611681888fdb1fb470747ef99ce387425c8df88fdb387438b8dba861708b41854757857e0eda373c74f1c2917fe0bb84b3096218e42e285a08b8706c449a45b3839e3d522d8c7f10f9d08a611495fa88e318cca0543e788de575219cc5cf0b4e071c38b8ebc861706b415f81898bae0622140c56f0ee109fe3a78ca282b75f4c2fe400584fe356c18583630616056c66e8d5b050235440028d170a8e1514257821b06c235b42298d6306720a6c154835b1aea12e45f643399ab60c2c0ad80051a2e0d8466e85470a8a13c42718d5707ce35a4b228c93022203b419c85b114550f9e1408d511ab6056c10d8d6d08a613b427185ef07ce11c4228843288e311c40d182811aa2001468b817307c633040e88d37126a1f344078d5b043635b42298d630b6610343ab45b3850235446ad815b000a345c10d8d6d08a6358c185836119ba151c2a28be911ea16c61ad82a31ae90f9e2f78d5719ba13c42718c9302220af407685b114750c2e6ad82811aa20f9c66e80051a2e114c6b1830b05360aa46aa89011ae90c2e0028d172b3e056c6ad82811aa213bc2788d57075a0c2c1518d550b66074469b82e9057e2f0a2d9ccdd02b6356c1408d511aae0eb427884e3192604440768a468617356c1408d511aae0eb425784531ac6001468b959f02b6337427884e31aea1fb425c85b3147e04440d182811aa2001468b817307c659140e88cc11ad234dc38b893530fa1b9a0adccdd000a345c18582a31aea170c2ff87ed0fde358c25c8173095e13c42718a63022245fc0ad83e315ba33040378b9a8fdf356c1408d5108a60f9a3f6cd571ab60a046a883e7050235440028d1702e603b464983e31982022c3abc4511ac917fe6ba85c31aae356c0028d170a8e151425784ef09c61d3c6b68d772b3e114c6b184b9067203b46498cef03d20f0c6b4873506c20d6438b8c0e8673356c3a78d6d08a622ec6b1430b99ba170c6ab83a5050235440028d1702e612cc2578d550bfe068c19c93930e220c2c3f687ef0f961e84057801519260f8c0e881e9198234dc49a8d688673068c2e18d571ab60a046a880051a2e05cc0768c9319de0f8c0e881e9198234dc6b482bf126a1f3492483390ef517fe2e180052d46345a2e1c32108e30a046a88d5b000a345cacf83e7843635b219cc3390b86357a1d5c4f109c6574a15ec4ed09c60f9c21c4281800a345c14087df12c2324c0028d1705020ab466e8015034607340ef81e31a6e355c6b480230ba60af46b184130eae1e343e5818d057e0a8c6aa42bd8046001468b82ad19ba00542579255080e0a8c3ab84711aa90a064b080051a2e12bc27684e31aea0af414081a3039a077c0f18d371aae35a42d38717075649541f3c44f08750eae6b485d31926008c0028d171ac6104c2ff88590f96063415f82a11aa90a060028d171aea324c27684ef09c648f415381811ac6355c2df8d690e6a10e438b81cb05010af60028d170756355c0ef82bd24a635a215eccdd000a345c1d58d5703be48f46b184b912c2324c00a83e701ce567c6b6829b057a35521f3c4ed09c625842f78439192612bc59743ab92c2324c66e8015000a345c25784f109c60bbc07681110756068c0e681e31a6e35a401185d30b4e1c5c1f38d6324aa101caa843ab92c2324c07680051a2e12bc91e8d63097227f40d981cb1a6e0eac6b4496192c2355c0028d1703c213bc2718969055a35d470d96450b0a17146b487351ab635b438b874f12ca2d324b4ccdd12c2355c0028d1703c212bc27784e31c36591491e85850b9235a46b18d750e6a12e438b8b4112cb06d4b168d3692c3001468b81e1055235d41538cdd1c3648f42e2829b1ac635b46ad8d550e9e240249ac5d32a551f1e2d581ab0ba617f23e1c40700c915ee1169316800b00142bd82771aee15ec3538934800b15ec0028d57078a33ba2e1c3c31aed00162bd87c712c2356c2a184ed000a0e9c6778d5f1aee040c9e78476800b001469b87c31ae257fc64985e702ea0bbc25984b109da13bc27189350c6616842dc85c10b8635a46ba87351ac610e438b8413184d24d649a8d5a92c325846bb466d8c6619b24b0c7c319fe35c23e1c6551ab6001469b87c70f86357c1d38d7712e225844b28d6916e607042e7865715de075c4b449718a8613b49e784748f8719542a184ed0f861f1c6bb80051a6e0bbc0bd89611ad2173c4b289710cae25a401781d72c560b6415795a119dd25a60e085ab12d2356a4b8cd690382001469b8af303ae33bc6498103198202246b286b10ade1dca4b2c9611ad2173c0e085ab1ab6001469b86610cb225940eb89699926005ca9987c9107e17f420a84131aca358c226893492cb07046ad8b370d4e24d24b0c0051a6e17840ec86ad2c5a324c0df96272c491f0e3e1847c8f8f259467745b1882610546b1844f1ac90a062098b32800b16c400282810af61f0e0818cee8af715ec6ad428199de356c140857b842e3542140c7c30af60a046b1801f198200141df89608f87069c2bd82811ac6007c6608d7f1ae200146498089010e))) (q (ReplayFast.packedGroup 6 0x105e25385f1082d46c6026804b163d3d3e7a786590cae2dca7a7d781185d20a64148bea9c6b0f1c1e28ffe9b631dac9a64d2b8cc2546a68cc37906ea2baa62dc5f718b5264638b911c92cb11ac4bc48ed84ae2be2346c4830be21a320aec15d0a4623b249ac6130942530c44649019dd21152476d7970ede2642445c3671b611a3632b868d10d61df4964888a9047013402789f486db0db4411489b871a5332441c30f1a31205e376896485e30e94178423f8cfa08fa3f9c1b72f351b3e3a486ce8fd3170449a44718d2611c22ddc5bb1201066601a819881d7144407547e582c24f6a222c44108891ec624888ec8dc306dc37047a98e0e38d2362c37927a9197e28a889a881706cc8d8423f847e34aa0a3c54b028d0b2e24287f284a709b47a74025a58614cc37c83750ec20c041da80cb0a2a094c2b2865f045a0b2c3f487e50f62205c44186c5004a594cb2e840b0b4e1ea28efc45923b7091449151d5acda2dba4ecc9d9152a01cc569503380e640ca8e6c04d090a02628e0c28d024940ce330837904ae40dc81995c90ffe136c29b970ea36f0a1c9e84f478cc23d1a8d4ca6f05e62f9a764c3dd07be3b228bfc42100c1038e071819105d139260258e48a2ef2f849d48c16880b0dd42025159affa47da806c379201944a602582fd01f1444634f9194a21b487cc2251038e0e4c5490f9408a15b4abc1d884df09a64e3a849c70906261cd2845c4770081421e3ea8652a1030de41b78b6c905f20bc158504f86de0dec559504b86f64ee2822d3152ba13eb67d682eaa00b0de4802503f86e2033281bc379019940ce9b08564a05319cc359502585fa4e2a7aac3791ea9408e1bc86610aca53b4adf500d84ae2f1a802c3a506ea55145424ff19f5a0ba27f0c36f2ca139de1798e769fbb11fc04b4f438cde020c3308f428d17122c32b8db10d1520be41782ae9f7f125c9f34fad89fe17acc1e4f8d86f2284a7bbd3eb0d1d3d561b78b689017202c25d42598cb20de439e82589ea719641bc82589ea33c8498590b292fb25f479045f98b9e17e27a7c25715252d0e5a18c1316862fec5a1848318093d361ba93889e971d1cae44f4780e6585226bc2f509ad319e24884a7103a1454026937c84b70fd412d470b8e160b9a5c5cf4718ce19645c54f478cc2195c5cb4f458a92152c1ab4f33a5160eda458d8690cc201cc45849a797760d544d34f2784ce3f523c4c67d2239096e12d87889c33143470c4f119772210493c8f7686d70dac0664f0b863e1c24a9849c393865462784c02b2d753c1e9658c089de7505c9738f769ddf12246334ee98c9e606a773d28524953b862df85c90e693b2e07d8d689d9311f40204ec789465c7a75fc76d079d3af627e84eb0652185c39a4ea996b22a3a73dd12507923f2a73bc3750a1e0ec471592ac9ceb603c8f24e6f8a1e4b0c17984050196229c45587af25fe5ebc07c4e2d871e1964bf84e2b8a5a4e9a70ccf7725a64432664c1590aed2d5e30b8b56938709b44e146e3819e33222d6c73d304a154c28792a92ee64cfc42088430dfe1c0496492a10ebe5f7c2d6862b0dc532e6330875a89ab251c42095df2ee622ac26a92b0880b4b0c17993ba81cb128c07242e199722d3216fc2df05c2101270ac2d705aa1012703c38f00f24ffa485c6592c6124160b981752afa10dc4308905091e242a702d5cb089e50f2701c1ab2121380675d90690386466a6bbc50f276d04d60208559026935d610590de88cf119c6bb82111ae935de6bb905e9beb0c84acf4df3842242da6f6c4e709d217b26c2d0dd04663c3a6bbc467041a412a6bad0d70416446a6b7cd6f1ae335c410882171f5d35c67c7820d1f1935be7c98d6d9f6a082c7e54d69ad7a35a4b8e91249ad354e410690529acb0f741ef84750081358e81b8d631aca083410d903e9acb413c10a90329ac740dcaa3821d2c1935860f392529abf0a347634aa1add62a84b628aae9abb48e423a4d5b9ab64154865820b2215356e6ad90b1042e40d26adc211041a41126abc6b90bb61af26aad027205208348164d519aa2420c10590889aa3085c10890809a9f03243d94d3b9a765b1c1c28a90845708ac8414d4b80063fb269dd6c7155d34de0018fbe9a631104add4d2f89e213bc1734d25a032402c20690129a2f1614a164cff82460d62677c4970aed337608780d311c1333e0268a7899934b0450d4cc18bd658b265ccb4b0be22cd24dcc2af11c204c400593a08d1721ac3454945928a60544dc833b1f61324ec3195e698d331a4575838115d931a61c2838b15fd2586b11896115d520f606b883c8d9f0a3c3674c0380e64ffa5f1c5730aee14843b740e5a9d218540724bdda75a281a196c32d2b26042a45bc84510a2210c301850b116e104c38d487b90f6538a172c5550e7a0c0437c86db05ca0a125e3c3b317331ffc4038915a5924bfcaef48e78f5e239c054891496cb4d849fb4b5b8cf21a047e94939ac2e24e45ad837d07122aa25add4f315350bc65948ebf05fa0bc45134b578ece52ac13793b50e6d2cde59b808b011a38b259bce4701123b92594cb2913ee3afc5004b29966e2c0417d8b28966f0bcc75f8b0c95771a6434f843a941b0de41bd8a8a889b171470d844d24aa48f40f1843a93fb124c57c45dfa9ae177c281850914cd26e6c0a8fda936746048ab833f21c1) (q (ReplayFast.packedGroup 6 0x60bc9cc4891805a2242112c2251ead4b161078e80a563386cb2285c90e614aa628d852524a9187e01c861ea4db5aec25452458a4a01928d3c2bf1b4924ce4998daea33758ec9719788a317432c8b1821320a946164d9926ca12346149229090a30b46140d4985d20a9461672f81a71d49455e22095c2a223058495e5061877e35aa7dfc12f1ad5336e66d8fbf22c2069c8305065a0ca084c86e509fa13e461420a8eaea13f10342078eb2a0bf397c75a82131d013efe7df8cda95ef2bdc8c7505da1a64174109917c9f7f06d40d590548337066c753c585030138feb34819a95eb2bd484e4e01905a2a5a6c2c1030261347e77b82131e1d336e84d902d0382424257bd0d70426417a57ad02d0426420a579c0891e4123b69298181064a539212ac8ed04aa5ffa476c8ed164d2bbe131824f04be2bba538c16924291fce2e587f293ef16142c392070ce526ce2ad96e692474fe4912422ba7f2054a112c2251e1e08847824225844a08aa1f4c3e91d62022c718485386a21b3414c484f863a516a41bc88905d120367df84e72b2900ce03f80331c7d1fce26583f08f8f427c84b84b91ebd00ce019807e8f7b02347fa46d3828a05a234fcddf1b8e12e46704663a36227da326ca7115ee2bccb568af48b67361411382251e7910960178424899b133472f81c920c113360de81bb1d6511668be87bd1ff110be2db801f07ca5f4c3e3441184020814bc481271d4d0fa604680871e6d08fe2eb86632c0508de095854e833f05dc90f93d682df03b4057415b82de056c1f486330d2a11ac329416f87d2056c8d0823f2336169491c90e102de18b40cf9069046e068c3ef923d234e462c1eb84111d7657fc85085d3085d10460d1923d231606dc0e59399214245a440685b3054e0a6c3ed8f8322ae26ccb2a4237833e41a491c90e10b4a08dc75d95ff03c2428491e918b04e209d433a869f232a10342bf8f412e0261bcb6a4237833e41a420890a1046e46543f9845910b645a440781df273248f48c54237a4724384227918b04e608dc2138f4088b3008c2e987f3082a216442f87cb0f2257dc42a82bf1f060a848ab44278d3e6192208c1cd229a3d04044911104e908fe1f4815b23423504834819fa47260820adc3e9234a067c11f92bb1d7610448cd8427214206dc2e78ebb08a2114c8ca918b300a19f42d4815b2731109e1f4819f19b608fa208c3e91a8208fe0cf91a520d210448cd823f214211442298427232a462c409867d081a217c3e344278b56114422991952316007c958423fa34a10448cd85cf20d216ac0cf83e9084e43842288453232a462c33e801f081a0f944068813109e217c11f85fd1e8211647004411a0d2067c8d283e90d46104485084272eba114422991952316133475d81ef04e913362db801f0352008c207977f2bc1109e07d819e882316e43518de31bca49bc0ec85e11e8211448ca80891d76109c68f95cf01b2187a0cfd1a507d246843158411124643840b7821320d23504b8281e11c36466c8d3923d0b0a168c2e7918b07ae067cb16842f2141067e8c583d7234246948cd8677234e067c850975d0c9a008401380611e825f14040419f805e573c030819f26d613349d18b3e885f06d48b482a7053610bc7c1464d82da19dc2e7862b2bc2612c3e68853106e1b4c3264411a34a468431583e91d764aa449190e102de35048cd85a50b9e19dc962918b300a104400c94b70346072c3ef9169234e0a6c35f9156a58b35048cd923d089e07348ca90a1255b105437052a9a0d2468410990e1124737946f1811488233aec208918a88b3075c01580812f8a58a2217d1571d461afca8443e9885e4654954919b1246116495683e9224a1a24229959f2316068c0e885a9081a428491c85d321c217f496292df90b2216c3e5880f03164b6600083e4a5534ab47668459885e465495683e9224a46946b286811d9605cc2e296450302466c0d181d1214208b407d90e10c62114c22c918b1e8216a4206802b2be2004c05e885b28da3e0a3c3d7d32be110be22892ac83bb077442b43e987d23aec892845125510fa68d08923224a3cc475d92a9089e10bc8c585af1d760fa48cd81c9082360149cc97d325950fa6315867b003216bc1eb92531ac2074c8b490a102da15ec2eb87cd0fa61e1c42987a1101e19341f283e90dae10442aa91a710160a8c07680af22ad248e76592d88dcb00d4040445988b2248a217d23923490b5e16b84fe884b03fc0308425085e1b9296cd1a1224a0864834419d8b0a0672965c6772bdd4b1611282211e8242840e8914ca577171470d52b1881a0f92957c2c127c54ab66f18de5022a3cc2954c08d23293f8e7f18ab6a54f0e5ca38529b89722cba94ad8052335481632c9204999f333c4f2804f13b9333e0258ccea5234a440379632a5232ae40398a88a50b0cd48b45283982a07f45cf527fa4fe4a0c1b7882315554a0e8d889e2a4ff0dec8d88387145549e693c8abd06de2ac293cc37b070e2fc293bc11d2e4149a691d8ea6a4b31694c2541858006061292bcab527622a9a928c5890b2e194a925c6410e9948fe001901ca4532fb45f986db17e948560018ff8a40b195c5c65203871651fa8fbc38f11fe1984a704d2b871e01e469551e180de3d02263c2352165129e1c6931288cb119432b94b1098e137c41288a928a1) (ReplayFast.packedGroup 6 0x12242879675245514ae2448379121a14b42958c0309b650da49fd7492df2229c36887af127e5cf28e7d79d246d472691b80c52f3912061fa84810a1603249ee95b0a0cf092c8338e6ca1bf086c10790d921be1c5c865507f9e62083410d9100a087608c8e4907f042a410a8e4c211043a44028a1c48b090a30928a0c6770cf2471a89ccc8b192a0d141045137a26e44d489f8679228144de89b86830cfa451a89bd139226d39b673686810d0e473a833c67f0d12472277ac2151de90946128865903fa53741c293849ee344bc7b884b922853f4e8338217043a3f4a833cf8f04363e726bad12320ce08046ba543fa9a2488c2a744ad869e12b2424d23d1091157e324855ea8671cf494751f3874647caa16c5530e7a22743a842f785ee21da66cc06f19b14d369a68a12a853124489e541f87b601042378454a837055c4f6496b8bea319243ac8c701aa25ac23f8874a8330e1cb4d4e0787ea12147035411946a5036a6489ea8ef3244c52f441d883a1de420c4f0789261cf47839338954f001c55348e7871a239a9f8c38927e2505a657ccaf15d1239e47394caa4d349a41035277a4ee593aa04c6832239501e30597eaa80b38a46fe84b919d1500e7a2861f06a54ffe02c96caa7e3239c3dc528d87ba0f7c020891f2e0d1bf615c80a305610b2637e884529fe0b228bbc525251945ce38385252fc941ee8bb8ae29da741ec8b981bf1da5390e5348e4315c50e2e1c5838d15214fb65b4806f155d4fae2209706a7c728dc00389e0a6d750fc4404f1194723c444f74e43ad6e321a0ddd36b0376390c0e48f9a8af3549c1db45078a0e15e298cc73d0df25bca92dc509097521de067838d26324ca23f5c87707161faca3f41bba6d606f40dd8e4ea037406c1e483c52289406e92d901a995f5f6c537461f81f6115228dc30d07220a1c1718caf095e1bbc28d861f056114162b188410a0a2ee49c88bb28a0b2acc2828aa4a7bf53ec1db53db870a2a4a9eac5f305f245ca260d59309814f4e37682b8a7a3099c5bc53c986ce02a4489490d80e624329cbc24b124d4cf62448c2ea59705e49cb40c38186042c965800b11c206042c4829927254c1e18a9306a597043c2938060a27319dc89c52ad82f216340b9859f0de60ac2946c70727bd2436244866112191c2e145870a9cf761848b44e35a47a1d8a520ce351cf50b26422885105f64e942f782c89447288c52044258cfa4ab20edc1db084939be1ba8e6e90c70bf443151038b4a4b2a6aac1d129ed3376b108cbc937313bc88144d7a40226e2012c4d700492d5e9468cdc86370c6c23c432f865e2d5a482c47f120935466a88d54931306c44c452939436287292dc3c71fa10f4e1e683d3064a1db2801c37b25252efeacb8bbe9c13000c80147f78cc2496a3dbc74728d204743db87f71c113e561058f9492930dec4a45337983a001c55a4505a67a4ec222ec505019e1c0c255845d27d924568068a068d77179c35d489d912a245444e453d86de4cda22ec0cf0956047428283f5103214f43dc845d2f654a4e1d989498ffe25248ec92c90a5e14b4949446d89964bfc23653c78402000a9dec4cb146d4eee5128a32a77321a45ce53b786521bb4a6f53b58a0615444a853af85e6423a9d3c5032c3d4e8e50b93a1870627ba9cdc5532735146e377851b21254e76374944284b7120c12d539baf9e558a9c7d1d9282e2dba1bfc37f023a01bc9c7984ca6671244be54869823a21a4b5847b180064082075c491009a214440e87af01d61ec28d8c1eb0e6d198e33191b126653d2e7a58c28a71f4f4cbd94f4b9e96291a0b7c01502dd4e361ba83b6a70761045f3534b84ee4512435c657269621ac3ac4f4b988e30cc1658ac08a630dbc7a542cb87ea121428a80c900e248cc16594290e2a14c2458c6f9116146de18791b6a70300c491346c3a2f21b0c41b4d7f803e35fa1a1c74706854df69be800f00bd4df602f800d0056248a9baca430eca29127ebcfd70e2e3f42431c0e710c60bdc5e0536d8b0e55a29b5ce471fa2070c7c753618e8e5d5299bc387266d4c4698889eca6bf01345655311870e28da968c64904ca5e64968852f2621392617e8e48a6b70c7c9e353598922013413b8e98a6af03848bc958502954d562c785910e994d363308a56a697122cbf4473f86de1cfa99dc4a511de1a4c6b25337870a2a22990ce471f9a104c7e8480b8e065154aeb473fa6c2568a37dc5070db6155440546f786025e8440187af10a2200495086030a2a1b6c2aa9357050a4c84a26875302fa02b437d86f70e7e4d1432594b6a667013c51d533190c62ca2995c159292613ac2b953218aaa5c52695cd2b14794c5e0ac93f10ae540de4a387ff206d4c4e14880a6a61b000c7284cf999f22dea985cab90cc22a22982c04b009e294297cd7d91401225e2aa86db0a0e225a967c5b10609493684f92f885af18cc92642d585aa0b5a5ded819262a4b3a520ca4105f62ef2980c3f725ed4bee86a8f650972437a97cd18d1d62104c8c152f580ca017429280310865422e1ee83df211545860d681b122c14bae27881109ea35f1403f4af3a54a521230fc1d30b7e187cb2b45b38b663d42266c4cd208e3a4c0e1911c87d30fa45798e929a8f074c218968c8c3f17846a3803b0c3d4b9e79d820f1e1d4b860268e4a95e72bcc88d4f578826)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6c410d91709187230c85481c72129230e10d88bd841e420a45bc215216d22be0da908c90ff14a439a487589de13d492f48399b0e4f3466f47b5a20a3dac25c90ee8da716dc00f81c1081a4d04a99461d801e55922f8c4ef0e65167649487328b33139427a87328b2728347f1458b839a06022b0d6cd14d1127e7ff8fa304223f1222dcd271a52153a1efc00320250f76384839a87b70dc448c414988a215ca09ac1592aa5035628783031c561012020c7ff100e476497f95bd0279004600781770025003e0078011008203546b2859908a208144d840d591e201041ef85990b16194ca0f4063860259c2020c06311e2247c08f96050082156403183dd11e20f6c48f811f029249c41ef84991aba0044668902f001e1b4c6b4876328050046031813519a21dc4007c01100c604d41ed85990b26162c0078d592786334446188c90a32267443f805f0ca618746f7804d1da1004622d806307b635642b08011115e001c06a850d1e5a581c36883d31179004603193c301aa158424f884510a2116c28683db0022003c79686d123e20f4c2ce88df2516238a2cec0d508b6018c2b0849f108a16742a980072c0e03ac43f88748b3b018c9e1851908b614341ed88eb000e3cb4b0386d107a6257a2b0d69700c5127e06a978708b5035603193c30a3226acbba806307b6356446c8011001e210424f895925c623e4964845b1fbe035224fc063278614644d583db1ab22364ac1845b826a276c03183db1ab24f0c66888d10a0214644e585531e5a1b4424f898d2ee6210c95092f112da581c22d8168893f0f6c0318f2d0da204d466889cb278614044ed969711ee0f4c4b6806b2c0d0f4e1b0939a80c7018c2cc858b11de194c020849f26763324463409386f24fda031c0630f6a04d404980d507a627044ed898d0a060de41b1895087a7035412780410be212646b289090d221a541ed83df0c3e024c09a87710b3a162c37983d3227a451489997dd081a44542b08d69086e07940c045f18b32162c32985f08f6b15442a989c48be304d404987770082164c2c58839116e242424a861d125617c44ed87b5131924ae4a5934a907304d404987770b3a162c379894b1071018e09a80930b3a162c37989cb139e018c49589c90eee252432491dc929324ac2c585990ca524ae04981351396018c4c0804107b6481c06a824d07a704d4049859d0b161bcc49583d322a124ae09a87708127024c46181351396018c2ce858b0de601042cc859310fe194c484849523a1230e4e7864910fe2722049c87f125604d43b685990b16194c2ce81350de601041ed8593001e242423f84950c3a024c8ee91bf23a622dc2f889c1134612e42098f8b1daa02fc02f45f18be2158245bc1351186274a049c1350c92274c4de899f0df224bc46194e3116e1954421884d1d924a843ce80690de2086c04949438e2e45224a0c50316b124ae495887f8082156424c908b1aca242448f92710d2621fa495c9c5026a276c02085990b16194c4eb849329c6211c4368909092a26ac2f8950d01a9230682188b39ac60f2c6b547fb861a0a6209ac041001e513409a905311663fac02f87fb118226744c0804d093223c44848d6501aa1a5412b83791c8e1b4c74a48c19182414a3fdc7fb026a22cc28780410ab2003c4958943026603545ac95cd12824b1c0a44943a0a63fac09a892b12ea123c459804d0aba5134007805f008205a424c8e4c92571fec09a855d289a003c8298feb00be22cc495894908b605a4b7e88ea88b7143cbb988412592575c426879d0e7a035412b900d06f20d7c99f875f0dea19546b28ec908fe01a4bd4883308b6250c8db895e929322cc28787fb2ee6210496495d7109a1e748298feb00820f7c1ee970700d24a3406a8257201a20cc1af8943258e257a3fdd44d001e414c7f5805f008212644d589f11aca242424787fa9257143c1bd969d198622ac3af86551aca3b2423f80691256159a45fc37b12925e42459d44d0082414c45988c9289a04d445f80d511b24c7e1b1900ca59b140c2a8835d2ee132fe39e8cbe86d70d7c1b552438e7a1012829c5990b16194c4778599040a04d43b989b184ee3cc2268c21d20a50f4e35486951ac904d646389b107a6162c09a8d4103020c942688157263e4c741c995532b1a0a94921413587a616642c592710ca6048c09a92cd09a2488c0ab8d6aa59b0f4c13a927180820f6c1ee92070d2a1752258d2cd076d0f4ea0e80410ab20f7c2cc859d0962004400783d32cc61d3411b981c87a749c41ed8041283a481c94e88c707260f4aa0ec0410ab216642c5800f0ca61d9c478807d10ff047c43f8148a4e3055c46344d184de1342872c52924e2439283fc36328393cc683f8f31218608548a5544f82c65ddaa26ca25118d23c602088f10932422a463c04109a21264463544b88a215c2a22c4430faa1152a21d443150e0dec5b05443871e0de45544ee78a1a3b9cbc3543780ea004a770c6ed1dc20ae29eec04d091e0242669c087011a334a1d8c94906f60ec29e9c17f27a5479e15c96452125030e06b80550185176636d951c81570ca430894c080531cf428484ab05e6226c40591e72646509401485d9015602b408d97132a554e1630186d124b5408e3dd87bf104a22b48115361870e4d84a104f778da21d3c7bb522ba89e0d561aa94f09807) (ReplayFast.packedGroup 6 0x28d4054838123921de223eced33011117694e89d115ca219c535438982ca4a749e5838918c22b246318afd026a0bec0549549239231521c4c1652796013422e84970a360e245738ad10df211f41db85d923922b6425585550db617a437d891306c20d9ca388ab08bd3144c05480e924024d4c55888950f01176637c81650bb22b64a92889701520d849008ab08bb305948e4447d82ca11f48e48ad88713144c02681652796039c94e8afd026a4df437c80cb05f602a422780f70f16223c04f871d0da2413459f832125963ab44ac83888a37144c0738165253a27446448ae518e226f457e937d07ea30641b08ca1129d1176026816527964a742bb857309d6117428d89d115ca26f48f48c19058e0f0410083612acd146e94e8165279601342bb857309d6117491b851307122b6437c84ab0aaa1b6c23e83b725162ac41b095630df6225c44a80e926a6146c568447d85f617647f195488713039c1c4445d81ce2b9c644838995fa47a49be82fb058e0f041de824f1d2108f609e8165253a0e242b9851f08ba08f46448c630596146c639423d88ba04f41c481650ae6147c94e85e918c211f460c851b240231c4054823c8bd3147c91b85e918aa1b6c39e888728623ccc5fe45e98596146c39e86f92de62e3a28dd23711f1117609e83892f4a4a74535851b14d90e2609e845d071217a45364389827a0e2422e851a8bd302fc2f4451b82ca146c90091cf0bd2297c51a85550db60d84b5092972ac517a60b285232ea60c8c4d8810e8a37059405491c9017e5a1c3bc445d827a117428d80c90942125c626873d010a2e1228dc4a118c5117609e83890596117424b8c7288bb04f41c482cb0192125c39e86f923f62e3a1c4c165253a32241c48c19240202a4bb38a6b0942318411e849718e10e2694e838914d611742508c6088bb4a740b28ee918fa117496e83b688bb155429183870e7a1174a278c7088fb227c5d1438990d22e8a1beca6d009a318a18bc39125e504f618b8a650bd204f457e8adf019232141be968b19050df62f4813d15fa0c5c56f8a65190a0df42f4813d076e0e244e389aa871317a409e8afd062e2b7c53283b7190a271c3b6838918262e744a3882b0a3654144a88c770da202a42aa925a8713321418b93b914c90df69dc8c12862f32142f4831718260d8409e83b701b22bf40b092ed26862b7c3b6970123c22e7218bc13d076e17a418b83912a160a1c97991fd1e8a4decbc489bf08fa30f209ecc850bd2271c5ce824f027a2b7c1bf8c1304020d841be8fde86ff055c1c9861c827b2e741c4806f06fe2994065813d0f7e22b49948c8486ff17a45ce8c8502c261bc56f837f2c1e304a636c1e104e930f656f8b9d00de0e3c7a18c6c96af06bc07c45e9987a32141b1877302b50cc60618161017e48041988161021617a48bd852902662d5c7708e1b23e5030e0618a251da7030cc37876e81873b4c4798abd1fa62b7c96e929d02c202fcbb383232686030c49592da9fc75e345584fd38aba3b4c55e816111e63f4c3b64fdf83fa61b486949b786e226da2fcc01d0bf13ba606091ce9da73b4c77488f3074a1dccc248fd393624bb2774c3a5275a3ba41cd97670ee53ba61d291c50edd3b4e1d281630ee53b264e087349d630d748254e95949e309463088711591082e0028e95041a082c6904e959b02084468d4457a2da4bec1078457230d39e651b836114dd39a66438361182938ae5798fcb1f1e082471547fb824604843fd4e2b84223eba701c12d24bd37be14382b09acb27fc58482fb168934a63d080ae9a4f4f8c519404f93ea013c5164d15a60a4be2685c2071a9634dc90a80031c12406480f833b1636072c0da930d1f56590c99695ce99fb458c38b919699a3085485a49919322334489f4991841a086c87b48e391c633f410a936f1322442a67ed0c121621c5c85d4cd1842a42ea62dc215217d2ef608e936095e73f4c7fc8f9304323f2a31fc63f0b41283639e8747182d003e00794369407003cac244c1801e1302361c00f0d8527c6007935693b7003c5de49d7801e46124e9c00f2601273e0078af2833f003c0cf4837801e20da4d9c00f1365248e00789228457003c11549cb801e41124e4c00f221924060078900926b003c49a49b9801e26e2197c00f065d27160078ee89383003c98a432d801e0cb23d4c00f0f5126f60078a029363003ca4f4445801e11124d5c00f1a29220e00788829347003caaf499f801e5f824cec00f2f81263600793349303003cbe143ef801e0fba4bac00f2dd9028600780a092db003c9f04889801e22224b5c00f19f9257e0078d0a92b3003c9fc4951801e536246dc00f11b5184e00786129297003ca424949801e4bda4a1c00f2549219e0078866832f003c0cb492b801e485a48fc00f243d246600792208b43003c2d04013801e004a484d09f1d6123e6afc846b248e25e22fbc8f9191217dc63148f98be625aa47bc555280123c601a81f691df0a841a948eb841a5902471d13f1286444a469c58d11a5237e72c9027036640d20dfc21d037e3aac0d38e78837f06fc0d4909491b3236483b821121ed236610e82152079234646881c11c05234681681b520a917d646885f50be63172468cc5b190523261a282b0918f3b4c46381c103863ab2463ce6920b522be88988af227d230e46181ad22c2)) (q (ReplayFast.packedGroup 6 0x36242d984cd213e2bc2019d3272f2e0564252871f135e19d4097812b190a0194019923d03022124acf925308aa481caae85870b1217242a188cd0b9a4e4c64c827d181a0a1c16f8eaf1c7a3acc4848eb909721c5c62b42df8aae2cbc93f8f7905be1f1c0d983408b9b150c0c085c90b46161cacf8849247a01942ab8335053638542e682070c5a2cbc93f839f1ef118b67578e3d1d663a847388e8112123ad475c801d02e21afc2e9862d296d23366c48205193d17361438e1080675e5c095812f0e3e155c01984af2b965cf492e84530b9a1d2c72d45cd8d8e492c2e6470fa3161c3c81a821d219d1c3e108821520b10a7e1a8924a80675e5c097829f05720a7c65086510b1a16242c38585094a32140329797025e4c9c0ac871f135e19d42ab948d191e0abc480920704fa150c6c98c0d0e1e55ac01988d115fa233472e821d1d55233666788cd160627cc9198b049b270a1c10385cd84e2358a1a0cccf0682208c589429f994219442c685890b0e16146429797025604bc9938159094a1c7c4d786750aae0bbc19a85cd0da25234647829f120255742a18e11240e38546c94e118a86155c1ad932f1e89364e03282071b12358c72b824b24fe38446c945cd8ca2161c2ab82b7050e081c4df8d6312ba497435685cc99433214bcb812f094a1c7c4d783f129160cd465084550886396e1388d4c9c23333c70886629caf3abc7598e71121210bc72f4e11876a1cf447c4d939e960ed440287991b262b5456691cd13dd364ebb28c6514de48cc63a4d899b123d2c1ae8ab5183a28e460582cb180136261b1836117d62fcc5548be9059628aa6a6c2051ac53286bcb812b025e4c9c4d785570c9e112c3538ca1056e1fa437986c724bd32862ab8287040e26fc1058236993301948ae8ea522ce4a6c7ba4c85a64e129438f8557193232846c482710aae1294642923d1a9936262ab84a5264e326435692531a9b30f46b14d2d99a2346c690cd2d04363482668ccd1042e08746ca4cd19bae08646c04ca18aae12949938c990a86115491e8ca112bb25740028dd704263482650c71f04e230f264cc4530d4210cc2768c85886e10cc02e84f91121303659482f126623032641d23b046d31de0cf925c94cb35246a6874f1a791b9e2a2854314ca1b9c6e84c71894a05dc2ab94d10c3e08142c381150e3e138c25a84af264e004c1f88c3d0d5a4ffc1384c3d8aae1294a68861f173a0454271979702b2020c09782050b2e161c4d784af0de60fc40bb84b5002613c42c7923901f61adc76385bd24a658bc9bb8e3e98273aec76c874f1da93036431937497772cdc7e78eeb010e39325d8c9490d9d2e8ebe2869724112e76a68811509da35725abc0c90a2a51849df4a8f952e141c5474a9b95360bec4f14b3f817a004a57ecea5256e022479748d1a0ae234457e81bf036e072c8154afd837e415c72e81b51cad1d5657e8b3f0eaa396a59fc2190436397a57ece9d1cce085c75a4adf888219444c04755843a3a4a0ffc5c50ea9019e318806703fd29b601a801294d700642f44a659c22383c2a74a5f9932325c2a74a579b125a7a527cd911b26153a521c4e325d518fe2ed863e946b2fcc5f780071551284e133840701ce125c9ac89eb80be27460159380938f3ec415f8fb290ff0ccc43f49bf8d9a1d324ded133081a44f20d0d157034125c627284f70219253ea2389712f8a253c99e4971827a5f144a749518926123c564494f8926122c6164941891231ca47cc7ff1002476496492a1256625c2435c48b10d5232e7ca8fb6913f029c009489d8a1a50ca44dc5a50ba606dc2fe4897912e226c893820d21c5226e10d8cd0912f45f4869820f222d223e10381270455221e2e292468d1f1a3cad4856690d347049f4839a90cf44dc83386851cd91e0635b86b90c2e1dc23bcd59f03021d562df86b68e3b17b42d045e98b5210342e797d48a371714258c12b210d03360d9908880830ddc037804101990e061c08a6d14860d8c25889eb0702146c52144b1896229b22eccf47268e1592258c5d9027a04d40548381148612c451a9841076e0dd40ac8a132406581c3bc8a6b0a4222a441297772796295c7a38a4e8bb329b41c08a4314260de42588a35282a29ac96384cb076e250452f44b1866e0e04521835d04c6080413b871d21650e0653688cb07020dfc4f58381047a01acb0385d90962297a1c0c23d0aa628d42f483b727620e0445487d9281a232c0ab95530c3a02f44918013058e01a403d934d2f751c760fe8a128bd328d411e855325c650322ecc2870246284c2ec8391287117665368a430aeb0d8c81b44d986f6136223ec23d0aba1db209dc47d027a08f496e8a6d14be290c28b85d914d61dbcc1c89eb06f65d24aca9209115222ac52b8a4f104a4a2403885750a7204ea2ecc47d027a4b742658a5e8a3740dc509447d88fa297c63f851b15b24b8cc168c37181a2e5c1af900c8a3731fc2a994c9306a303223ec47d26e64d3c3688bb12782504c28d873d0aa6176444e94150eaa0d8c62145d986ce51c493c451b9912001c573447d94da154c2ae80c509961db4535847d14863e34a0a447da5c652e4a08445daea22eea1c4c17902e602fc19582ae8053032439e850905e64e4444d840500521eac5ab423d827a059494e823d0712117423e89eb119629b457e8135137a) (q (ReplayFast.packedGroup 6 0x3162109c263026a084c1b18a6f14a6235437c8b3f142e01ec2ec8a5a842704d4109984105ca1cf4aa0875d115222b44128809075e0bbc9568b3f00f60bb45288a151e8e2962176d29905ea2882172ca6f14a623545148a1705ea0ebc3ff8b3f0efa01ec7a38a5a8427084c5378a531472235459f807b14b622c450b4213842628dc94c8a3084271d041098a51119e2cfc03d8a59142a1214bbc4213a532568c52588c511522cfc412807b141e3d1c52a4203894a4c5c01241f396c201cc5f54063a6620bc40318b28834300140d0820d042a36520d0cd81041e375a07cc33b067a4422053c1590049018e4318a44804b1c7c0128063094a5e941018441094a155c0d089eb0ae2548427184e7244e4ecc48b812b046e29b425284410ae2139c6ae880d0cca13ac274943d0406029c1cf96f5137e25e41f882ed0d2a1a4449c929521ce083489540a78882260456f89a30b96410a012c02500c6080c25280a72f4a2792053c02500c6080c4d784a52f4a1c7c5298a512f2a28ea012c063040611044d784a50aae039c4f580a7034250f42b89521101a138c27384e909d6140491393b3122e01a491c8a6d0e3e00cc095823705ca199406484412b761a5434889c515be07dc366839f05de0bb449c96850f7247643df87af0ffe22b49a280f9004a17346324025a7ee5abc614802517110686252820313d61104add8213244e11e4200869d0d261a5c903803303e655f429c81a08427129410189eb088220449d989170d3a1a4c34b8a6d240e07ce01981f703e6495415495ea8407129428f920b07f22e8cb80843a814f018c4d784a50406029c9af804d159a084c3b58363156d084ea1e880d158a1954283943501da2442053c4a501ce27ac4d780a7287a15c4a90880d09ce489c9d98917247229b4095871f0066084c172d20724aa410a109c6650caa1a543488adf03ee0e7c1778e6b151e2a52053c4a501ce27ac22095bb0aae084c35386930d4211d4afc84fb09da1004019957d138a04bc095823700261b340534213894a039c4f584412b76481c10986650d3a1d540b985cb24aa168428b86eb2bd1084e252891a8407129403180e70882080c026821329f255e423a4213894a018c4f58441042650f42b884e71aba0b94229869112110b96903925520bd084e03184a50aae1a743498e931d6a2e74962420380c626bc101871f156d080e4748acb159a0c041729367158a2aac09183ee80db1cf4a12807100d9059eaf98858810b47645aa406d871a4fdc4559289114e1ebc42887030e7a033c28a82fb286250949d2888116ae4d1436c806d2b01018e04280630102020c252816716fa2e4c3b58db11e9212145c44167810a018c04089af0e3e2b046238c330df20e3c33083550ec1021625289af00c60204bd2808514de2ba45d38c750192408ca734085810202140b38a172e5a2a5a0b3c6f906f219842b2847b11560c0494494f113dd02165c98ad52e36296a040c56d1c01018e04284a52f4a00cc266876b18e2059c04080830e7a1be4109826306c6018c2428f3722360d04353804d15ee0784101406393ce018c5464213a5224c2c3ad8ab88103101c39e86f92f2a4a442f096f30101059e109826302ce31c404284cd0ed62d9439f8367200a4bcca21421382ce31c404284a52f4a00cc266876b01064a4426e8ab71512093c30c821289bb1294bd280330ed61cf4291851f0c324ffc26e9425123a2d4429cd6a50025148e37c873d0bc25bcc5b84167810a1294bd284cd0ed60d8c94881670bc22dc498c8ab682cf13343b5836325220d846388085094a5e9401989af0a3e517439e816709ba509448e8b6116a2048c64f874b0e925a9449a41678a3e5e9498589e31552239428a8123193e1d2c3a497bd02ce24d4ab696a51535137639e86f9134e47ecb79853909ba34aa042c4a52f4a00cc266876b010626bc4ec852318e2173430c86bb04260d8c6188a45157e02145bd42138cea3c3c79c8f210d3a1a9c79e8f3b0c96084c77b81e1039a18b43708f048d77098c1278b7a8c5b38c410a8e2e8a47148c1b189d901063cdc2428b91206e2b4a291cc31157e2dec39e8e06899b020c4d784a50ae2482429184cd13b21c7c2e68f4106c630c45bd824f0fee29122e6cc27170e15d456544cd894a15c429192092a4213342e6834102ca17865048a3d14761cf437c8cb88b9b31c426684a50ae2148c90480830e3e00cc9488081049e17340268ab7183e021639e80c9010902060408a888b9b3cac78f8e3903c23c041088f40899b12942b88523010600cc1318363099a4654892808906823aec18081eb22d115b64168cec899b0d8c7a04341a4325d5c4ef42cb807a004a040cb7305962dc2019c71f04e20204019856d094a0d04acf92530d790d0638f8033010215b41388c3d1ad10b7e2f086ba810300cc28f84e70e3e26bc25286750aee09c461e82df1ac61a4c2ea84cd0d420204c208340899b0cd46068d5a868309c4032808317750b7e91e81812b3e27dc3bc40818e3e09c425280330a3e30f42bb806509ce138c4d786750aae358cad384670c9e114c34985d505be04d498b932b1c065ff404096c314da0e6cb6d80211aa2218415d85d3031a1f4c41f8341099a16ce20684151d0a084473044cd96262cd41af8b1e8683427c6ba85a70bf90b7e13880650106) (ReplayFast.packedGroup 6 0x4f9c7668d6a87ff35ac22092110c660ffa20fc517031e0f2c35d82748783107c28b818f07820f2c1e39441275a4b8c2cd82752daa466c35385f70e3e31a22cdc3c1079647a427d8479087a09bc30e93e70b2a166c33544798a2e063c1e584511ad5107e28b843d083e063c1e083cb078e3f9c1a98cff24021b342a4874b0142028c36983ff08f25aec00944798d6211ac9238d6a87ff11dc23c83ff0d3a19aa369d7012f121b4c34e86b12b0d1b4e13a876d12be07d228bc43d0ab203ec0c783cb0a2d1aee3538d6a887b10f40c783cb1ad61a463d28517822a3424675821d19f510f620f818f07820f2c1e386a701f6234c228845304ea1db43ad8517027a0cc41c087790a1e2504bb98843108a180c3d786910e12222421e86bb05cd1a462a983810a1e0edc06584cb09ae3bbc054925b01e61b4401f93ef2425145ea20866f0d2248147fd85170d7f33645488073159d1aee4a580a300251a4624987788a2f3bfc1088f1a883f0f2c3b5841f0a2e580424b95f9246e259228bcc070efe57e220fc76b0eaa1da40c783c107960f1c33793cb0eb6510434880fb02921144229841f0a2e54ec369808113b21f1c35f8b8b0db61aea35fc6bf21f2084483c47c78cde1f1c8b291a30e2e46623e3d7a317151b4e33787c7102a084479a8f391e5e1b4c79b48159dfe3bec33e8ef88f8f3c6c78b867d1e291d6e04196c30c391a461e583c1031e1da42ab94411ad61a4408a89d919aa32ec10e8cca8b635d4c4e7418f87820f2c1e3818f04de1a9c35687670b6206043ef875b0b0a161c68545b184de32a20c7c7c704ea07841e585b1261a0f1c1e583c10f8e09d42d88815039a07840f181a310c621dc10a8d4b1f56382401183a5031e11d243bc3cb0b621f1c90a486387961f1c2d88d3690c3104c9cc801930d520560f18d37242a085480c47939da23acc10a8e8888eb0b0496784748b6309d40e681e103c6068c3e383c107960f1c76286350c6e221c2e2817308a2114c2d88437047633fc41690871c0624ac408958700421cfc2b988150f26393c776808920211e4e3c98e3b1c9a394c424c01d095920567dc8ff32002402419d8b428f27104c00c9399102a1e4c0298f59101a0224778482d9a0632346838d011a1a203633e8a6a8b6305cc30e418f8fce0ab41d280031fda38249868fab1a6e406480f82c10046174c11a83070b62063a3f3c0031eb51f1e1e083cb0e891ee649482f10e691d16100939502460a8409841b39fda3eac3a281b3034e59147ce4783a482424a3bccfbb1fea08447cc47618ed2301c939475d912201723adc8ef24011d562ae823c8e8b1d147f641b39fda3eac0d98e508e8b3eac0da90188e834f5c2a742cb89e213b425a82ca8e7f139c275803c8bef17dc82e46d99dfa347c10e86d88e3f1c3c84881bf0dc2237c0d9821520611bee57b86fb042a087481d46fba1e6084483946e19cb2085473346d99dea3bf235fc6bf04223e7c33e8f988d7f3f0433e8fba8d773f0c1088fa08d1b27ec34689f88d2303ec91c95f9078e4f2c012855d047a1c442ab86910402081408a92010b0e165c9b693fb0fda19244858e130e2e3892348c3c7279600942ae823d0e22155c91c8205022a4db46dd8dbd0cee36da332d0fd233a084483e464b814204d231fc201208518b6a68834b0401107e60387e684f7107c13d44c7898e445a2fbc5f7042a084483545f7a072087487145e99ad638ac353849e8a5b1984601445d871e251c420958b0a5e14b422e45e186ea0ed43ff880725924bfca9f92c28bb3098c55145cd9ffe408410e8fa28adb0dec9c887ff2f6d1596bc392d3136d14d65ec83b48a6727042f6452385e6032c4a9450781920dec1da93650ffe200c29d92c90f5e5d1c3ae44dda596267a266c59f1761084e0678212895b19f42f444a7a5963b22252c35109590b862fb82e088f729047f24475836a4aba14fc6cd053d05d60ba8a6c87b305dc31f43af86524f4a1c6c1790d9216821aac36325a10bc627a89b882e34b2c3c1415fa56a4f1a014c50902be0bcc43b83d902e200a2176c0790cc248aa172c0c906f6598493d4213842614d429984a684271c0c40c94ca82bf4c8c29a880a82bb413c9fa40f7928e2e1a03dc9130df60e9ca974033823e0564b024025894a029c91b89af004a057c0ae803301ee28fc52386752a424dd403d8a2b06c21bec054813480f712940539237135e00940af815d006603dc52393cb14765e5c275833728fa47d41b3807a81ef00cc05397970a0212944d7802502be084c9e582e5009a48dc09a931726560d9c1768c47131e1be407b8bc330822df45fa88b1186602f450140f7987612ac4c78c4701520bec06580f70f5602f49a98a0318650bb61b0807b80d204d439e82ed13162fcc59f984100f62f0467c8c310e061d6a176c0a912264fdc4bd88a9017a20945018b751e8e30aa172d2371852309c610813527924caa109c033014e4f2c2529237135e00940af815d026a4cac9be80a906ce4b84101cc29184e244c6104033814e5484bcb850109c64f2c2529237135e00940af815d0cea155c10180332656047c13181a306ce084c1728fcb0d4e50fc90a42e584c60d8c1ae813501520b946328c1d1e9a4e0a172c3010df20ed4918922f0ffe200c96487af21d21d7407885cf0e8a01344d289a9281e)))) (q (q (ReplayFast.packedGroup 6 0xba42268c9d1936324413f88d0889b104c7ab864918c910a66d78dc71ba2377c6ed8ca30e2e19dc7ab43278402001419382ad067a0854466433d89de138c15e8d410e6a080400284af1b561fb46eb8e1d067a30741b19229031e3882193c201000a350415e84af01c649541ec8a43085237e46dd8ce71b56383c658841301da0c9c19e8a2c8853085419343d9ae0a0aca193cd41057a12bc071925509de13c46d7869f1b8e36946e885c90fbe5c142c591ed194624cc1748d3d08260afc50e42bd83be151c1538131078a09c20b6c5470a8a59ba071c8150852205491e84ed09c6038c0b681e303c210ec251827682db11f40b984b50dba2394071861b0c3250ac3bb40e388fa12bc40a8173096613b427785ff057a061c071816d2a0e2714a7485ed272619c43498345079d038e40a85ff057a061c47784f1064e038c2e58173096612d4271844f00264ffc02c844d0c320f64b9d88b10e9e36546738cb112d203b41c042bd902a172c70d81e3057917fe40a85cb055a0a8446a847d02e612d42ff86dd83ee1b5602c80128bff205447784ef09e211f415082e9055a038c30c816d2e7629942ff86490e9e469c1db45ff8eae365223ec1d303a20af2071c0e311be113640a84af2b720aa42e584b3055a48f40b682a30c32078c0c383d9116211343a18d94889b086c3ab40e3902a038c214c8df03ce48f2071c8df102a114c071416d89da12bc2718815089a48f40c3860d0bfd038e071816d050e08046a081a082db038c15084f1102a12bc46f95b9243610a425a84b30532172c203817309de48f40d1926503a61864309860d03c618a4477816d030e17fc1a283d9116225a423e83ad188911f623e83ce830f114c0d0416d895e337c6ce8d39192e24c40b68023002a014c5378a2911ae298c3c686dd0daa20ec0c38a1691df23bc6be48df902a05cc46f923c91df36bc10d84531b75237e25a84e3089e4ffc00940e391be20540b984b509de138c91e88e50eae086c6d78da5089e3734009868701c64ffc30c81d3076e0afc69e48e588a620523abc815247a092c2e58173096612d427784e31b7636ac0d0844f0026038c9ff861903a60f646a489690ead237e40a84af09da13bc27884e311be48f493288e5089a05c40e68dbb1b561fb417488d11a91239640a88df08a6365246fc8150b961d0c46ac1711c360af2468c2bf17cd1d0e40a923d0c8a172c0b984b3096a13bc27181a1089e363400980e327fe18640e983d91af61d0c6cc48cf867a36b213fc27f196523360978cfa918b13bc27882e909c61cd46fd8db51b4e350c6fb874f057e1c5c5f341718b7e05c2459c8c51c4122066db82bf1a8921de2a3813090c70a6c39a481590c6205425084a3092a05cc2a3845110ee59146b0925303a6078c30d81310596616c44048b19486375c6c089331bb619ec1c048819d7e1dda43bc81508a2128c0b984b509da138c21c8c6d034222040094863854e205425084a302e6138c431812f167e21dc45888b324a6186cb7187778eee232e7108de3118b086c6d048b389c6218c0b98b3f110221da458cd4111035b646544877902a128c27181a11a825b6413a486388a2205627684e3086a591421947c783c61cda3d2ca01168a509c540479f94ba27a40038a608817102c3cf816e8eff0d8449e47618e2e0ce4c2c83068eb734cc69a854e88f711ec6e78dcd0fa91bae6b98d9b041a3772369ce6504223a2235dcd33042e36822f4cb4706c22c622cdcf6f041a3d9a27ac4ef09ea421a18ac6350c6e0c546f18de50fa90c5618a8517846e001425fc20d1b4111ee20f87d51b1e08346b3441f800a08346c643ff9bc600141088d3287970b9caee8b2a8663056c18acd79041a368a16cc4e309de378c0028737041a084435186172b3e346a0fcc8b3062a114c6ac831505b207e445986a507820ffc3b386a12b4e119c3b584710da2191419883172c0e0f24bde8d5b28d601941e58d6512c201aca168a828797072c483433188a616542c8858f041632543a6925f1c061324095894b09ce13a42f68035005e2cda18ac8b303f21a843b383ff0b820f041058c950de6167c36386c91c065c5c1de83c906460c84186894b06a619d44a283cb083e17a216cc3c1116607e435284670d421dac1ff8453018a1704327838d24fa1bac15789c52bea24120fcc3c111660ffc229940b0c6a082c64a8e0303f254ecae5876c83f322cc1ff83c1281618d41058c951c060cc42e0845108ce421c46984710ed20c9439282af2b4e11e409e812b02460f3426b8f91129638ac16c81f9062a27f2198c3c108a2119c2298471170254ec19887252b4e11e6344867d08f50ffe1e0847911660ffc1058c95097e0f3415c8e030a9a421cb7a8349056112fe23c851688f712fc890821120a111e619083c905de0ffc1e088b308a2119c23c87550ec2569c3448f8f1f5e084423d4479864a1db41ffc3c10416325445983ff08f20f3428bc12f057111e615c82b1025a380c3ea843d869226fa1ffc3c9077a22cc35087670cea0f041918321061a0ffc90082b7026238ac0bc892b083e2584465441fab4e06ec0d8802f1aa10ffe14e8353128a38ac12f83cb963a2bfc4fa8b1b00da29d21a3c349068e497a1e3ca9706c22a1a1e0c4790a2e10f40c783cb078e0f0420f83ff00fa5c04bc4840103ea) (q (ReplayFast.packedGroup 6 0xd3c2a6811705465bfc2288453089619141ca828b03220b6c27a831b0cde020c23288b50a36143c28197ac8a370f0498385db0a361dfc5b545db810602043328b9a8a375dcc420884323b24a8450f8a07277e2a1a18dc401063611dc319866b0bb600ac0fb446583220f0423244f58d421a4cb8889c488cb19bc09e930717422e342328a90872b07e46fa83c1053204ac1e6811f02460e8a14cc1f905460a84acf829911b607e41508df52b3e0a6414485c502620f0c0b28394853307e4229959f1bea0a8415185c502620f0c0b281610e3a13d448485972b12219414c876d0a36002c932805f2bba241a484c1f90e3a3b12483cdf11b6633946f38ca70ff703b445d471d83f20a8409883c32b3e17140bc83c10d421a4c327871d0ff614fc1028cff2bba2c8a38ec64f09de12d4259871d002606544e247fb83f20a84098816505465bfc0b087670bbe193c34986a102ae1144229844b2b3e37d40bc83c10ff608dc3668c39138a2b7c1468013102206540fb803f04461e7c4728ad718f22e549f88bd691cb01ac56e8ea9153d088e0b0815702ca0f0c1e0866513b202041a086db2556088c542806b0d7d19964728907041a1992483cf291e4612e476e48e59e263c7425c8eda911b4aa45e9925500b2186c446456993da0e3c50a43958516065cb97864f0ad107e61ca81f911ca04ac48385c1089618e41048653071a0d4465e876705a2345a483c1f907822202477cccf00d62cc2472c3c103f20ef607d8af283f30e540fc8157054a554a1cac179078223944778c9503f2082c08f815724be187436683bd072923be07d88e48ff708241a8925e872b0e4c1ca95a4869f0d3c104429d853a480409882070b2e1fea472c3c111bf22046b148d7995e321a46ad6ab13c1234650b8b8916be3d345be471d89da12cc38e452d8e7a1d1c5fa407380e614b2467cf5516ee0e145f748cd8a1a033c1b9930f2f6d231609189c89103322c69681149077092c41d8d631916045243bd23b27ae08da1abc12b06ae320a41dccd11a4120b6504838514550cce2948332904b195cb9843338666501a3a6c6350e9914f629e9442807700ec01c94832de1208e015892a82c7058c0129848902b05cc0bb8d6282c7058c3e3c32b017e4bb41fb89b08f1b0744b214777a28630bc2488c1e85db0e3c17646659e7e3cd425c8ede898b19942628215043a4102370c6e1043a084474547578e12148439b474598f602c456e46dd842a441487d87170db91d0e8d6821521cd1b9e6f18d33043a388205ad09d21b63cec05a91968dbb08543a787b5190117fe51a83611582311c0038c408b4f2a9c5f3456786ba0d8c4b744f1a1a2084482d44c5a0ca199223ec6af0d621cc2234cc8904de311a226c5a90b4e16948de4429a32e09cc8c343d9ab56131468a42e198260b843c943d19cf60eac10a90fa875745d419ed1dd0e2e474a16ccb6f00de2ad215ec1df0f8d09fe0f791b0809f09fc02740cd9d2603348854281904a11a213fc8231b2d063e1e883c10799042e188810b02db00ac009411385ea4b52053c0550025025627884e3057a0254053816d02c2044a0b6c095031e13bc0b684af0502055c27194d3014e0af46a0812f0e6e11f43cf416d8a8e151409882a104fe05b4acf427f812a0ab40c78de304fe0cf410082150009029e04a80e303c201942a39110812b12bc07192550a860b6404a81e12e0a019407380bf08aa48b46fe8ce9117638a204ac2bd07560a0425783d91a820b6415e824b01c649540b9854309de13c4271812f0852113410a800519560b2c22a8069020611fc04a82eb04ee4f3c3cc80a70e6e211c2ef85671b7e288c63c444d87b204bc6a082d905020af425780e324aa37e46dd8e0f1962339c20980ed149510a614082bd095e038c92a8dc7194624cc6e8841314950f6616c8877055a0a8413f93c706790b6613b86a309de13b42a186a90d2a171425780e324aa05cc259858b0bda2402140c2bd05024aec1ec8a430b8a151c25984b509de13c4271844d1a82162c100800505b2063ca2587371bc604c40ab83bf05d60a64214847d99d236fc0768cb48853233c69342d9889a080414085c5057a10a413b84b3095e1a9c16c86f288530a041ec84af01c649542148276889b0f6414092bb0b8a05cc2a384b309da13bc0988d410b1611342f6847d0b4111362a38545247211341ac447d87b2151c14085c50b1604c495d81732b12113608182ca88531a9ca0243d98502151c2a2959f054204bc0b6c3d906b618e40b643d983c6068c1ec845108521a5413b4429a57612bc071925510590f66100800509c60af40e692bb01c605cc2a184ed031e09bc228944b07a20b2c44388110baa0b1c0fe8b431c150c9e1e093ce85030c9c15084af01c6495419382a30d3e0f6415e854309de138c6a08735042a001410083450e8a1154140818f28090a06140940487b30c9c25780e324aa0a8415187ee864f0af40b985470a8a0c9c13f83d906b60d5c6558d85059509fe6a082bd01c605cc2a38545096a13b427882ad06b60d5c0b68cab2472161c0098ca91c3600f40d18103017e113468484ef09c61cd425780e324aa10a413f88c4889b13bc27882e90a8e1b9c6568da911025abc514427f84fe113420993991026217c8818e250e2e36f2226cc9d0e2e32ca13fc4ef09e2) (ReplayFast.packedGroup 6 0x26c0519155057e02ec88f81890f9a070c9249646817700ac00881ef0176017211fc1a9232e005c75a808900561f2c2fd81dd002242748b18089047e0a948aa80bb06165b540f7911e8bf7358c3c68620847f4b2c37e816c8353022400b8eb5231e418c32a85ef0b56173c33e81c30f9220fc2fd85fd19fa06a48cf41c3a0c605ac00f9187017e1124a2c9499301906a6203840d1a1e461a00bd18f11b6447c0e180171bb202246eb82010caa53444088127287d005e831808924de42740d4801721b6014c412916303da1e7a029c2392c061f443c886310046014c2428491047d070e8318017231e19548cb91ef0b56173c0e184152ac1236e046918e9193021c79d483b810e3ad2412c0ed1f0204bc7fc46298116463a044c089039320ec88f40898caa022475a878d1e7609c441281a303ae07bc8c791ef213a477c3148631039120960448eb520c6592c138919703ae16ac0d18f3b213a418c2278d7f230d022679d878d011220948c748578f1a20969e791a08f3f09c43c6c3c12341072610290da835f06bc0e4909d10ae465a3a2c78d03a23a9a346c79f00db1d143468ad717ae01b463c468d80d65dcc56d82c9153d18de63d83631869189664a820b1c0500ee01d82ad01f6502c64a820b0c49116e259820b02ee18e42d0403b80760ab4765403b855a03ec64a820b0c4a116c2ca86370e421c9c01d8b3e8c6f0ab407d8c950416189422d85910b824fea01dc5950b2213d40ca803a8c4b18d431b96ee88b70ab435280fb08ce082c64a86a10b82114c225845b2dde1b1c9fd445b804a1ca4b7786c70b420034482838928760172123c6370c7218d422d9387048e1f522bbd075232a084487a43d98ee235a2163d2e71e410946128815702c21e92128cb45169a154c13a8afb0782092c7ff83611636581c5a085030246243c1bf8a8100de249c24784891666267459c404f8c4a00fc9a192090aba009411e816529a64a742bb84eb07b211fc24b868d244a4c748f48069009e0944163468d84ce333c346804d104a2cb2312d4d30aba009411e8261241214841ec86250be609d48a248c1825e1fec7bf447d8ba64b7c2fe446d8eca41ec23e925708da22aa23ec8c1099611f2460c5030aa25324a7d8bb488fb2f6c9d48c108223035c4488110853b11f414e80250ee2214e8218723a446534437388850c8708dc2e6429d918222044608201244617c41dc83c5053a1f722f8c2b9025e23240c74599a4721ad21e4c3c9000111f623e85f11ac6166491c86b68be317c415c819f259604bc6b58201040a534491181230b0e1ee2307c123040118160cf873088fb237c23e85f1864a0ca41384599833e185c2cc832504e1166630b925311bd067e302860f0c2e4b2c92982b90b321c8c3568c8b1ac634b40cf812d2dde49a432184cd0b41166630b92530572166437e88db0562238ca68820110a65bbc25285f091c73efc15c48db857204bc6f782011ad520862579491104225c428e896d09fd1a1620990fa8cef19dc8eb91d30cf6451233bd7ed229619dc342914e8f13446c3c491209187254cb3f83b4916b13a4a4d48af9ef63d7c1398f7e90cb04acc214757863a1d5a42dc367031d208e00084510aed20368af910f041a4332367c6cf0b411dfe0f194868ed741b473141b5a14646ac0da916a8e83256c1b0898e8d231d0434886a708a200045f187728d2300043a0827103c21a423a0c0fb162a03ec0a3811486970d2c3a04147828e33ca3aac69b0ee516c678c8de91b2219dc6cc436980aa16c218cc36906311c76303876c8d07333410d8cd68cd732c410d8ca28ccb383c10d8dd08c6737e410d8dc68bb71aac254451b918622ba240d0b9042a446a110c21b042a3d8a0b3c22102cd11966b1818124a617241204395841a3a2a1a7cf69041a3dca196c31b1322086c10a868321710c6e18d868728110c6e8c6868522350b5e88f91970cfe4672120c8e30442437c4758cfc82cf4dbc0b3914884434dbc10d820d21fd062e10d820f21b2071c8654167842a4302000c0010782059c6798cf50229059e00080fb028e090408a41479a12086c67d400187826074052845308a200047e58d6d1f263ed47fa8fdb1fe6567c6fa81a31fca1ef472581e903a23fdc7d485a9081a1a242e98221057e059c2fe4001878260742288453014a35c4acf8df5000208347dd8fb9028e02347224147834607a40e88fbd1f4a16a420686890ba6271c2fe885910b61f2c40792d9031900061e0981d2b3e068c22884531f9a3f3c0a386750d421a4c7e88fd50b5210342e784ad101a17f40008e4710b207443e58fa7260e062a0a3c3c119e660746fa8fc919ea567c0d185c502e6421c0a381e903a23e9c16b88231dc90b5e1e0981d014a3f1c15f8fd10ba611447e784531f9a10342d48faf074a15fc91a867d0f9e3f543f884711fae0c1a0a3c3c119ea60742e28cf3210e11447e78df508a63f341e6959f1c8e0b5c7e78ecd0112051c77242d79c8e068c7e881f7101a0b5c7ea429997222e7c54a8a1509022e1a145c123123106760238a94832306740c040a583f20f0432282a3054237d422996ff05320d3c095811f079a0d9c05287690ed61d5444395f901060644332808111ee27620c8cb8b1e4d02960fc8df507820a6409583cd06ce0a8405281792b3e0cb408f81230026))) (q (ReplayFast.packedGroup 6 0x7060db818d077e08043d8401b8e6239ec00d41b7861a063c0db823b038209bc91e8095078204ac0c092530b0a161cb7a9207308640a20e0c1b7078218fa0dbd2e3265a596c0dc81b7035d06e67218c16836f0c34b2d818f25c606dc60a8ae106c20e1c0d841b78e7a4cb497181b706c2158455780c90df255fa0dbc30d031e4b8c69d81b19b8a370c43b41af9a76225a0d6c21b09a106a61008f3081173c7c861808b21e9069e858821b219d066679282151e1906361e180008307434487d90851d1e174c1608023031a1f3c23a87f111ba0c1c1568717220900ee1578353077e00ea0bdc3c5093d05ae8c690f1042241c2087c55b1aa504262288d6281ff1504121875a81df05e415b4039880613fc01c85ec81b706dc43040d1839a3d840f08e4103c63e2491c8f6b1f0608547c5869508a63e1c13982351f0a23f47ae40bb8d76378a05cc64f04de114c2288df507aa08140b080b9016b056c05980b5081e3a3c1068e9e8173101c0f49459017246547a0808b224902e605980b5081a451410690fa816b44cc10690ee816744f410690f4814748e4798409d898e422204dc51d2e89022637993fb099101d603a80a680cf018c942401b810627647a040178e7a24ea008c017223e019c008919d0036468434d824f04c64f4200dc017223e463c045808d1e763ad47fc801b02b25c0200dc017223e463c7fc91a101163cec0468eb500ce00448ce8dd71bb21dccc06812b0c7a04bc40a816d005611cc333823700fa049400d86cd1ac616842e5845480cf005c88f826700ce3fe40ab8089231e0234b808eb4811300448ce846f0146055c8d095c70d360f2475a8381104a458a033c017223e099c12780a3002246746eb8dd91e76022c7fc918f02ca04ac097984323423e0439d869b07920e0409e916301de24ec5d2402782c60e0200bc78d0022467413b869d2341004600b8027002207343cf4027a13a019c008d11f0022463c00b8655011602341318f3b1d6a3fe40159645004e1adc4a797a502b23d44a2c406780ce3ad4008918f0112005c6eb8dd91ff21e340978271022a3e040ef90db002a458c076805280cf026c00b4011802e019c04e909d03a6465c0088eb510ae447c044844f230e4e642d484130f0d027603380111d6a215c88f80171ff208b42bd87cd0f42203c227812f230e3e042148ea303ce467c8b182a302de4552033c857223e2bbc7fc80a300223ad4044815723420f248b18067013a113c412918707021aac24c919700fe0084430409d90ae099c88f406790ae447c00888c91d69004642b911f0112005c32a80112c8a465c16b85cf013a3cec0518d55213a54ac3e687d306ca20fc7fc91a107920f0c8b180bb067207ec03396cf233d028e0b080012341027632a80170022009e0b9816d004e5f14bfe4027ac5251640b083688023005c0b9802702da0044a2c80b92aea245a008c8570caa005c05981e905ae465c04e909d223e004486d82270112101c21580a28167027484e80270056215c88f801121b6089c04486552c525924203842b232e0b5c051d1870b5211f204ec01702e6009c0b68dd71bb207446aa968d0a4e028a013c8570022005c88f80891bae3764013909d03a23554b468d4703b6039c203842b232e458c8c385a92be221743f8874508ca0aec18440279e76447c86d82270112005c32a8dd50306175ca9580270f9a1f3c3e98aef2c8a49241b2883f0ffa07948cb82d700ce47e48b1833708be0ce48cf82ad05463e048aa90c7057e027419f839f050604cc2be86c1016615fc05a8511294a5082051c0d31981004600b8857223e1954b22919705ae173c05181e503a2458c84e8011233e0ce442c87cb04520c2c8be9155068a0802008c01703f659148cb81e522c6074484e80bb1e7600ac00882ad0546049403e40bb8112005c0bd8dd50b86009c3e687cf0fa6492441f8339233e0ab47c082a322aa0afc04e877b050615f42c086c1131257c48ed871907ea2ef405988310fae087a059c0e901a1028e42b8aef223d026e0f0879e8113068c3cf80891e76447c41d8017223e022479d81a301363554032909d0362465c21886288137026c8b18109034603fc88f8dd71bb2028c8cb81b119824272051c1a324a6005a04dd11f0346071c0e281ad232e3ad4a96909c8113022475a81a301361e7c88f409b834606ba044c01703461e7c88f817302da022492991968113068cb6a80d3005601842938dd71bb2071c0d89163213a0664082970d01b60b541fc95c680bf08dc1a88876802f005c0e4401ba44608da00bc857002e3ad400d81c90f1a61c200dc08920c6458c00d81b90382069c88f919724de427200dc089002e3ad48b1802b20c6375c6ec80a31f02006c05d809b016616d40b5919f0b4616dc8c3842d2b72017c261801101a61774087812b18ed02ce00b8eb50112077484e90630f821f2c9318458813702ec83180a31f02006c04480171d6a00ac8c78655232e47bc2d585cf2a661f143e482b90f4620fc2fe8407081a461c2e383f100be004425b80e7013602ca05dd06301463e0400d83f70112005c75a918f0caa05b404d85fb232e47bc2d585cf2a661f143e482b90f4620fc2fe8407081a51648c380e70b8e0fc425b80b28147458c00b8eb50352465c11f87c10bf6005c75a8089005619540ee8011213a) (q (ReplayFast.packedGroup 6 0x9040008157112e15240b281610cea596cb83869b0bbe15a4111806c82eb05fc0b9891f0246132c79683eb0eda181c1f7824113b20b1c14c824f033105c60b3829f02e221948e5913b0436464a0b8ce1f1b3e086c6f0413fa3c601ac60489ee826f1cc43518604822f086400840f982e205d42e280f904960f0495d823b012a4d0c0ad81a904de421c4438117023e04dc09f81b3036e2a5c55a8e7515cd06de0ba81710b8a03e495d93430782056c6fa81a904de221c04a823b210e045c08f824b026e04fc0d99427031e0d9c9df91d9108206dc8f28c1a836f05d40b885c501f20f0495d815b2686025411d81a904de421c08f81171bea221ca83824b026e04fc0d99427031e0d9c06483a5074606dc5d293e503fa11a4722977d06f906deb4093be83673c441c0413f82e205d42e280f904960f0495d934302b606a41378887012a08ec8438117023e04dc6fa8361027e06dc1c0413f8aa60d84125850f0ac6211c436813f078e2ac4249865919e104fea13885b0fc104de2b0813d027e0d849f68aaf16d2032409b87bf115a228a09fcc1715c62e841c181fd00de04fcba58c5f0cb65f1463740f982e206a419081af036603e4104844b025604bc19883151872145a07cc1b303520c840d7817502e605c40c680a50412114409782b308e2070427184ed000a038c3f4841f065e175410680f9168507060d7812f014a06340e0863518710706095844b046e21d427b83ca836706a419081af02e206cc6f28de308a6112c228812f046e52bc61c41b383520c840d78175034605c42e280a503660acc104847103861c443b387251d8a114c228812b08f607048438ce11bb6371c2fc8dd08383338c0e086ea838711c410481a30eda1fa432786a50d425b6c229844b046e338c3758dcf0383374c4248dc8836706a4190812f035d06a60b8959f02e906261d289ff008e27720bac18902ea06c46b44189841205c20bac17104120f0465e817107fe114c225845102ea0f1409794af056a08da0bac3c1093d05c60ba83c10402410c0ba8d41035204bc1e283bf04020f048ba81b305461cc40b8923d1c6a062436e815a8313004419e9101235a47747c591bf067612e4607417182ea35040d483c5078206cc1518731040245d40ab8161077e05c41d281a304de07340f0815b0e86060c10a833b067a062469341b382ea35040d4812f078a0efc10083c1074a0accb8285c90fbe056c2c581a30e860b8c0c18215215e0b148ad4003800606ca0d4c17504020f043d8419d82b63a3c10a8ed482eb08040e181af025e05d40c5c18b00223d941078f6c82eb070c0d7815702c205d40b8819d00223cc40c6889703520704324838727b5070600881c71e6206bc0ab8161038227bc57380ed2b31071e865820f221507060d78161031a225c0ab8011070e06a60d48649156a509c51c41a98702509c558419d833a069e0c68f30833b070c0d3817502e20f3444b8161033a03b41c08161035228e40dbca071e0e27820d4c361274506761e68161112e065cb80819d0702099c249819901321e644238c09142e4e8416c419d879a05846b18d552c8a225c0ce95432d4e1e0a0cecd631aaa591444b81a703120bec12082a305c606dc1b081c68313143c0c48ae915ca20d4559418983120d844d6418998325d7c5b64175838605c40d48001031a06c43b3816102ae04bc100889702ea069c0c4818b01da065cb228d550382550c17182a304822db41c78ab2832f065c1ca8e9c832f085410d8e7e831708841a74189a622349c003836113dd05d60d4818d0402000409787670362070c0b881751eda442c44b815702c206240768e931aaa3a4cb228157112e550c1d282e3013a0a8c120819c83134c4400388d482eb00440e181a9000206340d8816102ae08040ee8897034204bc0958815074a083c8658f652a860aecb52818b21ba097c0ba908305c6062415187cf02ce1fc43b0830521b203b4b228e8082eb004410781751aaa0b1c0438e8083171a5c31e818b192605fc444870b032d07766dc855903ba020c0e441dd912e08bc0e095da83931a0c66341c78b4e071c00382fb13dd071e73c942715d1070e1e48f3106420f2491d82072bca190465e8d2d0c8507061c28387078d06de5d98007153105be0b78dc110a906c6000812f079207e415741af80020f520b8c201038e35ac0e381b1027a06dc0e081af03860f04958815b268615843f382ad054205c439841c7835e0f041df815702b634ec3a141c3836e06c409e83250383321c7348649002106de0e08201036e06be7988001031a055c0d741b986c200420dbc1b706420f048ba81b703c24d0c1e0815b03c6073419081c303720f420e1c1b70782056c0f183210e2e070c1d581c5842a44120e1c1b703c24d0c1e0815b039a0c840dcc2ad054615843f382fb077e0b8c0e141b7836209d41008465079206e20d8c1b102b6071c0e281c1036e09bc0cd82010362070c2f482f922ea0a6c1e283b90309071e0e081c504de06c40e388ed1cd1071e10090e111da4a0a0e2c1b1035106e619081810b0e081479841a7834e08541069112836306dc1e083c9000206343b3816102ae06e45508897036215841b08c15175e239c55741c1997a214c1e080010382358a0e1cbe106c22eba0e0cd2d10ed06de0db818d038206a2051c0a30d69) (ReplayFast.packedGroup 6 0x1cc439b8707129100060b88000800701344774001803648f4001804f0ed203e40c68cff2b3e0c941e0831724a6225c000815702c2557423f87670336258428d825f0d9600fc04c8799108e04fc11e838b0c922f82027c003003623b2001c00102ca01b400d81810b921624acf80f90006000491e815702c204bc79684610116054402787a50172359400380a313b9013e045801b0302162491e85c91e5a03e4000812f08c205841e083bf009d02e63d28175017227720bac00704ce2d1c324911282a329fc09e80071691022e001876d0006006c07c806d000206042e4812f056609f42c4923d1e5a1184091816102ae494cacf815100d608f4130817500fa4f542f9829f17ae3dc403e8095047648e4c21808a82eb235c5ef82f714cd054600d81810b1248f42e48f2d01f20004097846102c2055c036800302a2235c4f68aa515ca2b842a9889282a306042e492532b3e32a403e408b9ce617cc746914123a501b600d81810b92161c2c292532b3e03e40018001247a0f241e283bb054e0c34191829b1e8a133c0ab8455009e01b4035808b092a19a433b83b707022b9457394ef15b1022e07c80010776006c14d8f452b3e48f422a847f02ae0c8c0019253030216142c383c50b920f2418682a7099e013c036813f108a214403585df05de57d431384e1011501b61e4823d0cee0984334901b092a17d2027c00102ae03e400d81890f4a02e40358b47167a2c2436d91b28007000c07c8001003601b402783c9078a0a6c1a9959f24a61662045d3051826321c0358ae8809f01b40008003009e006c91e8f2d01f2048c0b081810b8a16fc0a8808b078205c41ac807d0a9209440cc8175081201920ccc00102c2000c530941b144e53f45334175809606720b8c01b19510546a628316817329cc53d8a8329de29f2051cd6500d60bec539408b80da006c0c085bf0b8a00040b081570336022c0ff80a30d96128c03240a392c232a444b408b8036000c07c81810b0e1614091923d02e6268c339406d8002006c0c683bf030217142df80a2809f006c3ef400382ca000600d81810b0e0814000804f2b56000400d959f24a606042e4804f0646063c03688ed000501f60458e7a809f01b400d81810b92494c00088ed2b3e01f40c7804f000703e41c8819b0005022e1d5917502ea0712001c001000660cc128404f8002006c0c085c924a623b4acf804e80fb006c0c085c924a623b4acf83b905360d4c07c804f809e4824012806505c101b600d802dab3e607200dc06d031a05c471b801b00da05c40c6802d00fa232c316407d9b46379410d8e22805b006c0368171034d006e03683bb00fa03e41c98391031a05cc2e28453089603ec095812f02c205440cc801b09c613942738929210e1cec1a48749088a06a493e80b901f1006e0a8806d031a01f407c80fb0256114c09785c5077605c40b984c903520a8c1a4828d051e004c00d83150b41006e095887501f6114422583bb01f20e4c0c6858f180e181c16f84031302006c0fb985b005a0cc404584bf09fd06a61ad87492725066628084c90bbd0546095806d01f6112c2e283bb00fa03e40c6817305e2066448c81510a02501a0ccc2a3069216720a8c06d031a01f407c81730b8a04ac1788151072203ec228844b07260d6c48c873b0c6a301c4c080b98172066435f8bc9284a2b1a0ccc06b159a2a745ac8a8a80fb05c403e419583323c820b8c06d077e05c441180950aae18b40c687b082eb1c5c1e84171812a01b40b8823b0c5905c6036826f031a0efc07c8123012a344c3d885c5210d01f61908165035d01b6036959b00fa01b40b9819502ea06a40918321040a05c41e741a980da0c840c783cf025e05840f083810307056c46e819d22ea08540768f8a82eb01f40ca806d030605d20cac0fb19fe1d2c76241839a8235841e7417580fa01b40d18173074a05d41a98321031e0f3c09781e1039a056c1468013004206748ba8743030608547c590af23a603b423a417582e648e409182050cee05c62c3858f0b2e025411d89c880fb03e41908165031d01b6000806d02ca03e2036c001025e05940b081570246220c0bf83c9078205cc03e8cff0fba357c252923929a203ec151820500264c242c781750e2606a422a819508fe591402c87b90952177c33a806d0d1a1fbc040c83904361a7a036c5df051e048c4e48171039202041a089d90db601b20d4c1730026113c92a888d1d8e1db20cac1230e2600843ee82a3051e05fc0d1817308aa11fc0ca89c909ee13cc0e48231007a0d040e986bf0f7201ac09f850f13b20b24542419581c65cec2ed80a50b621994319866b1eae21843f6821b126505d60b6808310224de4b64844f11625cec052821b0c6619ac6dd87fb19cd029652b8a5f19be1fec6be407d8e9608140b9800102ca1d2c3a4817f123e06cc0ab83c907820d4c14680a500fa05b447840a587820f241a980a511060a8c0b9800102ca05fc0ab816102ea0d4c146800102ca1d2c3a4891f036604bc0098195080606a20d9c95f0e3906a6000815707820d4c05288970e9615240b28161079207dc01f805907e2115423f81a90eda49b425386550a0206cc13380990f321e744238873027e1d641c58be08367059c0c5813d07020edc03588e501961ecc1608ae70972115c3a790a483530f041e48353014a))))) (q (q (q (ReplayFast.packedGroup 6 0x51609189a123d60fbc62b411381f2156c089814514a239dc5e6937f072e063c000877122d251641878d151d75063e17791fd050e4bcc7a28d2f0821051600081550ee23ffa089c36318c903e6000814518ba308c07c8a4d0602317cb388b8281f300040a28c5d01f22fec6118c5f031e2b1cc169413275a2f2462983670225063e000818f184505160008c23031e2b1c0a28a251499051600081451792308c5c18257080a1cf462f41458002308c07c8bfb031e4b1c56340f98002051407c8c5d1846289426c8ac681f300040a28c232b4622ac94480f9158e533c5c140f98002308c1b78337282603e462f4145970629340008c2304ae1d1c1b783370f6e07f41ae8201158e3d4c29890331f6a434c09e865500f60514a7c410bad4a0554ba780bf021506667169732831f317c2ba8b82831b00040ac8be28313000413b417b82f62b1c012873d15920d8c7a98a8a82f701ec2958a8a82eb0d7c7ff4171a82a00042c941658db6045ea0a850d0aa622741d3928681f3314c5fd835f253101ee00080f9189e314408b8c4b02c6292460f807b158659ac49f8c4880f7000407c8c1f022e312c012876f189e314409a81590152563c03d8c4881f3000462881171896058c5248995183e009439e8c4d01f22b0c09a81590c9602a49ec937d06ce11441b18649215a209472540f98002307c08b8c4b004a3134628816301f229220b0c2f304c6178208bc11709963144bfd97730002045c628816517ee05845618c1f10824b2496395d71789045e0008c4f18a205945fb8c1f02c22b0c4c9817118921b6c7738bc5305a045c52441718002313c2868c1f18a25dcc426880902c22b0ca098a4906025e820b2c001183e05c4627850d02ca5dca0b8c001183e05845618a25149259dc0b2c84d10120dac5bf416182c22fdcb0e8c5082c331445bf8001306a292460f967710821e9c1bd8cc32d3a22ac3af823306c6400a0abc2f30bc1054688d8e93081e446209fc2b70e520aba09bc6cd0d8e0ada08bc3630ded03fe8558413214d036e08f822a817324ac44f406784ba0db2031cb0f00ce2c2406d806301fe29cc0ac827b017103fe00080671612058c4f98b0101b60edc07cc0c906f60d52072c3670c95018e00080671612058c4f98b0101b60edc1368063066a2c343b788711fde056453940db80ce0094584406780022c040338a732fde2c3407280da80cf00045808d1900cd02e60008b0106c6098c05c406781fe019c4f9967710824b2407c83b700022c0409c8aea81ff019c5ae80da80cf00045808363000215743b88b0d113a019c36d9413160d03e601280db161103960008b0106ee2baa06dc00109962c1c2819773109a2024bc88b00817703b41da40b99f96056458491251b02156c0aa89f301b6442c2658b07025e3db40768e93017602e415c40db80022c0417787290e5a423caf48b0681771c9c390875c817348f48b640a3800258fa04dc0ed0046036a045c001073101b60ec81d50e6d000e765808a800300040d8800301360f14000806d0115026e00085cd00db03ec000800302f635a2001c0010006410c00087230007000407d849f013603e40008cbd0006114c225812f07ee0ae415797170b8212bc26481231252421c1a483cf04de1a8c036409b82ca208a045c08b0136045c834409b835a5a22045d125035a452a00fc01f095901b607c806d0002022c04d834d04ea35a204dc08b04ea0f3a045c0f900da1d243a5837f00060004911808b0692063c1e78161025e0ae482184530ca25b044ba80890136056c46384f104a2028c0c4408b855e0ac409793fb0ca235aa036c0f902460004045806d017202ec07283bf240204dc65e80fe826f03e40018001095e0ffc10296d30be103fe09196f724be0d6c152829c81cb048c0d7812f055e44e41a2820b24be358a05dc275017634fcb7b8d688173063c09780f90fba048c1ac800100060ae410294d12da63374168408b831a07e43ee406d80da163c045826f03e2081408482de8117163c6038205208501b607c812300da0814821844b007501b607c8123009f110c2cb8587007618e444286e7139100ee1ff80ff0a9d000e01d83c1000601b4137804f0886301c07c88d33032247c927812319fe246443a8929077e1ccc1529200807700ec03680f90002048c07d808b031a07e41a9406d8002237c1e0800110a5000e001800103f201b494f81ae800703e40368123000600041e7808b1a5a322c3168d62811703ec2288453009e082c64a944480db000c13a404fb032194a001c003007703e43b383cf07aa0004091803b068a4a7a01dc767079e0f54000820b1ac6325492f812f06920aba001c7670fca013c3b3864f0d521a8c03680e5026e1bbc07c803b135660644e586950dd216846f6963b1c7e2eac9f3800130aa231c07c89610c9a022c1df8189000638ca045c001093d00ee0278767026e03e4000817902ee00ec24f406d80ca276c006805c809f1d9c0ad876701f21f9409b86e90dda000465e9855009e257418b808b00da258483085f68117048c032805d22e600344e4406d8e1e1c7c370965703962362027c76701f21f940008cbd024661540bb94d1040a26ac3208e3f009e063c1a282af2dde13bcb6494e901060194165404f8ece00041df823709de53a40328d33043a06fc4b08dea8037) (q (ReplayFast.packedGroup 6 0x6a406a92c71516164c5058b89035f03241aa41ad80f603540d781ad035e01ec0ac81b1159a490c54e41b1835e01ec06a97f316a506be08d804501aa282a022c00100f6058c02241ad81f2143c0ab8b52835306a401280d5170906a606a811b01ea01ec00c8b8481ab046c07a807b01aa06a4013804500320e020d4c00101aa01ec1bc81a902b2058c4f28e2d0ffe5e6452941a981aa046c03d804501f2196407a84cb149647ac95f884113ca4b249639292823b286c940830281ab046c091807b01aa047407c8025035206bc0d8873d080a06b454e41b1959a1b8c5e741af80f60de414381af159a01bcb4287bb0f7e1f644568249267207ec39d835a835f01ec1b18258835b03240ce41a980f62b242ba8c62823b035407a807b0236157400c811d00d62b2208ec07b01ea132cbaf8ac523d6210496481391599035608d80f500f6056496380f9003203541db91e510824b2409c8bce823701ec08d815901f2055408e81a906de0ecc5e387ff100e294c3fa92ff0a1e158c297834303fa2e220d4c11d00f6046c0ac80f9180240345b1411d80f604740d3c363180105c609c8b62823b0d7403d411b81ea132c000807b0236058c07c811d20060d8c600960918b1047608d8aab02e204745624171899603d208ec00100f60dbc0b180f90a064e7c566411b80020474555817102362b220b8c74700f62a2c7a9835f159904760b8811d00f62ff451680c918022d8c0ced2c10271047608e807b2cf21d1c6319783171105c6000811b804a05a207ac00100f603d403b802502c605641318e95033a05c4b36811a833b01ec438968f14a503d6000807b01ea00940ac816318c22b2c528837b01920d5463240f580f606746308265034e2b2c75880f517fd069e03d819d18c203e40aa8a5123ca21344048fe117fe069cbd08c64834f294403d82f3254e2f320cec07b01f203dc5ff836f033a2b2c0aa8a5104c6143c9cf8c64833b01ec07b8bff01f204743fc8c6482f7083c0084027800200940134171800201ec4f28acb02c601da08dc07b151621c45c340f5800201ec022816880f7000403d8c28814321dc37d407b8002046c07c81710142055451d850f02f600045db80012d4a0674610811b01f205c405081551476143cbb9884125921cf42a98973034e1b6c61392c717d22dc448680f5070a01ec612875f14061954a7c41a78002046c07c81710142055451d850f034e4b1c1e98be8834f000408d80f90aa61cf40b880a102aa28ec287977310864a843a88645033a308430184bb108a214442092c9184e1dc4a0a86f9286a4d74a6383670e36195461280ed0f3617bc359806908fe21ea0cec001023603e40b880a102aa28ec2879773108a214442192a110824b2439e855312e6132c0628c270ee2505437c943506ce19540ce8bb72d4a1e6c0349459034e1b449ae87510e36309432285ef0d661ad423f9396834f000498496ff09d2304c009972f0cc50676000811b02e202840aa80f91476143c0bdcb5916e102860008171023e25cc09880a106ce000408d80f9282a309c39e8171023e132c05e8c21274e47aca56933f10822edc37a92c9062627c43af8b710cc201ea0b8c001156e046c07c8c2916e2164c26a411b800230a408d8ab702c628ec0128c2501924dc45b84145a8d20e1c65f411b800225cc0ac864b06ce0094612811b0a4230a4bbb82670c921a2c03d411b800225cc3258367026a02a40ac91c9040503d60008a1b29ba2fa49638bb6808b01dc07c804523d621048ec92c901ea069c08d98351539046e07c8045023601dc8f58841259253d407b8c6102722e1a08dc0f9008a47ac42092c923b201dc07a81a718ca53d45e740f5a3d62104964982d01ea289463240f5abae28945e6404580ee0114a098a2518ad0116000812301f203d46ac92b9089e01ac4748acd008a0d8c3b98951232903d60ce80f880ef03e407a807702330554ba1407781f201dc07ad7ef02e203e203bc94d01f201dc07a8a2d2cda2d8a07ad2a70a1a03d450e826d05ea178207ac3012cda2d4c1ba8e1880ef04cc03b80f9145a0c040898b6280ef03e40a28ac918c61cf40b28c5528260e049538e6f076d01160918ac507de05ea00cc14501f2132c0d492c729ea006452989e514960dec28191eb267e210426f91d929ce282a00cd2c700322b3462c80c923d621048ec94e7171100669638019158a26644cb837b06c616b200cc0012cee21143d788430c062104964873d0aa6143c1898287258e19d403b86d10dbe1b5c159859301524cfc90697a7097a03cc07a870107ae006417e80450c2e0d8c7ab88c11fed011653c8af10ff2197408c804480ef59dc42192a106c61bc2022d677109a202442087f90f4e046c0228af1120601dc974404585fa40943d98921008906a607c81a9099606b41ba81af18b2294c131850302ad06be5cc9790835b03e40d48bcf16a62874b3b884d10120de4bc841a9944a132c0ce91eb1082476496481a7153a251c5a941a7abae4d44566419db06a2b120cdc8fb128655d20a2c711028a03e40cd92a72f0e210496495d701262d4a0cdc711028a03e40cd8bcf305a294c1808b8902270de4089419b81f21b145c4418f84ae15920a2c0f701f205140b8c1711599051607b97ef01f1044e2c1934881ef03e40898acb28e601ec0a280f71081) (ReplayFast.packedGroup 6 0xdac15c436589da0d921b5c5c102561f541c6917703810da61af86a500ba0ff41b2c45308650d7e352810708a64bd40e043598e4207021a8c45308a20ce21a7c1991f960d3c72587bd0d4a0b8a1a7c1990d2200b60168d6e819b03346a09090868b104c88c43439fea3fcc2068ff68683446c88e840d223102de84491212bc21f343d080af016e441c151916c867f3adc8c4841323310cf673890970826426a19dd119116e44c219cc437249a006219ac24306c208ea198c413003101ae091806b0261016602c8018865f08bc0ad4325862645e2191c0c502390c861fc8018862f030428e949712950c5628f8018849b0804126430fa4160062126c35d03fa0934859430d8a3e10ca000c00107b10c2e0008636861300043aa43078002233a182c0010a590c0e000853c85f300043bb41638002058a17bc0010bfd0bc60008a1283e700040f942ef800228d2176c0010f010b8e000961085c300041ee42df8002450a16cc00124510b5e0008aee85ab000493c425580020952168c00110510b260008f4e858f00049f941a580020692162c001131d0b060008984857f00044bb42b780022c9215ac00113050ac60008986854300044bf4279800209e20b4c00102d10a7e0008c2e853b00045b94299800228f214ac00116410a0e0008bea85030004616427d80022fb213dc001147d09de0008c3284e30004622426f80023102132c001187509860008c4684bb00045934251800229da124c0011489090e0008a46848300045f9423f80022c4211ec001175108ee0008a2a846b00045f742338002256a118c0010edd08be0008772845300043ba422780020e7a111c00116f908860008b60843f00045ba421d80022dda10cc00116f1081e0008b508407000450441ff80022af20fdc001155107e60008a8883eb000456041f180020cd20f4c001074107760008c4283ab000461f41c9800230da0e2c00117e9070e0008bf0827f000464f412d80020d6c1ac82950741016e229805b021e15042a3811502566072087c001027e016c2a6854b0a82151c01284530386172c91e81df1c36043c08a8123025a04ac022839f0fce29c4704882d074e352a0e1c05b08a615042a38115025635aa00dd2a9003504fe229800102e605dc0bc805b0a9a152c2a08547004a410c3b896ef027d06de06b84c0830b00042b3874081a31a84765405b836e114c227802500b605cc2e5923d01a2488c0e1891f030a077c6a08e1b038a072415682a30dde52349ff843b039713ec05c41c98e6a22d43f941c5800214fc2a287710d6618f40e48c38830b000429f85450f0218f4b6d81850c2e0ca425341c3804a113c22981b700b6172c91e922301a2070c2f285e3038a355c0008a0502e615144d98889034e0e849ca877105360a8c26e41c58002178c2f28a050b9605cc2a28e1b1576495493089b311124d541d093948387016c91e8607004a113c22981b70b9603440b986b70d66077c0e6800126aa1dc417884cb09ba17b41fd948c81a306dc29f8545022a016c9548453004a034400081858ee23cc2068c00100b64aa491e85cb02e606dc29f854508a61124227802503be35040e68e1b0386071431e869d00fa06149aa95bb22ea072415981312e6a034414680130e7e020c0aa81cb182603b45228a15263e299a0e5c0012352311a0e4c12f0f6106160008173123e26fc61c96e9025e0e6c0c241c580021dc435941c380b648f40ef92a9036e0ab436382a309864e4a02dc1b708a60a742e386c711be016c261948d0a4a1bca02dc453036e14fc2a28025022a016c2659043038300043b8405b8002114c138829d291a18640db85450a7e04542e386c70de60ca422793ff004a0704210805b03863efc1fb41c38002004c59f813102d226cc43487a922b107069ff8827087607d40098b3f27d248720dbc00108a611242278929036e13b425a84af037e34b44ae8177053a09c4009948d00b255c20dfc4af01c649520dbc001089206942a741b38d8e2f420d8c2a92c1506b621b801883530e240ba41a7800224e41ce88968333000413841758b1a05cc2cf86f301dd006e194801a82e3016c00c407985da14ec03c82ed11fe47dc29b87bb09b60a0208ed27d003103e62209499003103de000802517c503562478ff4808b4af402294a080f70ddca6a4077800205642288be2808b0154495401980f6098c0008019008a01dc03d836304ee3f2a00cc0d5003201ea03bc0d500f603e400cc02500ee006407b40f9800203e4022807b0ee65ca4b1e40f98002011403d8be308fe318cb9480f9159a06645c440f9800201ec0b18a53008a035495a8bcf023a234206ac00102e2035402280f917c601ec2288363040248520b8cc0101aa318c022807b04ca0d740c48fca81f301ec0ba80f906ba300207cc07b00ee05d40d380d501f20d7c5fe84cb17f247ac42092c902e1069e03d8c6506be2ffa0bac00101aa1dcc0228ffe81ab05d4265807b004a03e406a824b03522fe45b185510a060de4bb8807b034e06a603d802501f20354125836f03524b3462c41a980f60dbc01280f901aa092c1af8bc682eb0004022807b004a01dc3b88c6502ea2ffa08dc0010735035603d80d5008a046c60083631f95046e03d804506ba3f2a07ac35f02b5011602280d584c601ea022c00101ea06b408d804500f6))) (q (ReplayFast.packedGroup 6 0x7fc0ee94c92f0a001cbc681c2844f01b4033813d01ea05be0b28ae481eb04f42a997ef299260d460c406d80ce04f46448ae708ba2e92033c22f027a0d2c033806d01ea2ac2036cae709962b648f588412592575c1db83131086180c281873d0aa60a1c417806d05661b441b1928e81eb03d4573406d855a483a033c13d0696132c03388bf18fd019e09e85510a064f7c1a5822f06a20b541898709069608bc1139181200e45ac0b4816f075a019c294806d22550d4618994f502d20624b92434b899604f40ff82710392140cbb98841055f251c10c41938b22163c4af81931bda424a149c2af1d9d037606e8292838f3eb40e38ff084ab186c00c41b7801606da03cc66100f1025e250801880cf02fc2949759007e5a941c4813d00ce006441e801280cf09542479775109a1e7404b806f174a2be40338b6a86370c6c00842fb8606089c44b420f9322004488e820f21b1038e1db838105e60bec0ee4005ac8a13b4071800507c611dc00c834b04c6083417c8dcc8697151c2a28d871b1a1034527416f82de05a2024c1a500910d163198d86867f19946c8433d9d0e103420a8e84866343c4875840f1d11014e21b801906620cf40298e98867b103420a8e96866310dc00c91351d36103c8974129834a12d4094834b1abd0cae10b8f96861b3e6c10b8fd085c7119cad3840d068237cc824410f821e534430f4211af1e27820b5c01502d610dc00c8e8704221daa157d1c7082646e2046c08d00290aa602f82a9042a09ee13d91d285533dac747840b219109ee76a8413237d09ce87891c3042a4632130c01504c209cc207906f042243aa139c6d3002909862d98014810f078c0f08081802a02043c98087081e0854875422586ba00520fbc1e103310766209868e816702cc8ca41d3886e0cc20e7c4811fd1071e0f48287044d056e24d801882a3056c0a841bf8a4e00620bdc24106c2098201ac14b026200d459f416f844e5c0a0adc35d06c6305a0a8c26f06c208d20a6c94913821b3a081c329055d03fe6b186350b1e161c22981090c4a04c422d8c95295d033619591fe816f404c80a867b1f9d02be0d28114813b0a34157408d9d0e08540a691b4810f3b4420791ba810310542068ec3042a3a1202fc0ff1cf9014e89684132269005600a805300be05ec19c405f802a06640ec81a302060622029c015021e0622011c5450a7e15348434015802a114c011404388720062011c023067200542dc8043002a017c0298d831b0212c47e5405f802a328c65284b11c95014e04687bd1b9e37342584043802a1a848929195011a3aea011c451002b014c46f81a500460054a81804300be02bc00c84a309420cba02fc44f00a5010e46f81a500460054a818053089e010a011c8df0022138c25784b31b0219ac0d080e3037e098c0218019028e494c6b085bf025e013491c91ed116209ec30b80890101005608a981d022a014c097812b3086017c00a844f223a4224008830d00a6446405782730032089404e849530b50056008830d00be422401190b30316005446f8053102a113c6b085bf019a056c0d9896b224208e405b405f80220c340c5801511be014c40a820f2106113c86a80431ac216fc0ad81b312d622ec86e936f0af60a8c3e68d292189014e46f8151038e04ac097805f080e004440a80e3034a05bc186818b011a005485981cf24a635840e980cd2216056c844802300a6021c42a912105461e3c31e9123101e184c75181b324ba44620e7c151038e06940b78011061a0234859812f0316017c071812b080e205419c832d07da48f492e82e30c7a07dc0e785e7036616820fbd11d211207dc44d82a90536216489191070f961f6cb2a81fd10950b8e008815107d206940b7830d011a44742d290b300be5f1489084250dca42220e3ce4b011a3f2a0b7c05f01c604520a8c0111b9e446c6e6820f02dd017e008801902a2083c02f8dcf1b9a05be08a90d680bf00440a8820f011a017a0a8c16f22360544749848f009a016c1c08163027905be13384912235056e008830d031603b40e340879eda441c0b7910a8087099c127826300860862024c60f24d1010e19c80431946329475d86a50022083c024404384be0ce4043815b00860b8c24c86e485c73cd479c8413056f128c00c422d82c60e020bdc3270312128c94a8018808700941718043089e128c00c8e4b1fee104c7f9404385c61ac422784a30032010c057ce93068a4472021c2e30d36113c2518019067e0cf422386a50cea05ec021805f99463294024c1151d01010e116801100860134024857b0f9a1e841a8812f115e0adc6e98dd100be02bc8a942b7856e49621a8d0d9082643520bdc2e30d4a05ea1a7c8bd21110c369628e9285c7016c19c42b78e220702081c6ad21421ab434c91a50d5e465433a86a3002218ac8ef8f411bca378c7ff81031a82410ca68922300be0d5a0dec9c1038101961a780650d4206f42dc812b03320adc6c09086856f019435082e2852b12e48c141bd8aae08ba032c1992b3e01942ab85591a46360c6e981bd05c6098c35282b7052a12246e7406586be08bc1a7856f06a2058c02e806507fa114c186435f86a200941a7812f2b3e0d941af88f508a60194030968d055e0ae46ac86c92d821c8427a4365801a5d8c1fb435f8d4a0d7c1b2812f2b3e0da408280fd055e) (q (ReplayFast.packedGroup 6 0x19c58c826901e609e40338235163209a4079822f12ce066c2ac80c30a52036418f87091b42071a079c05b02a2066490380652249038e0ff832104e9030e0338b19046a305417f8c172ce22da2033c23500ce28cc4b38c17141a5ae42028baf2d4a2da47aa8151015a572481982590caa3014014816d29f1019e0338aaf275a259c085811a80cf283460b8067182a5b1c11a826302a25e4483f88f9175e1b44384887f1e16185c1174067ad8e08d41618c16806f019c13a403586e60bcc065936306aa2dba019c04b05fa023c1da806906ce602a014c029018600cc09e803502aa0e042878263006e055c1db40378052030c01b8ba5254e06241268c1a806f030c1318033045e0d8c0c49124806b00cc11780c304c606247ec4033845a030c0148033023e056409a9839199202a4275831508fe524c0a5804d00d202443cb87af0c460edc228839704020624c0e4033846200a409a80bd0066038c0ac852127b200d4079864b0236605c0b68037191a013404b40f38052056401980350a4204d405e80e3018661041db82f301e633dc01b40f3805204d4153832904f201dc46f40358a4205249658815065209e2019c6d101c600a409a80a902b2047c01980bd05560a94118852101e60edc070829f006a0ba2079c0c30052032c1798cf7006e26ec3d689d4806f156c00980371245038e014815909fa524c1b384e90ae6030c1318231012e1c249c483b6806700cc01440c38186080406181c304e20d8410c81892acd030e01492a701c608c407183b7099607240618521045d030e014813301860e0428484ab01961c0c1608271045e1554325813506ce0864054947f0fd62294453825d0c061ebc40c84bd264a03cc1f983e104aa00fc02140e3876e038c2658029307604f413881c90a060d5a071c1dd076e0b040148271024e0b2409e850d295a5e1c1b38845275a21441c080e3298e4b94ac186d103920d360be8f2c8593192c0ac8cc919de0d34228866f059248fa093c2710052049c2ad835f027a05646648d1130850d7e286835796b208621a8c32108ed0d2e59f894a803705cc00d432d81822082192c00d09e90c3607d888085f305dc44742e58c1e5bda0c9c59503250b7e1868ff6825b1d2409642d58c8a0cb215ac59b1ef90ac63a19180831b00940c64197832e0052157c41f1b990ab638284cc853f1c2419240ef82e603ba030c40700c10a1e20383f0803310ec00c427588660062129c4350031089e24a801883ff127400c417d87d600620b7c6190031051630a80188277183400c40f587da0062062c6090031024e2118018810b10b400c405780ae0062037c519003101b61fe801880cf0fec00c40518a4a0062014c02900a2094c033806d003200a40b1806f13d62b441c087f7152501be0148ae7015a0142036c02915ce0144479806702c60e04904823100da0edcb52831306c6098c05686d514fe09d417e910a80db019c9048231094200a4573805102c60e04036850909560bcc049880b007e012c1f98bcb14fd00a6028806702c60e04036850900de00a41db80850a3e482411883130e7a0dec0648363015a5e4401f880311f21ebc36880f30152479a042c06702c60e04028806f06f6032400c80c5010a5e443ff91d90efa49ac5c740c582c627ac056406f80ce058c1c0805100de08c4644920906fa0b92037c06702c60e04037803f00960df45a5861b25460314639406f80ce01441bd80f500de2e9207ac16307025a143dd879904c6023a062c079174902161bb808500f502b61b180148127575c065942e80a3024c12e806702c60e040ff80c904e201b4056801900a24f140ee405182c60e04284936b076e0064064804b0e7a155425b85210e120c4c06282af09b6206c3ca87ab112a014499280a91dc203d414f89790c8a1d4436884b90836424a07ac01900e20b7cb549422815b09c4033816300da0e040ff809304ba1424904823126d60edc3848313015a0a7c03c8218815b0b0490597c5229a19540a281c3050e20da049c2710e7a07fc036806702c60e040499209046202b41db942500d201c4905829e815b101c39e8555056a142493380c50da21c0437f82af105622540be925b0ea216bc0568647296d024e138873d03fe019c0b1838100da142404983b7284a084c034807107e6489c14f409380ce058c1c081ff04e201b400c804d0956142404981dd03461cf42aa82b50562031426d87010dfe03d40e182d5028a2ee493b8655103610fc317841d08fe561c17c40f58a421c2440b84b7050e086403c829f12f2008c43e40938e7a1be4062406d80da024c0e440c5ade60862036c06d012631fc2ba8b968127019c26580c504623812036cad909962b9c033816307022b9418096711525019e09e806700da03d4287977310824b240b7813b15ca024c549413b82de04ec036813d01ea039c28797731082476403397ef25fa31f460c81692c0d05be09d806d027a03d428797731082019c0ff81dd03925984003960705a904ee036813d01ea143cbb988430c062104033813b03fe0774b309785000e5e3416a413b80da04f407a850f2ee62134404979300da019c0b7813c81eb0e040368067027a089c15680f515ca04ec9c6941481eb03d41c042ad8702089c033813d03fe077409d8578844f04f4036855300ce47ac4218603044e) (ReplayFast.packedGroup 6 0x5e44180908080130024020406f801200a401282410df2001c28a873d001200a403381c10aa6615cbb983671082210c422884d25924a84428879d286a195403782ef010a08f4070980b00d2029c13e82d924ea0a143a8871b01da19142f786b50d66092c7ee40a780d2001c9ee8322810b001c28a9773108a21442a992e52b062f94053827c80df1be4033800730ae0d9c119861d000e019c37c830330ad0026004806f0e7a090437c8007010a019c0ac81fb2de60882042c007048214542a991e51082210c42292c9254221449ae86d105b203ac1a6406f80de002433a82310109029e368834c810b001cb3686f90602207c042815900ce154c24981652a521b441a68b66810b001c073816900f30c5404b857080df002403c806f156501e6003815900ce479442092c902722db2037c007019201e2004c00900de08cc12081fb023e192430e836711ee581413e406f8cea08c4bcf4009800e0324037800900f306745b6406f800e19d4118824100de019c677806118ce0a0a037c0070482145433a82310aa6124c8f29017125e2104421884505a24b249508851103a1ebc113935d2f920b62030c315012e15ca022c44106a1009e2aa9466800f009c003816300cd01060128028800f1574013804500de001c0308a25008201e2030c02700de011403080572eea21343ce848f007e5ce2030c02700de001c1c48538800f021404f96a5014e021404f96a5000e015c009400780c2030c0038085013e042c06091eb10824b2499b831101b2011401780cd05d61bd40b2815c819b03048f5884d1012520499b40c3810a00fc0229369037e5dd4247884d0f3a5ce2003c0852782021404f80d92d4a1304a0981a5020a4d3c368851d1ab212bc04280d9008a030cae280cd05ba001a066c89122fe13fa003d3370aba1c3416d81c10b7a0334003837b036a2c6a066c1171565030e04280f3013f0c447fe40858aba0114005809e80df15740138045001601bc042809f97665fbc04f40c1981e001c5564085808a0214061976b02aa303cbf78aac810b12dc05f8175008a042cbb580ad266d01be013806f0aba0214022409f82322a62037c0bf0181011608c855d00de0bbc02281fb017e132c060827d047a47ac42091d9282e0882037c0450466273c06b832d04fa47ac4228851017e5dac06694a1021a08f4120823f013e06fa022c23300de273c0228057047e123c5df977480df046402381fa804f009c033823b14720d8c48a4027804e28e411d806f01aa019c246957710824b2409c8a0680df01bc24b80f702b227840938a190dc6281a093ca3900de22e411d96a50026274405640d580de08ec33a8321044e4f9c32a812701aa28e4bd388ad10125e62093c22708820c8423b823b00ce002c50c812700a21c2409e825304ea0954b6a413d844e0c849f38655088211dc2ac88b9047605f451892bf13c225649d58a02824f019c113832127ce195451b8a392aae24ba037ca2f024e04f40a58157146201bc977413d945e08ec09e80670a56281a09eca2f0906195c11d80d5029228e2093ca2f024e28c40ab813d029719d40a58315012e08c42b841578cae08ec033800b090e56bc95f94e3143201a44f0884101c2222cc05414b8476025c9ec8159042104f632b823b090628e409e806701aa0526bd388a910da5dba09ec4831472195c11d9577108e21b4bfa412787c228bc0be93bd07ea120c288841681ab22e411d836706f6192c4f040d389962c5a067d1eb108e21b428180ed27fa21bc7bb874f03b20142061c51d2eb50306294935a8143154c2af4085801602b45da407983f6002c54c404180f20e24033800b06c6005413180410f8e02c404280132d4a2d3a042c44100ae00c40159775091e11dca3c8847093219544368cf1005101e6265806700162ed460891eb109a1e7405f85292eb200fc13197d1011d002e005836300f202145128ab500ce02142658c1123d64e3c420408580f2019c042941312de307499b8ab5119a0c5c58e4085810a033c1b98067183a266c3c2408580f202fcaba8ab480f3002c1b18a3900ce143c0b0400b80f2002ca0980851472021403c93bd00ce02140c78a06810b019c06582f300f22494191400b80ce002c0428e7713c1021600580c300ce545cbb48a36801701e4033800b002a3564082844f01aa05f2005c07901860aec03380150a3a3ff40d280c11ab212bc07988e109ae002c0698085091e5fe422980a0810b02140b8970d19b62c6cbf78a7481e703049a782a301e624aca47801281e735640db923c8187132c03cc07905e6030c079836706e22f72079c07905ea03cc03393b5181d03ce03380c300f20bcc5128a310a061544ba697708187019c03c80c318222ab40208b668187019c17a85030576550ca5680670aa2140c15d9543011646044e1802908da141203cc2bb00ce01e4061812680f303cc0338079027a39dc518413d80ce0dd496b40f392de019c079896307b64b5a079c06701e604f45189677109a202481f8b66827b019c131908e81e7019c03c80f3024f0ec455640f38576019c061d54325ad01e60aa974f139e00ac00a4067846a019c58c82690186283403c8baf0ada10149dd8aae80f3019c58c823500f228cc17e8269141a012c18388c3076a134c450407981e630144b3810b155e01e45b440f3846a)))) (q (q (ReplayFast.packedGroup 6 0x439436886ef0c6a05441b0833522ea099446e886f042a03b476a4073825604bc027819900e605a42ad8077012a077c3bf82370886274a03bc3ff24be410a039c52900e607dc13f8875208501ce4d8947680df05ac13081ac80db00a427784ed12ba205c229865304ea124412340698cea0622027d22329a2013c04a81a5046d013e102858f0402488c0c481770246043c358804e80cf19dc35a8028809713ac27d82748067012c019877880c701b444880188067012c01983df2576350422990111c9a074c804404b9a06341408a403380663f3a021c329038100d635e8028806700cc1de8d6e806700d416b8173006603ec2298061008600540d6820d04aa05bc1148fc4808701641a54033806a0b5cc0e92390066009c01bc16f005100d601a8ff50436083480980fb1f7500d601a8037303a010c02d8029247200ca021c04304360d0cb228014808734948059645081e394201bc035006e1714014924f110e1a047fd820d1f8100de01a8453006e0d0c106804301f63ee2021c40d01f63ef201bd6450d423954207900e806b35bc579863908a600dc16f8343081a0caa019c0b716b63f54343901c805b068c0168033006a2bcc31c803781a24c0a01ac25f1fa200d47d381ab00663e3a01accf319ea00d40d18043006e0b3c00b8ca9037600bcafe80fb03b6009a01bc035034658ac01b81ba808700d40d182cd053658ac0dd40378e721d1491e9321008601440df81f0806b3e44019c1a303025314016402790ce1adc0144017928a002e1a980068013031401b4007806a019c00380330096005c00480d30016018c189802700de00a4136849300d203842ad8709009a2c740148051045e0cbc39b80cf22de36fc04984fe80df001c01a80670a1e002400b800b0066012c031804d00a2009c0a28b1d2ee62134069909310121b44576886f04ae0de405d4069800e00d4033850f001200cc0268051002e002c0258063004e29d406480690052051458e8c930aa65dcc66996671086034c84980ed270901a600b80070066012c53a803500ce009c8f2884123b201a201ac0070066005c0258027004a00a401a806f14e900d60138017000e00cc0258009004a00a4136800b00c660ec0ac9817031a09e41f38d1d15d900ce0038027002e002c073803300c600d4012802904da01cc0ac981704f25b547234073802e00cc0138035004a00a453a800700df2c74064819d15d901a603d8aec806b019c00b8033163a005c0138363201a2bb2019c03300ce0024290802704d2001c17e8017001601a40ac8135006a02a449b80e50a6901a60138269000e00cc033802500520bf42838069115a2ad409c8a8680d300cc03380090996009c134800705fa20243c580f1015204d40348509225203249c58a8680d3001c2838aac806700242658069109a1e740194069800e143c4ab4033800e009c034850f04d220243c59129018e00ca034c55d0012132c003802705fa005c073816900d20c4c01a92451c9101a60058007175a353c54c4035834a0bf407387090626392467b875c804f005c11f802700ce0094014826b001214842ab80070096039c0cc8077038a0a0c32482f12eee125c19092272daa04ac64b80190fc63a72013c0070a1e0714bb9884d0f3a005c11f825f009600d4013808e806b001c28781c52ee621343ce8017047e097c0cc804b01ce1f0c050848f10663a64014849903e5009e034830f03e5005e013805b0012005c30b831d0e1200d402882b704ea13ec03691790a7100d6013805b000e002400b97e300ce0134247977510864a84037803504661cf40429207050601cc110408580125f8c0338553063a1c2432287510da25a94a558ebd0d261a940c98ec1138a4e7436686c2806b002400b80272fc600d2037c009002e009cbf1800700ce01bc0e24035800e01bc03340278012005c003802904ce009c03391e5109a1e7401a822f109e2a8c12a4035800e00a4013806723ca21343ce826700122a8c02840278052002400b831d000e148401a81c50e7a192403b828305e2125c12a832104ea22641f0817d0da209f4284802680ef0714324823304ce1a2c435836700e2192c0fd40358052099c00b8009000e00d44b780772d4a0214605978f0d162ad40ac815e810b148401482f1092e0954190801902da489a03bc96f06ce50643258ab4806b0024290802904ce005c1b18649002201dc01a8303076500d6324831d10022014950886d0ea61b4444c85ef2666095200bc00b000e08f45da8363006a00a43248011002e019c03b8a992a8606ba00bc00b047a2ed43248363000e143c00b4035801608f45da8363004a019c8068b4e8017001c01a800b004a019c28781c516b20882005c035004a002a01ac035014e2ad40048085001600a4003815904da4f644aa8f4d02b6302a053c0850052001c1369242810b00d401482bb046607ec04280670236192a042c1c5000e124c2a9850f023e08cc1338b0b00d208ac1b394ac806b00a4003803500ce002c2878ef3044100d6014800702660aecaa1803507520a0c05383210109029e003803502660aecaa183a90506144c10983f3010b0c14a128069244d01bebba884d0f3a1762004c009038a00240378067004a00a400391d5183901be0038009183a0c040898b6e8013001c037800900ce59dc42688092f42) (q (ReplayFast.packedGroup 6 0x29e3518028814b1a84014409d86b6001a04dc123000d025e1478006812b19d4118407b851a001a03ac00d3055019e05f81a8809b00646b540218c9206e2008c01103121aa4358802100321732010c0110312016c15b86af0d621aa404a81f7002a09ec10a8021009a019c2098dff0229019e65b8114809b385c08a4021a1de1a14747401181360084026802904ce1144a688011089e32a491c82012446048c0d282e50b62079c6d085bb2e7602940978146809b1144a688011002a0adc02d82012446048c0d282e5068a0134209833f0d5622ca026c66b14bd00862288011002a065c2278075067601340338363005201ec10a8021092e19bc48590be80f700440cb844f002a01d419d80670052008424b866f1216451a03ac44f04ce083410d802900ce43b2026c44f0022065c19d804d00cf0adc2098f310d56083a026c44f067600440cb80290042058c04b8497009a104c101825b053100861178f30802311440088147002202bc228981c8023026c0108451025e0274033801100ea05641848f3080eb114440a80750026026c010812f00ce004404e81a105f604ac096813f0a7e18ec053818100f60154448856b02d1029e2c2846b093219ca03ac09b004204bc033801108a202740d0812b102a111c03a80a701ba07a41468352814f5a940d34075825e04ac2ad822b024a08dc31e843c80cf60340159701044e55d4c15402183a200bc0c84011813a1144008824f12fa3c0c18c8195048a316a008c45101365914033856f013a083c0958815089e01d400382fb045e070408c822b12b219d415b871105c2046c3e1982b0362068c010844d309600441b0835d044500461a7801080eb114404d964500ce15bc097809d0316205422780a702d2039c03a82d703020cec2e488bb02cd029e228809b2c8a019c2b7809d034204bc0958815088e156caba822b12b208dc11781c10e960d2415b80b90f8600c4051c0ab0a66053204ec09b2c8a114440a8447089e32a491c82012446068c0e880670ade06940948237002605b41a285b1067e00842d481c10e220274c258d391a92086c69e40a186c60874a568206813b093c6cc8cc5048a34e204dc30d0211024e07d808fa472009a046c01500a6083401d408b8d7a567c00140898e5e1cac2b84087937a4512004c0510011021633a822e80c7018c3c486890d024662040c709038101f67068da30d02389a036c55b00d901ee31e85e30b4101de4e08230807700ec0d640738516001a036c55702d100ee19e8330802f00ec06f801702f22cfa00bc11f002e04bc0a740178076050430e8177002d018e3c4918d0cfe4642027c051038100f62488252807704bc8f440259b1a365433c8d98803715cc01984910629006600c801b031200940e04039810200ea00cc077033204bc00d812b009e0ebc00c87250e4e01b419386e90e4e1c843928199075e132c0d2803d007202540f082a300e6018a01cc199075e0ca401e81a30df6062433a869d098a00e400a801103ae18ac57a91df0db2603402d9206807313144ae86fb034a01ec04e88c50072004a03dc00702a20d841ae848f01460c84bda406d834a0664353845100d900660cc812f075e132c19481a5003604ac02782b9012a0c9c00c86a7210d00660f181e100e60144741801880e7078c0f0828700e501de03b801a80db421c04a806c80c7018c0e5801880ef1d940c4407380e600ee04682728037006c01d95c10332013c097812b02b201dc228803d208614841949407276e078c15187571232022c18182b080ef00ec0cc877f003657040278451208500ee00d8163025604bc027803b00ee0094014904308a201e4248857680ef066401281e103be078c04a855702fe421c03e818314de02b4124403b8036155c095812f009e066401d809503be0a8c2e480771c0a01ec9c980850366610a03bc557004a421a01dc0251c0a54ec821401b825604bc0278199003601dc04383ff20861144229844b0b8221e401d853f0d8e421c37980890d4604746ac806f3056075c006808e810f013c097812b003601dc0cc8173012a07340f185c9034a021c22884530896421c92f88790d8e0224047cded1201021e027812f0256006c03b81a50332078400a82a303be078c0e6809522ea01ec04298430d8e4e4c154811c810b01ccb4c407b834a04bc227805b08925a64014823709221b1c08e939280ef066404281e1039a078c0ef82b300f645d403e8087089e016cb4c8029092601da043c0150ec61b747c591bf1daa474c04d90ae80f702140cc81e303be078400a817f034a073404a80ef08a2114c22596ff210e497c0d6869500f63b5c02f8293091e1214add830b171a08e43da408587fe410c228845308965bfc01d853f010a1a8c3f14085a086066403781eb2e2d01ee00a891f0366001c3a6822500fa05ea03bcc87015a0752039c1e303c2021c0d6401b825e066400d803d82f205cc081401b8332013c03b8073025e013c0cc860b06661c1c0b489590036410c2288c0708a601bc34a81d71bda09fa00dc7070c16163c0f081cd03be1dfc00d82bd17560a8c0288ded017221e401e8087084e5a6203bc0770b921dfa03bc61120861144229981903d601ba039c12b025e013c0cc80730a8a14fc48f80772086421c09b89c480ef001c0f081e303be1dfc61c8015044a) (ReplayFast.packedGroup 6 0x12c022802b02da24ac05e931280030044002805b002a014c0038041091e012c00e844101c601141908d5d00a200ac000970102e6280c59f80df052202e200ec007091e122400d8011000a016c00a805314b6007413b89b500b60054008804b007e008459d82fd064631ac2a8908f0f6635dc1ae80cb015204245ea816d0199008613b89b500b22cfc05c8013023a01ec1448c6b06ba4ebc5ea401d800e122413b89b5091e006c008800500b60054029804102d22b540168fcb16760d7402c8b3f00d5006e008800500b6005402980071ab2019c00b801b020e0084071801d091202c456a401d8022001402d801500a6008400380411ab2019c00b801b020e038c00e826f15c631bc038964d001d0086002805b000e004400a8d5900ce006c09580410682123c242814501ba31ba00ec011002a014c020802b0062015c2478485010e03cc637401b9ab2019c008801500a6273c7e88fcd081a015a00bc155002e5d3a003c00500b60054008801b0042014c0038d5902aa5d3c03380178056273a003c01b000a010400b80210022016c00a8053007e446c01980990f32211c003835d028a478c1214007802204bc0a1811f000a016c2ad8d8d288a010489e801500a604540e081cf08ce02ac22580bb027e05ccacf81d101ae001c20180b88037001402080110066006c13181f5008e09ba00dc00500820044019816900b6356403380e7002a014c88d8d8d1b1e44b489e810101fa04140838f6f117644ec1ac81110172004c007828906ba04dc094401780360044002805b002a156c08f93ad002e00840298d8d1b1644d48968f6f007e511400e80990f2a1e64423802505f2036c0b98466804b16a402096d50056068cc1583e51026217c30085fd2cf61744534865f17c1006e00d801701c2602c010800500b60044020801500a644f40158081263605b414480b880370014020805b002a00440198169013e036400d802100a636346c7913d0202041408380812e060b9c088844b0bd6004c14b80ec8037006c010c24f04c6088a00dc011002a00840134005802a00441338005004e006c2488021a472073a00dc011002a001401392390022005400280270036068413382d52296008440a81a5235e03d400880450642026c31e808500ee0c544eb40218022099c002801505aa42f418d802106ba07f4111401b80220054002831b04ce5574c088025039e358c16a848b2296006c27384f9064200dc010835d04ed00de00a809d05460a6c39a8094804b0014011c011002a023a002c0fb0022099c00a845301e200146b482e308ce569c23c801b0642042a00dc0150022022c13a80512dbd00160088267002a114c029844b01de03dc07881190236567c2e281a5000a511403181d1295e0504090836106ba05b47718222802b0054011801b1ac2237a011c1ed0331006e00a801b014e3584068401b8b720054008826701e204b476680f701de006c0428025033201f40118da1028100960f681e71ad1006e2dc80150022022404a814700f1005600a8069006d005600d8037002a00441338023285201e2011c2670022449489e84930289006e01b802501ee04b401e801b04165914a8182ca803700dc03080250b72008c02480eb0886004411b801a807b00dc0308025025a03dc01e804c80c3155c042403d8022138c2768187055e0f8c01e404d804a00dc2dc80f7020600440728121023e020c9f38401002501260428036804b00dc13380150022013408680250091013601b82670022358c0e792530922095404a4037802a010401b80a3038100de0268097009a004402d80d1024a591405a80372b3d013605380c51a8204e200ac04d002a004402d8073014a030422a844300c23532051c0a50e4a04f2039c003012e069406385bf02e6026c039409780223cc491c80ac809b005402640738896567c05b80d680c30104008811324a501360538011021e013200ac0a3002a01a491c812d04ce004401280ae802b124400a804d034220546b185bf24a6069409d8073012e0502026c19903c6013200ac4910916124c0088ecd01f203240cc801903de018400a80ff98de0d8c14040c98b7203dc07880c901d6112c22984910022026c039811701fe24a40d2813f2c8a13b412940a38022099c0348d8f1b1a028c23381cf02e616fc07780f1028104b62dc812c8147099c00880691b1a363c08a408b862a09d2003c0a3000d00a6045802880ef19d403b40058cea00120a4cd310051051e33a959080930cdc024410f821e00a2071c0e3005101ae0358006828b0cdc0a840238cea008a0a0c8c5000d016e02d8028827f0d1c003413d833e00a209cc3370c7d04de014833708d903460688028826b0cdc0c24133864a00a2096c675249d04a619b82f6824f0cdc4df4125866e0822091c2ad000d046e33a8886823319d4762411799fe001a089c2ed0051043619b8670821719d43364109a382001a081c675248d03de33a88d2801f003c00340f3a7d600a2078c675180d03be33a925081db240401440eb8cea4c0a072c6750fc5037e222802881bb00a44d1800681af263400340d5a9f200a2069d60f000d033e9038028819b4dfc00340c9923e001a063c64f00510316356802881871a9c01440c18d2e00a205fc695005102ee3498028816f181c01440ad8d7200a2055c6510051))) (q (ReplayFast.packedGroup 5 0x12140a2809b01ba03fa002c003000201a4020805b0332005400881ad00de00ec01c81cd017e030c149805f1dae123c11c80192dfa2842001c00100d2010402d8199002a00440038003021e0014037803b035a073401c80bf01860a4c02f8ed7091e08e45d04007800201a402d801500220ce4002c001033201540f58ffd0032273a001c00106c2006406940018002001402d80150022001c029800d00060d040438361034a0024018802f001e557422a854305ca073c107840d0675003e02080150156031c05d81bd026617b409181c08013003cc154003800603ec01180038022001402d8015000e014c0068041000600d422a8d63088600240e080150022012c028827509f200c459f894910c602e2004c04100220022001c00500b60054008804b001a001c02980032b3e069402c8b3f002624ac22580b9096a005c03d4003800a031c055800d000e000402d8041002a00440018c952b4e119c05d844b00360d8404d80d7001300240e0401ba232019482391210346007a006c011000a016c00a800700a60104006817302ee000c171832300ce0174021943a800f0014020801104c6001c0b98177102a0a8400184670176123c24480f9057d001e1318001000a016c02080150022001c0d68339011a085c1b0809b01ba006c24784850501006e0088015035a398c16980ae800f098c0028041000e093c10e401780225114093854e800f001402d80150022005c025800704c6093c00082d7053a01640b884890026080c25a850f006601b408a812f023a02e415a821f00f60d8414a83d2802f098c003824f053a006c2478011002a0014020825f04c6001c00b801d0126119c0f2880d03a200fc0008463108a2074496850b07ea10642d4884d0f3a21041278033012204bc05882b503f25d3c06d820306ce03a40108361019a0282010cdcb213220c438a8988803b123c00887c32e9e0944058803280370014131824f0082087200bc02b00fe005cc15400784c6093c0028041043a001402d80110882052407684b3003a033c2ac8001091e118c426879d000e035408a80bb0165001e01f94488003001402d8041002a0044003800104c60b141378489091e09dc00e81ac8003001402d801500220104000801b139a0084029980d000a016c00a8011000e0104000801b139a008463784850096014c01f8025002602f402089cd125609bc5348131023a02e40b48c7b02a614241b382890a462f82012c007000a0104000801b139a008463784850022016c00a80530062016413a804f00510086008800500b6005402980cf003a021cc1580bb1e110076008800500b611040a480ed002a) (q (ReplayFast.packedGroup 2 0x16c00a833903c2075c00c80151f263fdc7d4842f1fe5000e000806900b6066400a8011021e00140f580190006012c02c800702f216342cf92cb026a0c8c379800b053e014416380e32d85001e00080190695000e008800100d2043c0cc800503c200240018075000d00262bb80c30df5001e02d8041091e) (ReplayFast.packedGroup 0 0x20054008806900b6000c00c8343000201a400181990022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39443 : (runProg 6 (evenMask 217) (s39443,get4 s39443 0) p39443).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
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
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1751 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4597 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 29] [40] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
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
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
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
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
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
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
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
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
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
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h63 h64 h70 h78 h87 h90 h94 h102 h126 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u69 := (R u102 (R u78 (R u70 Z282 70) 78) 102)
  have u72 := (R u102 (R u78 (R u70 Z288 70) 78) 102)
  have u66 := (R u102 (R u78 (R u70 Z291 70) 78) 102)
  have u86 := (R u102 (R u78 (R u70 Z293 70) 78) 102)
  have u14 := (R u78 Z671 78)
  have u26 := (R u90 Z1307 90)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u102 (R u78 Z2364 78) 102) 109)
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s39443 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3615,(R Z7370 u16 16),(R u1 Z3 1)⟩,⟨(R (R (R Z1089 u69 69) u86 86) u87 87),Z4949,(R (R (R Z1089 u69 69) u86 86) u87 87),(R (R (R Z1089 u69 69) u86 86) u87 87)⟩,⟨(R u107 Z1828 107),(R Z5723 u126 126),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2653,Z6654,Z2653,Z2653⟩⟩,⟨⟨(R (R (R Z349 u69 69) u72 72) u87 87),Z3848,Z7489,(R (R (R Z349 u69 69) u72 72) u87 87)⟩,⟨(R Z1276 u26 26),Z5205,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2054,(R Z5860 u126 126),Z2054,Z2054⟩,⟨Z2850,(R Z6809 u94 94),Z2850,Z2850⟩⟩,⟨⟨Z602,Z4272,(R Z7629 u64 64),Z602⟩,⟨Z1432,Z5353,Z1432,Z1432⟩,⟨Z2242,(R Z6266 u16 16),Z2242,Z2242⟩,⟨(R u63 (R u43 Z3016 43) 63),(R Z7081 u64 64),(R u63 (R u43 Z3016 43) 63),(R u63 (R u43 Z3016 43) 63)⟩⟩,⟨⟨(R (R Z932 u66 66) u86 86),Z4572,(R (R Z7775 u64 64) u94 94),(R (R Z932 u66 66) u86 86)⟩,⟨(R u63 Z1585 63),(R Z5553 u87 87),(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨(R u49 Z2499 49),(R Z6458 u94 94),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3324,(R Z7261 u94 94),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z88,Z3680,(R (R Z7394 u16 16) u64 64),Z88⟩,⟨Z1149,Z4996,Z1149,Z1149⟩,⟨Z1867,Z5755,Z1867,Z1867⟩,⟨Z2677,(R Z6698 u64 64),Z2677,Z2677⟩⟩,⟨⟨(R u65 Z434 65),Z3880,(R (R Z7538 u64 64) u94 94),(R u65 Z434 65)⟩,⟨(R u90 Z1341 90),Z5253,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u102 Z2086 102),(R Z5993 u94 94),(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨Z2877,(R Z6830 u94 94),Z2877,Z2877⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4385 u87 87),(R Z7657 u94 94),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u90 Z1450 90),Z5375,(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u107 Z2274 107),(R Z6314 u94 94),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3079,(R Z7109 u94 94),Z3079,Z3079⟩⟩,⟨⟨(R Z988 u87 87),Z4610,(R (R Z7793 u64 64) u94 94),(R Z988 u87 87)⟩,⟨(R (R Z1623 u87 87) u127 127),(R (R Z5579 u87 87) u126 126),(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u113 Z2521 113),(R Z6490 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3413,(R Z7305 u16 16),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3758,Z7420,(R u8 Z146 8)⟩,⟨Z1165,Z5016,Z1165,Z1165⟩,⟨(R u109 (R u102 Z1918 102) 109),(R Z5781 u126 126),(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨(R u113 Z2725 113),(R Z6763 u64 64),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u78 Z498 78),Z4088,Z7576,(R u78 Z498 78)⟩,⟨Z1365,(R Z5275 u126 126),Z1365,Z1365⟩,⟨Z2179,Z6118,Z2179,Z2179⟩,⟨(R u49 Z2908 49),Z6863,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z755,Z4476,Z7679,Z755⟩,⟨Z1489,Z5405,Z1489,Z1489⟩,⟨(R u109 Z2321 109),Z6372,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u45 Z3115 45),(R (R Z7144 u64 64) u94 94),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z1004,Z4684,(R Z7831 u64 64),Z1004⟩,⟨Z1660,Z5669,Z1660,Z1660⟩,⟨(R u113 Z2553 113),(R Z6568 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3488,(R Z7329 u16 16),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u72 72),Z3800,(R Z7456 u94 94),(R (R Z190 u66 66) u72 72)⟩,⟨(R u22 Z1214 22),Z5044,(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨(R Z2017 u47 47),Z5811,(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨(R u63 Z2807 63),Z6786,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u107 Z557 107),Z4208,(R (R Z7604 u64 64) u94 94),(R u107 Z557 107)⟩,⟨Z1404,Z5304,Z1404,Z1404⟩,⟨(R (R u43 Z2225 43) u47 47),(R Z6198 u94 94),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨(R Z2968 u26 26),(R Z7053 u16 16),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u78 Z815 78),Z4528,(R Z7736 u94 94),(R u78 Z815 78)⟩,⟨(R u22 Z1528 22),(R Z5532 u87 87),(R u22 Z1528 22),(R u22 Z1528 22)⟩,⟨(R (R Z2457 u16 16) u47 47),Z6420,(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨(R (R u63 (R Z3236 u47 47) 63) u64 64),(R Z7214 u64 64),(R (R u63 (R Z3236 u47 47) 63) u64 64),(R (R u63 (R Z3236 u47 47) 63) u64 64)⟩⟩,⟨⟨Z1027,Z4926,Z1027,Z1027⟩,⟨Z1731,(R Z5700 u126 126),Z1731,Z1731⟩,⟨(R u113 Z2605 113),(R Z6596 u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3560,(R Z7349 u16 16),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3619,(R Z7377 u16 16),(R u1 Z18 1)⟩,⟨(R (R Z1094 u69 69) u87 87),(R Z4969 u87 87),(R (R Z1094 u69 69) u87 87),(R (R Z1094 u69 69) u87 87)⟩,⟨Z1840,Z5735,Z1840,Z1840⟩,⟨Z2662,Z6664,Z2662,Z2662⟩⟩,⟨⟨(R u8 Z360 8),Z3861,(R Z7503 u94 94),(R u8 Z360 8)⟩,⟨(R u90 Z1283 90),(R Z5225 u87 87),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u8 Z2058 8),(R Z5869 u126 126),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2859,Z6813,Z2859,Z2859⟩⟩,⟨⟨Z611,Z4288,Z7635,Z611⟩,⟨(R Z1437 u26 26),Z5358,(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u43 Z2246 43),(R Z6278 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u107 Z3035 107),Z7091,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z958,Z4576,(R Z7779 u94 94),Z958⟩,⟨Z1589,(R (R Z5557 u87 87) u126 126),Z1589,Z1589⟩,⟨(R u113 Z2508 113),Z6468,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3337,(R Z7286 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3688,Z7399,(R u1 Z104 1)⟩,⟨Z1153,(R Z5000 u126 126),Z1153,Z1153⟩,⟨Z1875,(R Z5759 u126 126),Z1875,Z1875⟩,⟨Z2681,(R Z6710 u64 64),Z2681,Z2681⟩⟩,⟨⟨Z459,Z3884,Z7557,Z459⟩,⟨(R u90 Z1348 90),Z5258,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R Z2100 u72 72),Z6006,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2882,Z6843,Z2882,Z2882⟩⟩,⟨⟨(R u109 Z663 109),(R Z4400 u87 87),Z7665,(R u109 Z663 109)⟩,⟨(R u90 Z1454 90),Z5379,(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u107 Z2278 107),Z6328,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3091,Z7116,Z3091,Z3091⟩⟩,⟨⟨Z992,(R Z4615 u126 126),Z7805,Z992⟩,⟨Z1627,Z5653,Z1627,Z1627⟩,⟨(R u49 Z2525 49),Z6514,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3427,(R (R Z7311 u16 16) u94 94),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u8 Z154 8),Z3762,Z7427,(R u8 Z154 8)⟩,⟨Z1172,Z5022,Z1172,Z1172⟩,⟨(R u102 (R u70 Z1976 70) 102),Z5796,(R u102 (R u70 Z1976 70) 102),(R u102 (R u70 Z1976 70) 102)⟩,⟨(R u22 Z2749 22),(R Z6769 u16 16),(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨(R u43 Z519 43),Z4104,(R Z7587 u64 64),(R u43 Z519 43)⟩,⟨Z1384,Z5281,Z1384,Z1384⟩,⟨(R Z2203 u110 110),Z6132,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u113 Z2928 113),Z6870,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z767,Z4492,Z7683,Z767⟩,⟨Z1505,Z5412,Z1505,Z1505⟩,⟨(R u109 Z2325 109),Z6386,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 Z3150 109),(R Z7162 u64 64),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z1008,Z4696,Z7837,Z1008⟩,⟨Z1670,Z5675,Z1670,Z1670⟩,⟨(R u113 Z2557 113),(R Z6576 u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3496,(R Z7333 u16 16),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z300,Z3825,(R (R Z7460 u64 64) u94 94),Z300⟩,⟨(R u8 Z1218 8),(R Z5049 u126 126),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R Z2022 u47 47),Z5840,(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨(R Z2834 u127 127),(R Z6792 u64 64),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨Z568,Z4218,Z7612,Z568⟩,⟨Z1410,(R Z5310 u126 126),Z1410,Z1410⟩,⟨(R u107 Z2229 107),(R Z6230 u64 64),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u90 Z2976 90),(R (R Z7059 u16 16) u94 94),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R Z828 u72 72),Z4536,(R (R Z7740 u64 64) u94 94),(R Z828 u72 72)⟩,⟨Z1573,(R Z5537 u87 87),Z1573,Z1573⟩,⟨Z2478,Z6430,Z2478,Z2478⟩,⟨Z3309,Z7223,Z3309,Z3309⟩⟩,⟨⟨Z1031,Z4931,Z1031,Z1031⟩,⟨(R Z1756 u38 38),Z5708,(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u113 Z2616 113),Z6612,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3578,(R Z7356 u16 16),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3637,(R Z7383 u16 16),(R u65 Z32 65)⟩,⟨(R u22 Z1100 22),(R Z4974 u87 87),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1852,(R Z5741 u126 126),Z1852,Z1852⟩,⟨Z2669,Z6676,Z2669,Z2669⟩⟩,⟨⟨(R (R u8 (R Z375 u6 6) 8) u16 16),Z3866,(R Z7522 u94 94),(R (R u8 (R Z375 u6 6) 8) u16 16)⟩,⟨(R u90 Z1290 90),(R Z5230 u87 87),(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨(R u8 Z2068 8),Z5974,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2867,Z6819,Z2867,Z2867⟩⟩,⟨⟨Z615,(R Z4305 u126 126),Z7647,Z615⟩,⟨(R u90 Z1442 90),Z5363,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u43 Z2250 43),(R (R Z6290 u16 16) u64 64),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3052,Z7099,Z3052,Z3052⟩⟩,⟨⟨Z970,(R Z4584 u126 126),(R Z7784 u94 94),Z970⟩,⟨Z1599,(R Z5569 u87 87),Z1599,Z1599⟩,⟨(R u113 Z2512 113),Z6474,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3357,(R Z7297 u16 16),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3716,Z7407,(R u65 Z118 65)⟩,⟨Z1157,Z5006,Z1157,Z1157⟩,⟨Z1882,Z5771,Z1882,Z1882⟩,⟨(R u49 Z2694 49),(R Z6739 u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R (R Z482 u14 14) u26 26),(R Z4066 u87 87),Z7568,(R (R Z482 u14 14) u26 26)⟩,⟨(R (R u90 Z1355 90) u94 94),Z5264,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6014,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2886,(R Z6850 u94 94),Z2886,Z2886⟩⟩,⟨⟨(R (R (R u78 Z720 78) u94 94) u110 110),(R Z4412 u87 87),Z7669,(R (R (R u78 Z720 78) u94 94) u110 110)⟩,⟨Z1458,Z5385,Z1458,Z1458⟩,⟨(R u45 Z2306 45),Z6340,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3100,Z7129,Z3100,Z3100⟩⟩,⟨⟨Z996,Z4660,(R Z7816 u64 64),Z996⟩,⟨(R (R Z1648 u16 16) u64 64),Z5659,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u49 Z2529 49),(R Z6536 u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3437,(R Z7321 u16 16),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z161,Z3767,Z7431,Z161⟩,⟨(R u22 Z1205 22),Z5026,(R u22 Z1205 22),(R u22 Z1205 22)⟩,⟨(R u102 (R u70 Z1985 70) 102),(R Z5800 u126 126),(R u102 (R u70 Z1985 70) 102),(R u102 (R u70 Z1985 70) 102)⟩,⟨(R u102 Z2772 102),(R Z6775 u16 16),(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨Z533,Z4112,(R Z7596 u64 64),Z533⟩,⟨Z1392,Z5294,Z1392,Z1392⟩,⟨(R u43 Z2212 43),Z6148,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2946,Z6874,Z2946,Z2946⟩⟩,⟨⟨Z775,Z4499,(R Z7687 u64 64),Z775⟩,⟨Z1510,(R Z5522 u87 87),Z1510,Z1510⟩,⟨(R u45 Z2330 45),Z6402,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3179 u64 64),(R Z7171 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z1018,Z4710,Z7844,Z1018⟩,⟨(R Z1674 u94 94),Z5687,(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨(R u49 Z2578 49),(R Z6582 u94 94),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3505,(R Z7338 u16 16),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u8 Z309 8),Z3831,Z7474,(R u8 Z309 8)⟩,⟨(R (R (R Z1248 u72 72) u86 86) u87 87),(R Z5194 u87 87),(R (R (R Z1248 u72 72) u86 86) u87 87),(R (R (R Z1248 u72 72) u86 86) u87 87)⟩,⟨Z2035,Z5847,Z2035,Z2035⟩,⟨(R (R Z2838 u87 87) u127 127),(R Z6797 u94 94),(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩⟩,⟨⟨(R Z586 u16 16),Z4236,Z7618,(R Z586 u16 16)⟩,⟨Z1418,(R Z5331 u87 87),Z1418,Z1418⟩,⟨(R u107 Z2234 107),(R Z6244 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u90 Z2992 90),(R Z7065 u16 16),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4548 u126 126),Z7759,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1577,(R Z5542 u87 87),Z1577,Z1577⟩,⟨(R Z2482 u110 110),Z6438,(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨(R (R Z3313 u126 126) u127 127),Z7233,(R (R Z3313 u126 126) u127 127),(R (R Z3313 u126 126) u127 127)⟩⟩,⟨⟨Z1037,(R Z4938 u87 87),Z1037,Z1037⟩,⟨(R Z1781 u66 66),Z5713,(R Z1781 u66 66),(R Z1781 u66 66)⟩,⟨Z2645,Z6624,Z2645,Z2645⟩,⟨Z3585,(R (R Z7362 u16 16) u94 94),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3649,(R Z7388 u16 16),(R u1 Z39 1)⟩,⟨(R u22 Z1108 22),Z4991,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1859,Z5747,Z1859,Z1859⟩,⟨Z2673,Z6690,Z2673,Z2673⟩⟩,⟨⟨(R (R u8 (R Z379 u6 6) 8) u16 16),Z3875,(R Z7533 u94 94),(R (R u8 (R Z379 u6 6) 8) u16 16)⟩,⟨Z1306,Z5247,Z1306,Z1306⟩,⟨(R u102 Z2078 102),Z5984,(R u102 Z2078 102),(R u102 Z2078 102)⟩,⟨Z2873,Z6823,Z2873,Z2873⟩⟩,⟨⟨(R u45 Z631 45),(R Z4378 u87 87),(R Z7653 u94 94),(R u45 Z631 45)⟩,⟨Z1446,Z5368,Z1446,Z1446⟩,⟨(R u107 Z2270 107),Z6300,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3072,Z7103,Z3072,Z3072⟩⟩,⟨⟨(R Z983 u87 87),Z4599,(R Z7788 u94 94),(R Z983 u87 87)⟩,⟨(R Z1619 u87 87),(R Z5574 u87 87),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u113 Z2516 113),Z6482,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3395,(R Z7301 u16 16),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3733,Z7415,(R u65 Z128 65)⟩,⟨Z1161,(R Z5010 u126 126),Z1161,Z1161⟩,⟨Z1887,Z5776,Z1887,Z1887⟩,⟨(R u113 Z2714 113),(R Z6747 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u78 Z486 78),Z4078,Z7572,(R u78 Z486 78)⟩,⟨(R (R u90 Z1359 90) u94 94),Z5270,(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2175,(R Z6108 u16 16),Z2175,Z2175⟩,⟨Z2890,(R Z6854 u94 94),Z2890,Z2890⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z4472,Z7675,(R (R Z747 u16 16) u47 47)⟩,⟨Z1467,Z5400,Z1467,Z1467⟩,⟨(R u45 Z2310 45),Z6354,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3104,(R Z7140 u94 94),Z3104,Z3104⟩⟩,⟨⟨Z1000,Z4676,(R Z7822 u64 64),Z1000⟩,⟨Z1656,Z5665,Z1656,Z1656⟩,⟨(R u113 Z2549 113),Z6552,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3463,(R Z7325 u16 16),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z177,Z3793,Z7449,Z177⟩,⟨Z1210,Z5039,Z1210,Z1210⟩,⟨Z2006,(R Z5805 u126 126),Z2006,Z2006⟩,⟨(R u63 Z2796 63),Z6780,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4116 u126 126),(R Z7600 u94 94),(R u107 Z548 107)⟩,⟨Z1397,Z5299,Z1397,Z1397⟩,⟨(R u43 Z2218 43),Z6160,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2957,(R Z6883 u64 64),Z2957,Z2957⟩⟩,⟨⟨(R u78 Z807 78),(R Z4508 u126 126),Z7708,(R u78 Z807 78)⟩,⟨(R Z1516 u94 94),(R Z5527 u87 87),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6412,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3184 u64 64),(R Z7182 u16 16),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨Z1022,(R Z4722 u126 126),(R Z7848 u64 64),Z1022⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5694,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2591 49),(R Z6588 u94 94),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3540,(R (R Z7342 u16 16) u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z320,Z3842,Z7480,Z320⟩,⟨(R (R Z1252 u72 72) u87 87),Z5199,(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨Z2046,Z5854,Z2046,Z2046⟩,⟨Z2843,Z6802,Z2843,Z2843⟩⟩,⟨⟨(R Z590 u16 16),(R Z4246 u126 126),Z7624,(R Z590 u16 16)⟩,⟨Z1422,(R Z5336 u87 87),Z1422,Z1422⟩,⟨(R u107 Z2238 107),(R Z6256 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u63 (R u43 Z3005 43) 63),Z7076,(R u63 (R u43 Z3005 43) 63),(R u63 (R u43 Z3005 43) 63)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4564,(R Z7768 u64 64),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u63 Z1581 63),(R Z5547 u87 87),(R u63 Z1581 63),(R u63 Z1581 63)⟩,⟨Z2486,(R Z6448 u64 64),Z2486,Z2486⟩,⟨Z3317,(R Z7257 u94 94),Z3317,Z3317⟩⟩,⟨⟨Z1041,Z4943,Z1041,Z1041⟩,⟨(R u107 Z1815 107),Z5719,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2649,Z6638,Z2649,Z2649⟩,⟨Z3595,(R (R Z7366 u16 16) u94 94),Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3616,(R Z7373 u16 16),(R u1 Z5 1)⟩,⟨(R (R Z1090 u86 86) u87 87),(R Z4950 u126 126),(R (R Z1090 u86 86) u87 87),(R (R Z1090 u86 86) u87 87)⟩,⟨(R u107 Z1830 107),Z5732,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2654,Z6658,Z2654,Z2654⟩⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u87 87),Z3858,(R Z7492 u94 94),(R (R (R Z350 u69 69) u72 72) u87 87)⟩,⟨(R Z1278 u26 26),(R Z5206 u126 126),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2055,Z5863,Z2055,Z2055⟩,⟨Z2852,Z6810,Z2852,Z2852⟩⟩,⟨⟨Z603,Z4277,Z7630,Z603⟩,⟨Z1433,Z5354,Z1433,Z1433⟩,⟨(R u43 Z2243 43),(R Z6270 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u63 (R u43 Z3018 43) 63),Z7083,(R u63 (R u43 Z3018 43) 63),(R u63 (R u43 Z3018 43) 63)⟩⟩,⟨⟨Z936,Z4573,(R Z7776 u94 94),Z936⟩,⟨Z1586,(R Z5554 u87 87),Z1586,Z1586⟩,⟨(R u49 Z2505 49),(R Z6460 u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3325,(R (R Z7264 u64 64) u94 94),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3683,(R Z7395 u16 16),(R u1 Z91 1)⟩,⟨Z1150,Z4997,Z1150,Z1150⟩,⟨Z1869,Z5756,Z1869,Z1869⟩,⟨Z2678,(R Z6700 u64 64),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z440 65),Z3881,(R Z7545 u64 64),(R u65 Z440 65)⟩,⟨(R u90 Z1342 90),Z5254,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u102 Z2087 102),(R Z5994 u94 94),(R u102 Z2087 102),(R u102 Z2087 102)⟩,⟨Z2879,Z6833,Z2879,Z2879⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4388 u87 87),(R Z7658 u94 94),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u90 Z1451 90),Z5376,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u107 Z2275 107),(R Z6316 u94 94),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3083,Z7111,Z3083,Z3083⟩⟩,⟨⟨Z989,Z4612,(R Z7794 u94 94),Z989⟩,⟨(R (R Z1624 u87 87) u127 127),(R Z5581 u87 87),(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨Z2522,(R Z6492 u64 64),Z2522,Z2522⟩,⟨Z3417,(R (R Z7306 u16 16) u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u8 Z148 8),Z3759,(R Z7422 u64 64),(R u8 Z148 8)⟩,⟨Z1166,Z5017,Z1166,Z1166⟩,⟨(R u109 (R u102 Z1924 102) 109),Z5783,(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨(R u113 Z2726 113),(R Z6764 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u90 Z501 90),Z4096,(R Z7577 u64 64),(R u90 Z501 90)⟩,⟨Z1366,Z5278,Z1366,Z1366⟩,⟨Z2195,Z6120,Z2195,Z2195⟩,⟨(R u49 Z2911 49),Z6865,(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨Z756,Z4480,Z7680,Z756⟩,⟨Z1490,(R Z5406 u126 126),Z1490,Z1490⟩,⟨(R u109 Z2322 109),Z6374,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u63 (R u45 Z3117 45) 63),Z7149,(R u63 (R u45 Z3117 45) 63),(R u63 (R u45 Z3117 45) 63)⟩⟩,⟨⟨Z1005,(R Z4686 u126 126),Z7833,Z1005⟩,⟨Z1661,(R Z5670 u126 126),Z1661,Z1661⟩,⟨(R u113 Z2554 113),(R Z6570 u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3489,(R Z7330 u16 16),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3811,(R Z7457 u94 94),(R Z191 u66 66)⟩,⟨(R u22 (R u8 Z1215 8) 22),(R Z5045 u126 126),(R u22 (R u8 Z1215 8) 22),(R u22 (R u8 Z1215 8) 22)⟩,⟨(R Z2018 u47 47),(R Z5812 u126 126),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨Z2810,Z6787,Z2810,Z2810⟩⟩,⟨⟨(R u107 Z558 107),Z4212,Z7608,(R u107 Z558 107)⟩,⟨Z1407,(R Z5305 u126 126),Z1407,Z1407⟩,⟨(R u107 Z2226 107),(R Z6200 u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z2970 u26 26),(R Z7054 u16 16),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u78 Z816 78),Z4530,(R Z7737 u94 94),(R u78 Z816 78)⟩,⟨(R u22 Z1534 22),(R Z5533 u87 87),(R u22 Z1534 22),(R u22 Z1534 22)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),Z6422,(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨(R u63 (R Z3237 u47 47) 63),Z7215,(R u63 (R Z3237 u47 47) 63),(R u63 (R Z3237 u47 47) 63)⟩⟩,⟨⟨Z1028,Z4927,Z1028,Z1028⟩,⟨Z1751,Z5702,Z1751,Z1751⟩,⟨(R u113 Z2612 113),(R (R Z6598 u64 64) u94 94),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3561,(R (R Z7352 u16 16) u64 64),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3620,(R Z7379 u16 16),(R u65 Z25 65)⟩,⟨(R u22 Z1096 22),(R Z4970 u87 87),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1847,(R Z5736 u126 126),Z1847,Z1847⟩,⟨Z2663,(R Z6670 u64 64),Z2663,Z2663⟩⟩,⟨⟨(R u8 Z363 8),Z3862,Z7507,(R u8 Z363 8)⟩,⟨(R u90 Z1284 90),(R Z5226 u87 87),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u8 Z2059 8),Z5960,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨(R Z2864 u64 64),Z6814,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z612,Z4294,(R Z7643 u94 94),Z612⟩,⟨(R Z1439 u26 26),Z5359,(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨(R u43 Z2247 43),(R Z6280 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u107 Z3041 107),Z7092,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z959,Z4578,(R (R Z7781 u64 64) u94 94),Z959⟩,⟨(R u63 Z1590 63),(R Z5566 u87 87),(R u63 Z1590 63),(R u63 Z1590 63)⟩,⟨(R u113 Z2509 113),Z6469,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3339,(R Z7289 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3707,Z7401,(R u65 Z115 65)⟩,⟨Z1154,Z5002,Z1154,Z1154⟩,⟨Z1876,Z5768,Z1876,Z1876⟩,⟨(R u49 Z2682 49),(R Z6712 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z463,Z3885,(R Z7560 u64 64),Z463⟩,⟨(R u90 Z1349 90),Z5259,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6008,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2883,Z6844,Z2883,Z2883⟩⟩,⟨⟨(R u78 (R u70 Z699 70) 78),(R Z4404 u87 87),(R Z7666 u64 64),(R u78 (R u70 Z699 70) 78)⟩,⟨(R u90 Z1455 90),(R Z5380 u126 126),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u45 Z2299 45),Z6332,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3096,(R Z7117 u64 64),Z3096,Z3096⟩⟩,⟨⟨Z993,(R Z4616 u126 126),(R Z7811 u64 64),Z993⟩,⟨Z1630,Z5654,Z1630,Z1630⟩,⟨(R u49 Z2526 49),Z6518,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3432,(R Z7316 u16 16),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3763,Z7428,(R u8 Z158 8)⟩,⟨Z1201,Z5023,Z1201,Z1201⟩,⟨(R u102 (R u70 Z1979 70) 102),Z5797,(R u102 (R u70 Z1979 70) 102),(R u102 (R u70 Z1979 70) 102)⟩,⟨(R u22 Z2752 22),(R (R Z6770 u16 16) u94 94),(R u22 Z2752 22),(R u22 Z2752 22)⟩⟩,⟨⟨(R u43 Z522 43),Z4106,(R Z7588 u94 94),(R u43 Z522 43)⟩,⟨Z1385,Z5282,Z1385,Z1385⟩,⟨(R Z2204 u110 110),(R Z6134 u94 94),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u113 Z2934 113),Z6871,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z772,Z4496,(R Z7684 u64 64),Z772⟩,⟨Z1506,(R Z5413 u126 126),Z1506,Z1506⟩,⟨(R u109 Z2326 109),Z6392,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 Z3151 109),Z7164,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z1009,Z4700,Z7838,Z1009⟩,⟨Z1671,Z5676,Z1671,Z1671⟩,⟨(R u113 Z2558 113),(R Z6577 u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3498,(R (R Z7334 u16 16) u94 94),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u8 Z302 8),Z3826,Z7464,(R u8 Z302 8)⟩,⟨(R u8 Z1220 8),Z5051,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2026,(R Z5841 u126 126),Z2026,Z2026⟩,⟨(R (R Z2835 u87 87) u127 127),Z6793,(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩⟩,⟨⟨Z573,Z4220,Z7613,Z573⟩,⟨Z1411,(R Z5328 u87 87),Z1411,Z1411⟩,⟨(R u107 Z2230 107),(R Z6234 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u90 Z2982 90),(R Z7062 u16 16),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4540,(R Z7747 u64 64),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1574,(R Z5538 u87 87),Z1574,Z1574⟩,⟨Z2479,Z6432,Z2479,Z2479⟩,⟨Z3310,(R Z7226 u64 64),Z3310,Z3310⟩⟩,⟨⟨Z1032,Z4933,Z1032,Z1032⟩,⟨(R u102 Z1768 102),Z5710,(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R u113 Z2617 113),Z6614,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3579,(R Z7357 u16 16),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3639,(R Z7384 u16 16),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R u22 Z1102 22),(R Z4975 u87 87),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1853,Z5743,Z1853,Z1853⟩,⟨Z2670,Z6678,Z2670,Z2670⟩⟩,⟨⟨(R u8 (R Z376 u6 6) 8),Z3868,Z7526,(R u8 (R Z376 u6 6) 8)⟩,⟨Z1292,(R Z5231 u87 87),Z1292,Z1292⟩,⟨(R u8 Z2069 8),Z5978,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2868,(R Z6820 u94 94),Z2868,Z2868⟩⟩,⟨⟨Z616,(R Z4307 u126 126),Z7648,Z616⟩,⟨(R u90 Z1443 90),Z5364,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u43 Z2251 43),(R (R Z6292 u16 16) u64 64),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3056,Z7100,Z3056,Z3056⟩⟩,⟨⟨Z971,Z4593,(R Z7785 u94 94),Z971⟩,⟨Z1601,(R (R Z5570 u87 87) u126 126),Z1601,Z1601⟩,⟨(R u113 Z2513 113),Z6476,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3359,(R (R Z7298 u16 16) u94 94),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3719,Z7411,(R u65 Z125 65)⟩,⟨Z1158,Z5007,Z1158,Z1158⟩,⟨Z1884,(R Z5772 u126 126),Z1884,Z1884⟩,⟨(R u113 Z2708 113),Z6740,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4068 u87 87),(R Z7569 u94 94),(R Z483 u26 26)⟩,⟨(R (R u90 Z1356 90) u94 94),Z5265,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6022,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2887,(R Z6851 u94 94),Z2887,Z2887⟩⟩,⟨⟨Z724,(R (R Z4414 u87 87) u126 126),(R Z7672 u64 64),Z724⟩,⟨Z1459,Z5387,Z1459,Z1459⟩,⟨(R u45 Z2307 45),(R Z6346 u64 64),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3101,Z7134,Z3101,Z3101⟩⟩,⟨⟨Z997,Z4664,(R Z7817 u64 64),Z997⟩,⟨(R (R Z1649 u16 16) u64 64),Z5660,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u49 Z2530 49),Z6540,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3439,(R Z7322 u16 16),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z165,Z3771,(R Z7433 u64 64),Z165⟩,⟨Z1206,(R Z5027 u126 126),Z1206,Z1206⟩,⟨(R u102 (R u70 Z1988 70) 102),Z5802,(R u102 (R u70 Z1988 70) 102),(R u102 (R u70 Z1988 70) 102)⟩,⟨(R (R Z2782 u86 86) u126 126),(R Z6776 u16 16),(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4113 u126 126),(R Z7597 u94 94),(R u107 Z542 107)⟩,⟨Z1393,Z5295,Z1393,Z1393⟩,⟨(R u43 Z2213 43),Z6152,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2947,(R Z6877 u64 64),Z2947,Z2947⟩⟩,⟨⟨Z776,Z4500,(R Z7700 u94 94),Z776⟩,⟨(R Z1513 u94 94),(R Z5523 u87 87),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2332 45),Z6404,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3180 u64 64),(R Z7172 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z1019,Z4712,(R Z7845 u64 64),Z1019⟩,⟨(R Z1675 u94 94),Z5689,(R Z1675 u94 94),(R Z1675 u94 94)⟩,⟨(R u49 Z2579 49),(R Z6584 u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3506,(R Z7339 u16 16),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u8 Z310 8),Z3832,Z7475,(R u8 Z310 8)⟩,⟨(R (R Z1249 u86 86) u87 87),Z5196,(R (R Z1249 u86 86) u87 87),(R (R Z1249 u86 86) u87 87)⟩,⟨Z2038,(R Z5848 u126 126),Z2038,Z2038⟩,⟨(R (R Z2839 u87 87) u127 127),Z6798,(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨(R Z587 u16 16),Z4238,Z7619,(R Z587 u16 16)⟩,⟨Z1419,(R Z5333 u87 87),Z1419,Z1419⟩,⟨(R u107 Z2235 107),(R Z6246 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z2993 u126 126),(R (R Z7067 u16 16) u64 64),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4554,(R Z7762 u64 64),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1578,(R Z5544 u87 87),Z1578,Z1578⟩,⟨(R Z2483 u110 110),Z6440,(R Z2483 u110 110),(R Z2483 u110 110)⟩,⟨(R (R Z3314 u126 126) u127 127),Z7234,(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩,⟨⟨Z1038,Z4940,Z1038,Z1038⟩,⟨Z1784,Z5714,Z1784,Z1784⟩,⟨Z2646,(R Z6628 u64 64),Z2646,Z2646⟩,⟨Z3586,(R (R Z7363 u16 16) u94 94),Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3652,(R (R Z7391 u16 16) u64 64),(R u1 Z43 1)⟩,⟨(R u22 Z1110 22),Z4992,(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨Z1861,(R Z5748 u126 126),Z1861,Z1861⟩,⟨Z2674,Z6692,Z2674,Z2674⟩⟩,⟨⟨Z406,Z3876,(R Z7534 u94 94),Z406⟩,⟨(R u90 Z1335 90),Z5248,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2080,Z5986,Z2080,Z2080⟩,⟨Z2874,Z6824,Z2874,Z2874⟩⟩,⟨⟨(R u45 Z633 45),(R Z4380 u87 87),(R Z7654 u94 94),(R u45 Z633 45)⟩,⟨Z1447,Z5370,Z1447,Z1447⟩,⟨(R u107 Z2271 107),Z6302,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R Z3073 u64 64),Z7104,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z984 u87 87),Z4600,(R (R Z7790 u64 64) u94 94),(R Z984 u87 87)⟩,⟨(R (R Z1620 u87 87) u127 127),(R (R Z5575 u87 87) u126 126),(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u113 Z2517 113),Z6484,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3397,(R Z7302 u16 16),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3735,Z7417,(R u65 Z130 65)⟩,⟨Z1162,Z5012,Z1162,Z1162⟩,⟨Z1888,(R Z5777 u126 126),Z1888,Z1888⟩,⟨(R u113 Z2718 113),(R Z6748 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u90 Z488 90),Z4079,Z7573,(R u90 Z488 90)⟩,⟨Z1360,Z5271,Z1360,Z1360⟩,⟨Z2176,Z6110,Z2176,Z2176⟩,⟨Z2891,(R (R Z6855 u64 64) u94 94),Z2891,Z2891⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z4473,Z7676,(R (R Z748 u16 16) u47 47)⟩,⟨Z1468,(R Z5401 u126 126),Z1468,Z1468⟩,⟨(R u45 Z2311 45),Z6356,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3105,(R Z7141 u94 94),Z3105,Z3105⟩⟩,⟨⟨Z1001,Z4678,Z7823,Z1001⟩,⟨Z1657,Z5666,Z1657,Z1657⟩,⟨(R u113 Z2550 113),Z6554,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3464,(R Z7326 u16 16),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z187,Z3794,(R Z7452 u64 64),Z187⟩,⟨(R u8 Z1211 8),(R Z5040 u126 126),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2008,Z5807,Z2008,Z2008⟩,⟨Z2797,Z6781,Z2797,Z2797⟩⟩,⟨⟨(R u107 Z551 107),Z4192,(R Z7601 u94 94),(R u107 Z551 107)⟩,⟨Z1399,Z5300,Z1399,Z1399⟩,⟨(R u43 Z2222 43),(R Z6168 u64 64),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2958,Z7040,Z2958,Z2958⟩⟩,⟨⟨Z809,Z4514,(R Z7729 u64 64),Z809⟩,⟨(R Z1517 u94 94),(R Z5528 u87 87),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6414 u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R (R u63 (R Z3232 u47 47) 63) u64 64),(R Z7184 u16 16),(R (R u63 (R Z3232 u47 47) 63) u64 64),(R (R u63 (R Z3232 u47 47) 63) u64 64)⟩⟩,⟨⟨Z1023,(R Z4724 u126 126),(R Z7850 u64 64),Z1023⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5696 u126 126),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2602 113),(R Z6590 u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3553,(R (R Z7344 u16 16) u94 94),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z344,Z3843,(R Z7482 u64 64),Z344⟩,⟨(R (R Z1253 u72 72) u86 86),Z5202,(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,⟨Z2047,(R Z5855 u126 126),Z2047,Z2047⟩,⟨Z2844,Z6804,Z2844,Z2844⟩⟩,⟨⟨(R Z591 u16 16),(R Z4248 u126 126),(R Z7626 u64 64),(R Z591 u16 16)⟩,⟨Z1423,(R Z5337 u87 87),Z1423,Z1423⟩,⟨(R u107 Z2239 107),(R (R Z6258 u16 16) u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u43 Z3007 43),Z7077,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨Z883,Z4566,(R Z7769 u94 94),Z883⟩,⟨(R u63 Z1582 63),(R Z5548 u87 87),(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨(R u49 Z2490 49),Z6450,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3318,(R Z7258 u94 94),Z3318,Z3318⟩⟩,⟨⟨Z1042,Z4945,Z1042,Z1042⟩,⟨(R u107 Z1818 107),Z5720,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2650,Z6646,Z2650,Z2650⟩,⟨Z3601,(R (R Z7367 u16 16) u94 94),Z3601,Z3601⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3617,(R Z7374 u16 16),(R u1 Z9 1)⟩,⟨(R (R (R Z1091 u69 69) u86 86) u87 87),(R Z4967 u87 87),(R (R (R Z1091 u69 69) u86 86) u87 87),(R (R (R Z1091 u69 69) u86 86) u87 87)⟩,⟨Z1833,Z5733,Z1833,Z1833⟩,⟨Z2659,Z6660,Z2659,Z2659⟩⟩,⟨⟨(R (R Z352 u69 69) u87 87),Z3859,(R Z7500 u64 64),(R (R Z352 u69 69) u87 87)⟩,⟨(R Z1279 u26 26),(R Z5223 u87 87),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u8 Z2056 8),(R Z5864 u126 126),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2853,Z6811,Z2853,Z2853⟩⟩,⟨⟨Z608,Z4278,(R Z7632 u64 64),Z608⟩,⟨(R Z1434 u26 26),Z5356,(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u43 Z2244 43),(R Z6272 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u107 Z3028 107),(R Z7086 u94 94),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z941,Z4574,(R Z7777 u94 94),Z941⟩,⟨(R u63 Z1587 63),(R Z5555 u87 87),(R u63 Z1587 63),(R u63 Z1587 63)⟩,⟨(R u113 Z2506 113),Z6464,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3326,(R Z7271 u64 64),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3684,(R (R Z7397 u16 16) u64 64),(R u1 Z92 1)⟩,⟨Z1151,Z4998,Z1151,Z1151⟩,⟨Z1870,Z5757,Z1870,Z1870⟩,⟨Z2679,Z6702,Z2679,Z2679⟩⟩,⟨⟨(R u65 Z449 65),Z3882,Z7548,(R u65 Z449 65)⟩,⟨(R u90 Z1343 90),Z5255,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u102 Z2089 102),(R Z5996 u94 94),(R u102 Z2089 102),(R u102 Z2089 102)⟩,⟨Z2880,(R Z6839 u94 94),Z2880,Z2880⟩⟩,⟨⟨(R u109 Z657 109),(R Z4396 u87 87),(R (R Z7659 u64 64) u94 94),(R u109 Z657 109)⟩,⟨(R u90 Z1452 90),Z5377,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u107 Z2276 107),Z6320,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3089,Z7114,Z3089,Z3089⟩⟩,⟨⟨Z990,(R Z4613 u126 126),(R (R Z7795 u64 64) u94 94),Z990⟩,⟨Z1625,(R (R Z5582 u87 87) u126 126),Z1625,Z1625⟩,⟨(R u49 Z2523 49),(R Z6498 u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3418,(R Z7307 u16 16),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z149,Z3760,Z7424,Z149⟩,⟨Z1167,Z5018,Z1167,Z1167⟩,⟨(R u109 Z1930 109),(R Z5784 u126 126),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2734,(R Z6766 u16 16),Z2734,Z2734⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z4098,(R Z7579 u94 94),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1371,Z5279,Z1371,Z1371⟩,⟨Z2201,Z6122,Z2201,Z2201⟩,⟨Z2916,Z6866,Z2916,Z2916⟩⟩,⟨⟨Z758,Z4488,(R Z7681 u64 64),Z758⟩,⟨Z1503,Z5409,Z1503,Z1503⟩,⟨(R u109 Z2323 109),Z6382,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u63 (R u45 Z3119 45) 63),Z7160,(R u63 (R u45 Z3119 45) 63),(R u63 (R u45 Z3119 45) 63)⟩⟩,⟨⟨Z1006,(R Z4688 u126 126),Z7834,Z1006⟩,⟨Z1668,Z5673,Z1668,Z1668⟩,⟨(R u113 Z2555 113),(R Z6572 u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3493,(R (R Z7331 u16 16) u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u72 72),Z3818,(R Z7458 u94 94),(R (R Z193 u66 66) u72 72)⟩,⟨(R u22 Z1216 22),Z5047,(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨(R Z2020 u47 47),(R Z5814 u126 126),(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨Z2816,Z6788,Z2816,Z2816⟩⟩,⟨⟨Z559,Z4214,Z7610,Z559⟩,⟨Z1408,Z5307,Z1408,Z1408⟩,⟨(R u107 Z2227 107),Z6204,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z2971 u26 26),(R Z7056 u16 16),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u78 Z819 78),Z4532,(R Z7738 u94 94),(R u78 Z819 78)⟩,⟨(R (R Z1542 u14 14) u26 26),(R Z5535 u87 87),(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),Z6426,(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,⟨Z3307,(R Z7218 u94 94),Z3307,Z3307⟩⟩,⟨⟨Z1029,Z4928,Z1029,Z1029⟩,⟨(R Z1754 u38 38),(R Z5703 u126 126),(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u113 Z2613 113),(R (R Z6600 u64 64) u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3572,(R (R Z7353 u16 16) u94 94),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3632,(R Z7380 u16 16),(R u65 Z26 65)⟩,⟨(R u22 Z1097 22),(R Z4972 u87 87),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z1849,Z5739,Z1849,Z1849⟩,⟨Z2664,(R Z6672 u64 64),Z2664,Z2664⟩⟩,⟨⟨(R u8 Z372 8),Z3863,Z7508,(R u8 Z372 8)⟩,⟨(R u90 Z1286 90),(R Z5228 u87 87),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2066,(R Z5966 u16 16),Z2066,Z2066⟩,⟨(R Z2865 u64 64),Z6815,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z613,Z4296,Z7645,Z613⟩,⟨(R u90 Z1440 90),Z5360,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u43 Z2248 43),(R Z6282 u16 16),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u107 Z3045 107),Z7095,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z960,Z4580,(R Z7782 u94 94),Z960⟩,⟨(R u63 Z1591 63),(R Z5567 u87 87),(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨(R u113 Z2510 113),Z6470,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3351,(R Z7294 u16 16),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3708,(R Z7402 u94 94),(R u65 Z116 65)⟩,⟨Z1155,Z5003,Z1155,Z1155⟩,⟨Z1879,Z5769,Z1879,Z1879⟩,⟨(R u49 Z2688 49),(R Z6732 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z474,Z3886,Z7561,Z474⟩,⟨(R u90 Z1353 90),Z5262,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6010,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2884,(R Z6847 u64 64),Z2884,Z2884⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R Z4406 u87 87),Z7667,(R u78 (R u70 Z702 70) 78)⟩,⟨Z1456,Z5383,Z1456,Z1456⟩,⟨(R u45 Z2300 45),Z6334,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3097,Z7125,Z3097,Z3097⟩⟩,⟨⟨Z994,Z4652,(R Z7814 u64 64),Z994⟩,⟨Z1636,Z5657,Z1636,Z1636⟩,⟨(R u49 Z2527 49),(R Z6530 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3433,(R Z7317 u16 16),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3764,Z7429,(R u8 Z159 8)⟩,⟨(R u22 Z1203 22),Z5024,(R u22 Z1203 22),(R u22 Z1203 22)⟩,⟨(R u102 Z1981 102),Z5798,(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨(R Z2755 u38 38),(R Z6773 u16 16),(R Z2755 u38 38),(R Z2755 u38 38)⟩⟩,⟨⟨(R u43 Z525 43),Z4108,Z7591,(R u43 Z525 43)⟩,⟨Z1388,(R Z5283 u126 126),Z1388,Z1388⟩,⟨Z2205,(R Z6136 u94 94),Z2205,Z2205⟩,⟨(R u113 Z2937 113),Z6872,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z773,Z4497,Z7685,Z773⟩,⟨Z1507,(R Z5415 u126 126),Z1507,Z1507⟩,⟨(R u109 Z2327 109),Z6394,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R (R Z3153 u126 126) u127 127),Z7167,(R (R Z3153 u126 126) u127 127),(R (R Z3153 u126 126) u127 127)⟩⟩,⟨⟨Z1016,(R Z4702 u126 126),(R Z7839 u64 64),Z1016⟩,⟨(R Z1672 u94 94),Z5677,(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨Z2574,(R Z6578 u94 94),Z2574,Z2574⟩,⟨Z3500,(R Z7336 u16 16),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u8 Z305 8),Z3829,Z7468,(R u8 Z305 8)⟩,⟨(R u8 Z1221 8),(R Z5052 u126 126),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2029,Z5843,Z2029,Z2029⟩,⟨(R Z2836 u87 87),Z6794,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z579,Z4228,Z7614,Z579⟩,⟨Z1412,(R Z5329 u87 87),Z1412,Z1412⟩,⟨(R u107 Z2232 107),(R Z6236 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u90 Z2987 90),(R Z7063 u16 16),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4544,(R Z7753 u64 64),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1575,(R Z5539 u87 87),Z1575,Z1575⟩,⟨Z2480,Z6434,Z2480,Z2480⟩,⟨(R (R Z3311 u126 126) u127 127),(R Z7229 u94 94),(R (R Z3311 u126 126) u127 127),(R (R Z3311 u126 126) u127 127)⟩⟩,⟨⟨Z1033,Z4934,Z1033,Z1033⟩,⟨(R u102 Z1769 102),Z5711,(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨Z2626,Z6616,Z2626,Z2626⟩,⟨Z3581,(R Z7358 u16 16),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3641,(R Z7385 u16 16),(R u1 Z37 1)⟩,⟨(R u22 Z1104 22),(R Z4976 u87 87),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1856,Z5744,Z1856,Z1856⟩,⟨Z2671,Z6682,Z2671,Z2671⟩⟩,⟨⟨(R (R u8 (R Z377 u6 6) 8) u16 16),Z3873,Z7527,(R (R u8 (R Z377 u6 6) 8) u16 16)⟩,⟨Z1293,(R Z5232 u87 87),Z1293,Z1293⟩,⟨(R u102 Z2076 102),Z5980,(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨Z2870,Z6821,Z2870,Z2870⟩⟩,⟨⟨Z617,(R Z4308 u126 126),(R Z7651 u64 64),Z617⟩,⟨Z1444,Z5366,Z1444,Z1444⟩,⟨(R u43 Z2252 43),Z6296,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3061,Z7101,Z3061,Z3061⟩⟩,⟨⟨Z972,Z4594,(R (R Z7786 u64 64) u94 94),Z972⟩,⟨Z1604,(R Z5572 u87 87),Z1604,Z1604⟩,⟨(R u113 Z2514 113),Z6478,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3392,(R Z7299 u16 16),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3722,Z7413,(R u65 Z126 65)⟩,⟨Z1159,Z5008,Z1159,Z1159⟩,⟨Z1885,Z5774,Z1885,Z1885⟩,⟨(R u113 Z2712 113),Z6742,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4076,Z7570,(R (R Z484 u14 14) u26 26)⟩,⟨(R u90 Z1357 90),(R Z5266 u126 126),(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6026 u64 64),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2888,(R Z6852 u94 94),Z2888,Z2888⟩⟩,⟨⟨Z736,(R (R Z4416 u87 87) u126 126),Z7673,Z736⟩,⟨Z1464,(R Z5388 u126 126),Z1464,Z1464⟩,⟨(R u45 Z2308 45),(R Z6348 u64 64),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3102,(R Z7138 u94 94),Z3102,Z3102⟩⟩,⟨⟨Z998,(R Z4666 u126 126),Z7819,Z998⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5661 u126 126),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2531 49),Z6542,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3460,(R (R Z7323 u16 16) u94 94),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z175,Z3773,(R Z7444 u94 94),Z175⟩,⟨(R u8 Z1207 8),Z5036,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R (R u102 Z1990 102) u110 110),Z5803,(R (R u102 Z1990 102) u110 110),(R (R u102 Z1990 102) u110 110)⟩,⟨Z2787,(R (R Z6778 u16 16) u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u107 Z545 107),(R Z4114 u126 126),(R Z7598 u94 94),(R u107 Z545 107)⟩,⟨Z1394,(R Z5296 u126 126),Z1394,Z1394⟩,⟨(R u43 Z2214 43),Z6154,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2949,(R Z6880 u64 64),Z2949,Z2949⟩⟩,⟨⟨(R u78 Z804 78),Z4504,(R Z7701 u94 94),(R u78 Z804 78)⟩,⟨(R Z1514 u94 94),(R Z5525 u87 87),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2335 45),Z6406,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3181 u64 64),(R Z7175 u16 16),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z1020,(R Z4714 u126 126),Z7846,Z1020⟩,⟨(R Z1677 u94 94),(R Z5691 u126 126),(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨(R u49 Z2587 49),(R Z6585 u94 94),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3519,(R Z7340 u16 16),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z314,Z3835,(R Z7478 u64 64),Z314⟩,⟨(R (R (R Z1250 u72 72) u86 86) u87 87),Z5197,(R (R (R Z1250 u72 72) u86 86) u87 87),(R (R (R Z1250 u72 72) u86 86) u87 87)⟩,⟨Z2043,(R Z5850 u126 126),Z2043,Z2043⟩,⟨Z2840,Z6800,Z2840,Z2840⟩⟩,⟨⟨(R Z588 u16 16),Z4240,(R Z7622 u64 64),(R Z588 u16 16)⟩,⟨Z1420,(R Z5334 u87 87),Z1420,Z1420⟩,⟨(R u107 Z2236 107),(R Z6248 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2999,Z7069,Z2999,Z2999⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4556,(R Z7765 u64 64),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u63 Z1579 63),(R Z5545 u87 87),(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R Z2484 u110 110),Z6442,(R Z2484 u110 110),(R Z2484 u110 110)⟩,⟨(R Z3315 u127 127),(R Z7248 u94 94),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z1039,Z4941,Z1039,Z1039⟩,⟨(R u43 Z1789 43),(R Z5715 u126 126),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2647,Z6630,Z2647,Z2647⟩,⟨Z3589,(R (R Z7364 u16 16) u94 94),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3654,(R Z7392 u16 16),(R u1 Z44 1)⟩,⟨(R u22 Z1113 22),Z4993,(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z1862,(R Z5750 u126 126),Z1862,Z1862⟩,⟨Z2675,Z6694,Z2675,Z2675⟩⟩,⟨⟨(R u1 Z414 1),Z3878,(R Z7535 u94 94),(R u1 Z414 1)⟩,⟨(R u90 Z1336 90),Z5249,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2081,Z5990,Z2081,Z2081⟩,⟨Z2875,Z6825,Z2875,Z2875⟩⟩,⟨⟨(R u45 Z634 45),(R Z4382 u87 87),(R Z7655 u94 94),(R u45 Z634 45)⟩,⟨Z1448,(R Z5371 u126 126),Z1448,Z1448⟩,⟨(R u107 Z2272 107),Z6304,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z3075 u64 64),Z7105,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z985 u87 87),Z4604,(R Z7791 u94 94),(R Z985 u87 87)⟩,⟨(R Z1621 u127 127),(R Z5577 u87 87),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u113 Z2518 113),Z6486,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3399,(R Z7303 u16 16),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z139,Z3737,Z7418,Z139⟩,⟨Z1163,Z5014,Z1163,Z1163⟩,⟨Z1889,Z5779,Z1889,Z1889⟩,⟨(R u113 Z2719 113),(R Z6755 u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z4080,Z7574,(R u90 (R u78 Z491 78) 90)⟩,⟨Z1361,Z5273,Z1361,Z1361⟩,⟨Z2177,Z6112,Z2177,Z2177⟩,⟨Z2892,Z6857,Z2892,Z2892⟩⟩,⟨⟨(R (R Z749 u16 16) u47 47),Z4474,(R Z7677 u64 64),(R (R Z749 u16 16) u47 47)⟩,⟨Z1471,Z5403,Z1471,Z1471⟩,⟨(R (R u45 Z2312 45) u47 47),(R Z6366 u94 94),(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨(R u63 (R u45 Z3108 45) 63),(R Z7142 u94 94),(R u63 (R u45 Z3108 45) 63),(R u63 (R u45 Z3108 45) 63)⟩⟩,⟨⟨Z1002,Z4680,Z7828,Z1002⟩,⟨Z1658,Z5667,Z1658,Z1658⟩,⟨(R u113 Z2551 113),Z6558,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3465,(R Z7327 u16 16),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u72 72),Z3797,(R Z7453 u94 94),(R (R Z188 u66 66) u72 72)⟩,⟨(R u22 Z1212 22),Z5042,(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2012,Z5808,Z2012,Z2012⟩,⟨(R u63 Z2802 63),Z6783,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4200 u87 87),(R Z7602 u94 94),(R u107 Z554 107)⟩,⟨Z1401,(R Z5301 u126 126),Z1401,Z1401⟩,⟨(R u43 Z2223 43),Z6182,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2960,Z7041,Z2960,Z2960⟩⟩,⟨⟨Z810,Z4516,(R Z7734 u94 94),Z810⟩,⟨(R u22 Z1521 22),(R Z5529 u87 87),(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨Z2435,(R Z6416 u94 94),Z2435,Z2435⟩,⟨(R (R u63 (R Z3234 u47 47) 63) u64 64),(R (R Z7187 u16 16) u64 64),(R (R u63 (R Z3234 u47 47) 63) u64 64),(R (R u63 (R Z3234 u47 47) 63) u64 64)⟩⟩,⟨⟨Z1025,Z4921,(R Z7851 u64 64),Z1025⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5698,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2603 113),(R Z6592 u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3555,(R Z7345 u16 16),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R (R (R Z347 u69 69) u72 72) u87 87),Z3845,Z7483,(R (R (R Z347 u69 69) u72 72) u87 87)⟩,⟨Z1254,Z5203,Z1254,Z1254⟩,⟨Z2048,Z5857,Z2048,Z2048⟩,⟨Z2846,(R Z6805 u64 64),Z2846,Z2846⟩⟩,⟨⟨Z596,(R Z4260 u87 87),Z7627,Z596⟩,⟨Z1430,(R (R Z5338 u87 87) u126 126),Z1430,Z1430⟩,⟨(R u107 Z2240 107),(R (R Z6260 u16 16) u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u43 Z3009 43),Z7078,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z907 u26 26),Z4568,(R Z7772 u94 94),(R Z907 u26 26)⟩,⟨Z1583,(R (R Z5549 u87 87) u126 126),Z1583,Z1583⟩,⟨(R u49 Z2492 49),Z6454,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3320,(R Z7259 u94 94),Z3320,Z3320⟩⟩,⟨⟨(R u22 Z1044 22),Z4946,(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨(R u107 Z1819 107),Z5721,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2651,(R Z6650 u64 64),Z2651,Z2651⟩,⟨Z3613,(R (R Z7368 u16 16) u94 94),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3618,(R (R Z7376 u16 16) u64 64),(R u1 Z15 1)⟩,⟨(R (R Z1093 u69 69) u86 86),(R Z4968 u87 87),(R (R Z1093 u69 69) u86 86),(R (R Z1093 u69 69) u86 86)⟩,⟨Z1837,Z5734,Z1837,Z1837⟩,⟨Z2661,Z6662,Z2661,Z2661⟩⟩,⟨⟨(R u8 Z359 8),Z3860,Z7502,(R u8 Z359 8)⟩,⟨(R u90 Z1281 90),(R Z5224 u87 87),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2057,(R Z5866 u126 126),Z2057,Z2057⟩,⟨Z2856,Z6812,Z2856,Z2856⟩⟩,⟨⟨Z609,Z4280,(R Z7634 u94 94),Z609⟩,⟨(R Z1435 u26 26),Z5357,(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u43 Z2245 43),(R Z6274 u16 16),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u107 Z3033 107),Z7087,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z954,Z4575,(R Z7778 u94 94),Z954⟩,⟨(R u63 Z1588 63),(R Z5556 u87 87),(R u63 Z1588 63),(R u63 Z1588 63)⟩,⟨(R u113 Z2507 113),Z6466,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3328,(R Z7277 u64 64),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3686,Z7398,(R u1 Z100 1)⟩,⟨Z1152,Z4999,Z1152,Z1152⟩,⟨Z1873,Z5758,Z1873,Z1873⟩,⟨Z2680,(R Z6708 u64 64),Z2680,Z2680⟩⟩,⟨⟨Z455,Z3883,(R Z7551 u64 64),Z455⟩,⟨(R u90 Z1347 90),(R Z5256 u126 126),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2092,Z6000,Z2092,Z2092⟩,⟨Z2881,Z6842,Z2881,Z2881⟩⟩,⟨⟨(R u109 Z660 109),(R Z4398 u87 87),Z7663,(R u109 Z660 109)⟩,⟨(R u90 Z1453 90),Z5378,(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u107 Z2277 107),Z6326,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3090,Z7115,Z3090,Z3090⟩⟩,⟨⟨Z991,(R Z4614 u126 126),(R (R Z7796 u64 64) u94 94),Z991⟩,⟨Z1626,(R (R Z5584 u87 87) u126 126),Z1626,Z1626⟩,⟨(R u49 Z2524 49),Z6506,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3420,(R Z7308 u16 16),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3761,(R Z7425 u94 94),(R u8 Z152 8)⟩,⟨Z1168,(R Z5019 u126 126),Z1168,Z1168⟩,⟨(R u102 (R u70 Z1973 70) 102),(R Z5786 u126 126),(R u102 (R u70 Z1973 70) 102),(R u102 (R u70 Z1973 70) 102)⟩,⟨(R u22 Z2743 22),(R Z6767 u16 16),(R u22 Z2743 22),(R u22 Z2743 22)⟩⟩,⟨⟨Z512,Z4100,Z7584,Z512⟩,⟨Z1383,Z5280,Z1383,Z1383⟩,⟨(R Z2202 u110 110),Z6124,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u113 Z2924 113),Z6869,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z764,Z4490,Z7682,Z764⟩,⟨Z1504,(R Z5410 u126 126),Z1504,Z1504⟩,⟨(R u109 Z2324 109),Z6384,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u63 (R u45 Z3121 45) 63),Z7161,(R u63 (R u45 Z3121 45) 63),(R u63 (R u45 Z3121 45) 63)⟩⟩,⟨⟨Z1007,Z4694,(R Z7836 u64 64),Z1007⟩,⟨Z1669,Z5674,Z1669,Z1669⟩,⟨(R u113 Z2556 113),(R Z6574 u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3495,(R Z7332 u16 16),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3823,(R Z7459 u94 94),(R u1 Z206 1)⟩,⟨(R u22 (R u8 Z1217 8) 22),Z5048,(R u22 (R u8 Z1217 8) 22),(R u22 (R u8 Z1217 8) 22)⟩,⟨(R Z2021 u47 47),Z5839,(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨Z2819,Z6789,Z2819,Z2819⟩⟩,⟨⟨Z565,Z4216,(R Z7611 u64 64),Z565⟩,⟨Z1409,(R Z5308 u126 126),Z1409,Z1409⟩,⟨(R u107 Z2228 107),Z6218,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z2972 u26 26),(R Z7058 u16 16),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨Z822,Z4534,(R Z7739 u94 94),Z822⟩,⟨Z1572,(R Z5536 u87 87),Z1572,Z1572⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),Z6428,(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨Z3308,Z7221,Z3308,Z3308⟩⟩,⟨⟨Z1030,Z4930,Z1030,Z1030⟩,⟨Z1755,(R Z5705 u126 126),Z1755,Z1755⟩,⟨(R u113 Z2614 113),Z6604,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3575,(R Z7354 u16 16),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3633,(R (R Z7382 u16 16) u64 64),(R u65 Z27 65)⟩,⟨(R u22 Z1099 22),(R Z4973 u87 87),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1850,Z5740,Z1850,Z1850⟩,⟨Z2665,Z6674,Z2665,Z2665⟩⟩,⟨⟨(R (R u8 (R Z374 u6 6) 8) u16 16),Z3864,Z7509,(R (R u8 (R Z374 u6 6) 8) u16 16)⟩,⟨(R u90 Z1287 90),(R Z5229 u87 87),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u8 Z2067 8),Z5972,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R Z2866 u64 64),(R Z6817 u64 64),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z614,Z4302,Z7646,Z614⟩,⟨(R u90 Z1441 90),(R Z5361 u126 126),(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u43 Z2249 43),(R Z6284 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z3047 u127 127),(R Z7098 u94 94),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z962,(R Z4582 u126 126),(R Z7783 u94 94),Z962⟩,⟨(R u63 Z1592 63),(R Z5568 u87 87),(R u63 Z1592 63),(R u63 Z1592 63)⟩,⟨(R u113 Z2511 113),Z6472,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3352,(R Z7295 u16 16),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3713,Z7406,(R u65 Z117 65)⟩,⟨Z1156,Z5005,Z1156,Z1156⟩,⟨Z1881,Z5770,Z1881,Z1881⟩,⟨(R u49 Z2693 49),Z6735,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z4056,(R Z7563 u64 64),(R (R Z480 u14 14) u26 26)⟩,⟨(R (R u90 Z1354 90) u94 94),Z5263,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6012,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2885,(R Z6849 u94 94),Z2885,Z2885⟩⟩,⟨⟨(R u78 (R u70 Z708 70) 78),(R Z4408 u87 87),Z7668,(R u78 (R u70 Z708 70) 78)⟩,⟨Z1457,Z5384,Z1457,Z1457⟩,⟨(R u45 Z2301 45),Z6336,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3098,(R Z7128 u94 94),Z3098,Z3098⟩⟩,⟨⟨Z995,Z4656,Z7815,Z995⟩,⟨(R Z1647 u64 64),Z5658,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u49 Z2528 49),(R Z6534 u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3434,(R Z7320 u16 16),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3765,Z7430,(R u8 Z160 8)⟩,⟨(R u22 (R u8 Z1204 8) 22),Z5025,(R u22 (R u8 Z1204 8) 22),(R u22 (R u8 Z1204 8) 22)⟩,⟨(R u102 (R u70 Z1982 70) 102),Z5799,(R u102 (R u70 Z1982 70) 102),(R u102 (R u70 Z1982 70) 102)⟩,⟨(R u102 Z2763 102),(R Z6774 u16 16),(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨(R u43 Z531 43),Z4110,Z7593,(R u43 Z531 43)⟩,⟨Z1391,Z5293,Z1391,Z1391⟩,⟨(R Z2206 u110 110),Z6140,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z2942,(R Z6873 u64 64),Z2942,Z2942⟩⟩,⟨⟨Z774,Z4498,(R Z7686 u64 64),Z774⟩,⟨Z1509,(R Z5521 u87 87),Z1509,Z1509⟩,⟨(R (R u109 Z2328 109) u110 110),(R Z6400 u64 64),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3176,Z7170,Z3176,Z3176⟩⟩,⟨⟨Z1017,(R Z4704 u126 126),Z7843,Z1017⟩,⟨(R Z1673 u94 94),(R Z5678 u126 126),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u49 Z2576 49),(R Z6580 u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3503,(R Z7337 u16 16),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3830,Z7469,(R u8 Z308 8)⟩,⟨Z1245,(R Z5054 u126 126),Z1245,Z1245⟩,⟨Z2032,(R Z5845 u126 126),Z2032,Z2032⟩,⟨(R (R Z2837 u87 87) u127 127),Z6796,(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩⟩,⟨⟨Z581,Z4232,(R Z7617 u64 64),Z581⟩,⟨Z1413,(R Z5330 u87 87),Z1413,Z1413⟩,⟨(R u107 Z2233 107),(R Z6242 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u90 Z2988 90),(R Z7064 u16 16),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4546 u126 126),(R Z7758 u64 64),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u63 Z1576 63),(R (R Z5540 u87 87) u126 126),(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨Z2481,Z6436,Z2481,Z2481⟩,⟨(R (R Z3312 u126 126) u127 127),Z7232,(R (R Z3312 u126 126) u127 127),(R (R Z3312 u126 126) u127 127)⟩⟩,⟨⟨Z1034,(R Z4935 u126 126),Z1034,Z1034⟩,⟨(R u102 Z1774 102),Z5712,(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨Z2628,Z6620,Z2628,Z2628⟩,⟨Z3582,(R (R Z7361 u16 16) u64 64),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3642,(R (R Z7387 u16 16) u64 64),(R u1 Z38 1)⟩,⟨(R u22 Z1106 22),(R (R Z4977 u87 87) u126 126),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z1858,(R Z5745 u126 126),Z1858,Z1858⟩,⟨Z2672,(R Z6688 u64 64),Z2672,Z2672⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z3874,(R Z7532 u94 94),(R (R u8 Z378 8) u16 16)⟩,⟨Z1296,(R (R Z5233 u87 87) u126 126),Z1296,Z1296⟩,⟨(R u102 Z2077 102),Z5982,(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨Z2871,Z6822,Z2871,Z2871⟩⟩,⟨⟨Z618,(R Z4376 u87 87),(R Z7652 u94 94),Z618⟩,⟨Z1445,Z5367,Z1445,Z1445⟩,⟨(R u107 Z2269 107),Z6298,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3067,Z7102,Z3067,Z3067⟩⟩,⟨⟨Z982,Z4597,(R Z7787 u94 94),Z982⟩,⟨Z1610,(R Z5573 u87 87),Z1610,Z1610⟩,⟨(R u113 Z2515 113),Z6480,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3394,(R Z7300 u16 16),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3724,(R Z7414 u94 94),(R u65 Z127 65)⟩,⟨Z1160,Z5009,Z1160,Z1160⟩,⟨Z1886,Z5775,Z1886,Z1886⟩,⟨(R u113 Z2713 113),Z6745,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z4077,Z7571,(R (R Z485 u14 14) u26 26)⟩,⟨(R (R u90 Z1358 90) u94 94),Z5268,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2155,(R Z6028 u64 64),Z2155,Z2155⟩,⟨Z2889,(R Z6853 u94 94),Z2889,Z2889⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z4470,Z7674,(R (R Z746 u16 16) u47 47)⟩,⟨Z1466,Z5399,Z1466,Z1466⟩,⟨(R u45 Z2309 45),Z6350,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3103,(R Z7139 u94 94),Z3103,Z3103⟩⟩,⟨⟨Z999,(R Z4668 u126 126),Z7820,Z999⟩,⟨(R (R Z1651 u16 16) u64 64),Z5663,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u49 Z2532 49),Z6550,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3462,(R Z7324 u16 16),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z176,Z3774,Z7448,Z176⟩,⟨(R u8 Z1209 8),Z5038,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1996,Z5804,Z1996,Z1996⟩,⟨(R u63 Z2795 63),Z6779,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4115 u126 126),(R Z7599 u94 94),(R u107 Z547 107)⟩,⟨Z1395,Z5298,Z1395,Z1395⟩,⟨(R u43 Z2216 43),Z6156,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2952,(R Z6882 u64 64),Z2952,Z2952⟩⟩,⟨⟨(R u78 Z806 78),(R Z4506 u126 126),(R (R Z7704 u64 64) u94 94),(R u78 Z806 78)⟩,⟨(R Z1515 u94 94),(R Z5526 u87 87),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6410,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3182 u64 64),(R (R Z7179 u16 16) u94 94),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z1021,(R Z4716 u126 126),(R Z7847 u64 64),Z1021⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5693,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2588 49),(R Z6586 u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3527,(R Z7341 u16 16),Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z317,Z3840,Z7479,Z317⟩,⟨(R (R (R Z1251 u72 72) u86 86) u87 87),Z5198,(R (R (R Z1251 u72 72) u86 86) u87 87),(R (R (R Z1251 u72 72) u86 86) u87 87)⟩,⟨Z2044,Z5853,Z2044,Z2044⟩,⟨Z2841,Z6801,Z2841,Z2841⟩⟩,⟨⟨Z589,Z4244,Z7623,Z589⟩,⟨Z1421,(R Z5335 u87 87),Z1421,Z1421⟩,⟨(R u107 Z2237 107),(R Z6254 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u43 Z3002 43),(R Z7073 u94 94),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4562,(R Z7767 u64 64),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1580,(R Z5546 u87 87),Z1580,Z1580⟩,⟨(R Z2485 u110 110),(R Z6446 u64 64),(R Z2485 u110 110),(R Z2485 u110 110)⟩,⟨(R Z3316 u126 126),(R Z7256 u64 64),(R Z3316 u126 126),(R Z3316 u126 126)⟩⟩,⟨⟨Z1040,Z4942,Z1040,Z1040⟩,⟨Z1807,Z5718,Z1807,Z1807⟩,⟨Z2648,Z6634,Z2648,Z2648⟩,⟨Z3591,(R (R Z7365 u16 16) u94 94),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3656,(R Z7393 u16 16),(R u1 Z45 1)⟩,⟨(R u22 (R Z1120 u6 6) 22),Z4995,(R u22 (R Z1120 u6 6) 22),(R u22 (R Z1120 u6 6) 22)⟩,⟨Z1863,Z5754,Z1863,Z1863⟩,⟨Z2676,Z6696,Z2676,Z2676⟩⟩,⟨⟨(R u1 Z420 1),Z3879,(R Z7537 u94 94),(R u1 Z420 1)⟩,⟨(R u90 Z1337 90),Z5252,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2083,Z5992,Z2083,Z2083⟩,⟨Z2876,(R Z6828 u64 64),Z2876,Z2876⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4384 u87 87),(R Z7656 u94 94),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1449,Z5373,Z1449,Z1449⟩,⟨(R u107 Z2273 107),Z6312,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z3077 u64 64),(R Z7106 u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z986,Z4608,(R Z7792 u94 94),Z986⟩,⟨(R (R Z1622 u87 87) u127 127),(R Z5578 u87 87),(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u113 Z2519 113),Z6488,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3412,(R Z7304 u16 16),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z141,Z3756,Z7419,Z141⟩,⟨Z1164,Z5015,Z1164,Z1164⟩,⟨Z1890,Z5780,Z1890,Z1890⟩,⟨(R u113 Z2720 113),Z6758,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z4084,Z7575,(R u90 (R u78 Z497 78) 90)⟩,⟨Z1362,Z5274,Z1362,Z1362⟩,⟨Z2178,Z6116,Z2178,Z2178⟩,⟨(R u49 Z2902 49),Z6860,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z750 u47 47),Z4475,Z7678,(R Z750 u47 47)⟩,⟨Z1477,Z5404,Z1477,Z1477⟩,⟨(R u109 Z2320 109),(R Z6368 u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u45 Z3113 45),(R Z7143 u94 94),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z1003,Z4682,(R Z7829 u64 64),Z1003⟩,⟨Z1659,Z5668,Z1659,Z1659⟩,⟨(R u113 Z2552 113),(R Z6566 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3467,(R Z7328 u16 16),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u72 72),Z3799,(R Z7455 u94 94),(R (R Z189 u66 66) u72 72)⟩,⟨(R u22 (R u8 Z1213 8) 22),Z5043,(R u22 (R u8 Z1213 8) 22),(R u22 (R u8 Z1213 8) 22)⟩,⟨Z2015,(R Z5809 u126 126),Z2015,Z2015⟩,⟨(R u63 Z2805 63),(R Z6784 u94 94),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R u107 Z556 107),Z4206,(R Z7603 u94 94),(R u107 Z556 107)⟩,⟨Z1403,Z5303,Z1403,Z1403⟩,⟨(R u43 Z2224 43),Z6186,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2963,(R Z7044 u94 94),Z2963,Z2963⟩⟩,⟨⟨Z813,Z4520,(R Z7735 u94 94),Z813⟩,⟨Z1523,(R (R Z5530 u87 87) u126 126),Z1523,Z1523⟩,⟨(R (R Z2456 u47 47) u64 64),Z6418,(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨(R (R u63 (R Z3235 u47 47) 63) u64 64),(R Z7206 u94 94),(R (R u63 (R Z3235 u47 47) 63) u64 64),(R (R u63 (R Z3235 u47 47) 63) u64 64)⟩⟩,⟨⟨Z1026,(R Z4923 u87 87),(R Z7852 u64 64),Z1026⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5699,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2604 113),(R Z6594 u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3559,(R Z7347 u16 16),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),Z3847,(R Z7485 u64 64),(R (R Z348 u69 69) u72 72)⟩,⟨(R Z1275 u26 26),Z5204,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2049,(R Z5858 u126 126),Z2049,Z2049⟩,⟨Z2847,Z6806,Z2847,Z2847⟩⟩,⟨⟨Z599,Z4268,Z7628,Z599⟩,⟨Z1431,Z5352,Z1431,Z1431⟩,⟨(R u107 Z2241 107),(R Z6264 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u63 (R u43 Z3011 43) 63),Z7079,(R u63 (R u43 Z3011 43) 63),(R u63 (R u43 Z3011 43) 63)⟩⟩,⟨⟨(R u90 Z924 90),Z4570,(R Z7774 u94 94),(R u90 Z924 90)⟩,⟨Z1584,(R Z5552 u87 87),Z1584,Z1584⟩,⟨(R u49 Z2496 49),Z6456,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3322,(R Z7260 u94 94),Z3322,Z3322⟩⟩,⟨⟨Z1068,Z4947,Z1068,Z1068⟩,⟨(R u107 Z1827 107),Z5722,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2652,(R Z6652 u64 64),Z2652,Z2652⟩,⟨Z3614,(R (R (R Z7369 u16 16) u64 64) u94 94),Z3614,Z3614⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39443 ok39443)
