import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s31120 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506491) (lf 57349) (lf 57349)) (node (lf 2751782921) (lf 113260301500446) (lf 2751782921) (lf 2751782921)) (node (lf 125908377182341) (lf 8265060173910305767468) (lf 125908377182341) (lf 125908377182341)) (node (lf 7852630117) (lf 9002803832771928522790) (lf 7852630117) (lf 7852630117))) (node (node (lf 110512261111943) (lf 3244411) (lf 110512261111943) (lf 110512261111943)) (node (lf 1062944631225090188) (lf 139651399532616) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912724033677) (lf 950367282642059272) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127590605) (lf 134155988795496) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 46732801187861) (lf 878307490654584856) (lf 46732801187861) (lf 46732801187861)) (node (lf 64324987412517) (lf 7822284261949826400280) (lf 64324987412517) (lf 64324987412517)) (node (lf 134704470204565) (lf 950367285326413872) (lf 134704470204565) (lf 134704470204565)) (lf 1135041812513849524)) (node (node (lf 10551960982613777399822) (lf 878307492936286266) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1126002723126591642) (lf 6862999530218191224862) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1728667) (lf 6494019602851450667020) (lf 1728667) (lf 1728667)) (lf 17114603713))) (node (node (node (lf 1597579) (lf 3457353) (lf 1597579) (lf 1597579)) (node (lf 97318121824393) (lf 102266124582956) (lf 97318121824393) (lf 97318121824393)) (node (lf 1646665) (lf 7822284277342989189172) (lf 1646665) (lf 1646665)) (node (lf 108203214782563847118569510) (lf 127554758180906) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 10403029131) (lf 10201096216) (lf 10403029131) (lf 10403029131)) (node (lf 7449600043) (lf 756688302966538264) (lf 7449600043) (lf 7449600043)) (node (lf 100949364644900102929465414) (lf 1044951121422778380) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 909391)) (node (node (lf 1677910035) (lf 107214463729692) (lf 1677910035) (lf 1677910035)) (node (lf 1499191) (lf 837761893560287260) (lf 1499191) (lf 1499191)) (node (lf 1777875) (lf 15570985064) (lf 1777875) (lf 1777875)) (lf 974965)) (node (node (lf 15033958552) (lf 1135017070347386952) (lf 15033958552) (lf 15033958552)) (node (lf 4228341791) (lf 9371783745845017919518) (lf 4228341791) (lf 4228341791)) (node (lf 15101305045) (lf 7674512145478718750734) (lf 15101305045) (lf 15101305045)) (lf 3211529))) (node (node (node (lf 11074084997) (lf 3391835) (lf 11074084997) (lf 11074084997)) (node (lf 102815948431499) (lf 123157382692916) (lf 102815948431499) (lf 102815948431499)) (node (lf 128106595131529) (lf 9298077847537477845046) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108541542600) (lf 8560145030894435418160) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 94567463469188) (lf 12214362166) (lf 94567463469188) (lf 94567463469188)) (node (lf 4362477613) (lf 9371657641756916432920) (lf 4362477613) (lf 4362477613)) (node (lf 1712209) (lf 950367283447365652) (lf 1712209) (lf 1712209)) (lf 7315726417)) (node (node (lf 6715326495144419672198) (lf 878301993499017246) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3691421721) (lf 837769590141796380) (lf 3691421721) (lf 3691421721)) (node (lf 5973385289) (lf 1099005866588143720) (lf 5973385289) (lf 5973385289)) (lf 16846250171)) (node (node (lf 95119098552453) (lf 94568200896536) (lf 95119098552453) (lf 95119098552453)) (node (lf 140200551833759) (lf 9371765736944066543656) (lf 140200551833759) (lf 140200551833759)) (node (lf 12986944728738600517712) (lf 6567806583544469602324) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3522845))) (node (node (node (lf 13355786375) (lf 3195245) (lf 13355786375) (lf 13355786375)) (node (lf 59926672416805) (lf 116560715481146) (lf 59926672416805) (lf 59926672416805)) (node (lf 13893197963) (lf 9298077853035035983936) (lf 13893197963) (lf 13893197963)) (node (lf 16040943819) (lf 127555295051826) (lf 16040943819) (lf 16040943819))) (node (node (lf 113260302033030) (lf 15033172035) (lf 113260302033030) (lf 113260302033030)) (node (lf 102816485367955) (lf 7527082313574408159256) (lf 102816485367955) (lf 102816485367955)) (node (lf 123159329751244) (lf 14966636582) (lf 123159329751244) (lf 123159329751244)) (lf 2007157)) (node (node (lf 3959676955) (lf 878301994975412276) (lf 3959676955) (lf 3959676955)) (node (lf 11584834533905444192282) (lf 1144027563506122780) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1007709) (lf 8560081958509419560968) (lf 1007709) (lf 1007709)) (lf 14093884496544902529118)) (node (node (lf 127005875314855) (lf 12482723868) (lf 127005875314855) (lf 127005875314855)) (node (lf 1614019) (lf 9371756731943835041836) (lf 1614019) (lf 1614019)) (node (lf 1990885) (lf 96768029491236) (lf 1990885) (lf 1990885)) (lf 3260715)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408193) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26940786647049) (lf 139648580960286) (lf 26940786647049) (lf 26940786647049)) (node (lf 8412670170696942895236) (lf 9298167914032467279916) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6778560549) (lf 130853024677926) (lf 6778560549) (lf 6778560549))) (node (node (lf 110512261243017) (lf 3441021) (lf 110512261243017) (lf 110512261243017)) (node (lf 3288686607) (lf 139651667968076) (lf 3288686607) (lf 3288686607)) (node (lf 130306960629957) (lf 1004380791624548364) (lf 130306960629957) (lf 130306960629957)) (node (lf 1135037413930598604) (lf 8707908142365311565886) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 117108257235091) (lf 918841536568459288) (lf 117108257235091) (lf 117108257235091)) (node (lf 7852171285) (lf 9298077831044803428376) (lf 7852171285) (lf 7852171285)) (node (lf 9002984002601856041108) (lf 1044957720908464176) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2023543)) (node (node (lf 10671546511) (lf 1144016570873266234) (lf 10671546511) (lf 10671546511)) (node (lf 4362592315) (lf 8264952079822667284510) (lf 4362592315) (lf 4362592315)) (node (lf 9224371956932425629850) (lf 8781442889593360089100) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 139654889996480))) (node (node (node (lf 1089541) (lf 3440975) (lf 1089541) (lf 1089541)) (node (lf 128104984289445) (lf 113261241024556) (lf 128104984289445) (lf 128104984289445)) (node (lf 57729259970569) (lf 8265096207105371308084) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257831) (lf 8781505956480817807402) (lf 15638257831) (lf 15638257831))) (node (node (lf 11476787339) (lf 1597468) (lf 11476787339) (lf 11476787339)) (node (lf 7449600015) (lf 837753097467166744) (lf 7449600015) (lf 7449600015)) (node (lf 100949364644899552838074382) (lf 950349690858405902) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 1144045712696983758)) (node (node (lf 2080563219) (lf 107215269134364) (lf 2080563219) (lf 2080563219)) (node (lf 34638307680295) (lf 1134999473395925020) (lf 34638307680295) (lf 34638307680295)) (node (lf 1777815) (lf 15973638254) (lf 1777815) (lf 1777815)) (lf 8523849851)) (node (node (lf 417827) (lf 1135019269370642508) (lf 417827) (lf 417827)) (node (lf 8523341879) (lf 9371810767442782191646) (lf 8523341879) (lf 8523341879)) (node (lf 16980353237) (lf 8781397854696597929998) (lf 16980353237) (lf 16980353237)) (lf 3195149))) (node (node (node (lf 13221601413) (lf 3375457) (lf 13221601413) (lf 13221601413)) (node (lf 1053944578930204834) (lf 105565330604086) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 7969930299079227113608) (lf 9371954895824997842998) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 128108407095464) (lf 8560226095687728234544) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 918828891447050372) (lf 12886237248) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11879678120) (lf 9371702677753190219800) (lf 11879678120) (lf 11879678120)) (node (lf 53331750412361) (lf 1004399484933111844) (lf 53331750412361) (lf 53331750412361)) (lf 1657385143260479568)) (node (node (lf 1677893641) (lf 1008913529518686238) (lf 1677893641) (lf 1677893641)) (node (lf 3691323417) (lf 1008906378532012060) (lf 3691323417) (lf 3691323417)) (node (lf 794713) (lf 8781289765007005958152) (lf 794713) (lf 794713)) (lf 1711436586065756268)) (node (node (lf 99517413499013) (lf 105563317338136) (lf 99517413499013) (lf 99517413499013)) (node (lf 1144019871287656606) (lf 7379562412976084877352) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1585320401457315920) (lf 96766955749396) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3473695))) (node (node (node (lf 11208417415) (lf 3375473) (lf 11208417415) (lf 11208417415)) (node (lf 97318390292621) (lf 109964048269376) (lf 97318390292621) (lf 97318390292621)) (node (lf 59928820162635) (lf 9298113881832055013440) (lf 59928820162635) (lf 59928820162635)) (node (lf 9224444023324234301610) (lf 114361960628286) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 82814444134824463330082835) (lf 16912449603) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 133602945163411) (lf 9371756720948718764056) (lf 133602945163411) (lf 133602945163411)) (node (lf 680003) (lf 1062965521677123622) (lf 680003) (lf 680003)) (lf 7852564565)) (node (node (lf 12550627475) (lf 954870335466537012) (lf 12550627475) (lf 12550627475)) (node (lf 11585104749883086422042) (lf 6862945487022662680606) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1007643) (lf 114358336749576) (lf 1007643) (lf 1007643)) (lf 115457101795695841518534718)) (node (node (lf 1035927981128999074) (lf 13825064988) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 46734412161093) (lf 7822239236948668891180) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990887) (lf 104464611000356) (lf 1990887) (lf 1990887)) (lf 3457327)))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 1335429) (lf 1335429)) (node (lf 57727112224777) (lf 102265856147496) (lf 57727112224777) (lf 57727112224777)) (node (lf 6912860231) (lf 7527091336166825705524) (lf 6912860231) (lf 6912860231)) (node (lf 15638241445) (lf 7010555475006696325162) (lf 15638241445) (lf 15638241445))) (node (node (lf 900812294652502150) (lf 3383707) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 7449485351) (lf 139651802185806) (lf 7449485351) (lf 7449485351)) (node (lf 8117504253868195217548) (lf 1004396184787566604) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9298226494919463764140) (lf 8707800059272789360708) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 117110136316053) (lf 1135014318682636312) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702322573461) (lf 9372080980121890029592) (lf 134702322573461) (lf 134702322573461)) (node (lf 974937) (lf 1098994319367241776) (lf 974937) (lf 974937)) (lf 974903)) (node (node (lf 12953313433) (lf 954870336271843392) (lf 12953313433) (lf 12953313433)) (node (lf 35738356211743) (lf 7527091324072197799966) (lf 35738356211743) (lf 35738356211743)) (node (lf 8389402717) (lf 104463000387596) (lf 8389402717) (lf 8389402717)) (lf 3252619))) (node (node (node (lf 4630585349) (lf 3424597) (lf 4630585349) (lf 4630585349)) (node (lf 1044931881915957412) (lf 139649520484396) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 99135754527527676485861384) (lf 8264979114614571089974) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16577781927) (lf 9002812845468741419056) (lf 16577781927) (lf 16577781927))) (node (node (lf 7453250302387237781643) (lf 11543085091) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11142328850567259275278) (lf 1134990677302804504) (lf 11142328850567259275278) (lf 11142328850567259275278)) (node (lf 113813078204559) (lf 950363984509779982) (lf 113813078204559) (lf 113813078204559)) (lf 139654017630414)) (node (node (lf 10671562903) (lf 116559171977244) (lf 10671562903) (lf 10671562903)) (node (lf 135801968418983) (lf 819754091852234780) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827015) (lf 1062965523287736382) (lf 1827015) (lf 1827015)) (lf 17114833147)) (node (node (lf 1466531) (lf 1135023667417153620) (lf 1466531) (lf 1466531)) (node (lf 106115691405471) (lf 9298113863140357341214) (lf 106115691405471) (lf 106115691405471)) (node (lf 778319) (lf 104463134605326) (lf 778319) (lf 778319)) (lf 3195157))) (node (node (node (lf 7231862348606289805445) (lf 3490145) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1417261) (lf 116560447045686) (lf 1417261) (lf 1417261)) (node (lf 8560262142083443753096) (lf 8265006138411358617658) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7315742795) (lf 8781695110963702595632) (lf 7315742795) (lf 7315742795))) (node (node (lf 2080497671) (lf 13691805772) (lf 2080497671) (lf 2080497671)) (node (lf 1466419) (lf 7379472332187444281368) (lf 1466419) (lf 1466419)) (node (lf 5436448841) (lf 1044951123033391140) (lf 5436448841) (lf 5436448841)) (lf 1657384043480219696)) (node (node (lf 10268893321) (lf 878307491728326696) (lf 10268893321) (lf 10268893321)) (node (lf 434217) (lf 900822184887795740) (lf 434217) (lf 434217)) (node (lf 729113) (lf 90169080578056) (lf 729113) (lf 729113)) (lf 16980599029)) (node (node (lf 8412490009117514285188) (lf 123155503644696) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953575601) (lf 9371810772940340330536) (lf 12953575601) (lf 12953575601)) (node (lf 1843417) (lf 114359142055956) (lf 1843417) (lf 1843417)) (lf 3195173))) (node (node (node (lf 9740061028098481635332) (lf 3252619) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 130303739125901) (lf 123158187999296) (lf 130303739125901) (lf 130303739125901)) (node (lf 59928551661581) (lf 9298167936022699835476) (lf 59928551661581) (lf 59928551661581)) (node (lf 8389501005) (lf 134153170223166) (lf 8389501005) (lf 8389501005))) (node (node (lf 12013723795) (lf 17046683715) (lf 12013723795) (lf 12013723795)) (node (lf 8929043885775664726162) (lf 7527091320773662916632) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1990867) (lf 14966669354) (lf 1990867) (lf 1990867)) (lf 139104664576181)) (node (node (lf 10478164980977407000588) (lf 878307492667850806) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 105015911211163) (lf 6641602572536254922782) (lf 105015911211163) (lf 105015911211163)) (node (lf 1810635) (lf 78074720927756) (lf 1810635) (lf 1810635)) (lf 17114783983)) (node (node (lf 1384489) (lf 17046683676) (lf 1384489) (lf 1384489)) (node (lf 117111747322053) (lf 7527109346167288709164) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925315) (lf 129753378816036) (lf 1925315) (lf 1925315)) (lf 3277107)))) (node (node (node (node (lf 1335431) (lf 3293509) (lf 1335431) (lf 1335431)) (node (lf 7046766601) (lf 138549740404776) (lf 7046766601) (lf 7046766601)) (node (lf 15503843527) (lf 7527109350565335220276) (lf 15503843527) (lf 15503843527)) (node (lf 16443547845) (lf 9002812842170206535722) (lf 16443547845) (lf 16443547845))) (node (node (lf 5033271307) (lf 3506559) (lf 5033271307) (lf 5033271307)) (node (lf 4228210727) (lf 138553498501216) (lf 4228210727) (lf 4228210727)) (node (lf 8707854109071898083468) (lf 14966423564) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 909419) (lf 9003056057440805912656) (lf 909419) (lf 909419))) (node (node (lf 954862087250813074) (lf 92369915805724) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 134152566751380) (lf 864777994168942620) (lf 134152566751380) (lf 134152566751380)) (node (lf 974919) (lf 14161576004) (lf 974919) (lf 974919)) (lf 17114783975)) (node (node (lf 12886196376) (lf 1144021520621748288) (lf 12886196376) (lf 12886196376)) (node (lf 69823350956063) (lf 9371765731446508404766) (lf 69823350956063) (lf 69823350956063)) (node (lf 6241820701) (lf 129751768203276) (lf 6241820701) (lf 6241820701)) (lf 3318163))) (node (node (node (lf 2483200005) (lf 3359063) (lf 2483200005) (lf 2483200005)) (node (lf 1400875) (lf 109963242962996) (lf 1400875) (lf 1400875)) (node (lf 128106595147913) (lf 8265006136212335362102) (lf 128106595147913) (lf 128106595147913)) (node (lf 860233) (lf 127555160834096) (lf 860233) (lf 860233))) (node (node (lf 81000834017453136196747268) (lf 12080144436) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 4362477609) (lf 6641539518842936737816) (lf 4362477609) (lf 4362477609)) (node (lf 8191291231262545068174) (lf 1071979316391034894) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 7449976881)) (node (node (lf 12282159251) (lf 138551552344092) (lf 12282159251) (lf 12282159251)) (node (lf 1107986125593821334) (lf 918833285130780700) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1630359) (lf 1071979320820219984) (lf 1630359) (lf 1630359)) (lf 17114816755)) (node (node (lf 88255274378863047984037892) (lf 1144052856904466556) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 140200686117023) (lf 7379508369780556333096) (lf 140200686117023) (lf 140200686117023)) (node (lf 1827023) (lf 8781505941087655018510) (lf 1827023) (lf 1827023)) (lf 3375389))) (node (node (node (lf 4764803079) (lf 3228003) (lf 4764803079) (lf 4764803079)) (node (lf 24741897609229) (lf 105565599039546) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893214411) (lf 8265096210403906191418) (lf 13893214411) (lf 13893214411)) (node (lf 16846266603) (lf 9003083061446384140336) (lf 16846266603) (lf 16846266603))) (node (node (lf 86871016292486) (lf 14227767363) (lf 86871016292486) (lf 86871016292486)) (node (lf 92487031301390908245950482) (lf 9371720692151699734552) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 123709085573325) (lf 1004396186532397094) (lf 123709085573325) (lf 123709085573325)) (lf 16443662515)) (node (node (lf 972861642219094152) (lf 1135014319756378152) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 335897) (lf 1008911876090232860) (lf 335897) (lf 335897)) (node (lf 15101272265) (lf 6567788562548890320904) (lf 15101272265) (lf 15101272265)) (lf 16980549853)) (node (node (lf 3691323431) (lf 11274616860) (lf 3691323431) (lf 3691323431)) (node (lf 1597507) (lf 6715425585324827770924) (lf 1597507) (lf 1597507)) (node (lf 942183) (lf 6567788577942053109796) (lf 942183) (lf 942183)) (lf 3162407))) (node (node (node (lf 9740205152083657170950) (lf 3449251) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 130303739076749) (lf 113263120072776) (lf 130303739076749) (lf 130303739076749)) (node (lf 112713566560397) (lf 1004399483054063624) (lf 112713566560397) (lf 112713566560397)) (node (lf 110016824868412175078228012) (lf 129756331606096) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 46731190509587) (lf 774708756306296856) (lf 46731190509587) (lf 46731190509587)) (node (lf 3557187621) (lf 8264979098121896673304) (lf 3557187621) (lf 3557187621)) (node (lf 102762974726248130400632900) (lf 1071979318270083114) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 139104664330421)) (node (node (lf 1279072873654419468) (lf 1008913531129298998) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 855786745484361882) (lf 7822194193255813709854) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 2056415) (lf 6493992581253686394892) (lf 2056415) (lf 2056415)) (lf 140204310388927)) (node (node (lf 57727112241189) (lf 100066161770526) (lf 57727112241189) (lf 57727112241189)) (node (lf 117111478853765) (lf 7527172396562072010796) (lf 117111478853765) (lf 117111478853765)) (node (lf 8929278100447367282850) (lf 8707800041680603316260) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3211577))))) (node (node (node (node (node (lf 90117) (lf 3522875) (lf 90117) (lf 90117)) (node (lf 7046766631) (lf 116558836432926) (lf 7046766631) (lf 7046766631)) (node (lf 8412670172896167502018) (lf 8265069181109560524844) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315693637) (lf 97867675353126) (lf 7315693637) (lf 7315693637))) (node (node (lf 92919001325701) (lf 3375485) (lf 92919001325701) (lf 92919001325701)) (node (lf 1062946280693858444) (lf 113263388508236) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 130306960662733) (lf 1044951121154342920) (lf 130306960662733) (lf 130306960662733)) (node (lf 139104127590573) (lf 130857722298476) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 83417800140907063963435012) (lf 900827138058944536) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 64324987412501) (lf 8265006119719660945432) (lf 64324987412501) (lf 64324987412501)) (node (lf 9003002018649834406084) (lf 950373882396278832) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1103514964915290292)) (node (node (lf 10551960982613777367054) (lf 1008913531397734458) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 9224227823600260169882) (lf 7084360459103108497438) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2056395) (lf 93467883945996) (lf 2056395) (lf 2056395)) (lf 16980385985))) (node (node (node (lf 1335443) (lf 3490121) (lf 1335443) (lf 1335443)) (node (lf 128104984289447) (lf 105564659515436) (lf 128104984289447) (lf 128104984289447)) (node (lf 57729259987013) (lf 8265006135112823734324) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040927463) (lf 129753781469226) (lf 16040927463) (lf 16040927463))) (node (node (lf 11476770955) (lf 13087473688) (lf 11476770955) (lf 11476770955)) (node (lf 7449436175) (lf 774702701744455704) (lf 7449436175) (lf 7449436175)) (node (lf 100948774286038799349235726) (lf 1062965519932293132) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 8523735119)) (node (node (lf 2080579607) (lf 100066497314844) (lf 2080579607) (lf 2080579607)) (node (lf 4228309043) (lf 864783491727163420) (lf 4228309043) (lf 4228309043)) (node (lf 1827033) (lf 15571083368) (lf 1827033) (lf 1827033)) (lf 958569)) (node (node (lf 303139) (lf 1144024269602144328) (lf 303139) (lf 303139)) (node (lf 8523341883) (lf 7527136360068471586846) (lf 8523341883) (lf 8523341883)) (node (lf 15101305037) (lf 7674584203072756809742) (lf 15101305037) (lf 15101305037)) (lf 3227913))) (node (node (node (lf 13221568645) (lf 3440987) (lf 13221568645) (lf 13221568645)) (node (lf 129205167038635) (lf 138550545711156) (lf 129205167038635) (lf 129205167038635)) (node (lf 128107668971721) (lf 9371873831031705026614) (lf 128107668971721) (lf 128107668971721)) (node (lf 128108541542568) (lf 8707718983484380266544) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 112159649513604) (lf 13087719478) (lf 112159649513604) (lf 112159649513604)) (node (lf 4362477609) (lf 6715371531134182948888) (lf 4362477609) (lf 4362477609)) (node (lf 44535523156041) (lf 1044951121959649300) (lf 44535523156041) (lf 44535523156041)) (lf 7315726385)) (node (node (lf 1253401) (lf 900827138461597726) (lf 1253401) (lf 1253401)) (node (lf 450613) (lf 864791188308672540) (lf 450613) (lf 450613)) (node (lf 729173) (lf 1071986467847127148) (lf 729173) (lf 729173)) (lf 9372081034555501134010)) (node (node (lf 125905692598437) (lf 98966247473176) (lf 125905692598437) (lf 125905692598437)) (node (lf 864796144299327646) (lf 7527109343968265453608) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 12986944728738600517712) (lf 93468420816916) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3359007))) (node (node (node (lf 10134610055) (lf 3244397) (lf 10134610055) (lf 10134610055)) (node (lf 59926672416781) (lf 123157785346106) (lf 59926672416781) (lf 59926672416781)) (node (lf 15772246155) (lf 9371864829330008408128) (lf 15772246155) (lf 15772246155)) (node (lf 16040943787) (lf 129754318340146) (lf 16040943787) (lf 16040943787))) (node (node (lf 927828394254614662) (lf 15033983072) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 133603213615283) (lf 7822230218754297856024) (lf 133603213615283) (lf 133603213615283)) (node (lf 123159329751240) (lf 1004407181648838694) (lf 123159329751240) (lf 123159329751240)) (lf 7852679253)) (node (node (lf 10671579283) (lf 864790095440904244) (lf 10671579283) (lf 10671579283)) (node (lf 11585104751532957909034) (lf 1135030259721961500) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 761883) (lf 9002803816279254106120) (lf 761883) (lf 761883)) (lf 14093884496544902398014)) (node (node (lf 127004935774343) (lf 12885426204) (lf 127004935774343) (lf 127004935774343)) (node (lf 1630403) (lf 6863008545114027376684) (lf 1630403) (lf 1630403)) (node (lf 1876163) (lf 8560081973902582349860) (lf 1876163) (lf 1876163)) (lf 3326251)))) (node (node (node (node (lf 1106053) (lf 3440961) (lf 1106053) (lf 1106053)) (node (lf 57727649128485) (lf 94569274638376) (lf 57727649128485) (lf 57727649128485)) (node (lf 8412670172895966150788) (lf 9371954890327439704108) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906709733) (lf 8781505954281794551846) (lf 15906709733) (lf 15906709733))) (node (node (lf 756688309476966532) (lf 3506557) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 7449485355) (lf 116562057658446) (lf 7449485355) (lf 7449485355)) (node (lf 130305886822541) (lf 950340894631034892) (lf 130305886822541) (lf 130305886822541)) (node (lf 1135037413930598572) (lf 8781695118660283990078) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 117110136283283) (lf 954870333587488792) (lf 117110136283283) (lf 117110136283283)) (node (lf 64324987297813) (lf 9298113859841822457880) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002017000365523092) (lf 1062965522348212272) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 974963)) (node (node (lf 12819095695) (lf 900827140743299136) (lf 12819095695) (lf 12819095695)) (node (lf 35738356244511) (lf 9297969747952281223198) (lf 35738356244511) (lf 35738356244511)) (node (lf 1810525) (lf 97865930522636) (lf 1810525) (lf 1810525)) (lf 17047486656))) (node (node (node (lf 872488965) (lf 3457359) (lf 872488965) (lf 872488965)) (node (lf 128104447385737) (lf 116559775957036) (lf 128104447385737) (lf 128104447385737)) (node (lf 99135754527527676485877828) (lf 9298167918430513791028) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16577847527) (lf 8707800044979138199594) (lf 16577847527) (lf 16577847527))) (node (node (lf 13624270987) (lf 10603749406) (lf 13624270987) (lf 13624270987)) (node (lf 11142328842870677880846) (lf 864774695634042904) (lf 11142328842870677880846) (lf 11142328842870677880846)) (node (lf 114912858300559) (lf 1004396184921784334) (lf 114912858300559) (lf 114912858300559)) (lf 139654017663206)) (node (node (lf 2080563207) (lf 109964249595932) (lf 2080563207) (lf 2080563207)) (node (lf 93696104730988573316399126) (lf 810742494416699420) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1728711) (lf 15973736558) (lf 1728711) (lf 1728711)) (lf 8389615675)) (node (node (lf 1351843) (lf 1144026468625399884) (lf 1351843) (lf 1351843)) (node (lf 69823216672799) (lf 9371846796239801221150) (lf 69823216672799) (lf 69823216672799)) (node (lf 16980353229) (lf 93468018163726) (lf 16980353229) (lf 16980353229)) (lf 3244301))) (node (node (node (lf 11074183301) (lf 3408225) (lf 11074183301) (lf 11074183301)) (node (lf 1053936882281627786) (lf 109963377180726) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8560226109437932765320) (lf 9372080996614564446262) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1925227) (lf 8707800048277673082928) (lf 1925227) (lf 1925227))) (node (node (lf 112161729912964) (lf 12885450816) (lf 112161729912964) (lf 112161729912964)) (node (lf 12886352044) (lf 6641602569237720039448) (lf 12886352044) (lf 12886352044)) (node (lf 5436465225) (lf 14161313828) (lf 5436465225) (lf 5436465225)) (lf 1657385143260479536)) (node (node (lf 10330573011789929414664) (lf 1134996726899245086) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 450601) (lf 1135007169977434140) (lf 450601) (lf 450601)) (node (lf 6510288921) (lf 6125057697579801018376) (lf 6510288921) (lf 6510288921)) (lf 1711436586065756252)) (node (node (lf 125906229502117) (lf 112160387203096) (lf 125906229502117) (lf 125906229502117)) (node (lf 1581121) (lf 7527136365566029725736) (lf 1581121) (lf 1581121)) (node (lf 15101305041) (lf 9002803822876323872788) (lf 15101305041) (lf 15101305041)) (lf 3490079))) (node (node (node (lf 13356032135) (lf 3457393) (lf 13356032135) (lf 13356032135)) (node (lf 130304007577771) (lf 112163071557696) (lf 130304007577771) (lf 130304007577771)) (node (lf 42336231399437) (lf 9298167925027583557696) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941613) (lf 127556100358206) (lf 1941613) (lf 1941613))) (node (node (lf 10134659219) (lf 16913031292) (lf 10134659219) (lf 10134659219)) (node (lf 133603213598867) (lf 6863008534118911098904) (lf 133603213598867) (lf 133603213598867)) (node (lf 679955) (lf 792726998475997226) (lf 679955) (lf 679955)) (lf 7852433461)) (node (node (lf 12550627467) (lf 1008913530995081268) (lf 12550627467) (lf 12550627467)) (node (lf 94905178124557991190806554) (lf 7527028273677414498334) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 104576584825608356753915930) (lf 127552476479496) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 17114816759)) (node (node (lf 1035920284480454790) (lf 14227767324) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 46734412128261) (lf 8264961094718503436332) (lf 46734412128261) (lf 46734412128261)) (node (lf 1892547) (lf 107763145932836) (lf 1892547) (lf 1892547)) (lf 3162419)))) (node (node (node (node (lf 1597573) (lf 3178821) (lf 1597573) (lf 1597573)) (node (lf 3288670217) (lf 105564391079976) (lf 3288670217) (lf 3288670217)) (node (lf 13893181639) (lf 8264961099116549947444) (lf 13893181639) (lf 13893181639)) (node (lf 16443613413) (lf 8560081977201117233194) (lf 16443613413) (lf 16443613413))) (node (node (lf 900812294652502148) (lf 3408255) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 4228259855) (lf 123159530176596) (lf 4228259855) (lf 4228259855)) (node (lf 8707800064226900869260) (lf 950356287794053132) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1135037413527748780) (lf 9002947964452679057476) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 117110136283269) (lf 1144021517937393688) (lf 117110136283269) (lf 117110136283269)) (node (lf 134702322458773) (lf 810734797835190300) (lf 134702322458773) (lf 134702322458773)) (node (lf 729111) (lf 14161428530) (lf 729111) (lf 729111)) (lf 8523800631)) (node (node (lf 15100797081) (lf 1008911880586788928) (lf 15100797081) (lf 15100797081)) (node (lf 69823350956087) (lf 7600878300367170224158) (lf 69823350956087) (lf 69823350956087)) (node (lf 6510321693) (lf 107761535320076) (lf 6510321693) (lf 6510321693)) (lf 3260675))) (node (node (node (lf 1409392645) (lf 3473749) (lf 1409392645) (lf 1409392645)) (node (lf 1044928033423917192) (lf 100067638165556) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128106595147973) (lf 9297996782744185028662) (lf 128106595147973) (lf 128106595147973)) (node (lf 15503777959) (lf 104465416306736) (lf 15503777959) (lf 15503777959))) (node (node (lf 1155085) (lf 13087637548) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 1143997876691763224) (lf 1450033) (lf 1450033)) (node (lf 131405532717199) (lf 1004407180038225934) (lf 131405532717199) (lf 131405532717199)) (lf 1144045712696983758)) (node (node (lf 10268893319) (lf 116561319460892) (lf 10268893319) (lf 10268893319)) (node (lf 855784546461073558) (lf 837768490630152220) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 2023647) (lf 1071979319612260414) (lf 2023647) (lf 2023647)) (lf 16980599027)) (node (node (lf 1351717) (lf 1144030866671910996) (lf 1351717) (lf 1351717)) (node (lf 140200686117051) (lf 9371900839435329765406) (lf 140200686117051) (lf 140200686117051)) (node (lf 1040479) (lf 114358739402766) (lf 1040479) (lf 1040479)) (lf 3293461))) (node (node (node (lf 1105927) (lf 3514795) (lf 1105927) (lf 1105927)) (node (lf 26941055131685) (lf 123157516910646) (lf 26941055131685) (lf 26941055131685)) (node (lf 1663051) (lf 9298023806540972556346) (lf 1663051) (lf 1663051)) (node (lf 7315742763) (lf 9003056039848619868208) (lf 7315742763) (lf 7315742763))) (node (node (lf 5301854223) (lf 13826023502) (lf 5301854223) (lf 5301854223)) (node (lf 32439284441139) (lf 7822194189957278826520) (lf 32439284441139) (lf 32439284441139)) (node (lf 6510223437) (lf 1044957720103157796) (lf 6510223437) (lf 6510223437)) (lf 7852679219)) (node (node (lf 10268876937) (lf 918841537642201128) (lf 10268876937) (lf 10268876937)) (node (lf 434201) (lf 1008908577555300380) (lf 434201) (lf 434201)) (node (lf 15101272277) (lf 8560027915313891016712) (lf 15101272277) (lf 15101272277)) (lf 16980599021)) (node (node (lf 8412526037914533249156) (lf 138548666662936) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953575601) (lf 9298059825442386935848) (lf 12953575601) (lf 12953575601)) (node (lf 1843409) (lf 129752305074196) (lf 1843409) (lf 1843409)) (lf 3227941))) (node (node (node (lf 9740205143286557491204) (lf 3375481) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 97318390243469) (lf 138551351017536) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323595) (lf 950337595827666952) (lf 130306155323595) (lf 130306155323595)) (node (lf 8389500973) (lf 127556503011396) (lf 8389500973) (lf 8389500973))) (node (node (lf 12013756563) (lf 17047249022) (lf 12013756563) (lf 12013756563)) (node (lf 8929061900174174208146) (lf 8264961083723387158552) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1728659) (lf 1004407181917274154) (lf 1728659) (lf 1728659)) (lf 134706483601589)) (node (node (lf 1279072873654468628) (lf 900827140072210486) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 138001528610987) (lf 6715389548831227346974) (lf 138001528610987) (lf 138001528610987)) (node (lf 2056413) (lf 6567707499954620760076) (lf 2056413) (lf 2056413)) (lf 17114783935)) (node (node (lf 26940786663461) (lf 92369580261406) (lf 26940786663461) (lf 26940786663461)) (node (lf 125907840344261) (lf 7822257251347178405932) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925283) (lf 130852890460196) (lf 1925283) (lf 1925283)) (lf 3309875)))) (node (node (node (node (lf 1597575) (lf 3342661) (lf 1597575) (lf 1597575)) (node (lf 97318121824421) (lf 139649252048936) (lf 97318121824421) (lf 97318121824421)) (node (lf 13893165191) (lf 8264979113515059462196) (lf 13893165191) (lf 13893165191)) (node (lf 16443547813) (lf 104465013653546) (lf 16443547813) (lf 16443547813))) (node (node (lf 5033287691) (lf 3539327) (lf 5033287691) (lf 5033287691)) (node (lf 2886000655) (lf 139653010145376) (lf 2886000655) (lf 2886000655)) (node (lf 61028331806735) (lf 950363984375562252) (lf 61028331806735) (lf 61028331806735)) (node (lf 909415) (lf 8781713142954398154832) (lf 909415) (lf 909415))) (node (node (lf 954862087049461892) (lf 107213658325020) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1098977826827436180) (lf 927828389891653660) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 581655) (lf 14966882372) (lf 581655) (lf 581655)) (lf 17114783927)) (node (node (lf 15033680024) (lf 918844288233209928) (lf 15033680024) (lf 15033680024)) (node (lf 4228341815) (lf 7084387480700872769566) (lf 4228341815) (lf 4228341815)) (node (lf 8389369933) (lf 130851279847436) (lf 8389369933) (lf 8389369933)) (lf 3326211))) (node (node (node (lf 4630814725) (lf 3408215) (lf 4630814725) (lf 4630814725)) (node (lf 3959791659) (lf 112162266251316) (lf 3959791659) (lf 3959791659)) (node (lf 128107132035269) (lf 9298023804341949300790) (lf 128107132035269) (lf 128107132035269)) (node (lf 860201) (lf 129754184122416) (lf 860201) (lf 860201))) (node (node (lf 9887797121271134789636) (lf 13087703092) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 401449) (lf 6862900447727854010392) (lf 401449) (lf 401449)) (node (lf 8781650092566125297806) (lf 950356288330924052) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 7449944145)) (node (node (lf 10671546503) (lf 139648916504604) (lf 10671546503) (lf 10671546503)) (node (lf 1107989974220062870) (lf 1008905279020367900) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 2023575) (lf 1098994321514725456) (lf 2023575) (lf 2023575)) (lf 17114816747)) (node (node (lf 88255274414891845003001860) (lf 10200776728) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 105015911309471) (lf 8264952085320225423400) (lf 105015911309471) (lf 105015911309471)) (node (lf 2089183) (lf 8707800029585975410702) (lf 2089183) (lf 2089183)) (lf 3391773))) (node (node (node (lf 9597689991) (lf 3309923) (lf 9597689991) (lf 9597689991)) (node (lf 59926403964965) (lf 109963645616186) (lf 59926403964965) (lf 59926403964965)) (node (lf 15772262603) (lf 9298113878533520130106) (lf 15772262603) (lf 15772262603)) (node (lf 15906726091) (lf 104465550524466) (lf 15906726091) (lf 15906726091))) (node (node (lf 927828394254614662) (lf 14228676692) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 102816619602099) (lf 6715425574329711493144) (lf 102816619602099) (lf 102816619602099)) (node (lf 123709085573321) (lf 950356289538883622) (lf 123709085573321) (lf 123709085573321)) (lf 16577880243)) (node (node (lf 1269787) (lf 918841537910636588) (lf 1269787) (lf 1269787)) (node (lf 11511056562061215858712) (lf 1144019866924613660) (lf 11511056562061215858712) (lf 11511056562061215858712)) (node (lf 15101272217) (lf 8560036922513145774088) (lf 15101272217) (lf 15101272217)) (lf 16980484317)) (node (node (lf 6912663591) (lf 11543085084) (lf 6912663591) (lf 6912663591)) (node (lf 565315) (lf 6862999537914772619308) (lf 565315) (lf 565315)) (node (lf 106994141370981130044981282) (lf 8560036937906308562980) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3211559))) (node (node (node (lf 9740205152083657170948) (lf 3506553) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 792728653582860428) (lf 116561655005256) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 130305886871693) (lf 14161084424) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127639757) (lf 130855843250256) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 29139004497941) (lf 878300893584719896) (lf 29139004497941) (lf 29139004497941)) (node (lf 3557187605) (lf 9297996766251510611992) (lf 3557187605) (lf 3557187605)) (node (lf 102762089264516544363790356) (lf 14161412144) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 134705544077493)) (node (node (lf 1302559) (lf 1135014320695902262) (lf 1302559) (lf 1302559)) (node (lf 1126004372998078634) (lf 8264916051025648255006) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1826971) (lf 90169349013516) (lf 1826971) (lf 1826971)) (lf 9408965512754617893054)) (node (node (lf 3288670247) (lf 102265185058846) (lf 3288670247) (lf 3288670247)) (node (lf 125908377247941) (lf 7600959372857044434988) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315726437) (lf 8781587017975575740452) (lf 7315726437) (lf 7315726437)) (lf 3277113))))) (node (node (node (node (node (lf 155653) (lf 3350935) (lf 155653) (lf 155653)) (node (lf 57727112241161) (lf 123155906297886) (lf 57727112241161) (lf 57727112241161)) (node (lf 7822338331541218279556) (lf 8265096202707324796972) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315693605) (lf 104464745218086) (lf 7315693605) (lf 7315693605))) (node (node (lf 110511187370117) (lf 3391869) (lf 110511187370117) (lf 110511187370117)) (node (lf 3288686631) (lf 123158993305676) (lf 3288686631) (lf 3288686631)) (node (lf 121510062301325) (lf 1071972718918615048) (lf 121510062301325) (lf 121510062301325)) (node (lf 130307497500845) (lf 134156257230956) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 83418980840614172431630340) (lf 918817891967852568) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3557072917) (lf 9298023787849274884120) (lf 3557072917) (lf 3557072917)) (node (lf 8117540287063797563540) (lf 1004417077924724784) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 9298262528114529304756)) (node (node (lf 10671579279) (lf 1135009369000722467) (lf 10671579279) (lf 10671579279)) (node (lf 1564735) (lf 7527082316872943042590) (lf 1564735) (lf 1564735)) (node (lf 1663131) (lf 96766418878476) (lf 1663131) (lf 1663131)) (lf 17047716064))) (node (node (node (lf 1597587) (lf 3342667) (lf 1597587) (lf 1597587)) (node (lf 128104447402121) (lf 109962706092076) (lf 128104447402121) (lf 128104447402121)) (node (lf 40136939708425) (lf 9298023803242437673012) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577798375) (lf 130853293113386) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624254603) (lf 1335324) (lf 13624254603) (lf 13624254603)) (node (lf 7449600039) (lf 810731499300290584) (lf 7449600039) (lf 7449600039)) (node (lf 100949364644900102929465358) (lf 1071972719187050508) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 140203773485263)) (node (node (lf 1677910023) (lf 107214597963804) (lf 1677910023) (lf 1677910023)) (node (lf 3691405351) (lf 918826688060915740) (lf 3691405351) (lf 3691405351)) (node (lf 1777863) (lf 15839420524) (lf 1777863) (lf 1777863)) (lf 1693418338862825560)) (node (node (lf 319523) (lf 954875284275494988) (lf 319523) (lf 319523)) (node (lf 69823216705567) (lf 7822284265248361283614) (lf 69823216705567) (lf 69823216705567)) (node (lf 16980386013) (lf 8781388847497343172622) (lf 16980386013) (lf 16980386013)) (lf 3293449))) (node (node (node (lf 10000375941) (lf 3490139) (lf 10000375941) (lf 10000375941)) (node (lf 129205167022219) (lf 139650057355316) (lf 129205167022219) (lf 129205167022219)) (node (lf 128107132035209) (lf 9298113876334496874550) (lf 128107132035209) (lf 128107132035209)) (node (lf 1049465172316979368) (lf 8781505959779352690736) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 918828891447050372) (lf 13087752250) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 106114751766697) (lf 7084306412609045069848) (lf 106114751766697) (lf 106114751766697)) (node (lf 53331750412365) (lf 1098994317488193556) (lf 53331750412365) (lf 53331750412365)) (lf 7315529777)) (node (node (lf 1677910037) (lf 918841536971112478) (lf 1677910037) (lf 1677910037)) (node (lf 4362526761) (lf 918834384642424860) (lf 4362526761) (lf 4362526761)) (node (lf 5973385241) (lf 1099008065611399276) (lf 5973385241) (lf 5973385241)) (lf 2072701)) (node (node (lf 99517145063557) (lf 100065759117336) (lf 99517145063557) (lf 99517145063557)) (node (lf 1144019871287689398) (lf 7600896320263237877800) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 1585320401457348696) (lf 9002776801278559600660) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3408159))) (node (node (node (lf 11208351879) (lf 3342701) (lf 11208351879) (lf 11208351879)) (node (lf 59926403915789) (lf 138550948364346) (lf 59926403915789) (lf 59926403915789)) (node (lf 8634004080183119200394) (lf 9371873836529263165504) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846250155) (lf 130853829984306) (lf 16846250155) (lf 16846250155))) (node (node (lf 1204243) (lf 16912449571) (lf 1204243) (lf 1204243)) (node (lf 102816619585683) (lf 8264952076524132401176) (lf 102816619585683) (lf 102816619585683)) (node (lf 123159329734856) (lf 1004417077253636134) (lf 123159329734856) (lf 123159329734856)) (lf 8389566549)) (node (node (lf 10671579275) (lf 878307492533633076) (lf 10671579275) (lf 10671579275)) (node (lf 11585104751532957909018) (lf 1144037459110920220) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1007691) (lf 8707664918298619166728) (lf 1007691) (lf 1007691)) (lf 14093884496544365527102)) (node (node (lf 127005875298439) (lf 13422362652) (lf 127005875298439) (lf 127005875298439)) (node (lf 1663171) (lf 7379517379178834346028) (lf 1663171) (lf 1663171)) (node (lf 1876131) (lf 97867541135396) (lf 1876131) (lf 1876131)) (lf 3359023)))) (node (node (node (node (lf 1138821) (lf 3506497) (lf 1138821) (lf 1138821)) (node (lf 2751766537) (lf 98967321215016) (lf 2751766537) (lf 2751766537)) (node (lf 1630279) (lf 6863008549512073887796) (lf 1630279) (lf 1630279)) (node (lf 16443580645) (lf 8781587019075087368230) (lf 16443580645) (lf 16443580645))) (node (node (lf 900803497552822404) (lf 3539325) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 4228259879) (lf 123159127523406) (lf 4228259879) (lf 4228259879)) (node (lf 130306960629901) (lf 950350790235832332) (lf 130306960629901) (lf 130306960629901)) (node (lf 1067481769849749676) (lf 8781713133058793504830) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 99516071190661) (lf 1008913529116033048) (lf 99516071190661) (lf 99516071190661)) (node (lf 99517816152213) (lf 9298167903037351002136) (lf 99517816152213) (lf 99517816152213)) (node (lf 729171) (lf 1071972721602969648) (lf 729171) (lf 729171)) (lf 1040503)) (node (node (lf 105014032031887) (lf 918841539252813888) (lf 105014032031887) (lf 105014032031887)) (node (lf 69823350956091) (lf 6863008537417445982238) (lf 69823350956091) (lf 69823350956091)) (node (lf 6510321749) (lf 8707664920497642422284) (lf 6510321749) (lf 6510321749)) (lf 16913268928))) (node (node (node (lf 1409359877) (lf 3375445) (lf 1409359877) (lf 1409359877)) (node (lf 128104984289417) (lf 123156845821996) (lf 128104984289417) (lf 128104984289417)) (node (lf 99135754527523827993837576) (lf 7084387493895012302902) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16040911047) (lf 8781587021274110623786) (lf 16040911047) (lf 16040911047))) (node (node (lf 11476885643) (lf 13087522846) (lf 11476885643) (lf 11476885643)) (node (lf 11142328850567661961230) (lf 918817891967795224) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 131405666967751) (lf 1004399483456716814) (lf 131405666967751) (lf 131405666967751)) (lf 131407344877774)) (node (node (lf 3691241495) (lf 112163272884252) (lf 3691241495) (lf 3691241495)) (node (lf 105015642841255) (lf 918828887084204060) (lf 105015642841255) (lf 105015642841255)) (node (lf 2023635) (lf 16376291444) (lf 2023635) (lf 2023635)) (lf 8523833403)) (node (node (lf 1368227) (lf 1008919579315667022) (lf 1368227) (lf 1368227)) (node (lf 8523341855) (lf 9371864810638310735902) (lf 8523341855) (lf 8523341855)) (node (lf 1135030266232471756) (lf 7674611224670521081870) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3293453))) (node (node (node (lf 13221666949) (lf 3440993) (lf 13221666949) (lf 13221666949)) (node (lf 8633913990596238000266) (lf 112162400469046) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8560262138234951729288) (lf 7527136375461634375738) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449976939) (lf 8781587024572645507120) (lf 7449976939) (lf 7449976939))) (node (node (lf 1171471) (lf 13087801408) (lf 1171471) (lf 1171471)) (node (lf 12886352040) (lf 6715389545532692463640) (lf 12886352040) (lf 12886352040)) (node (lf 6510223439) (lf 14966620196) (lf 6510223439) (lf 6510223439)) (lf 1657385143260282928)) (node (node (lf 10268893333) (lf 1135014319085289502) (lf 10268893333) (lf 10268893333)) (node (lf 450585) (lf 1144014369366392860) (lf 450585) (lf 450585)) (node (lf 729161) (lf 6493992579054663139336) (lf 729161) (lf 729161)) (lf 1711436586065690716)) (node (node (lf 6641602578041397330052) (lf 113259898847256) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4362592305) (lf 7822284270745919422504) (lf 4362592305) (lf 4362592305)) (node (lf 15101305041) (lf 97866467393556) (lf 15101305041) (lf 15101305041)) (lf 3522847))) (node (node (node (lf 7305658333200028598407) (lf 3482023) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 95119232770189) (lf 113262583201856) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928820162629) (lf 9298167931624653324364) (lf 59928820162629) (lf 59928820162629)) (node (lf 8389501035) (lf 129755123646526) (lf 8389501035) (lf 8389501035))) (node (node (lf 10403094675) (lf 17046683683) (lf 10403094675) (lf 10403094675)) (node (lf 6863008549520194945170) (lf 7084369463003828371480) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1745107) (lf 1004399485335765034) (lf 1745107) (lf 1745107)) (lf 68727329169461)) (node (node (lf 837756402512576650) (lf 1144021519816441908) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 105015911276715) (lf 7600815249972386922526) (lf 105015911276715) (lf 105015911276715)) (node (lf 1827037) (lf 129751499767816) (lf 1827037) (lf 1827037)) (lf 17114816751)) (node (node (lf 8486322021408760414342) (lf 15033171996) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 97926681079912863791333380) (lf 9297978762848117375020) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892515) (lf 114360215797796) (lf 1892515) (lf 1892515)) (lf 3195187)))) (node (node (node (node (lf 1138823) (lf 3227973) (lf 1138823) (lf 1138823)) (node (lf 7046832169) (lf 116559507521576) (lf 7046832169) (lf 7046832169)) (node (lf 15503794375) (lf 9371765743541136310324) (lf 15503794375) (lf 15503794375)) (node (lf 15906676933) (lf 9002803834970951778346) (lf 15906676933) (lf 15906676933))) (node (node (lf 1006739467) (lf 3441023) (lf 1006739467) (lf 1006739467)) (node (lf 7449600049) (lf 138552693194836) (lf 7449600049) (lf 7449600049)) (node (lf 8707854109071898132620) (lf 1004399483322499084) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1957999) (lf 8707908152260916215888) (lf 1957999) (lf 1957999))) (node (node (lf 810731505810817156) (lf 89620801110044) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 99517749035156) (lf 819741997224149020) (lf 99517749035156) (lf 99517749035156)) (node (lf 680007) (lf 14161526846) (lf 680007) (lf 680007)) (lf 17114783987)) (node (node (lf 15101075615) (lf 1008913531800387648) (lf 15101075615) (lf 15101075615)) (node (lf 4362592287) (lf 8264961087021922041886) (lf 4362592287) (lf 4362592287)) (node (lf 6241820749) (lf 114358605185036) (lf 6241820749) (lf 6241820749)) (lf 3285391))) (node (node (node (lf 2483134469) (lf 3490133) (lf 2483134469) (lf 2483134469)) (node (lf 1044931881915957384) (lf 102266661453876) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 110514274869385) (lf 9371783759039157452854) (lf 110514274869385) (lf 110514274869385)) (node (lf 9076870068535266164902) (lf 107763951239216) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 42334217805837) (lf 12080021539) (lf 42334217805837) (lf 42334217805837)) (node (lf 4362477613) (lf 6198817661073102192664) (lf 4362477613) (lf 4362477613)) (node (lf 131405532684431) (lf 1044951121556996110) (lf 131405532684431) (lf 131405532684431)) (lf 7449976937)) (node (node (lf 12282175639) (lf 123156241842204) (lf 12282175639) (lf 12282175639)) (node (lf 1107989974220161190) (lf 864790088797028380) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1826967) (lf 1062965524495695952) (lf 1826967) (lf 1826967)) (lf 16980599019)) (node (node (lf 88253503491431971867082756) (lf 1135030264486920288) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 106115691372703) (lf 9298167906335885885470) (lf 106115691372703) (lf 106115691372703)) (node (lf 778271) (lf 129751902421006) (lf 778271) (lf 778271)) (lf 3408153))) (node (node (node (lf 1006706695) (lf 3539297) (lf 1006706695) (lf 1006706695)) (node (lf 26941055131661) (lf 138550679928886) (lf 26941055131661) (lf 26941055131661)) (node (lf 5302231115) (lf 9371810782835944980538) (lf 5302231115) (lf 5302231115)) (node (lf 7181262891) (lf 8781713125362212110384) (lf 7181262891) (lf 7181262891))) (node (node (lf 113810124955787) (lf 14227767331) (lf 113810124955787) (lf 113810124955787)) (node (lf 92484965266054652776169490) (lf 8264916047727113371672) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 6510223433) (lf 1062965521542905892) (lf 6510223433) (lf 6510223433)) (lf 16577896691)) (node (node (lf 14563877013) (lf 954870334661230632) (lf 14563877013) (lf 14563877013)) (node (lf 532521) (lf 1144016568389681180) (lf 532521) (lf 532521)) (node (lf 14564368585) (lf 8707601867903835865096) (lf 14564368585) (lf 14564368585)) (lf 139105067245805)) (node (node (lf 8412526040113556504708) (lf 139648178307096) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1581247) (lf 8265069178910537269288) (lf 1581247) (lf 1581247)) (node (lf 843877) (lf 134150351650836) (lf 843877) (lf 843877)) (lf 3309861))) (node (node (node (lf 9740205152082650513412) (lf 3408249) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 130304007577765) (lf 139650862661696) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724082829) (lf 1004392885984198664) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315497005) (lf 129755526299716) (lf 7315497005) (lf 7315497005))) (node (node (lf 7748434236364146507923) (lf 107212584484888) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8929061901273685835922) (lf 9297978751853001097240) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1744981) (lf 1044957720505810986) (lf 1744981) (lf 1744981)) (lf 139104664461525)) (node (node (lf 1279072873654468620) (lf 918841538581725238) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 102816351084699) (lf 6862963501421172195358) (lf 102816351084699) (lf 102816351084699)) (node (lf 1810587) (lf 81373255860236) (lf 1810587) (lf 1810587)) (lf 17114718399)) (node (node (lf 2751782949) (lf 94568603549726) (lf 2751782949) (lf 2751782949)) (node (lf 112713432342661) (lf 8264979109117012951084) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990851) (lf 134151425392676) (lf 1990851) (lf 1990851)) (lf 3326259)))) (node (node (node (node (lf 1204363) (lf 3375433) (lf 1204363) (lf 1204363)) (node (lf 92919941079177) (lf 98967589650476) (lf 92919941079177) (lf 92919941079177)) (node (lf 15503777927) (lf 9297996781644673400884) (lf 15503777927) (lf 15503777927)) (node (lf 15369543845) (lf 107763548586026) (lf 15369543845) (lf 15369543845))) (node (node (lf 5033517067) (lf 107215269134371) (lf 5033517067) (lf 5033517067)) (node (lf 7449436199) (lf 139654889193596) (lf 7449436199) (lf 7449436199)) (node (lf 43435743043599) (lf 1004407179904008204) (lf 43435743043599) (lf 43435743043599)) (node (lf 8523735119) (lf 9003074071839315427408) (lf 8523735119) (lf 8523735119))) (node (node (lf 954862087250813060) (lf 107213926793244) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1098977826827436180) (lf 1144001175226662940) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 974871) (lf 14161674320) (lf 974871) (lf 974871)) (lf 16577781943)) (node (node (lf 123158188507288) (lf 954873085252239432) (lf 123158188507288) (lf 123158188507288)) (node (lf 34638576148511) (lf 8264979101420431556638) (lf 34638576148511) (lf 34638576148511)) (node (lf 6241755165) (lf 134149814779916) (lf 6241755165) (lf 6241755165)) (lf 3350935))) (node (node (node (lf 9463472261) (lf 3424599) (lf 9463472261) (lf 9463472261)) (node (lf 58827831877675) (lf 113261777895476) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912455598217) (lf 9371810780636921724982) (lf 114912455598217) (lf 114912455598217)) (node (lf 128108608430249) (lf 130853695766576) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 112711552835723) (lf 12214255651) (lf 112711552835723) (lf 112711552835723)) (node (lf 532529) (lf 7526983234382605828120) (lf 532529) (lf 532529)) (node (lf 8781650092566125265038) (lf 14161182740) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 7449944113)) (node (node (lf 12282224791) (lf 139651063988252) (lf 12282224791) (lf 12282224791)) (node (lf 9076653868811560468630) (lf 1135006070465789980) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002143725928598) (lf 1062977069569114216) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 17114816699)) (node (node (lf 88255274414894044026257412) (lf 86871619387416) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 140200551866551) (lf 7084369471799921393704) (lf 140200551866551) (lf 140200551866551)) (node (lf 1826975) (lf 8781587005880947834894) (lf 1826975) (lf 1826975)) (lf 3440925))) (node (node (node (lf 10134560903) (lf 3424615) (lf 10134560903) (lf 10134560903)) (node (lf 59926403964941) (lf 112162668904506) (lf 59926403964941) (lf 59926403964941)) (node (lf 13758980235) (lf 9298167921729048674362) (lf 13758980235) (lf 13758980235)) (node (lf 15906726059) (lf 107764085456946) (lf 15906726059) (lf 15906726059))) (node (node (lf 113259295359110) (lf 15033172003) (lf 113259295359110) (lf 113259295359110)) (node (lf 100617462112403) (lf 6862999526919656341528) (lf 100617462112403) (lf 100617462112403)) (node (lf 123709085556937) (lf 1004399485067329574) (lf 123709085556937) (lf 123709085556937)) (lf 16846315699)) (node (node (lf 2080612379) (lf 954870334929666092) (lf 2080612379) (lf 2080612379)) (node (lf 1531963) (lf 954875276826345500) (lf 1531963) (lf 1531963)) (node (lf 14564270233) (lf 8707610875103090622472) (lf 14564270233) (lf 14564270233)) (lf 1139548161054703836)) (node (node (lf 88859811120682653817520134) (lf 12080021532) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 581699) (lf 7822230229749414133804) (lf 581699) (lf 581699)) (node (lf 1892581) (lf 93469494558756) (lf 1892581) (lf 1892581)) (lf 3227943))) (node (node (node (lf 92919001325703) (lf 3187075) (lf 92919001325703) (lf 92919001325703)) (node (lf 1062946280693907620) (lf 123158724870216) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 121510062301381) (lf 14966390792) (lf 121510062301381) (lf 121510062301381)) (node (lf 139104127639725) (lf 129757942218856) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 46731190542357) (lf 878301993096364056) (lf 46731190542357) (lf 46731190542357)) (node (lf 7852171315) (lf 9371783742546483036184) (lf 7852171315) (lf 7852171315)) (node (lf 102762974726248130400632852) (lf 14966718512) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1135041812513980628)) (node (node (lf 10551960965571011592206) (lf 1144021519950659638) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1126004372998078618) (lf 9371720695450234617886) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1728715) (lf 6494001588452941152268) (lf 1728715) (lf 1728715)) (lf 17114833121)) (node (node (lf 26940786663433) (lf 105563719991326) (lf 26940786663433) (lf 26940786663433)) (node (lf 117111747289221) (lf 8265042159511796252716) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047258181) (lf 96768163708966) (lf 7047258181) (lf 7047258181)) (lf 3359035))))) (node (node (node (node (node (lf 155659) (lf 3375425) (lf 155659) (lf 155659)) (node (lf 3288670245) (lf 138549069316126) (lf 3288670245) (lf 3288670245)) (node (lf 8412634141899923931268) (lf 9371900847131911159852) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852564517) (lf 129753513033766) (lf 7852564517) (lf 7852564517))) (node (node (lf 110512261111941) (lf 3416479) (lf 110512261111941) (lf 110512261111941)) (node (lf 4228259883) (lf 138552156323916) (lf 4228259883) (lf 4228259883)) (node (lf 130306155323533) (lf 950337596096102412) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127393965) (lf 8781587032269226901566) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 99516071190675) (lf 918817891968114712) (lf 99516071190675) (lf 99516071190675)) (node (lf 7852171301) (lf 9371810764144247308312) (lf 7852171301) (lf 7852171301)) (node (lf 9003002018649834406036) (lf 1044951123838697520) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1135041811574325428)) (node (node (lf 12819095707) (lf 1135009369000796218) (lf 12819095707) (lf 12819095707)) (node (lf 35738356244535) (lf 7822230222052832739358) (lf 35738356244535) (lf 35738356244535)) (node (lf 2056347) (lf 7010555458514021908492) (lf 2056347) (lf 2056347)) (lf 17047716032))) (node (node (node (lf 7158066364012550996100) (lf 3359055) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318121808009) (lf 112161729380396) (lf 97318121808009) (lf 97318121808009)) (node (lf 44535120437257) (lf 7527172400960118521908) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257863) (lf 134151828045866) (lf 15638257863) (lf 15638257863))) (node (node (lf 10403045515) (lf 548892) (lf 10403045515) (lf 10403045515)) (node (lf 7449403407) (lf 819738698689249304) (lf 7449403407) (lf 7449403407)) (node (lf 100949364644900102929432590) (lf 1098994316951322636) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 140203773452495)) (node (node (lf 3691192343) (lf 107214866432028) (lf 3691192343) (lf 3691192343)) (node (lf 4228309031) (lf 927833887449874460) (lf 4228309031) (lf 4228309031)) (node (lf 2023641) (lf 15839518828) (lf 2023641) (lf 2023641)) (lf 2056315)) (node (node (lf 352291) (lf 1008918479804039244) (lf 352291) (lf 352291)) (node (lf 4228309023) (lf 9298023791147809767454) (lf 4228309023) (lf 4228309023)) (node (lf 14832804045) (lf 7674593210272011567118) (lf 14832804045) (lf 14832804045)) (lf 3326217))) (node (node (node (lf 11074117765) (lf 3318163) (lf 11074117765) (lf 11074117765)) (node (lf 837764100167843978) (lf 102266795671606) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8560262142083443769540) (lf 9298167919530025418806) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 128108541313192) (lf 9002866888664269963312) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 112161729912970) (lf 12885426211) (lf 112161729912970) (lf 112161729912970)) (node (lf 105564995944616) (lf 8264898033328603856920) (lf 105564995944616) (lf 105564995944616)) (node (lf 5436465229) (lf 1004393987374891044) (lf 5436465229) (lf 5436465229)) (lf 7047094321)) (node (node (lf 1677910025) (lf 954870333990141982) (lf 1677910025) (lf 1677910025)) (node (lf 532535) (lf 954863182198259740) (lf 532535) (lf 532535)) (node (lf 6510288969) (lf 76974940848136) (lf 6510288969) (lf 6510288969)) (lf 14020088513050675347548)) (node (node (lf 125906229469349) (lf 102264782405656) (lf 125906229469349) (lf 125906229469349)) (node (lf 1144019871287689374) (lf 9371783751342576058408) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1585320401457348688) (lf 6567833605142233874452) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3440927))) (node (node (node (lf 13355835527) (lf 3285391) (lf 13355835527) (lf 13355835527)) (node (lf 97318390292645) (lf 139650460008506) (lf 97318390292645) (lf 97318390292645)) (node (lf 1679437) (lf 8265096213702441074752) (lf 1679437) (lf 1679437)) (node (lf 15772246187) (lf 134152364916786) (lf 15772246187) (lf 15772246187))) (node (node (lf 3422724115) (lf 16912769148) (lf 3422724115) (lf 3422724115)) (node (lf 133603213631667) (lf 9297969744653746339864) (lf 133603213631667) (lf 133603213631667)) (node (lf 696403) (lf 1044951123167608870) (lf 696403) (lf 696403)) (lf 8389566517)) (node (node (lf 12550660251) (lf 918841538447507508) (lf 12550660251) (lf 12550660251)) (node (lf 11585104751532957843482) (lf 6715371534432717832222) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 614427) (lf 104462731952136) (lf 614427) (lf 614427)) (lf 14093884494345342271550)) (node (node (lf 819747502366670982) (lf 13690830876) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1613893) (lf 7527091331768779194412) (lf 1613893) (lf 1613893)) (node (lf 1925351) (lf 8707664933691781955620) (lf 1925351) (lf 1925351)) (lf 3440943)))) (node (node (node (node (lf 1204357) (lf 3522881) (lf 1204357) (lf 1204357)) (node (lf 7046766629) (lf 100066832859176) (lf 7046766629) (lf 7046766629)) (node (lf 5302198343) (lf 7084369478396991160372) (lf 5302198343) (lf 5302198343)) (node (lf 15638241477) (lf 96768432144426) (lf 15638241477) (lf 15638241477))) (node (node (lf 900812293645844612) (lf 3359103) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 3288653839) (lf 138552290541646) (lf 3288653839) (lf 3288653839)) (node (lf 8707854109071898132676) (lf 1004393985764278284) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1135037413930401964) (lf 8560226106682844512324) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 117108257235077) (lf 1134990677303123992) (lf 117108257235077) (lf 117108257235077)) (node (lf 134702322573477) (lf 9371954879332323426328) (lf 134702322573477) (lf 134702322573477)) (node (lf 729159) (lf 1071979318672736304) (lf 729159) (lf 729159)) (lf 974951)) (node (node (lf 8191210140077751713934) (lf 927847087293972544) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592311) (lf 7084369466302363254814) (lf 4362592311) (lf 4362592311)) (node (lf 6510321741) (lf 9002812825677532119052) (lf 6510321741) (lf 6510321741)) (lf 3162371))) (node (node (node (lf 2483101701) (lf 3391829) (lf 2483101701) (lf 2483101701)) (node (lf 792726454291169416) (lf 138550008840236) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 99135754527527676485877768) (lf 7527109351664846848054) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040911015) (lf 97868346441776) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624500363) (lf 13087604776) (lf 13624500363) (lf 13624500363)) (node (lf 11142328850567661928462) (lf 1008889885857382424) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 131405532717255) (lf 14161133582) (lf 131405532717255) (lf 131405532717255)) (lf 139654017663182)) (node (node (lf 10268893331) (lf 113260637044764) (lf 10268893331) (lf 10268893331)) (node (lf 135802505322675) (lf 1144008871808172060) (lf 135802505322675) (lf 135802505322675)) (node (lf 1728663) (lf 16376389748) (lf 1728663) (lf 1728663)) (lf 114248139091603013227069498)) (node (node (lf 1400995) (lf 1008922877850550356) (lf 1400995) (lf 1400995)) (node (lf 106115691405495) (lf 8265096195010743402526) (lf 106115691405495) (lf 106115691405495)) (node (lf 794719) (lf 96766553096206) (lf 794719) (lf 794719)) (lf 3391763))) (node (node (node (lf 13221798021) (lf 3473761) (lf 13221798021) (lf 13221798021)) (node (lf 1053944578863022218) (lf 113261912113206) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8560262142083443769480) (lf 7822284280641524072506) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 8255283307) (lf 8707908134668730171440) (lf 8255283307) (lf 8255283307))) (node (node (lf 2080497675) (lf 13423370312) (lf 2080497675) (lf 2080497675)) (node (lf 105564995944616) (lf 6862963498122637312024) (lf 105564995944616) (lf 105564995944616)) (node (lf 53331750395977) (lf 950363985986175012) (lf 53331750395977) (lf 53331750395977)) (lf 1657385142991847472)) (node (node (lf 84122774184073) (lf 864783498371137576) (lf 84122774184073) (lf 84122774184073)) (node (lf 532533) (lf 864793387331960860) (lf 532533) (lf 532533)) (node (lf 5973286937) (lf 6567779555349635563528) (lf 5973286937) (lf 5973286937)) (lf 1711436585663037532)) (node (node (lf 8412526040113757855906) (lf 116558433779736) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 175926223028272) (lf 9298023796645367906344) (lf 175926223028272) (lf 175926223028272)) (node (lf 1843421) (lf 104463537258516) (lf 1843421) (lf 1843421)) (lf 3178789))) (node (node (node (lf 1122313) (lf 3506545) (lf 1122313) (lf 1122313)) (node (lf 130303739125925) (lf 116561118134336) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535388872717) (lf 9371954909019137376334) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389501029) (lf 130854635290686) (lf 8389501029) (lf 8389501029))) (node (node (lf 12013707411) (lf 17046986878) (lf 12013707411) (lf 12013707411)) (node (lf 8929061901273753084066) (lf 7379517368183718068248) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1728707) (lf 14161362986) (lf 1728707) (lf 1728707)) (lf 139104664576213)) (node (node (lf 1279038238836817932) (lf 837769597188259894) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 105015911276699) (lf 9371702681051725103134) (lf 105015911276699) (lf 105015911276699)) (node (lf 1810643) (lf 8560226073697495678984) (lf 1810643) (lf 1810643)) (lf 17114816703)) (node (node (lf 1035927981061849222) (lf 16912449564) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 97926681115943859833552900) (lf 9371765739143089799212) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990891) (lf 127554355527716) (lf 1990891) (lf 1990891)) (lf 3227955)))) (node (node (node (node (lf 1204359) (lf 3260741) (lf 1204359) (lf 1204359)) (node (lf 57727649128457) (lf 123156577386536) (lf 57727649128457) (lf 57727649128457)) (node (lf 13490512007) (lf 7084387492795500675124) (lf 13490512007) (lf 13490512007)) (node (lf 15906676901) (lf 97867943788586) (lf 15906676901) (lf 15906676901))) (node (node (lf 2885787659) (lf 3473791) (lf 2885787659) (lf 2885787659)) (node (lf 7449485327) (lf 139652204838996) (lf 7449485327) (lf 7449485327)) (node (lf 8707854107422429315212) (lf 14161117196) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523735147) (lf 8781695128555888640080) (lf 8523735147) (lf 8523735147))) (node (node (lf 954846693886673028) (lf 107212987154460) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 134152566751396) (lf 837756396002066460) (lf 134152566751396) (lf 134152566751396)) (node (lf 679959) (lf 14966833214) (lf 679959) (lf 679959)) (lf 16577880247)) (node (node (lf 15101075609) (lf 1144019869408149568) (lf 15101075609) (lf 15101075609)) (node (lf 8523358271) (lf 9297978755151535980574) (lf 8523358271) (lf 8523358271)) (node (lf 8389369941) (lf 127552744914956) (lf 8389369941) (lf 8389369941)) (lf 3293443))) (node (node (node (lf 4630618117) (lf 3539285) (lf 4630618117) (lf 4630618117)) (node (lf 1044931881915941000) (lf 105565196386356) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 128107132035271) (lf 7527136373262611120182) (lf 128107132035271) (lf 128107132035271)) (node (lf 1908841) (lf 114361021104176) (lf 1908841) (lf 1908841))) (node (node (lf 9887797121270128132100) (lf 12080930868) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 401453) (lf 6346391613663047041048) (lf 401453) (lf 401453)) (node (lf 8781650092566125297862) (lf 1062972117136277518) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 7449976913)) (node (node (lf 10671546515) (lf 123158389325852) (lf 10671546515) (lf 10671546515)) (node (lf 1107989974220161174) (lf 900818886352863260) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 2023623) (lf 1071972723750453328) (lf 2023623) (lf 2023623)) (lf 16980598971)) (node (node (lf 88255274414894044227608610) (lf 1144037463741677664) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 140200686117047) (lf 9371954882630858309662) (lf 140200686117047) (lf 140200686117047)) (node (lf 1843423) (lf 130851414065166) (lf 1843423) (lf 1843423)) (lf 3424537))) (node (node (node (lf 2617319431) (lf 3162467) (lf 2617319431) (lf 2617319431)) (node (lf 59926672416811) (lf 139650191573046) (lf 59926672416811) (lf 59926672416811)) (node (lf 99740291179273090748661770) (lf 9371864826031473524794) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040960235) (lf 9003074054247129382960) (lf 16040960235) (lf 16040960235))) (node (node (lf 113810124955783) (lf 14228414548) (lf 113810124955783) (lf 113810124955783)) (node (lf 92487031319406406334308386) (lf 9297933715856727310360) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 114912858317001) (lf 1071972720797663268) (lf 114912858317001) (lf 114912858317001)) (lf 16846332147)) (node (node (lf 14563877001) (lf 1008913530189774888) (lf 14563877001) (lf 14563877001)) (node (lf 532505) (lf 918839882200645660) (lf 532505) (lf 532505)) (node (lf 14564368537) (lf 6494001586253917896712) (lf 14564368537) (lf 14564368537)) (lf 16980549869)) (node (node (lf 1368103) (lf 10603446300) (lf 1368103) (lf 1368103)) (node (lf 1581233) (lf 9371873823335123632168) (lf 1581233) (lf 1581233)) (node (lf 942181) (lf 6494001601647080685604) (lf 942181) (lf 942181)) (lf 3326245))) (node (node (node (lf 79791760605869319544422404) (lf 3424633) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 130304007577741) (lf 112163608428616) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886871749) (lf 950356287525617672) (lf 130305886871749) (lf 130305886871749)) (node (lf 68726792233005) (lf 127557308317776) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1220629) (lf 878288798956634136) (lf 1220629) (lf 1220629)) (node (lf 1482805) (lf 7084387477402337886232) (lf 1482805) (lf 1482805)) (node (lf 64327135043605) (lf 1062972119015325738) (lf 64327135043605) (lf 64327135043605)) (lf 139104664461493)) (node (node (lf 10478164980977407000588) (lf 954870335600754742) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 138001260109995) (lf 7527046288075924013086) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827019) (lf 9002677717688710758412) (lf 1827019) (lf 1827019)) (lf 140204578824383)) (node (node (lf 22542605918217) (lf 98966650126366) (lf 22542605918217) (lf 22542605918217)) (node (lf 125908377215173) (lf 9371783753541599313964) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990819) (lf 7674728330355460833316) (lf 1990819) (lf 1990819)) (lf 3424567)))) (node (node (node (node (lf 1335435) (lf 3424585) (lf 1335435) (lf 1335435)) (node (lf 128104447402149) (lf 100067101294636) (lf 128104447402149) (lf 128104447402149)) (node (lf 8486430125394151096454) (lf 7527136372163099492404) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892455) (lf 114360618450986) (lf 1892455) (lf 1892455))) (node (node (lf 9597722763) (lf 10939990040) (lf 9597722763) (lf 9597722763)) (node (lf 4228210703) (lf 711652306021744664) (lf 4228210703) (lf 4228210703)) (node (lf 61028197523471) (lf 950367282910494732) (lf 61028197523471) (lf 61028197523471)) (node (lf 1040495) (lf 8781713156148537688168) (lf 1040495) (lf 1040495))) (node (node (lf 1237015) (lf 98966985670684) (lf 1237015) (lf 1237015)) (node (lf 134152566636692) (lf 819747494782369820) (lf 134152566636692) (lf 134152566636692)) (node (lf 103367511432038938879508502) (lf 15570108499) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 1144050111280365750)) (node (node (lf 15033958558) (lf 1008916280780783688) (lf 15033958558) (lf 15033958558)) (node (lf 69823216705591) (lf 9297996769550045495326) (lf 69823216705591) (lf 69823216705591)) (node (lf 8389369885) (lf 9002947933666353479692) (lf 8389369885) (lf 8389369885)) (lf 3178761))) (node (node (node (lf 10000343173) (lf 3359067) (lf 10000343173) (lf 10000343173)) (node (lf 90068884532266470469812234) (lf 116560312827956) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 128107668906181) (lf 7527172402059630149686) (lf 128107668906181) (lf 128107668906181)) (node (lf 128108474212521) (lf 134152230699056) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 112711552835717) (lf 12215148598) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288703017) (lf 9297870665461944008728) (lf 3288703017) (lf 3288703017)) (node (lf 8781650092016033906830) (lf 14966489108) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 7449747505)) (node (node (lf 12282159239) (lf 878300893987373086) (lf 12282159239) (lf 12282159239)) (node (lf 4362526773) (lf 1144013269854748700) (lf 4362526773) (lf 4362526773)) (node (lf 6510288981) (lf 1071984268823871592) (lf 6510288981) (lf 6510288981)) (lf 16846315707)) (node (node (lf 99517413531813) (lf 92369177608216) (lf 99517413531813) (lf 99517413531813)) (node (lf 140200551866527) (lf 8264961092519480180776) (lf 140200551866527) (lf 140200551866527)) (node (lf 1843297) (lf 90169885884436) (lf 1843297) (lf 1843297)) (lf 3490077))) (node (node (node (lf 11208302727) (lf 3178861) (lf 11208302727) (lf 11208302727)) (node (lf 26941055082509) (lf 113262180548666) (lf 26941055082509) (lf 26941055082509)) (node (lf 15772278987) (lf 9371954898024021098554) (lf 15772278987) (lf 15772278987)) (node (lf 16846282987) (lf 114361155321906) (lf 16846282987) (lf 16846282987))) (node (node (lf 113260302033034) (lf 15033720928) (lf 113260302033034) (lf 113260302033034)) (node (lf 133602945179827) (lf 7084360455804573614104) (lf 133602945179827) (lf 133602945179827)) (node (lf 1008921229322191048) (lf 14161330214) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 9224480056519836713138)) (node (node (lf 3959660571) (lf 1135014320024813612) (lf 3959660571) (lf 3959660571)) (node (lf 34638576115755) (lf 1135019264605519900) (lf 34638576115755) (lf 34638576115755)) (node (lf 761931) (lf 96766150443016) (lf 761931) (lf 761931)) (lf 2089087)) (node (node (lf 100616656707719) (lf 12214255644) (lf 100616656707719) (lf 100616656707719)) (node (lf 614467) (lf 8264952087519248678956) (lf 614467) (lf 614467)) (node (lf 1925349) (lf 7674611236765148987428) (lf 1925349) (lf 1925349)) (lf 3244331))) (node (node (node (lf 110511187370119) (lf 3219847) (lf 110511187370119) (lf 110511187370119)) (node (lf 1062946280693907596) (lf 138551887888456) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 130306155323589) (lf 950363984107126792) (lf 130306155323589) (lf 130306155323589)) (node (lf 130307900154029) (lf 130857453863016) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 46731190509573) (lf 878304192119652376) (lf 46731190509573) (lf 46731190509573)) (node (lf 29140480991253) (lf 7527136356769936703512) (lf 29140480991253) (lf 29140480991253)) (node (lf 134705007239381) (lf 1004407182319927344) (lf 134705007239381) (lf 134705007239381)) (lf 1135041812513980596)) (node (node (lf 10551960982613777399830) (lf 864793393975787578) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1126004372998013082) (lf 6715425577628246376478) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 2056403) (lf 8707610877302113878028) (lf 2056403) (lf 2056403)) (lf 17114833089)) (node (node (lf 57727649128487) (lf 109961766567966) (lf 57727649128487) (lf 57727649128487)) (node (lf 125907840311429) (lf 7600977387255553949740) (lf 125907840311429) (lf 125907840311429)) (node (lf 7047258149) (lf 8560081975002093977638) (lf 7047258149) (lf 7047258149)) (lf 3391803))))))
set_option maxRecDepth 524288 in
private def p31120 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xeac7f7500f82ba16d42a4900d8b26171442488910f86402e1d38ea8a01315242c985c4a00f16bc388872d073e40163b18fcf0b893c3e787837ea007044428350018b660eb47e24fff85b60c622e0c54709aa17027fec2db06713fee27885889ff33a9c0134ff78a3210ba7fac0fb02e53e9630881ce9f1f057439483a502e63e3c7d24fef8e523fbc7544fc78b263f1a7f9c3990b661a7c15e83cf100e22443e1888f02fe14743b34f6789da3d9a7f8cfc7024621540bf87cd90221f323fbc8790fed1ede43c87b69fdf3ae47e44f9b9f36223a7eacfd50f853f4639d87390bf11f2e3e58fd1079d3fb61518e3c9fd716ec39e83bf0ef53fa627685a70a0d3f9e27685069fcb0fc42814fe38c161a2a7f0c4ed0a05214642988509fbf03bc1764f9382be05ca049c15d02463e4c0bf40918122002c0494fdd81fa1ef627387bc9fb70b6c1bc4fd98e561d2a7ebc2db06f93f4e2d98fd29fab22444244fa58b663e927e9c5c5109222447d2c7c3111e3e927d3c59f1f4d3f46429880c9f533ea44174fcf90923f36448888e9f970b6c19b4fb382023eca7e4c5b30e260eac3b14fa787323e9a7e3c54b0b893f1634f87649f871cac7e0c5b5025a0b4c1ce83650ffe221c3e2817e9f7f0af41e74fbd8826113a442c88711093eee2da838b02c205fa7dcc889106213f27dbc84b1d553ed67698eaa906321e44184fb38b323ec6273853f09fa3ebe7718eaa9f5b16cc3948f950ec63eae4428fa9910e224a3dac82f110e1ed27d3c5b30e523e5444288870f8a224c7d2c17f0a3a1d8a3dec4fd106221e43de81729f471d2c2e28ed39da622127d0c8530f953e7e76a81728f77221c3dd4f9d90a2214c43d4f9b9122201a7ccc1351f2f1c6c19b4f958e521d2a7c9c1731f231f0c7c7c8910f71118e0b584630b1106e601d81b89f1b169c1f885049f17028c7864f898c6618c429e4f878cc61aaa7c2c5ef0be603cc1794f83814603023e7c7eb0f9d3e0630586429eff18343214f7d83460b5400281bc9ef71974051827104993d163148f44819702b42c440c7818e003406548158c5e198c40a81ee9ef319741244f778c52088c321443f8c1e10fa7bac6250db60cbc3b9871e9ed706c47b54f738c321bfa7b8c62904463c427b7c0ab09623db606c80630a793dae07783111e313da61e982cc9ecf1684283443f887e19027b2c0a904953d8e23380b69ec3162475384790191206642388189ebf17842f7868c9ebb11ec24685889eb710542274f5981de3d5e02281148ca7194c33c4f55882e009a7a9c5e90bc2190a7a8c1b10bce17bc0f7801705e93d3e0d88015003a07bc2f482f49e9b155429e4f4b809a140408d4ee7809a3b9a7a4c6570d153d1e0b58169004d3d1603281ee8eef1ddc35547a990fe1ea27a1c5ef0d551e3e3c780089e83019412585e703dd3cfe0b4837c9e63188c7984f3d8c2e1a2a205c3e10916102a79dc48908ee16223f5c87d0fd53ce61f0840a9e6f01ac29e4f1180ca07aa432c1ab1e211a4e0d586928f3b1e7443247d990fa1f6279ac1ab009e18740e947dd8c46190a3c8c7910fb93cce1f18067096a18b420f4f318eea1aaa797c6891e5b196432d85889e5717e401381e50bf2009c38e8f29827e0cea793c01d04820bca792c1ab0c361b640ea800f05e13c8e36c86fe9e37086c0d58f2103a217742ef8f1a9e43002c00681eb0bce092a78fc6290c851fc632e824a8f2b1e543f847b387c2013c30e84068f330f84027861d0811041608287990f653c7632e868c8fdb21fc3f64f1b83d6205600a824a893314a419d4493893215c424947ad908e1eb23d5c7ab10e2205278cc6d905e53c5e0d5804f0c3a074278ac8630fa721c43e940398c0a00e40de4f138cce02bc1264f118c361b64179800f03a921663c888590bb53c3e0548f0d8cc6092a349c2ed05de003c2f081d48d1f1a3c2ef86929e1722443e14f098c463aca783c60f0c81038628f87c710f220f206fc0df002a038277fc6d9061e1c0a53cca7909a23bfa53cceff098e29e2782c355068e0d5c5614f0386960d645764f0189a218e474a4eff9506132c53b4efd846a08bc30886409df71904114860b05013be605785889def1b6430686fc9deb02ac2c44ef381521974127482190da2082324c01b0016186420446478c9217743234ef18b6e13b42a9853c83e707fc0f98d529ddf16dc26c845909713bb606185a3033d3b1e2dc8ec6887f10fc219853c993b198c3564c9b9936327429e4eeb8cca092a774c7410e7e17e2228ceb5031e0594013444b88a214942254ee787c2140430c840a8cc3198432f85889dcb15740ac4ee390963b86443882e9dbf05940584edd8b3213ec76dc1711db320c443c87bc9daf164c0b885c31dab1eec769c88710953b4623084be9d9f06ac0d682329633065c58c4ecd82220562765c5b90826116426b84b89d9316dc26d8ec7882612f2762c4130b6e136c25c4ec38e6e1d72760c459091d3afe6ab82031ac11ac6331824e8d5f1ac42f386ae9d7b16d40b0872d03023aee3b18eb98f96214c44c4eb782be0d921bdc6670b110de61bd858706f13ad609b8163031d3ace30686409d6319ec34085f89d5f19f434185f89d5b1aec35b8e7c9d5716bc29f858d0b893aa6096817e9d4f028405285889d4b03bc1784ea3834606e2750c0450185) (ReplayFast.packedGroup 6 0x400276ec0f71fd13b5e01f80430a093b3609f8ebd80c214f258cc04b0a11224609c8026910f3bec323450389da140a440c59920ed21fe2cf8f8e812716d404944518b7a114243ec4e71db921e62d78ed690ef0584825487182c241fa433c58d1f6121862a4900690bb167c7fa485b874a3af20dcc6090371215e2cf8f9490a716bc8044847835e3d02422c1af1ef120560d7881490870d5478141f383fa07ca420c01f1e4d20460d78f208073068c01c45c98aae3b3216cc193163106062da818085af16bc2e441a983520b6216ac1a905ad08fe0d482d4834f069c11f43ed87b60fb21f7c3db07dd06de0d181b6837b068c0de44a38b62128a27ec4e709f913e627384f88b8f16bc2e347638b661d8a0bec5b502f9060e2da81828ecb16cc3b247618b661d823b4c5b30ed112a62d884a8894f16c425344a18b621282252c5b1094906ee0d181ba836b068c0da48039022200a41dc85310751efe42987be9047214c41147a390e21e8a3d8c87f0f611f4643f87d0907f21fc430462190f2188228fc8790a3d209643c88768f5f221c3d740e9910e03a2402c89110491ff644887fc8fcb22443f24457900a115a40dc80510351e9642387a48ff7219c3fd45db90fa176a3c7c87d0f1d1cbe440872e8c43217431045db90ae176a41ec85b0bb515ae421856a907721142b54825907e15aa3d7c8410ad5147e41e851e8f3720ec28f4457904a115a074c7af01d100263cd80088f271e4c00450bd8e1a410e3968161208507760d281dc8b8316bc2e050bb825a05fe2da817e8b8716bc2e150b9803a0bca7f2c5550b4e3f923b3c5b30ecd41462d490509fbf06c47ef4f45835a3d127b2c1af1ec93c460d68f109f1706bc7c54ef3835e3bca77fc61b1dfd3c660d88f1890cb0c3c4324f25861e3c9285bc62f19393bae0d78eea9da316e476846b1835e1ac20eac1ab03a9074e0d581d288070f84201440987c2102236fc4f10dbd03d627980f4839f06ac0e741d1835607420e6c1ab039907b60d681ec83df06b40f74247835e091a0f5c1ad03d507a60d681e883cf06b40f3450b89da142a282c4ed0a091426276850888cb0f94232440587c21012203c3e1080d12e62dc84b8883f0f8c20f424f835e093a124c1af049109360d7824c849706bc12544bb8b7212ea25bc5b9096d12f62dc84bc897f16e425f477b8b761dea179c1b105e50bd60d882f485e306c417842ed83620bb2177c1b105dd3a960d88ea4a0770eec81d4f7b835e3dea7b8c1ad1ee13c4e0d78f129e37099c78d4eb58b7a3ad20c7c5bd031d42d616f85f8882b105429e50b388b21252828c4ed0dea4142858c5b9082614f2857c3a9200942b61dd813d066d42ae27b8d109f731bb47dc50a98b3e3e4a851c6ed2145429e0ae8fee9f73139c2cf8fb8a14b20d444546458c2219127dcc74b02023ee27e3c5af1f8d408e2a8859f20451f0e44887c32015428e2cf90768b8b16bc2e250a182ba402a84fc72b1f45412e091904aa13b0eb475d509b88b242662d184d9091d425e2da812302fd42562cc80fd1f25424e26a86ce9f4b06ac7d2509187120f3a847c0f71fcd423640383cea1171cd439985f8a11315d42c3875ca10f202c40fc879103d1f0640887c0a10b130c600488f912216cc44787628fdf21c43f750838e5a0e8c7e2c5b31f8942062c9872d1fa7057c1d285119fa6144c2888ebaa0ff152439683a51fa5400e2ab9002a06f1cb42d9903689f7139c27d50418e1a1cb482045038a063f941fb868ca0fb1eec404504da09a288a3dec5990f7941ee0d58316a0f31d5c249507782021ef283ac3e9085541ce0258116a0e304040b9506f8aea1d72830c31720c20c62836c30302e541ae3f987978012211c3cb50698b2605747f8c5b51fe1400e37c9002a0cf05ac786c1af1e19141e27685a90a0d419607b81729d5316d41d58ea8a0c7139c07b84fca0c3012c0e8500b8b6a402a41ac8531069209e4488826a0bf188c354505d8e6e3f5a82dc03d018141662d9870d20b11fc60d787f0a0b31a7c36787671f9a21a282bc5690ac205ca82ac4e70a860404375859909f93f962768fe49f1b13b47c6505380920302436c351141521ae436886aa0a30fdc281504f8696282a787c71b1e1e3faa801c4ed0b52400a75fcdff04323afa826c35514151fa643687e8a0971cac3869042a09303f40b9504789da400a822c88510113c3e39e83bd02ce3c3c81d5043874a3aee2d98ebaa08315242d785930b8a2124448888f206d40fe3949038a047139c07e9022a07b044c0858026a07716f409e8167031d40e63738fa2a06f0e8c3b1503582be3fd2819c5390a6e0cda818c5a90eb940be22c8588a00b16bc2c88729200940b62cb882e866b04042cc86eb0f790cce199853b066940ae3df8853111520be394870d09ce150c372882ea0531cac373874a9fef3fdc3924ebb9d7605fa813c5730aea0df2812c4e720471b9427e50218efa0f1a7eec59f0aa21b947ee501f9f360f3a80ec2db077a3e6280dc3bd1f9520be27e882f106a221c42988751126222c392876120331ad43a350179dc221d27d6c70d1f593e8e2d785490b223e8a3ffc8870ffd405627383e909f120e644888390a3d404e38a87190bf13f262b48fc88a0f155c283480f9022203a808c897105721b4415500d82ba16d48064fef8b6a)) (q (ReplayFast.packedGroup 6 0x1b9c3728c28a34346848d491a71c1d46a6129825f1b05469e12c8d84a34337848d08ddca34b094c1308e22a347096c71d51a184aa35ea8cfc0eb0281467602591998c3607528cac3ad07462e328b9c63920b145b61d3839b07522e82221cfcf0b8510de22184370a79189e31386250a792b2e56585c2a2d7185c13c81d4a1b342947ca50738dd6290a775c37d1dd60de2825c00d04953eae13887f09dc7158c2b08eba980f0b141414c05848617e25f9c15f0b3e05d25f4c54910f12f762c98b798a92453a56ad195088d2b4e39483a51fea3eac3b14ad1875e0b6c8134acf8e1a1cb475583a31597223c42448f98f7e2002458cee320a904763dd8fb6823304740078118905f18a40f747a9824605747d8405980b228aa34bc70d02430eb48254059944601643c189c113b6016409085b301fa16644178a2e8243288c3c08a30816f458c7d0889907561c4c8044099910a1d2a02cc9db144645ac47c8059180a164c2e288491f9a02645f4877f180e02dc8418bf2816f2b4c05b8b790e820d4c5ee40b78efe301c86c8ad281330d345694059944623e48b9877f13b616648b5805915aa2b647558849109621347e68ee1104a4154565809921062b3a04cc77f15b21c341d7907305b63f2c370833306f213f427c872501ee0f9c31b86390c760c545688a0b1e3608748b64059945a288c4ed916b22e623e43bf819b1d56212c770905500b21d0450e40598b3203f4755884b1dc213f427d83590e421eec42485af146201640908125144222c404c40598b3203f4755884b1dc213ec42687b70f7621242d784e7029620e421280590062166427388b100ea28843d0815f0e5a02643d48171100a001c23580b687b7011c060409987b63f342cc84e702be1cb40b888050ec200dc04c846b0d2d45ce60489c0a00b02a401346978d3a1a5c00448478152211a604c34d143d23e68b589db22e223e45154ad787464012336c66d0f2d23e65118ad711f22b545bd8c0901fa408c1a9883717be1d043e090a917e923e67558849109621347e68825145e22142cc919d11f22adc37291731fea2b647878ace8e830ed43a04ad795ae2fb68cc8ad495af467c5f68ad6a33f2704755884b233b3b84811519b8f862122833c2db0e7a45dc38d837920ce1dea79ec65d1e7946661a68bea97db0d345f651979daa3f1a7e4cfc9109146560218f38a3270f942c451918c361bf28c7c58d0b85463675c8766a15f1c4c857518b8a76063a8c4c6230c1a17e28c3c667015e092a7e5c5290a4e0ebc7e5518582c20e840c0518382ce4172839c2db20ba0c6418b80ed20e5460602381d4a2ff02040438026a2fb18f431f85f8a2f7184c8bcc6570bf145de16d91758e7a0df28b9c7290e1a1d1c39286b50ec145c60bd819aa2df05841d09096a2db08dc2268eff206545ae8b58ad30a9630128b5c5450a7e2b528b4c81b0fad459e35386a50bf1459630a8406a2c70574754516182ba05fa8afc41f0a794276096909ca2bb220c3a3515b89f2405e80b8724a2b31cac40251578a3a1c928aac6ed020237528a9c60d1d6645462f486fe90070d94401888ca29f3b542e2514d8dae1bfa8a5c09f0181452639e877aa28f189c7595145882612da863c7bb110a431a8a1c5a71fd2141437083e71e814506412881f1e8144fe0ae8172a27b1154402513b809244e630c8408a19f163429f84cf07d2433a868d0d109f944de2048615092944d603281eea26719ac36851319faa170a897c2e70dbd115e292853902b1002622b80089fef207c4128ff68e0f103c383512d8c3a3ce277bc3151dee0c7a895c4c51e4d42ee1ce8161217544a620984e0a24f195c346512580be08c2891c5830eb9448641588970ecd447e0248406a23b1074778511ba14a1d1a88cc4a120221d823dac7b509f9445e09e871b07820cda218c54f0dc2142c1f38723086144560598496a2271c6c1e0877aa13b058484e511180b60232887c72922171c34885510da1161622062c4870189418e3709062a2171a743b05109892a441e24780490811414e247809f20a5441602280c0a207116c2fc51018e2e0b7c36f50ff8aca1d827e4cf0b1f9a3f24754474182ce0b6c81d837d06f21d047b250fd8e5243ee38687608f37139c227844b081a0f9c3cd8ee109f143e60b3818ea1ef00fc04650f5803a0452879c5e90df9430e09c90c2a1e302a478650ef89ee1c92876c72d1f8943ae3518766a11f1b8484750e98cc212cc23250e7882612e2872c7310f15438e22e8490a1c31c3480250df881e128a7fbc6e50c723fda86ec529031d436e309868a912304fc44850799fca0fc483c50d9875a41a20bec12302ba05f286bc58d0dca3aac77184f8a1ab164c2e2815d10923c2c0be50d39f9e1712868cee110961712867c4fb1dc2433642585c2a19720ec44c4137826e009a864c70d0e521d8a863d0570e9543161de8786a1870b7407a50c18c32101a85fc459096d1c1e35084a68e031c1c2f08700a13b1cb41ce8ebaa0ff170c77184fca0ef04dc07a483d8a161ecc18f47978f2e20f2825d0971f422264804c69f0ecd4006311877a9feb167c7ec47b58f6a052a794c1df1e513d067a087249f631c34394909c9f1f19c43644f79809e18740ea4f418a3210aa793c45509413c8616d83329e071a7c1d4876688e711cc2c44efb8e52) (ReplayFast.packedGroup 6 0x33f4109821518fa348c135c05f0c5207aa06dc0db01c70f5493740dba4de036c059826b037e0b1413d925d192202a4071426b8af615e4135837d05b62c9c68b4b698d5e34ca5b3c05500e12c9e2de8b270b7616f45b783a717812c9e1d683a916cd09ae5b485bd04d632cc4f980d3164d2da62dd8b69075a0e845e34b698b7616f45b783a316d12f16389909c96db15b4291830d061e3f9a593c5b90b7616dc2de8bd516da2f145938bd681c716e42de80e324c208ba648cd0f19560a546484cab995633fa687ccb91a660a4c6874d2b8b2221c267bc39907260e345c64cf583d6006c2fc45118e5214420f2c1e5067133b6069818099c70eac1cf8b9a99b30f1c19b4cb78b3e1cac7e94cad873a3152655c297052232cc0718ce29937088402f8c8f8c5e07aa06dc5b90b761abc06d4c8980ae077206dc0db1a5509ae2dc85bd01bd036e1358c8901b609c42dc85bd052e037c35c8cb681b709ac64485b90b7a0a2c148829719b232ac03280da991309ac159926504f60a4414b8c8f01c6322264ac5bb0b6e1e12135c5310a6616ec2db85350a4609ac67e8c9504d2326c1e9878a992b33f413585b90b7a3254679925d1a660a8c06f8cb2992b0f4c2dd85bd24ce0f22621c05f004d2e4e2db85bd053f0f2c0cf426ba4ca15ec2bc8385053e0dfc1be82db04d62e4c1938cdd01c6498c65682a91a1d2e4e2dc85bb0b7a310c5b38b9317321a8c687905f24c608c2621c5b90b7616f41d68c4301a649b2135c5bb04d609a464a8ced075a0e545e08c07187933b664a85bb0b7a2d9c5cc8c07072e2e3a64ac5bb0b7a0ea41d3838f19da2dba14fd265053e325413582690b7633d467b9277178e0e546038c54a4ef0eb467bccf50b7616f45d08b69072e301c5cd4cf5874616ec1d085bd16de0e24676cc071751325614f8c9501461ac46878c91854a337407182a919590a7e2dc85bb053e33b415086af1a1d0a7e14f8c91054233dc35a8cf499f31d143c24cf7854a0aa466c8f71195532461508c9104ee33da14fc5b90b761abc2dc85bd19f20a7c06f8cb8a4cf499c1e352758cfe17e206dc09f01b5498e2dc85bb0cc6498a82fc5b90b76198c82f527381521ac2932d26504da3262938c15d0b2605c2937c5b70b7a067a932cc9904e6499467e526d81be32b2932c1bf24ca49b4937927124e6283c386885b1422499e2bd857924cd49ce9388ee324dd49c62dd8a1aa4df16f44f9526d837e16dc50b526b8e1a216a934c54905ad463e29f918ea4cf0b6c1c05265851233c2593d081164d498e31786b2a4c3016c06d525f8b6e16f40cd525d8b7216ec357525b8c5e3c4292cc0350369038e2dc85bd015201940714d09860a37d2669ccd31a12083c6644cd3840e0854669525787460eb45ba5255805e3a8a929c81b0f4d128e20784c90945494635084cd0949493e36c82f0a3e700f48f9524d87f6123a886c5ab22191106220860f00861022925c54705ad492603291e8a48f143c28d85c31faa05fa8a0c54d0c724502922c897113220ac42884a10a1e170a921cd851bc2099471d52418492093c0518282a47f197430b826f0d1948f613680470191479631c892a92af25e41a589569aa747946ed82011aa547960fa820d1ab535362a48d4d05ad355e435884e9a9b47944274bb98b5216ac79c42058022007c06041ff8c722ee20fcc1f9041607fc10b8d4a83f3081410881f91aad08161028d4ca47738846f782531c7148e66f78d9704be38e291bc63b1415380e70b8e5b0532380a91ac31f242f03bc17a425984b2485c6c1825b1af5485e12e921684b336646f882591c4548ce006801d022d48c60058017022d48be0c280a701b148b60108013019148ae0e386f7062d48a624384e0a44f006400d9012a44b38cc6f482611cd9488e30b81d0a443000c0d349ad935a1354269899a935b267c26589aca0ff14fc83f521f9cd60d7c710521d8c36073a90dc9e1016a297290ccded1b2a097c71b521784ca377290ac0470399484e7539104a19b1eec86652118cc60922907c07d004d08161028dd6a41b007408d520b9d4e474406052098a860cd2903c617039d44d6022811a82f318bc89a416f82de158c0bc52058c4a1c7a901c4d3139548062a485c4a3ff12942af85c2a3fb03dc7c651fb8b1e170a8fcc7510b1147de2c784d30b8547d606b80d5004d47ce04f80c2a3e3028c06151ef8096142a8f6c04b009e14128f5c5eb0be21ab28f4c1ef0e3218bc3bd4ee3825a1c442a483ab1dc63f267e485c4a3cf0e1483451e590d61b322b2c5650941477e2a985a123ba1b6475291dea3c7184c37f51db9fc2476c7f351e182ce066a8efc6ff0c3214128eecfe71fc203bc8edc04d022946362b9857506fd458e1d5918d22c5476675a91d9031e11442c2841b0971476629c813b0972475e23080269f1b15547c651d5a2d206ea8e9c5e70c81474602280490a09473e11d8e10a2d7011c8b551cd813e03728e5c54b0b8947261d8816706f9471e29485390899471630c844ca38717bc38151c18dda219a868c58d21a141de0b190769f8705847e151bf8d0e125a8dec84b1f8d46ee01e80c2a373115425251b78e6e0df28dac16905e146ce36e82f0826f04ec09b51b1824e048c58a51af8ce21cac3a651ad8dce427a8d5c83b111546a633b874c9de709ec7798282a34f))) (q (q (ReplayFast.packedGroup 6 0x2e8296bc5b908263d3296ac1df004d4496892823695970e8c56544998a4e1262969ca29037e4496892808ca5a30e9487652cf837e08c2894c44d2252112a966c2212597017c04752c98c361bfa963c4bb097e104c2724ef98b761cf477c837e907b20f47f352c58c2633b241ec55510794b0e02f81eea5833f3481b51c38bbe470a95fc1ab06294af637584fca08708ec1b345038aaa140a3b1c5330ec533de0e3831e9743048c821439187220e2c61a438799ee0e1c5d052bb8d4246e2822d045079d4ae6005800d01b14ade2ac84db1f794ad62e98e68a56703dc958c6e1063d488e1619222a55f1c7420c8ef0a55b1b9c955c6710815425e7e28569212d4aa62e98e78984b309437386e51841309661286eb18d14a9e6858d3d0d7a350a952c1bf045d4a8e7368e2306be398a950c24d0bbe075294fc3e309de14f294ec6750d994a6e17080f5825e03d294cc13300d94a5e0d881ad06714a5671a8e3f09ee3722949c41700d90e1e1c583869263113c224860f1e71249626984c71519248e27385950f5d01ee4988933004d01e64928923004d000603c800100f545660b091588e93150c3a45291863e0c5436c82f49297252c4a6802697331c34396869d22310e1e1c3838d173133d60d68cf4a35f164c7e451a38b3646ba7e0c1611f81338e1c98ce2a32b18343ee4f038e263c0a83fc58d20fd34261848d08a2ef094c8d1516da32a1d7c8b650d78a7e435a89fc3bd22ed13ae2c9913e81d313ac0744fa782ba3e9a1b1c61906c548f6051923ca51f02a412351838776460a0dcc1a3037140b62d9902c8aef154c2bb519d86264672828c55520a14a36396838d1f893ee61688369047209fa754c5431f7120061b288010ffe3e844498ea8a5171f2c0c051d7897a12ec20d91d68da3170426a884f10d61b423e7c2db038e07143e74f4d89da3d32257c4af0d593eee78585b50e563eec0b08517100943a62c480ab21d1406e38d901aa51304d404485c899ff33fc18f4fb9a14615a47dc528782ce16f439b85ab0b114a1622a84a2a507092c1bf527f9d0a0c1c6f8495fa4be257c33a89a8a4f317ac2f18642a4bf19c4339895aa4bb224c4428f94a1330f841f29098a453154c2d08fe0a3cf0f842fa85e30aae14147f081110dfd446e3a185888e931b943a44ff181123fc274ace951c921ae474b505f8d5612fa0fcc22703a107de31c890283e707e40fb81f31bb608246ad4ff187c20f8c2ae844c9d530584732c3a50ec637ce28e817e99e70dc42c44ceda48209f265cc5bb09de0f8c597c71b165d32562ae844883ef07e46b08de303ee37fa5f1c22920c12da61148d0e965f04d429e4ad9827a0cea514c1bf058a08da459ce6505f237ca3e7c33303be07847a38ee906f91d3e0df83168e93165c88d84fc8aef168428243638a0210221b0c3630ad20d822b0c54309f9102e3a485610e9d038e06d92830b7616dc2de840b01c62b645be8c0b165e479c06d92830b7616f40718b7d08162cbc56c85b7181649e483440e3a506038c93c85b90b761a7c5b4440b81b64a0c2db8a2d0816036c3e79283141649fc2dd85350b7a148c5f18159046e08bc0868107146227d42bb8ee3143d15de2de89f5116616e451485bb146206b42bd857703be009c06f80b10d46034c82f8cb897c7036c3e79283141649fc2dc85bb0b7a01bc0448b93144a28c451489f5081e151c0a989db062a164c0ae85c310922134785881f1d5210bc50f863704620cb493c8cec972716e42db8a2d14521324512451182ba14425bac5c71faa06022b6c7cd113643aa299c5610ad23fc2205c0e3192a102c06d87cf2506282c5c985b90af215dc2db85350ada148c3ae86f90dee0164063853302b2022401e84e30812123a299c0db250615e42b6840b0eba14cc2bd853506220cdc1be8d170b7616f45f18b7d16ea0e7c5b94be38b7628c41d583a517c5102e93f80db0f9e4a0c505856d0a4632543ab831f062e011492f80ef046e08bc305925d0c521904205811719e6140a205c5310a46400c914840b089133ce32e8cf2a4bf054c92f4d33863e184c67fc3150db21bf2679d27919fe34cc1458cf2a50749fc7d5cccd19a6028c7d5909c999b33f46668cf09a5f012430a840a9a3717c41254cbf997e34bc27b8d1a979b2f343728bcea503299c1ce8a56a45316e42db9228a4ff0f5c937527981b616ec2de927f16fa49e45ea9256a4ff036c2dd83ad07420e9c5fb8bd517dd49f61d08b7ca4f70c341be52798b7616f45be83a916e549de1238249001a3f4a936c24b0701499e0d881af070149960518faaa4c719a42fc526180be022a911c2b5141533361298ccca13b349c67e826119993f5e02392229fa7177c0e84d238146091a687c61119c3011c0e84cdd8c5207a2669cc991993333412f8cfc998f1e8c3ef4cb382c2425a656c611045632ae02081d099230b6c1e44c7d8f4a1f5263cc5e70d1930b66568ba896df0e946164b27964e33240fa8cdc964f07ec1038cc683db017c0f640db96de0acc59380da8f9f2dbc1598bc6837b08fc3e781bc96df2dbc9374c758c5e07a25b7c3d719f92c9e67e8b2716dd2f5e03281e697ab15ec2bc8fd6978f2f5410381f5041a2f1a5eaccd303e233240fd8213198e09ac63a4bc783e2334c66e826b18f12f0602f81ea96df07ec6704b2783e2) (ReplayFast.packedGroup 6 0x13bc8c9543982a608d2204cf170c3a4dcc2045191a3220c52a1bc4d514d150d629084f3286750bc01354319d0a389c12b8e3e99b304d466c542f80fa4dd2a16c4f10e0503d617280f4a57f06c495f542b80fe3b92a14c4590975509e343875ca57b163495e5123892612542809122a84b3b4c3a654238b1a13e2a10c4f309e20bd29cec459273a12faa0fc72b283b19cc3a6502f8b7240ba1fec3fd0a09506e0698a8ea8330eb480441f38122191c0f9541787ae08daa0acee31389504e1a68c34a033406439254118dca1c92a07c45909ae4512a06c181055a1fa43e44ffb8bf23ba47fd51ff8f923c2c415884923fd466e8cd85c2a81718e43685403a806224a8a7c593229e49c280bd01709f9502629781331ff1416615d9058a243106429e48b191623aaa793c69d22423c9a922c58f2489501e07e84fca80b0e8483454038ffe0d9aa00d3471d9d3ce630a8f38977b0d345de53ff805e18140dd53fd81de4fee025811aa7170574946872d10b6224c44d87ff101e4e2a9fcc605036d0d8e026836280db077c03653f785820f3a9fac34706ae2a9a9f9c4d505ad4fc62df878aa7df1a54849c6392125430628290c11fcd4fb680e878aa7d744049f4ceb10eb94a6e083929aa7cf15740878050a7cb06c40d6833c87230e641c853e39aae1b3a9f0c6e11ecd4f7e07f8796a25f1bbc89753dd839209ea9b5d36b0d954f6e0ef9292858718ec16186cea7b3459c3bd53d7836206bc1bc50318df240c241ec5a910794f562a4919b27294f4e1d6818082ef02cc0bb53d18c2a184c7f053cf808a045a9e6c5a70b114f2e815874ca32f465c5f953c98bce1a2a9e3c895104a1c929e2d0130a7943268648fa920494f0e3398e84a78321449cf53bf8de644029dec05b004d4eee3728820a7730d541a38b1ea0fb0f3c83e8174a76f00bc0dd53b5952a29fc1f48a86a53705a494d5137a26e12429d9c59d016a05d27e9c047014609b47e9824aa763058440053af8b2e4eb63728fd8820b039c08253ab8df60fee1fd850a820b04143f953a98ebe4e329d3c47115594e9634a9376a74719cc20553a180ca03621fcd1d1018501461fc8ed723a247b402847cb8f9605fa9cbc39501a60af49454ebb90924e5c75d539f8a924e52812c59720494e762958588a7371cac822874aa7330fec91453978ac617128a6c7010b0615cc8a683fb0c26123a9cac5910b8920de4078836a72716ec38d8135229212b429e4f738a0a3dcc7f35391a05605d29c7cf330a794e361e58786a7170f3c9c4c28906cd4e1e1e5878c9043134441053858a861bac0ae888095b70d1c1a7835715b54e0e2df878ca7030d1c1ab8af496df0eac5b74bc98c7618e45e4537f946e4df61a18a48904316541f4863910414dee0df8282a6df150c2ca84f8882f04cc20b51a7a6de469c61544158e3a10528e2c55d011206fc22b8cff063e3bdc8e253799dae05629bbc71b077a4522747c5bb026a1c6c7a684351dc9100e7478615080520862a68820a6eb04d40ac5373826a4dc60448ee4a6df0bdc8d386eb18e14db637b86f10bf14dae370866b1d854da622f9012a2b7150c8ad535f8e1a05841d2872d1f8a224c44a87ff104a1c9417e8364a0eb18dc37087249e83134483a48759d723f12419c7b326be101a410c4f910663b8441088751e814d9e1bf93658cce11929b1c2db0e9d3d9e2a98f66a6c3156420984db08913d561f18f54a6bf185413e535d86a60d34607535b8e22292256ac4db0826156456a92b6a6b318543058446a6af3c2c8b745158a2a1eba9aac60b0c814d4e372874a99230e04648837ea6a31c643bd534f8dea3f9a341c6f50d061d7284bcf0b1f9a425a9a6c63909a21b3a9a5c4c701a64aea402c455104e201428a8f26a693011c96f51518bba4542982c5dd2609446e2fa85f107ca446a9a3c5e50bda19029a2c5e30bd619029a1c6270c814d061178f45046d4cfe2f581eaa0bf17ac1f185f107ca417a99ec09f26714cee1d38c48a5ef089c97b533980b6036299bc43d087608dc896c04f2259101620284030f66010c30782368ad7115449188928a3f147c2b55335869a30c2999c04b03a54cc63869008a65f012c972532d837e0c7a91ad235062d4cae04f80d8a65303bc17953278e3a1c5c7575325a24a020411b5323883614f2990c5531ece43042bb531f83d601a419b531d9f9a3c0a98dc0af049d105e20b8f4ca63319741265317835606bc13d5315846e45f49885313a6260e941ce8c48a627317c1d58c30907b1be441e5311846e08bc3148eb2a61f0b441b4530d837e301a0ffc63b03fd4c2e077837ca04b150c81253098e561d228aec4ab0b1111ae235915ca60f197434453058bce1a22981c65d049d4c062938529066d4bfe36b8742a5fb105c040844ca5f7177c2f786fea5034a041d283ab148d022e02d808aa5f3177c2f786fca5ef186c1398ce097772eec5728351158d4bd6199833b02720bca961c231258608da979d2eb25b54576395915922b94bc62918588a5df1b6496452ed8c26185428552eb8bc217bc34451598b6a4562922c455098a1a8c9228766a5d3105c22752d584824b52973c4c523f54b9630b81d48ec71c341d68762a5c709041bf52e19e52009a96fc61b03a54b761d683a118bd2eee1a9835917754b6e30986fca5b3106c25f4ba18e1a)) (q (ReplayFast.packedGroup 6 0x427c5f990a90e9a1b8407b83190cd602cc53082d11f72223c1b450e19da647ea56bcad7152a298484190e111324cc44e74ad794c215243868ad690031cb40b083a510014cc64288fc713d52b4ea668a03271228fc5308ad3298a273ca678a9725a2224c442943d2661533e66c8a6f147e2b4ca6289cf02c21dfc1db8f99152a0b442c886e70742200aa62ccd914de048c85e94c5152d2b4e5698a3ea63b33643c08a6e95a72a4c66c8a6f263a2a4c66c8a6f0f062a54373870d15a627aaa66d4cd1526064c51f8353139d53365308a3f13d6057c2c994cd139e03ec7cf8fc6a99b4cc45308a3f299a2a5c3969038a99b336453794c58efe46b454a5389947e0d0c5285331a1c22a5298ec781152d43868708cd9032229ba821c15f2085438666c8a6f0f062a4c5308a0313d6336453790810efe2a5a7f9c72b1d6d3fbe66c8a6f0efe4cc454b4fbba63a212266cd4cb19b221247e68fbb152e1c342b34fbb99b221544078357069e273c51f901d2986298266cccd9001248045494cd980122a4c2c989ea91b3152487048d5872a5332447c25d1455002644794c51406235454b8e65100e0e2c1e782b30e5a058440082d1178a29440048a9506ba0f2c46d88d71f8a0d5c1a783551126273c51f8a150ffe33641b3823911b24fdc51548d9837e4c9c13e48d580121df454a4009911e531450188d511b200244f5482b9fea03dc16886e10635195678587fd271220aa004c59f0e560e2c0b082bd29864e5ca66928b20fa201c4048129025602543fe8fbb0f7622141b386552152468c0198008911f29847f98a95299e2a5ca628a0313d605747f78a511f4e1b84447834f147e0d5416d8a150e9e0ad451554cf94c253141e58199068e294480e834f147d53360ae87ca9fe73fcc3be8a969fe7531450189eb02ba3fcaa65c34714a1532626c9428a98b064ca6254c7857a45caa62c357139d4f0603581ea901b4f0440654c3857a4242401c72b10061d2a869c54921a64a32a60c69f1be5462e8c5877aa11b0e646f9908ca97f14bc2908158a97b3b5c86054bb8b423b5c99054b9817a02fc01354b7a7ae1cf438d837f1e523d1a976d2ed0a163f9c2458555223d52d63ba86aea96718a4788526389de13c42be857f24c511b6236842707d952c6128868c858f09441634e67826a157420a46d38c223c7a181c26f19590c061808dbf1bea0c0c6f243018da637341808dd48da70c2c17f8e6683531b4c0d4549b8062526c03a41bb8bfe06eaa57c325292952b609e84a72957161c0c754a98aba3d54013807f0891529e02d91cc8c630b6c79083370c623c42329c25b0ca5040e0738102a94b0c4475254a38c1a1bfaa50c017003a0372a4fc73d0f093c9e2638f26a93b03b40b64b5d8b1a163c2c98b5c927f24fc1a18940a93731f40dc54998f76212c2e350cd8a92164c86684eaa92f152486a4b7582ba2dd2a4ac7d90fd632242ec81a8a4a717f4214800124a60fb260ac70d0e22305276aced521513e762a486390b823e74392549389e613b408d54918db20bba999c3132665523e02a802b00e95236054824ea91740f47b3515f80b6023400680dca27b457c89e54898a26146c217548782ce1cf47f590f106fd153e8f492490276063a0a3c54f0a36051c21750478aae411a028c55500a152160cb8058a9070ebca4082db06f20ccc18a831703c2077c81e86fb0de609142fc5481875e1f3aa3fc665049951f673382f91be951ee9348fcf251951e61688336911f1ca41cc815d0f960f3c28e888ea8ef40740cc44a5904e3f3425254758b3e1eec44290a927c23f62a39c7b9110642a47fa93e181ee4f82a38c65d0cb20dfaa2cc4b70976106c06c52b79e1a490e00a81eaa2bf457c921825f1b31457e13282611b0944f66f89459248521be7c4915e8abf199412444a190d221bc41388510b8e0b5c2af850f094143fe2d8858f2279404680f928c8ed303b408a4567872e4022254c089256d129e38d877a894b129c252851921fd060e0c181810a3614742b38569095240443b445fb805617ec238946f88520fb20bcc32d02f151b613792e49103057c4404f658cba3d927ead0bb1faa4e7aa35c6e5213d46468c88318a8d3164c2e24431829210c298fc3330bd21c5c98f51ff827e0cda415c161071606023e4c7c923fe20ac28784a6a8cf16442e354239096221495d531b8032007c06c52bb8b22507a1c8c4c725750e1e1c8838681eb05a407a4f518a7e508a333c66726353d3e196836d1e9e3d4412751438a9a450a3e7c1ab0f9d482e276920a9fef15047fb47b58a8a1ed2334c45b0cd1519618786d90e0939960b08fcd1e161cb4732545d875a1a7ca2e54638c5e3e1aa30c0a92741517e11182cc911f223c403545d909237ce7858fcd0eca1d9c2b48df2a8b7186c382545984c635ea376c6ed2745515e02581d4a8ab19743455453a33a4cbc3ae43fba3320fec0ea545187ca0f8424b544f8e521d32a26c7270e95512e27984f105e151264289394a88f106425c52d988b24b62a22c4cd01a61a848ff81828a670eb42995443803600841f180d909714d7607b9372a57b075c19d50978a924af275dc089238d2bb69ae8adf06862bb2299c5330246152438690971d75471e2ae91c702b151060df8314a87f3bdc11b543d8b2240a2a1dd3eb0de217e437b93eaa327) (q (ReplayFast.packedGroup 6 0x2944a3e50e1a2624582286c4cd135626e4a83893d02be43fc8d1850d21c1541e396872b1371541639b9192aa07008400d950181ba40eaa7fc5570a09464e2de8167232553f68f59376a8931524a2454fb8b42479a960c70d258146ae2ab91aa8a230eb42884c658d423192a7cc5a91fc153de30985f8a9eb1c6c3c54607860e181aa32c61b28c950460c59338a763150431c94109f9f1cb47e28fcf240135e66be81f51af1418683d9060a6bb3bac12585ef05e120be117882f046d49160f78efca20316ac8174f5587524912512ca2f0f06289450f8347144528965178a250efa28c21fac44f08960fd47aa4565881e132c34e856521f537ce3789100952f1cb49d84a25945e53d44e089db03261e0c8268a23072e1c342d289f50d3e0af42b38df3071a22641a78873105a21a45108fa1143a4584801851300122a5c2cc87230c7213f49ae8a24a9eb0d5c51787831445531e1cb94c6a9e7161424754f18e2e0b9c19b51158cd644528d5c1110a11419e1d99066a2331e04511501f8796066228ac7290e1a131c22a910f0d3a145488c5011a356468a5cccb990a2b1454449438d871a40423b2d01f0ec953be34f90fca9db03f4816469782ba1a5a79bd1ed233121be79b886e944f289c2678a249f2305742758f9102fd0dee1bd8382a94b1b64a524be397c60c5a94fc09f1d41466e2c9815d233517f601885fca10b006c0128141253d2fe61db833a899348748f781cc898b13142649084898b2ff42628bf8831b063405394eba8b2037a7b0c481018d11b60248f6080e701540188603084e01cc23654e98aae3f82a57c0e7295d539e2d391ee9037005406047a790361e9c03b41f9808207e2a72c46f14ed538e2f787049397272c05a89baa9c3277437389eea9bf094434754dd8bde1a42a6dc251018d536678b8508a9af40a4815d02b215153560888f66a2d351d440441b9a2d206e28f7c04f23dd534e0d0819f026243e2049c59901fa0e2c04954d1826e14f2a67c71b0675533675d8a38a98b1ae43618d3ea2031ccc88051a98b3e46a2a37c0fd09f54b0690092c11091049602a81250295512637290d0a87f059c2c454078b32501aa0ec5a309b21242a04c59901fa05c29ecc5a90b114e762d5939ca7970f2c3c553c9810605629e3c37906fe05a492753b78cd64f2a9c4c72d206e410e1d188930ffe410a9b5c7450f1928ae0df8a2aa6a30e5c9225333a2ce475a8dfc5ab237d3c8e30d8379061e3c8a998c61b26653f7e1868fdea63b06c40d683328bfb17f4a3752e382ce1cf41df837e9c1b38b414d8e0ca4471c343b351fb83d231d49a851a58c161a228bbc5a707e2123a8aec38927ed4296789865d01960932839c4e11fca138a838c0a101852e1e7228b869fdf06c40d783829f4b13c41794f9fa446288c15f8a12971725941a18970970f2e1c5c54f7d81560372722c6e70dd62ec2721c5ef05e939067208e450d6a390a77dcfd127b101ce40d87a700e502e63d580b8970f1b945c34b2f8b762cba75ec1331d7938061018e009d5b1dcc29e4e918bba4f2273fd2f921b5336666c82b08c0f181c9db4df9826a04c41e14df7825e502266cc6e520e532ce0c6915c952f4dac3924a9395262a567568e770d6a39e2549ce7b1cfe1b047414a8b951646948bb8e0e951737846f882571bb929ee3728ff5214a4092537c70d278e4b42528c2fd060e379251fc2291f4928ae1628a290462285602f91e89407009c7a392e28c7f18fc0e3823293d7166483849cf896a037a46dc18b01bd06f646d87df034e000c00381bc91b71f4c3f78f7c90eb21d46fc86031bed21d630486051d2114ce3868f9c8563336453782b114a214cc0c88a03032e21d454948d9810604340e2943e91af167ca0e48758a9240344f54533939e0ac41a68a50856314cc4e782b106a628fa299c2b1147e14cc54a89eb0dce336453781911406167c43a8a930f022a5c92e8efa90eb167c66c8a6f10ea0644501815d0dce0ebc46d88d70a9240e42e2872910962a5c3dd88850e363e640ba840b05ca02cc335867306a228ac50a82c50506070413f8f290482009a299ccd914de064450187830efe2a4c54b854911b22264428946913d50ac666c8a6f10ea0ac40c8901d14062a5c0cb8a9313d6152429985930b8a21247e688d9875a3fba299ca9510ea407454b8cd914de0644501819715260eb446c42b190ea336453783af05b6236c4e782b1062e1f3c1ac8a148563273c43a8cd914de0ebc79082db056217742f4871d0c5e1bf485693770f06280c54b853315250ac64e7887519b229bc1d78a7b0e121c6c54b82b123064174501815b02410ac63708cd914de2a541588a03032a1e12158ca970aa221d466c8a6f075e3c840eb82db06f23bec44c933105622a4a53dc6e1139e154443a8cd914de0ebc79081d705b60de48568a0319661e043c18a9505632a5c38682391f0e0eb477d869f112a225c41287e90e4a0ac431c80cd01a629ec7648a8a996721d416d90ad03352b4e7dd85c494c303dc7cf488fa892222a43aca6115a62a5c3968cd914de223c5498195032e280c4e783a510ea32ca56bc0270c6e4c920ecc1d91c092b4e447931d1525223e56b8a9719b229bc3bf8a95273e336453783d7109622143dd88490ffa2b5c54b8cd914de1dfc54a859114c21cac56989eb02be) (ReplayFast.packedGroup 6 0x1ab48c548f5869a0d5c4b848d191a615249738849104e0f9427792870b7e033494288cf09c225340d047c985b646420c0c15d030114563c0898c87270e4c3b3450d81a61a8c1d687c90305103e06993d283df13dc6e9414583de0d7446980130bea009401085e3003605142df8549081e133428689390b22170c424884b1f9a2214a83941f287a24f448e89210b76145438d88d12a1a32e403d86fd0aba1b949a291e509c63a62468c9390a9216442e1884b110a50f4490941f123a004c2fa80250bc623d446886fd022e0c7c1ac81bf1235234647a835d0a9224e42c885c310962214a0f891d287a248428a88d106b2246a468c5bf037e0b1400983e3033604f47a693452249145600985f5004a00842f1801b00f20d2c48d81bf246a4a4437e8111069a23d2286c4cd0a1a2124934450d9f9a541c3bf893c881f234c0f781450a92057c2c984cd0b8621244258fcd0f76541c286840f11a240d4468859307c215ac0b9851501ee16a43bf850b0df225b2468c77f122515ae2c990488a2b1dfc4d9440f8a1a05142c988d303de152426685c3109622143dd840f0ad61caca0f943d1fea1b943a6895d12d2242c3358bf301664c3428a456b8b26057c4889049136114561ac8954881f234c0a281ef0a1a164c2a484cd0b86212c44285bf0be217ac2f185150d1223aca0f91a312b6242420782c50d5a13843218a928a2b23ac2d3815f0e561454451450d91a605142c98549099a170c4248fcd2a0e212c442897311a226e42868ff52a1e15aa468c973028a164c46981ef0a9213342e188491e1613bc1f188d108ce543c4ba855d165e251c85d81911285251e4a3897a92ab2564a35895492eb234c0a284cd12e62344a8785bf268a138c73b8639134251ac4ce48d192e605142c988d30a9213342e1884b110a23ac8d188d092e707bc3bf88d3028a164c2a484cd0b8621247e6950711e525362ae83e107c6111c224808924f114567e3894d1095051647181ef06ba004c0128021003605140cb851500f654743c085a10b6e13bc012802112e914560f781450a2a25cc3c189b092e725cc0f781970b6e0d74277802500421684a8e8975a23606540b6451591a6051428a89738f0207ba28ac72b02be0f8428a85772452245e07b86e111f514562cf85b11366443c28a8893134a168c4a6414583de234c4b989750e561b940a288f51fea220c7e6910b0f02244a0a2c97503de54244bb8781127a051485e8195122d25de8168781127925d6475878303dd25ce0cb81ee92c31b944d74953816650224a6c59f07c20f943dd888502ea44543a6440f8b26212c3dd9035110a21242a4835d0b620f842f880211352259c395909f28d62fcc85486e10e9a269405980f70a1219ac2aa899b081e0d644a9937b049a256c131825d19d61c840a2883883ef16a41f08013004a07dc2824947a8d625da4a1c945129a543ca3589468ad726cc37289b889bf215419fc80f298507be0f788cd11a60cfc26f88a902be238c2ac856b12860d5c451456b8b6223cc714872d251a15ac468494399720d1c4614933868e25d2481c6371fe1137e19f88cd09be24cc49b890329f65452481c3e124521be41a7892089bf0ac446684df0f1a0f842bb922929f603dc37088fb06ae244247dd02b1fe9137e0f788cd0aaa0f842d48fe10df2137a43dc34712f1137e1a788ba867f07bc1f0833f1152214c2c9884b0f763e4c07b84df05621554a8544df8b26214c42587bb1f2603dc44282b107c2155428486e11fea23aa19fc8cd03de22a42c684ef07c6214c869884b0f7642541a388a311e6230c2ae8b2e83ef546c7f041ef91a6233448181ef0b520f8426f855720063f8437081f70a92133419f834710f618e44b9950d28f6268a43dc3470e4a0d3c386896d2a1a258219fc013004a008400d887310f63f34428928d10a624f4490950d067e01e20fbc90303de137c80188cd03ee0d3c4b544df919a07dc48181ef09be0d5c48644df91a6152426682d710961eec26f80f706ae23d42c98f9289bf0d5c2d483e10a161be41a788fa83df07dc68f88cd11a61e2c35089ad09be4d140f7863923d63a5a0f7c9ad09be267c4ce899b231e212441388d323720d742f880210bd6006c12786ad07124d2c7068e8712860f040f74d1f83ee240c2d583e100260f9401084e31c15240e3c681f7a68a233446983e100260094a8895190efa240c27a85772452045418982f72a2a0d5c0af83e103ee24446f78e731a3e167c01d860906aa40448ea83ee92071df49a285f50bc61bf41ab890303ee242c48884cb2a2d54761f08013004a15dc914951b8df20452a8cc5f50bc61df4a7d86fd2a31404639585b108aa4042a8cc3e309de156c5979519068e25caa8cc3e309de156c59784cb0c725464a8b834712ed54661f184ef0ab62cbc3be834712f5545e37285d31d3154561ab88f4aa2317c42f586a9268a234ca8889a30c72234c26593452a27174c73b55118d3a233c26586390ba63a5aa87c5a723cd543627783e30aae2cbaa85c5a90a092b2e386872d0a922b2aa84c0fd14f5541e396910aa95b15dc8ce9228a8fb16fc0ce5131878252b287fc6370c723fc44c54e2987c2004c1f280210b4613743c38e0b8922123c34380c09b7b16fc0d04da79b5a369c14e8dbc9b730f5c7dc429b9b72382c14d8e2894a3))))) (q (q (q (ReplayFast.packedGroup 6 0x189c00185710b9a168c77684b712621de47c3888680071c2417b80d900ce014c00d801906ba0b34114822d03e20b2c1288f710c6e4ae41598385019a0dcc3b987871eea0f243a2932724563b0c6f98321133619042fc86e10eee12dc21089310c96056c34a84670a1e000c1564005805e06d463e8076800706f40ee8005047e001c3ef81a7000601dc3cf87a10fb21f4464481b51bb1001e3c887a3191201dc0178dd8800b00140038077198e069a0eec7f30f2a1e943f0922100ed06f62ea85d91aaa35740de81dd0bae1f6c3f682d48bb325e43ed81dd1a9618140de45d59aca35646a786050cf207743c888628a1f17542ec850f055a18846b28d4f0cf23c540db4621837a0b546aa87f50f3a19e2287c2ad0fa617540d3883f055e1f9c41286210a1e1c923e9c5d90baa1f7c3f187d30fde1e7492a82d50fd120fe001800700ee1e7c3d094950fa220fc92a87e98cf2379a156d40d055a1f9c3f48825112e1d9c5d985430e49267606c80670036006400b82cd045a0b2c95c85b90236524c77885a10c4e26743b987871d864c9c1e4499d9d663d2c9b0499b803600642c1845f0bf218343ae43738b7212ac26c84db06e6030c44349998afa14ac1e8818b033e266446d499587a2062c0cc819f0ab60b3411482cb11b60f0c1e38df9132a14ac2be89998eea174c25b49958e3616e459790b10c4e019c9aa80d9013e02a414048af833e16e44ca867f09b2168c45784b728b216243b78419003e3fec1e34995833e16e42e785891e5e1cdc39883c69303195c79849798fda20fc16a85d70cf11dde2dc94590c461624330877686e70dcc679497781de045a4bac16722e9110e2c88549088643f24b9c2bd119925c61df948692d700c4929402b80562d9a484c53f121125a6054941092cf04d4a6749618a8a51ba329c5532975182630286528077182401d495d84de3cf2303c20d0c0d256e2a2940692b31b54a5148af87ca22ba44ec73f113921ee09f887a92ab417c004494784e62da24a1c2791fad02be0579364927b426400449338b5650ea494c5ab27d5248616292d292274c74795490b8b52448a481c4ef286923fe2a19016900b0ef49c945b18b622012469c00b26491026027840887f7169c1fd4405a66e1012468c1111d1d233e0b58ef8915f510c00448ad8a8e4fca44ec717225d21ee04093da87df0e645b7403b80760fba42cc6cf1aae463a3d4c59321c11e2607b942e87fb169c1fe472f8e5e3afc10a82131ab51cbe0fd8203040235820fac72f03ea07ec1018de28e5f1cbc103820f1bfd1cbe6eb82151bb510462ef94e287b3073c0e685df001a093203ccd7705fa35ca004c07907b24e0c3c483d90012060e0bd819880131e2403c88a907b223441f08009132a26d41a38979030626dc7d3834f0dc2127c8d5896a80131e2403c88a907b2234446694fb001223ac9c286e5068e22ec7d388c3203a23ca1ecc07908220f643c2450d8be217d401085eb0bc60ebc7908ad105b6479c1bc86fd19ea0b6c3a7824a882322a428688d1082201e439788bb11620ac41a1950d11851cbe429884d104a164c80e854907c223ac461834b0e2222bc3278f9d0e4a240c467464f8dc21b948d582b08a1b0f64471449f92c226d224ec1bf1ded10461ec91710f110f662fa80790bc60f6437e94fb0f1222a43c088eb11461ea447943d980f223ac45483d90f02065c47994ed11450f661f0922905610516386840f1d72242a03cc8d10f1223fc03c8411028a05ec3be8937033a21ec0c1d01d2a1a25ac9c289ae828b234c3c488ff00f210442f885eb0d52051434e88f2828b05ec0c189b70ba605141ec89a283071c341cc90eb11323e840698182882301e447f878902f6234c2f885eb132a1df44cc86a90d3a174c0a2898b07b325340cc41458842132c31c93451d2d01e647f874511a21e240bd814511a616c41ec85bf0a9251f4286878b099a0b5c424884b109a213c770882510d601e444e892902ba164c45689710e2204b41a5949712a243fc3928b8b2006264427386e90dc620e4208849f093a1b243d7864f10b21cba456d01d2a1a259482a899080f3234447f85bf0f16004c012802100360d1c45694fd00f122b63c488ad11a514363c4850d11a523fe3c188e30efe1e24469850d11e523d631d82bf0d9d1436266850c915b13342c980d3072a2dd23c4c1450f1223d44c1891311fe22b41ab8195130123f61a6897891eb1e2448988f511fa25e41a6890c91fb540c45648f5915a008400d9501115a244c47e819511e923f61ab834711f9244e45681930f1222b44898191132a008400d83472a0225e2489c8ad0f1205140c98982905320a444a85648f1322b43c48191122524767f083130a09246e186830f0a15244e46888a32a060d34461490981fa43423c4c8ad0f1223460a288c48f1316fc46889090f1216a4a82490991a216fc484878892171a8c1cb8766921323442a488d307ca13bc9438909131a24a44c8899925ce1c344258ee120aa25948c18f5512e124261f284ef250e2344469890b12121c349a888d292170f9427792870a9226cc4d5893d25ce212c770905512da460c1a3897c92030d3448948f591ea2402468d3830e7a464c1f284ef250e16a4468898d121324b44d2885310963b8482a8967230624ca468c73d077e059c2f885eb11a2) (ReplayFast.packedGroup 6 0x13c42768863110f1d5c37e4863851a1fca42bc8571a79204630b87df03a2204431a48578e46351241fc28d03665312146c28d106f06cc69288318d7234a2146c17919de1f7c31481b319be0a44694420783f6337c0d9828d1062081c0f894b319ae0a5c6544831851a081c10a8cd0851b05e4677828d03e206cc10981af248620c46428f11052e31ca418c4ef09e6010462147e98afa13b42b7912d0f3210ec24a47df835e13c4277865d0c2e17e2146c2130c520a3410a8c82851b05e4677804109de13cc0d7805f004e02a4314828d042a32d2146c6290366085414b8d3e836705e467786630fd206cc41b825104c643c4146921104960db400a8d25195e1f7c418428d82f233bc3f4883704a216042bf828d061e0df4908428d82f233bc41b825121e20a3418c8cdf24220b6c40a48378fd205e46778663035e13c427788370c5e17e40e381cb0c3631d47ff9210906f1fa40bc8cef0cc606bc27884ef106e17e40e381cb0c221fd4505483799be20dc31187e902f233bc42b90f1107d215e3fa817919de06bc27784f3037e07241208027107e016c290852f02b2143c4df48378c461fa40bc8cef24e648441378837107f0a3c657483799ce1b0c674428d851a0a3c65847f583f6085467347e982f233bc0d782b301661fd418f82830fd218bc41b831502f233bc1b68cdf051a345241bc2b302f233bc0d7831f0fea02cc14187e90c5e49cc6578831851e337a3fac17919de198c0d782b3062a0c7c90882db102a1fd43f0825f19951fd627884ef23111f8611881f5141505e63f081790fa50a1632b86130eae1a2a0bcc28505120a1c0bc47f39a5a1fbe3918d2082f3345466f8179195d1f863f08d128fdb337c14e8d288fc31f840d982d106291fa627884ef22f51f863f08cca8fbf19ac32b87de8fc30a2c3f087da8fcf08745e047e185a20a243f047e3998a1c8c66147e1835613c427783191a5232bc30d862f24b617e410f86571a421b0c69247df89e213bc0d6862f03d617e40e3831b0c2633523edc28519bd1f6667d87d3851634a23e6c4210c8d1e8e238896a8f2b13b42958521089a113c240912c8f2313b427993fa8ef3188c27884ef0c1645e23bbc3d705991dce2e9878c8ecb13b4158426b844209aa3a3c03f12ed18863ab92da8c0b00f427784f3013e4ef22e6c4ed09e6054c08b450f997a052463d44b19976052463b43738a424bc2003ce3b1b0a0974707400383160f4400383c90642000c0c6c2510595000e0c583d1000e0f1c1ae837309da062c1e8800707920f1c46d80030332067c2e9850f0b9e156c16582cd031a11643c387370d0e40bc761848f245e0d8ca17418d83160f4400383c903320b3400188db033e174c28792b92642054c7678111059604d495784ed078e173c2ad85d50b720acc1c280cd0f0e1cdc44e8eaf1d861bd42fc845f031a188434a870909620d3c2e68b3f16722cdc0dec1bd298d1736522876711323e840c089f689630e1453484b116ae2d6c268917289630e1453a8767112e22644358fa103024d345d1437383160f4400388db000606640cf85d30b9e0dcc25887868b2b072c18b44b1878e0f242ad81b525720e1406687450e6e289416687771d8602a405380ab04ea32440c6811b0d2a07744fb89dd03021f3444d922314890dce0c583d1000e0f241e3819f0332156c00183730e8a1cdc3ab8a25059a1ddc04f80a9014e12c477f838086e7062c46d800307a206640cf85d30a1e001c1c286050dc20acc066837313e20ac44f785950e8e17344f247478e5220c444486710e8d0dce2ce876514ea0dcc5d58bb3079e20dc2e647658b3a1d9453487730b9a0ac23b9c82d1e1606044fe476585621d9482288568ecb1d940c08a068ecb167423387c51dc229fc9da854109f118160c592b911b6000c1e88199033e174c28780070792173c2ad82b3019a1de416582cd0eee027c0559137070a1d941c2879106e62eb2003c3d10316067c2e985cf0332156c46d87730c0a001a3c8cc37189a0ef4631476594d62a1c394869f0ec91de646d818b25720f440cf85cf0ba6000c0cc850f0f220f443bc82cc8f23452c5968459226d1de61e8818b033e174c0cc855b0006236c3bc80d90eee019c1e48b450eea42fa3bcc18b11b6000c1e88199033e174c28785cf2572027c055913713cd1dde0da92b926724e849ba8233037e046a287c50f1ed1188629e858900ce48ba302c5b90afa3dba0c6c4b7031a08fa003c775031a236c3b7823f0eea062c2e984b70afa001a2ecc5dd0bbe1aaa2ebc09f2741175600d802101b117362a0901489630f44165818b05025184258450f8aba02247de44b187a20b341658003050225a4119442794ee134c53e437382ba4a2a156c42729c908fe2dc852b096216220eecd091b7e0c1c6ea41bd89a228e20dac017003a0362003c00708c20362003c06300ce174400341a78ba61392003c5b91d59000e1e882cd045208b416588db031606640cf855b000605642978063245e036404f80a901560a043058981115d000e4ca83d103160b3411482cb2572236c001809f0152029c05582810c162604457857f13323244a49400387a2062c0cc814d132a067c2ad8f7111b6267408880030a5a26647fe83c88007062c06c8067132a0f440cc819f0ab6050c166822d05964ae446d85b90a7a)) (q (ReplayFast.packedGroup 6 0x31e2440c5ab09291ce62d3902e8b8318441148642878716ac24842d98b2652640b7419d8df63f9a073c5830ae6493204cc0e701321ce44bc89d081cf0b640734099833a02641e180e70b3e170481a40e781ce1e0439c83c3033a026444089991386057c4d0cfc710961eec2b582b093332b94a848c289103039c3c08a410ae602640ce83c302be167c4cc8fc71102212c42685550f76221440f81731fb210c607b8a3909aa10c24ccc739138525e63c080e68edf0e6c1d08b7e8ed7057c2cf93911fe90b6616c819c8e73039c0ce809907861dbc3b585730e721cc44cc89810e024554158476b8ed61e040c88a410afe135426689f7147228f47ea855d08262cbc519476b8ae61e043988739032225e43b5872713423e8c86680f7130233624d0c78114811dae39c87310ae626644c087010dce1daa4ccc59f01ee535a4bcc15f0b3e15cc4cc80f702aa42a42e0897893332604380899917122e1c84f49999c8a375408091ad175d25e63938b8924d23e8c4258979170d265629f90a292cb078419d488192f246f23a5c11d0ad504e600690f481cf02640ce83c301ce04e451b876f0b3e1ce439885730e96064c37390291d52222c3df90a901ee26043808ba50ed70e84738474b82be167c39385730e96260407b8964827302640ce83c302be167c073872702721dac44089658b8205ca3b5c139013206741e180e70e721cc42b9859f20523aa444587bf206a42a458080f7133104e63b7876b013206741e1815f0b3e039c39c873b0e621cf42bf85730b762b7c4b289631fba30844cd8553133203dc9948173069a1f04607888d1fea468c3708c1f23b64e6409c85f911b73e2419e488181f640e4581474b984a1d2c84f8c228e971d2c2a188808e9740e463345c18f82223481443c3833a02642cf80e70e721cc439e87270ae60f0c60b86e70e96222c3df883520aa313c2e08b9b11b640e462848db8e7a305c0c9835315ed170660b859f06a605742e08af687871cf451a819d0132167c39c87310e7a1c9c2b982d9078606443c08b9d0dce05743a5888b0f7e20d482a8c590b8341944c043c385b21cf41a9878115f10b66393903881331cf446d8b3301320d0c5a040998e7a236c599819d05b2221c55483c316a61ce439383b71f324ca404c8b5126e60d4459040998dce16442e080991095236e4ee819d078646b44f643c38f020b66443819d01ce1cf45a78b351556236c1e18b431f860b621e1c0e707861dbc4438f9915550f0e3b7876b01ce2cd40ce873d169e221c55587310e7215cc177932913020f0c38088db026a156c1a88b2326ea342410e833a91b746b45ac488786a62772406c13d076e3e5a3b6c35315610cd61a18b4a833b1cc44f78995066a06444ca8335033a039c39c87310e7a15cc0c98c6b0b26314c0af880d14c2214a19ac9950e620cd4073819d11b6221c39e87390ae61dbc3b6880d26523e62443c15d0e721cc439e87270ae61dac3b78781110e04d419b93291302482463848db8e622e9c3c08bb4866b1dbc0ce873111b6265419a8343172d2676307860d1fc10cd639885490e7a2e7c0af87390ae61c6c09a83372652260419a8bb091b726540ce87390e621cf42b9876f133a1c6c09a833705a24ca44c0854928d2212c77088db20aa316a46dc54928d221243fe872711b526765ee87390e621cf4393857302ba13ac4f580f71302316c7e08c44932b26541a9819c932b1cc44e948db87423ada443cc5d176a3f04623480d930231a408083c28edb314c1778c3b05a60e7472d43c38e0230946ea40e7869e039c0cec73114850416822874c81cf0d3c1e580e7033a0f0c406819f0b3e1cf4082876d0e76161c39381310ede39bc0c788db1c0a221c7a288091cd62214391874a901b1cf41a780e7020a0f0c59d880d110d0f0e0ce80e7069e27742cf873d020a1db41e58727110e064c40483c3110a39bc3a686b7256906760738ada820b0e241c78c0c81cf039c1e0871b0e7a0d3c39887390e4e15cc0828193132a2604380819d1836469c1c48e70833b33647d141058796068407383c10e7a1cc439c8573020a445c99489990e0233647384105869e1cf41ab838915b9039e1a789dd1342167c4ce8321069e1c9c4d187bb0ffe22147f993ad0e9606740a18f9317e600ce0738033020a06a20cec59f110a4eb41e58357033a51d457149a3933a2024443c887079d268639e899f869e28d24cec73d069e0e541c48b8091f342a447c8ff293371cc43c649998aa63dca4cac13526520cda4c0c5571ee525e62cf87270ae61eec4428173211e1d2a443c73b0e7a0f343b6876f1cde0a2c14b888692d309ec8d08a2e91b70a9c14e88879b62523470d483789e63e92408c38b2735188626c8459220e42ca277d25724fa2fda103c2070d721b1469b42079a861afc69a41b38a5a14bc19b4179840e06cc0bc8cef035e13c4277852b0a5a20dc32e8811110e18847a7863529ee0c7a310c4f109da188418e48879a2a06cc14a8d2890c713c42768886907f0c7c3ab8d32902320dc10388110eae0c7a408c60b063e0a3627884ed0df9081e14681b302f233bc295852d10c6081c1288811115d081e431828d040e06cc0bc8cef0566282c137883f254d218e14681b310c6236c69f86c31a85236e431828d03660acc35c92a6915f098c6924863838e) (ReplayFast.packedGroup 6 0x3d27e1cf0b28e53f0611f841b1e8d041615e859f020a0f3c2b488090f7622140b993e125553efe00a816c9f7b06742fc4fbb8b721c7489044c38b3a02d415a907c88ab11542614fb989da06e40ce93c49bb3404c7f544b589da155c5978cb90e3604d42dd899b078218b49f28dd90f1a16a47d38f550d5a12d420d8eb508a23c640878fe69f4f04d419b4dd98e3604d41e093e509da155c5978cb9022205646ec80891e6633127d2c38b0f953e5e37c932c9f233abc8184ac58b3e2b121bdcee906f617e276ec3971f7d1ea63708edc8987130c86f4547825a151c26a87a89f1f043c1fe4f8586f246d41bf4f7d9e8e198264cc4eb1f221eec2898c989eeb45a4a614f6fa9423ad27b4cd3714993d567c286609e9f019c25a89a49e5f13b49e88f2e9e8b12e40044b199ef22c627a1c3f70a11245e7c689171fc93cfe796868a9e7b04d416d929b037e3a1c0f28c911fb63d1c03e81df045e0ce400185372531372e22c823f0d0e1364440852b017e02f46e584b89d9f3b3c18b4cf585b63f6c19993010366090c7c48cf483cb090c12085f9004e1c740f245958dee1652798c24304f93cae08681c906293c5605a8a849e0b0ad451847138e26458a77cc10d03920c7a776c40d08590fce249849507e6440a310c5a30c413b4e0df874f1d9f418c18a4ebf89b242fa75cd0a713e53ade29e8f8927813ab62d18281092e125426e87989d4706b40d5822e9d1f436427e43ff8b563ac41ff848e86c30a241b0482b8f761ffc4154d878d0a49d26becd871b120a946be4e87821a4f22739c5a31c8b13648594e29827a406a70cc6e1121138461118ad98e360f0456c499b8e360f044cd877a9c1f36bc7f68e0e890b0efc0b3838288eb11d424285889c1709f49a4827e9bff3e2c89e431b8cd60c6a6ecc1310b76376419d4df98712291a6f3d16701bd20ae442882a9bc7347469086c11a490c9e71983271bf9376e78a86089bb3376488991310afe3e247884dd9878204c4317925b03d6063c0358581165d375e08091c0820b0af433881049b97035c013482b9fe620ac8544dc78e1a0e549c54dc5a0ea08da6e0c3bf29a536c639883c1222637cc6d8489b8a3a525c14987a88b6316c48d1433fa51a0cfc44d4b998e5a16cc5cc4db18d4e1a940c78eaf26da41ba6c1c1b90a79235615e88d49aef0cfc44647c9875e0b6c3e48d738e2e0cda6b2c63b20b13586044882e9abb06fc9868d5ba3e209f26acc675145d355626994671da6468a6a7cfcd21f516c644186a10b61350e96384e09a7b160c2c2837c9a6f22143dd93b30ad246a269ac045180d0aa626986710551347e0af93b285530a4c15486cc99fb05740904cf38d7638e20bbc31904fe03dc0bb4cf18b3e507a663c3d5198d33ae3969043210533a61eb8e3899cf19ac9864cd787423fca18dcfb9063533564298cd1874200ce424884b0ffa1eec4428032998f0f5c7194cc587821c6c7948131031e11442c08083021a115c5974cc3810608ba65acfcd29dd32c6032922e99533eec42946a3817e4f72252c6a3099a129264cc84b28d132262df87848cdf16fc0cd45118b261442336c66f0cd93216386941899070eb4a604c798cd636e263ac69f057a4232019c15f1fe6167c7fa90a917e641b40194c73850609ec9e8930698e3348c89e4b99aa0e11545cc423f8b4640ba0dcc0670a56162411f8f7c807706e401d42ed8b7a0bc4176944b0dba50fa180c2f1060131ae8d0827b141531a66fa8e3f04be3672631ce3f04a6389a624cc491bd91b5636a871e98b71494293863498b3389414b8daa98a71cdc1c04c4f8ae215d40584c4d84aa3882624ce1f04a638da601c3e307ca12dc0044bff85c23cfa5dbd313172a2e741cf8bb697f7028c12644cfa0960742262c4c518062ffc2678bfa988b00440118117257d2fde5fb92dd07462eda614ce3f1b3a09547134be19b920bec7174bdf99fa33c412a8c98800f001c5ef8be104aa36625f0ce2317bf098c12b8d828dbf13b49ec42e98bee1c5c01382e90dbd2f6e5ef8be116562f6c8408b7098430e8c60dc39b1891305e00b800b0235303e0808599181b3b6c82a4bf7a5ba2e725eec23b074638425e9c55717652ef6396823b0746500c81b4bb38b523de479b94f8976316a42854baf84aa371c17e8dca975b04d40ac8527066d2eae5d58dc505f638625d5c30905fa37025d2cf371fc12de62c98b7897473e2431381f49737007400780c080a316a40284b7996f205d25c5c00d24192e1e2ef85e1170342e41264b7f8c3646025bac5dd21e52dbe3888f9c96d30ecc32187dd0e3245224b3c6110c851e961db896680571e9401541e99e424ddc16d862f03d12d9e7c48bc096a3059c1bf4b378c722f4a599c5e91e852cb637387290d3e43ec2cf925c96470de48d9837e96431cdc581c5ab284d2c062c281691e96125a0f4c1e903d61c6c8ff4ae38bc2074a56ecde915ba0c1c1828e711ed6373a56ecde905f2396a562c15f10052986099942a841b08341098de293d705749ea49b98d6209f24d9c4d31f1d25de08c8977062d26c61259187049205ac2c449af8b524d3a4d6c59f218d25d61df897493570c3c96f49a98c0600dc1f649a5815203724d1c9a31e0a2b124d1cf051779266630b827503f211fc13a87991e2e08a422745ff8bfe084475149798bba))) (q (q (ReplayFast.packedGroup 6 0x1f060de8167077641743dec34f0126290232ac0930acf0d1c52945659fd21eca261c3891c6512be3af839488bf10dc320442d80ae00121e7c093079606821cac093279506f60499386823f2bbc1f48af08127024c63a81bc815f16641584093823e1df405782b1072a06f4533838b01260d544ea8a1b0ab60af41a38a570b3205741e787cb1012202c28d851d0f76209440f817301ee4dd49b9806f085a2a021cac11f08be0d3c3be8a451be60b6c47988ef0e6e06f40ae817b0e8a0f2c15e839506ae27542ad813506aa286c9158e871e7a289416584c3272e4a2c67d8a89152203347e08eee88bf047c3be8399868e295a0dec1bd0e1a05120f4c4cb0c7215920dec11f0efa06f41ab89d4837b064c504411fa752047a0a2c5671f363b7208fc1e9037a0e641ca815d08be156c0a2859914ca0af41aa94c3068e1f2c50c88091016295408f851b0a3a1eec412881f1f2603dc9ba937100de10b453f43998732117a216c5430c7243bc216445f837a0d5c4e941e9837a07a454e834f148640742574399837a064c50341e988be05740de81450b320d3c1cc865506ae0ef42a1891115ce0b6c1ca901b03d2047c0bf87c51dc21f3c767465586ae2c4222fd38d037a0d3c1cc8a431c52281a1ccc1bd27010e0e22b8448837b05140de8399070605743728599072a117c32a815d0dca0e541aa85430f7a03dc50888d5057a4dcc28e83cf14b6202c41293b0870706f40a283830732156c1e5854302ba1b943de80f702f602bc1ca845f0e3604d4a3b83bd26ee056438082bd0676326c723445f82ba1b941ca83550a861ef407b8347141e0af446a83cf023e14744059371104a4ec4525439988be06f21c1c54302ba1b943de80f70b32117c1c18a67057a20421c1c34714ae156c0ae839506aa286ca17834f148a04d4743937311de23cc05782db01ea3d1ca20802714623c14261928b07062a2406985a3152213641cc46558e564ebc40886551105117e1e58182837b05143e0845f032627ec6bb81bc88bf05149c687c108be1c6c1ab86e5137a271c09e83c1071251e456247c1a71a0d5c1a7845f0f82064c80e89f68f83270c71489bc88bf0d5c81a8193068e27e21ccc45d226d0e0e05980a320fa05d41c287c107062234a26438da2fa13748bf83f4837b27ec9d78a06828b0ac4057c0af071a400c0a2834f208a06f46e38a34837b0e340579003069e064c4fb4145815e0e3480185530b4213b42db8737205640dc44e81351fae4114386814520a210541a788b7117627dc2fc8fdd02ba0d5451d8a0d26e602240de8a3d09b6117c9b091451dce195c76141bd873243ac79388990a363e840bf4145a08a0e3481b80af20060d3c1aa8a39116e22ec5068145147a412c0de8a3aa097154c09a84ed1f76227439b85a10b6e3e3c26c902f08b23ac47a3848f092a50bc1b18b21241505161a780af071a400c815904513ee05740a250498aa60f8449e875729f1159634e86cf10d2209c7e68564a08b02bc3be838d2006410e1a78a44a06f02bc1c6902da0061982815c1930719407e8458f90871b0d5c80f902d057a0e344e3501fa03e02bc8159183206b0d1c4e2502d815e1df44ea502b86ae40aa602cc0506fd40ae1a789c2a02319849bf4ffd9806475a5fcc71b17f1080617d820093530edc7cc44858e7a12122ffc02f0bfd218e23889a88c1b184c431428d8c1a0a327dcc30f25dd25862cc89609f1f155c7c74ea39d464c526fbc3bd296d32ce29a8df68b7316e46594631875e18c2100c201295d3dd62dc939c966f18ec59b499f8b42154c141827d01460fe246dcea707f123460f083328e7f1c7488e410582ce16842a985b709da0b6c09e83bb263a04141bdc73f277d04161bd871d11b502be1e58787020a02bc257c34714a902be08280af0aa613b41e58b2f095e10344cf81110aee115c1f388d100de299453f842d210e530a4cfc105069e290a082cf75020910b631c854d08590416082899f1f4f0d1c523499f815e267c088857707ce04140c9855309da2cbc468840d08ae01bc4fd8a5b0c72153415e8395085a421c1e7499f933e04161e580af095e064c7d38ffd020a0d1c5264fa78aa602bc7c783cb095e064ca7d85a10ba63e9c823929b1ff61bcc1a389f9117e05747dc82bd272e4a2c52780cd26653ff61c78fb9872a27e27d3c3cb015e12bc330c347069e28ca257c73d032653ec2d085530b6e13b4a3b9377077a1c6c59781350c5a4f947d382e71ee6043c19d806b1e8e162433084ae9b0726749a1446181ee3e4a057c0af06ae274c7ba89c6815f0f2c3c383cb0332059c2d085530b6e13b439e83bf0b12464c7f78d830ba602bc22f84611ffa3ee4005811329160674379901322ce3faa7dcc5b70b4213b42c4846108be154c8ec813701ae40f47dc4ffd8b4216dc2769010815f059c39e83bf015d360e0cc8ffd1b05405e7bc94ac9ffb0efc0b3873d0b4213b47fe9015a05e3dba808cadb1fff059c39e903b21d24dda6c1c1991b06477c4ba4d838e7a059c2d085530b6e13b481d871b027a360a057c5a109da16dc2c480af06fd3ff62db85a109da059c39e858908b611741df8fef2326154c1fe8137004e43e40338ef1244e3fee37d93989fe30b8483b4fed933a19021fec11307f93f762d084ed0b6e0fc49f384dd20f23a9ca544fd78212) (ReplayFast.packedGroup 6 0x201c47780af030605fc386889d2712298a44ecf1502ba12d42d5813504a2223444e83af11c6237c0598351142e1f0475883d7227920a60578a41015e20a2477c0af0f0922362ab8f791e6e53a22b6c0af13a1103e1d6856d081d03d63c580af830605fc057878301ea065c4e1888d04a2031c4e5868f03a63662446c15d096a21562a98251202e168c2db83d70ba60b3c407d1dd14a10b3e12892fb229a436c1c8913c81eb1e0c0cb80f483a719cc33a8b0881eb203c0ca8b2d157d02be0bf88550f0e03d40e980af0562024c51b87cf02ba040460641d38f9e094406385530b4a024c2e98d9514d619d426884c71b3229a453693d1224e1a3432d914481eb03d40498c05146d03d60498a370f0e154c12885b703a605ec049819904a2405c80881352092154c27685b70ba641e407a8a690eae1a0431c93431d020c1c6f740f59f1e094412c913d1102242c0d782cf08ba3c4c07a943290ab23bc42a47cf812602d45354365a27a46849e88f1c83a72ecc5cd83910e661cdc3a882f314a1060e54d8b99175105fe488817f0d2e29141a9817f830628b4488818302fe0ac49c28a4082ff074c0c1891102fe29041b28a9b02ba298c39683a525a2399454b88930f72223417d83510ffe16740b78367016608e450b82c504fe1a1c54243659536298c1d287ce82ff074c488818306ca29044b28a4f026a2a6c56083ad075e1f04386889d0b524f5c0ae8cc711c63abc64190091cda3b0c43988990d861b843928fa10a2605fa560c351142d293e54d8a41075a1f3e3e78a9892cb2a6c41480b7182520a61a18a5286cb060c8b8891083a71e2c0c1c91115821e0c3a28a2520222ea4049818303a628dc602882902ba024c52c8a6b25a21cb41d2859d11261ffc1b2888da5a2224c3dd82fb1f2520a627681350ab616dc0ae80930d0e24f44648a590e1a4b4439683a5112622543ff882506ca22345828a6883a7024c51b8745144a057425a8829113a1cdc09a855b0b4a16dc04988c9119a29ac46d8a4f255e3abc3ae86f50bf2090c140827f23da074c2e084a914d213444b24a4f94da131c34e85d3149d259627685b708422592414c89d0e6e04d42d280930d0e24f459088c90dc21bd43868ba714d2153431c8725104a20a463a8a6c91b713b446d4c759c8a4abc82593490bf20b347984c05a70a0ac2582d051160a2e9a5d4c09314e92e9e7ee81091f192b064888787174e065c4e18ac113a52e9e3c38b99832e27525c1c63922852b7e75482b095830eb43e7491192222b7c3c18ac114812c1620a908a95bf2b040498a3695830d4c4034ab9898e2e62527c6af1cf5293622c917693033ba46024911900e1e1c3c2819506a627da46ac71705ce42b2403c80711aa24444c081911409260640388d50f15244640389d111ab244446a49658c72360ca8949118f0623be049819313f923563c18854911b153431c82fd0e49215604989c89023155c09a89811fce1c5c36c8336900f1e140498807032620440cb8b829023065c0c980931752024c0c98b2d174d201e049880715be203e0ca8ab8900f201c0ca8abf165a2b02403c093160e024c5968b048f9f1b9c2cf8fac8f831c744b247bd8092123a049c35701251ac637086e5208e0ac232ac2db1da512be0e18282853f3df435641bda2ae05fa049c1bd01260a7a0dec4af03790f3e08382dd20ed0e663708b02872b496c0428450837b0f3c0de83950732214c42a880f0caa1ac415a835510a6215440787c1069e1ef412880930796266c90886950596213c435915d02620f0438d8337263a0944462909314b615749b88e87198a0c348a591a08f83457450847bda98628d2358d15d14cd19860b2818e8cab0e644298855101e4fdc1c78df88733024c1e5866127da195433083cb04a20b2c0b38853109e21ac42a880f0262024c1cc83bf0e7a3704924834705824fdc3588a4b01123b9493d822e8d63424c1528dfc8cc309440b39043077e1cf47f78f0f0cc119561aa8347069e19543588e29141d1ac61aa8a1a8cab0d5450644b5a4120ac21cac395037a094404983cb056a12d416586550782266c9088a630712473a26fc7231c7112d63de8093072a38a42b34391818e169c90542afa2ca0a0a0dec2af07220e5442983cf09be3e9c38d813107824f94429884f10d6212c7708093079606f439884b513360ac434a9055146a3e646f98a21118a2b6435882bd0c5e3ca40df8eaf0f9e297c85b84cd05021b3c8e68639198a157452d46b18c5e0b34826925b03d6063c00a801b0aea1ac4757875d061e09f21c8c2af07220e549bb86952076033442988490fca4b8c11c8ad903ae0af4155439182ce0abc429884f10d6212441383cf01260f2c1ca83bf0e7a37047f780cd037a198494d92e301520d1c4618a1f057a090c1aa8a0f0f822c8477c8a4d004e0e4406b8a4e8f83230c4ba81670e7a0efc7f781310dee529480993711fd64fbc52544c38b4e411a157c6550f8206f41ca83cf0f7a024c1e584b5056216644088a2d0782130c398911315b20bdc15e8695037e07c40af81d721220e244038e331bd241f43f2822124b20abc6b3802b80561f52261c2bd07960b3426148118126298a3e7c73122262b6431783c11f320b74098871b27ca36c435280d526da3be401347cb933a190a39dc73b0ae654342ab81111f79)) (q (ReplayFast.packedGroup 6 0x4c747cb87c114be231439385691f223abc15889532619297e7e388491f9a1c348048385263a1a7c87d87272106297c15b8a2094bf3f1c427886b212637cc4628a2114b6297c6a6929d0cd629748188e191251297e46284cd09a6297c52e85ab1d623eb27cbcfc710923f341ac908314213e5616281bf0f823abc9868ced0166177ca04901f0561386670c82b0980f301c4ea8ca91389301e3c289d5230641044e34ad7938a0d2c4df43679f7a0df41bf82e104820d9c01f802700b62e621b3c1bf1f2e4cb441f86e1180e1c9401e8ad682ef1ca40af8ff31f2a513c1b382d10dc219ac11c81768c6304f4318903a9f7b0ec40df82c5105e4d0409d90f89f6b135452d4fad88b2135c7659053216502162ae80849f4f10045d8442b8c7214fc2c99161248e147421584f71f39109627380fd12c220e4212814a969330e40498b48813b0e8404e4661a51e19841234c998a7e32627d2d45d10a53b56a2e8eaa993303f40d447af8d3e43ea0d4ced5272902760af872b0b5e3264a3488591092212c0198f0b0ffa1ebc07f80f922c20d9c7f9809d035204ac835497f8ce6102c7da82b0890b06c40d7848512fd3e6e0d7900508a1223e7da92ba90b3164444746a1899a1a8442c456b8562057c2b5488f911e3f6218dc72b02be164c7e3884910961ff43dd888521522fcc7fa874d01ee02cc370831a905720ac42547af89ce165c3d74f7d82223cc2261c6e10dca130a7b6c0f7022229ec15844c389860ac27a2cf9d14b53d0e429884b110a33c2668cfd519a13cf6a12939e9e6f15547a14f318b4e4eaa780c95b0561310ea118fc6880718e426884031e01021609a810d010a05625a7c153297903862da812d0e22038485d43ef8e1a103a1c3c38707dd018694b8c43169d0176046805d00c23bc2793d11117313c7604989ba8b6333ac52c44c7898e167c395815f0b613c161a68a488ca7024c4b2457794920d2c50944358b6e15dc32984351e9924b6049892c9df3296404989e09dcf27f404989d6989729a404989e4983f3b9c4e44341983e0d0461b4b9798662e5c5d08c4a9dcf0d4c51b4335866a2cf2632c5df23a530f634f8c64985b1cb4a0143ef87de30b461e4b8f85621bac51b43ef87de2e3a671c76d16792e3e6718b8e9dbb024c1a389de9da7024c9fa4e8f953e2f1455442b981260ae2740c5e70bd21d0a1cbc093072d399e1a78e5f81262772722c3571561383e9ab9472934703dc9ba48439086268a6fcc59726a5377e1518dde9bdf134c5354ded84de3c5a180c00f008a0c024c9c65d04de185c2674935932624d26eacb9b02d9374670e8dc309ee389a6e6c2551b29264e04989929b8f0f8c1f28f449b6f19746db884484bf332c67d825f192d36de39b89b0818b09e404f80c49b632b0467d4dab9aea364c27b8d9c9b0709546d54d7b9aea0bec6c54d77840a3ac40634d6b843e1b4a145c26d1a45082e1058e0e831701940c5932a84230a2c71c82191abd08261048de11abe084471c4d598c5e4ada6a8c04100be2d6c733808e9037002c40d4cc584a2092a64dcdb504ae36aa63ac3f11e0d31be051826d07b52b961a68ae498db09440604c598aea53ca33bd1870d5e3e1c8788c58830719dc0c14c5f807a4b2a32fc65f0d55316631684b898372e9c7b642efa46a0bba607c065239930366068de505f636fa606c2f9060a3732602c15702a214f215cc2b913b113fe27f85889803169c4ce424984a209225d4ce5f1bda0bfc6e84ba78b7a53425ccc137031d1916311864496c30ddc36e82f481f703ec11b4b5b808249825a7c89106712cb62388afe9613011c0278496960b1b941584ac182f2325a27fc4ff0a7926966968d1909ee32f2145c215042635aa105cc5905160a246db42098412354410b8dee8413082c1048d6a8f5701944d243ed8c2e09d40fc40b9806e02e41f640bb806e098c23888630f5602ea53bc4d309aa29da54bc615223d293e5278b4f07362d0a403c807072f0e241cb8b54949f0e241c78b4092cb0af44f1480f8d3e203a488c4d11509242e34f86a118dd23be60d8c5e913b27f40698a6c90ab034c4f4482982c23e92407c6a116c1199e32e86670196093a403cb4f07462d6a3b4c7691ab231b23b4c6730ce2300236bc0b5150d15b62f085ef0d1512d625a80af1482024c3c18a36859f0944761875d28fe2a2a132c1150ed24c2a0bfc3d7034103ee01e9124815f05fc057878501f6099415885450b3203f42b642658f0e050c12885a10aa6405c1328139220a0b3c1eb8306859f09440a1878704ca04e48828251202e154c2db83d70ba60b3c89e91a127325152132c251202e154c2d084ed0b6e3d9c7b992fb0dae436c90589b104b1060e05a8d9881f7050c07d818302321c0466c8dd48307050c12885a10aa6405c403880f028603ec12890170d1e031c132813903060962403c14310aa1e1a132cdbf1ba609946ba456d99b229147478a42896b0d4c0574365978e3ada183c25106c9060e97d824a81eb1784a6e40af815e290440388ef113a060c15885a901e9060e0ae8c0e81eb05fc2b68251111a15b40bf8183015e03d447788071052227418383d525ba2b72183c3af04a20c1c06383ad1b210c1e0ae84b50b561cdc128888d1f1e0c1c06080a301420dfa183cd7b07ae0c1c89e875718d122762b6882901ea) (q (ReplayFast.packedGroup 6 0x1b241598f9f0cd61d7418789b8872b157409883c10e36266c19d8a6102624dcc1ca8158901b06c483d47619ab60a0a08ec59302e60474158473988624fc238fc43127051b6e35a8e4c8a97129436a871f0db60c5a27fc1b10bca06ac2fb86fd062d12962f48b75246910c60c88064827728d4a358a4280cb36f427f813b00ca3f1c218834d146510c62188167027612943bf809900ca04f49bb871b0d2a2b6497190b7109e21ac4258ee11486408c15884ab25ae28ec51c8639136510c60328353094a04ec032877f0862290a252c06506a601947e388491f9a129409d8a451e0628ca27fc35300c912960328353094912ce75a82f2894b01946448fc710961eec4248fcd027a0ed409d85bd0b2622dc52288bb0e1a0d6450687c10966059c39b903b11aa0df41bf80cd05ca129434f8a3d0ec2035c2b48f9b02e61cdc1bf80f701fa0ac436f8c5f1302461a218cfc7109a207c42588850a9628d40d48ff52346326451d82b1122e169c21844b3946a420c52244ab89da1ce2032c9c515ae059c1d8813b095602647f7877f0b7a04f49bb871b207620341728f0f25c62b641208f4f00ca1eac92d84b313a6270c4518dd7004e4e7c37382b10382212c4d684ed09fe3422255c4ab138b04ec4e289c2895727545258ad715ce059c39b903b10a621244258ee120aa0ac42de86df0b5213b4066869f094a273481784ab0966480c73d4ae793aa274c81f813b15ce2ba44298cb5109127161a189c495af2b5c4e34b2387ce450256bcb2314961dfc56b4b23938e164c96089d495af46b44e94a7f8202164c08e8f92949704ec4e14953a6ba2c8a09dc13b1b7923ce04988cc855f1ecc15748c58abe484488948bf85be35ca44fc1c5063d1d369cf884d104a212c44285490b261b9480c45198dc214620bbc72b1f8a224c3dd87ff110a05da28cc2d1063110be87b882e86cf4b8c121897505c645f40df831f093a1bec7848dd886371bec089831e82df06fc2c9816f01664c34335874d08164acc82b416f8b2605d40b7856901ee4ac47d1428797e61cac3a680b319cd079e6dc83188277079c09d8fc7109a1edc40f882510963b842a5836707720a1c0df831b113e0d3445f88c3148e4b8c39e89751f7a090c51582e300de18dc8be8a4b09aa5224217814b0a3203dc9588724913f0ee40df82c50efe1c6c09e8e29263a0cdc79487c1118a299416e82df204620ac15886fb19ee044c81e8f9b08a2027c13d431b837e0b142a5877f113e0c6c1a68a54913f057c1ae83b9037e0b143bf871b027a4c7419b8f2911e61f0416e82df11d620ac2ef8ced0c16361c3098237150e33dc26980f7007e2fa47cd80b312d120ae2fc856b9fa2129c331865704f90a1e1b3813b050e2b5c714882a850f0d9c09d81e715ae0ee43bf871b027a0cdc143835914310a1e0af8fc71096221442487fd0b26465c39580b318f21d3211dc953148d079e09d8fc710963b841b383b90efe16f40f3823b050e38a40b3873d25c6461c1eb834d143e29542b582b7204633ec9e682b08ad73da450f4327856e0c9a143cfc71096221477087bb0b26288453282b70ce6235c8118d372816415c1588a5d23fa296a11dc23b069a227a11dc15f1f8e213c435884b0f7621243fe85930e3604f456c833705a20a1c517823b056e347c1b481730ad62a1c39380f71f1a129c9f78a7e850f057c7e388490ffa152c39581a911e63fcc1b4821d04360a1c0a48d5e83cf04ec0f38ad786b20d34507489f943e310c52a41e782760d9c3bf906703ce20ae1ac8a1083cf3f1c425888506b228646788a0a83b303dc18f413b86ce3d041dc8ce9027607640df88a3113e271c4e2854910a6059c971873d12ea3ef4388884d0486090451582e3104a45f431b87250dc20c7c01f8f2683b333a456b413b8efe04ec0df89d3138a0e6c415885282770ee40ec81e717ae47ec09d94aa83b30ee44e289bf07360762674c3671e821dfc71489d3138e152467481bf11e533a61b3877f1e82274c71489c70a922b644df82bb0c7623cc0e58f1f19d13d061b383b91e863d044e389c1138a059c39e82b70a9e0f5c1934f4186ce1dfc7a04f438efe419c4e38f4193a63d0c4e043678b7e0d9a79ec5911e792d3e2ab8b4e9bab02846ea45418a823d02798cdc723b12bb656d8aec80db04fc0364e198b7e45c262fc6f51f4d301e1108c5e96b708745ad4bd3a0062f4a54bc48b152d2db65b680e283cb06bc0f243ff8bba0ffa1f9d45107e52c062ba8b0094bf16f47ff4531906e3d52174c5f505d106e629881b893332664896442581264ee20a3cfc7109a1edc40f884b1dc221242a585af09aa18e40a384249343072418f804504f5254e1a58a1092530d2c4e248f383524acc42c43859d5e407c2ef8cec86cf1e146038367070a0d3452b438586ce460c1da813d070a23cc0af8a6691e74c746f98fc710961eec47983591f2a286a1c2d18306ce299c1da931d027a3f1c42587bb070a1f040af859311e628c468f81730ad62a2407b86f91e62422c494438586b2286a1b3cfc7109a20944248fcd0a961a7c8418f030e1a43ec80485690e4e0e144a98a5f13420b144618a47117e059c1b349a18b7a291c0b3837f230e1b7c4d04a5f9f8e21247e683591e06283a4a9cfc710923f343869009070a1a7c87d908310961eec8c18df3027a) (ReplayFast.packedGroup 6 0x33c507849d1455033e31d80cf0e490c9e158803705aa10ac068806514120ecc39e877f1f6e3b84032859313f21c4450386e51f3a27fc8128f5101ee0f9c53091e9069627cc044863f238a3aec67f89f50c7a1704193442b81a214fc2c985bf203a3ebc21542d5806e0ac476a82d488570b6c1d78fcb1e422f545688fdb026a05bc0d98ecf1f121e141f5c9930fce3b0c189937485ab14fc032859301a20b5456989f8873307140418dc502190b56386875f0a7e16fc16d83af1f963c845ea8fdb026a40cc69e81b328c2518c7c484bf0b8a2804424884b109a1a7426684a11f9a3b8441290fb088605bc7678727140e27cc4b3863b11ea3a5c39289f507321382068c0650cdd033e384851d0e1e1c2c8a490d50d2a0aec06880cf0cda1b2a0b7c2db1d9e0ebc7ed86552902008468d414b808200fc18f413b8b7e33e2092d00b14ad03a63868fcd21fa1ca43a640d389a6466a01bc2b1024a00dc069812902ba1dfc0748995146903a64588c1c806f034c3bf82b1024a00dc755884d104a14fc2c98a650dca512486b80f707ce03a411d8a470e223d1439286371d7503a61588125006e034c7558a65289203dc3d283b70e361b9442588850f763e8c4bf872714421dec0b783d70c5e28440a58bc1042100de069877f02760ac40928eab10963b8417b80372046271a01bc985130e2bec0748036828f191c108413b8562049403280d3157603f4a24877f173d0496069877f0562049453f813a824b034c3bf814705623aac4248f0b21760494a358a54824b034c092814705623aac42487fd13520b4466b88e911ca050c251414b92ce3bda0a3c0d30efe0ac4032946b140d049606982b10efe0494a3589d2824b057c3a540d381a60fac53340379d5621343db884b1dc21eec4248f0b02ba14fc07e8909024605f4a048961069a0d6401b40e992121c840a340378dc6052c0928095291e00dc3cf87eb0f1e0b5407443eb85623b54069812980ca27ea069c2b101a604a48408a7f148904a60328a0900ca27dc82a8fa92105034e15884550d423aac84088491e1642ec52b8485085602142bb8eab109e21ac426882510963b844248f0b210214fc2c991850742033c06980d1019a4584548851d02523b2c3928a890dd2134c1f545778c6e18ec50d808914510fae54488f111da1c9437183eb0d9e1b2415d866b14360acc6ae43eb8d361a641f5442ba1022a0426a908128d62a74755884d103e212c77088491e16057c29f8593230a0e84069842b0aee2a448a784fb1512116405983e7237d12163509081090a28c2350c0652082282222ac2b108aa3aac84088491e1645bc4ea43eb823a1e5c1f584fa8aef3aac426881f10923c2c21590ce89473aac42587bb10923c2c04984eb01fe03e485d82f7230a0e8406780d1198e1e4c15d87fb06b512161d082b7198d11560328a09159e0ac21e7c5570b923a1c90740d586222982032c73900ca04c4451873d086216fc6e0816701aa024c24285bd119a214c4248827079e13b42ab84552706414436f84a314da4da485844a38e7a059c2de86df08a60334928445580ca0f3c2ab84ed0e72228c2df84310126214c42588851092209c6e080cd0e7a059c06a84850b7a29a422a8a6d095629ac2518a37255a29cc2d48a5f2021128e4668131253640748fa8e870aed115627684a308aa114c9e68a6a879f1ce40328131114616fc2188093119a1cf46e083bf02ce035424282b1079e4a6c80e85770e0e15749b880891d0e153c93d91f504664d04536863705661a82383c0650e72228c2df8431079e024c429901d0aee4a6c4248827119a370406680d5090a29a4a1b88d50dc21c1c53691f5021b043444f48a381aa10c40498a588e3f0f9c75d43cf8862024c1588a37171e3eca1cac0f72191047607c93de81ab035408e843101264dfa06ac3950a9210c4032859301260f3c15880d50b86212c3dd871f08c24dca38fc71f0862024c1a88a128e3f024c218811d146d03566f78f8d1f1e042406a43cf823a10c40498a7f146d0e562c98549012610c4a1b85c3109a207c412884b110a3b843dd811d00ca04c451b902920aa0ac41e7863908c2024c1ca85a914e50f3e049843114d10e562ab815922862d3a08ec06502be1c7c801839501ee047206ac8c9099a37bc06a8a6d01ae3b2a1cac39500ca04c445d93710862024c2bb439580ca04c445d93710862164c2df8093079e021453092bf01aa228c31d8951072a2b2c5e848a38126019421888bb079e021453092bf01aa214c427886b02624dc438f835d0b7e228c3c540d5898213346f7894d14da009c06a8eca9177019445d811101ee057c08e49ad87821c6c1e792e0917710c44d688bb0dc223562c9809318962dbc52448bb80ca1c7c80182b11176024c218932d063e1e6451182cb11a926b6032871f20061ce445d92bf0b2615240498431286e170c427886b06ba04c42df83c1133637cc88b87c10d2a26b43ab86f7061e26cc8498a6893670f0415989731056288c4628a8a935b0ac4032843101264cb418f8a230596102446ac2b7252922ee2c98549012610c4a1b85c3109e21ac42688250e720d7403285bf0c8e2f243c68731114622ec370935b0e4922ee45d84e51ced22ee2d58b030eba3e7c89948a382620f0438d899b1f320cec92d818f0aea059434a87310d9e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x123a350cc8310e51a6e1a58af28d331cdc58185a929d2141c7618a97055f01341574545815e2aca27ec54509f919b61d6933a8b8b0eb44fc4401804210022b9c5570b8a15ca200c015001a007420540c38476030c2004655899a27a231fc63b0576394a319cde905fe396a1fcc343154d08ee1fc8c728187169c813918d249e090400780c30ec2184c11d45c59e6a4cc496f8505001e493c81344018aae169c81384010a12043c75292eb0ec110062bb8401009208ea2bbc0c30ec2185411d45738aae3cd4a748509204e043c5718ea481a300dc068856b8b7e14422b2c5d512a914462ab84ed0f0a13ae09a85bb0e363adc3d244a3a0e23cba242c2e7263d11867dc86d91d4510ae9eb827f0506090412181c10bf222443e0428782224afc2ab82db15a214349ba8315033a520c65541e7a53604442ab904723560c7c18c857307c207240f38a610815054606880370222155c04e84611912107c21583d7021b107c39e83b30b76044495f855709da043437d8287010601f40a8808923d24d0c1188fb9204e0df48f38f46850f043439e85bb09da172429d8133229220bc7dc8379204e198c4d8410d8e7a04442ab91ab063e3fa408683e10f66298404491e9050e08d2215c03702fa1b844f584850a3a4e7c424884b1e1622148b093a3085512162a4939f109a2094392863b141d05f618f817d063111861eb803701a2322420f809d0e7a0ecc06d81110aae13b42308327265a06fc51593110df605449a14461a73e212478590a1006e04441fb841f141e18ec15d8e3887ef191c5b485dd07ed10ae1d38a1e88174f5c50143f796d23dfc79b437ba30e3c3425f43698c464522143cbff27ae009c7a3837d06fe0b8c122917c847709ec14182430d11079e18685650a1106a6122837e82fb0c34a6c417585b60ccc0ba801b267d05d67ed824304820b6c1bd8175062a0c5c089810b0df6244a0bacfdb04822f549eb81c90396224467a4129891e4994248409d806601945038129013a00cc42988491e1642ec52a412980660194503803709da00cc04e859310e204a42ab8175026a10ac4298849104e2a7438d83b701322cbc253840d0d2a2a1c8958a8f25ae12b41d08a771cd105d6094809d0b2621c40198037083e2a72094c09d0066214c4248f0b22de274a04eca65006704a404e872b006610ac03291ad1e7a19c45c24129813a00cc21581291aaa01943958f3d0ce64e7c42588850f76164c5c88b7706960a1c5b54129813a4e7c42587bb17e602cc42487fd0a9206a407b872b1e7a19ac84f86e102be10ac01b831f0252155c8d593750f660fdc94481e7195504a604e8033085611846aa872b1e7a4e7c42587bb17e6057c42487fd213e1b842a481a901ee0c64168836904ba2214032859316ee0a1c1ac8b6a813b04a4019c17d028605d404e803709ea019411d939f235a3f543b78032847700dc0a184f5064233520bec175013a10ac9cf91ad10923c2c0be916f15c105f66aa8175813a10ac0ba939f1096221411d817c85534e7c4258885255905f660c8343185d05d60be809d08564e7c425888502ea08ee9568a3482eb4e7c42588850f7600dc2ab815d0b263064373903f02ea13ac1a8840b2746315c05980f7178619ac5f887a526ea0b1410e8282813b121404e8143006e13d4668939e813b027424280370222164c154939f109608ec69b8a20847708ec52381bf265a1c4494886e1025e4dc47a242a9813a10ac154409d890a050c17b80370642107c2518cb711e223b404e44a3806e121420f851114cd107e088855726ea04d427685bb2a1a1c6c1db87a51d9a22fc7c481eb0fce4a2418f86fb083d1216215817d090a50146aa8fd515e112160be8d55085605f4a02832105ee241c482809d8a920272154c85310923c2c8508c2e82fb271c429884f10d612144248f0b20d20aa40be44a18bbe179c2b5448588562972230c0651aaa2af220fc5bb257e0edc38d8b2f0f4a4dd476686331df6107a221cafd214e2baa215c42b14ca15242219469109a212c3dd842b01a200dc2d38461146a0d0c81f84eb148e299c07b83b7102111862ab85a7098604447c6850514b63ed4591445589aa2e0a221c129085700dc06885570a92164c221908128d210ac424884b1e161eec85d85a7153a239c52a83b708aa118440844558f4a155c2768b2f0c6604d44d483b70b76543c2d38f7d208e22fc39d8fb907ae20ac1c884a7242225a2221c065140e00dc06885570a9210aa067c0cf15f910ae0d487a910b1108e1318e36864f06fc1628a611ac10b569f185c4824b42bc5be40ff8e224ec207cd2f90dfa3bfc96240cf8b2642047e48aea806f0ac445882b1024a00dc067877f1daa2912074c5ab27d1033e03288b113ed00de09282b119b23ecc158812519b20b54068853f09ce16bc52190d7273e51241f38849109a03dc4128037146604b4388834b10721c9450686370846533201bc2b1006e049466c82d5148603441d788b9273e21244268825116a03a452293770d2a213c435944901f203fc07b853f019e28349b98a392762135444d909285ab01944fb8dd7140d049615883271d562124785815d006e0b54215812521420ecc01b82d5056210ac193815d1d56212478581250efe1cf4427886b109a209429f88bd11822954372944912fe03dc07f80f9143e) (ReplayFast.packedGroup 6 0x28ac7de824305c6153c11884a50b4e12ac8c9836722fa044c8af8b98894b1d1c24e43b3869a2c3a1b4d343259d0c9e3c281c101a202441d9873d033640740f382b1006e28ac31b849d01ee167c37288ff0e22294a0f3d01d0e7a0ecc27685570222079c51583270df60da20e0c1c10f0910ae257842a838307040688511013a12941db819b1f320b4452086e70a33281453183a1158914460e080d1012220442618511094b0644252451189860edc98e871b1e52066c7cc82e5097a0ac47548a40897b13b425e44c3876e4c7438d8f29006e0194276819b1fae12f6a868557004e2cbc041810f08ad07060e08784894b06f44e84231846208bc8d291bb0505070e5728c12838303440618a5306862902061c091058a027401b8065076620440cd855727ae13b404c85bb0186070c0e084a506d212f42ba816923ce102c03e8133046a01ac261853c894b155c2768511094a18f425e4511a7ae16ec2ba816923ce102c20b84c38e2a404c1218f84897b0df425e837f04864f5c2dd90132292130c317862d180a08d2261c37f06fa4f5c4c08c9d05d6102c099932286d316ec9a186410a760da2252c37d094a12f601285f505e112961bf824306fa4f5c2dd85f920260bac20b840a8187155c04c85bb0186169c25284bd0462285411b44bd8aae13b48a9899d268605347f344a581123f9411b882f12b2105a242c9d713be3b8c4f84399812206fc16292351fca4bac6ae42e7863e03bc18b40d181a21e1201fc3b7027a22fc0df87c1263a1c6c79482c5094220ac67686850c26182c18f8237007e11448f98ef281a303441db809105ce04f43e09117263a1c6c79482c511520e644f08485037e22fc16e84a1105633b4309860b063e08dc01f802708a2027c779448593da46b44ee4399832226ec714888685cf275c0cd89ed0b22024406883b7058a04d47cc82d105ce27840b083a10732107c45f82b101f2512407b932c8733538440142e7876e024409a87c11f3222a498e871b1e520b1480d881105ce0b944ee80270106070411b84a1105611843058d3503b90e561ca8539083611421caced1097e16145cc431b869a2a92068c0d113be06441a689ba81a3275c06889f1075a1ca47e2889910a24e7c4f640d181a2275c4f689df1faa27820fac2b10b2e06fc16282b1094a1b9496186370a221272068c19b01220b1439e8811076627b44ef8549273e1c441a1884d13ba209451581bf073218dc39284c30aee193a048c09101a207d43c08195032e26fc50d869713e50346048831b03ea034450b431b81222864048831b032a0e5424288a3141d12163c0831b81220c6c0a1819b072a10c41dcc34d177d0e5618d8091069a2c7a18dc0910636065c0ca8ac315422ad43c090a715910c6e04881f5072a024418d89f2872b06442188ac68637024450b8a0f0686054450641f5812227620dec353148105d62df87810a89055e16d8fdb1e4240cca309463097902460de809102ae05d42df8197032a0d644ea89bd13a6271c43f8e6501ee220c057880103e714647fa41758f0202420abc1bd0122055c1ac8781032a065c2df89bd13a627541d784b505b605d4242919105620eb41ca41c996222bec5e28abe82af02440cb83591251051e4588ad881231e140ab81bd086206440488359161902461eb81bd02ae10c415d863f077206442de81c903e604f438d8ad9222e22fc0fa84ed1d6e1554048814683eb0ac407c86e51c7d07ce1ac869a83930aec1dc81910b7a478497189750c62204439e93d717fe153c12182e312ae226c27681f316d22604809872f03ea3fac04881c90c5a155460d8b9883e7072c37d831b03e607d47f2860b0ec1226e15886e511362da437e8e011ca5226e0e581f51dee182c9e782828c7f10c40c88bba8a2303dc47f41779536281453183a502ed055e1eb815687ef0e845da41578a2206f444d815717ee12d45318a9902ee2a6a0abc89b0a220fdc0cd89a902ae107c16f82b101f20aec54c86e51a2213ac2ae86470c7d055e4d4883709d6055c2ae814691370fdc0cd85110f0a1e9480e93770f2e18bc15d8701191e2f0460b8a61234e191c6b182191ca514460de83f7006e14440cd47978aae13b427543f787ee1e122b9c797173a1e5c1d38c3087ef06f41fb809d11350fde0cd81bd07661cf48fd889b006e0f5c2ab84ed07664f5c39e85bb0ae6079c08886fb07ee1cbc0fa81c91e463ee4121902706fa479c7a390131d7915ce1d988110aae15cc061889f03e922ee4f087938f2627c20dec1bd032e22e20dec7850f0206f445c48b1a6ee496c81d41bd9176064445e89e113ae27bc4f688b102c20e842a4939f0c76107c424884d05623c2c41286e5037922f680e88b091770d2c4ef48b986b226ea45ac9e113ae27bc4f68d2b13e122c61a889dc9147286475c8a1a82ef167c0bb489f98022da244dc34b14a5216639e8f4706fd209e1d585c490230ecc39e84008fd715fc845862d174d1ede2c78fce8f670d0c62340cf95f22aec2a480ce8f5330d4a768c328f2f0e6c1d08b948f2726ec5d089d68edf2d545a98b411dc62c5a3a6c1c9001a154c2d0874c8887110c55d474d87fa08ea3a5c3a5073e2c5239dc70f07462d3239ccb4b069a2ac2390c3a911dd1c3e1cd83a916a91c2e99a8af88e0f31741cd8c468d9316142ba849104f2)) (q (ReplayFast.packedGroup 6 0x275c4fc8ca91411030e01f877f03221e0c061882701f1044e25a89ec81f71e0c01f40db9412034e21889f0810f114c46f88e111ba0eb4386869f0ece225c43588931dc200fc3a28251057618ec6b286cb14de1304234866b0ca21b8430086e3150a19e42d58b03091e217c39a83e70bb613ec30f80f7010d030e06180db01f605ec7718549090a034c54440db81b603ee54d80b713d9036e096817b1dc615242429497038251140668ecb1521030e4ef8a531f4a295a048d31b0baa379a046c4c109a2439c2134087863e0c640e590b480bb282496089fa807f021c0898091007e01740ca80c30f020f542e7808d0aca036a046c3d5007e017404880c3037e0b1407d874d0119036e98e81bf01b60b141734087812200fc02e819501861e041d782db26c63f6c568931d1e42174c2b29441048207840ef8157024d017601f819500ba044c01f8781010e04840e48af482430d345cb405d8226017401f4113832e00fe0438121022602744da813f007e04a2089c113027f021c0908091018604a409f809d153104fe94d83af05b63f6c286931d1e423cac96a4129810e048409f809d188e04a41a68b0c827f044c094c1290322021c090809d188e1c4462e8091018606fc06d82c5176a0e7409690bb0f8a1f1c77087f7027e13b42ab8111265a0c5494886fb05a204bc195937103ae0da209fc711037e0b1415885990a863b3c168832b03ae4b3c9528153093904a606181210122021c3c281e7006e2a6201fc0c301221e1401f819a8243021c4f7405d80ba030a089c0c30226066a061c087148604fc0618129010e065c0ca812106a62afa090c70d02ba04844e9413f8186065c1a981748253021c0618b3d032e1db2061c0c3010e2a6404e89ee8187030c0cd8087025230ac1a98b0c8253019467140c38f0a030c1d78091263a021c38d8f9910223ca417284bd1532021c078c03713dd030e3c28087066a030c3d98c2a81a32cf401b8c2a810f024407881bf058a034404381290e9a03ec1ea808d9ff606fc2d0855309da16dc16281970ba608c411291251fda4d0c0f0813f011a4a92112cfe507e20c441999033089208942234157a63a520c0ab8008846313b418f8f8d26224494046813f268504a6068819501e2034427f8781012206fc09480870b6e0b142b282310b9e0f54173c1f516ea4be497f8ced1a664bcc3068d872466199c45f86a3112107d60df82c5063e0b9c9198977279e2684981930c8253021c06880910f020ebc0ca93d70b9e174c07882db1e424d8c7ed8565288207840ef8241024f049c98692f30c2604a402682ea824f4f5c0228ea105d6186409440f181a203860cb87810b7e12d444389ba810f03440ca80d1010e0c9c07081f50dc202442db8553037e065c162874d01f63fec07880f70f02049c47d8443069a291a093c3f9024d07d604882c50e9a06fc0cb9229246a0e642f48f07124103c627681bf062a4a447c680f126862482093caa71d1e2aca070c0d1032a0ac42cb83270122049c07b80e103ea034404382b10f02065c09380f701c20eac1a687a8875729ec22140e1824e021c0688327032e48cca4e9231233e03dc2e885cf012206fc3c0854b0562165c27385b7058a038437092f925fe0eac8d884fd0f6a20b40378fcd14524c4414690b10b12114c217872b22b22c6c8858b1c87572acc1d590c881c303440438327032e049c918919f01ee174404881bf0f02152c15885b7062e0b9ca1093cf0a7a4c34206866b01c24c24043842e824f03440438327032e16dc04881bf0f02152c2e890850562165c1628315063e34cc37092f908c24c3403780b311761dac22180fd0f6a048c0938b8c885f0d345a040e189ce2a7c5548aa70a8603821fcc34d169a2c5443b8b4087572a7c554839d154d08ee6df8deb09ee37d207dc5a10aa60eac006823a810f0344118832700bb02440df82c5010e03ec2a985a10e9a24847f686250c52017411740fb812206fc16283f91452234c07d90f71a664c321fcc1bf093a48c42174087812206fc1628559010e16843a683ab09ba3f947c683f107aa529409443ab8b4216dc4cf84a318e5021e04881bf058a0eac5148087258617745ba897719fd0eae0df82c50f021274918882f0c7a15642db8439010e25dc08b828d0daa03ac29e432781a208c43c085bf015e0c9a094cd3d02520de218dc31b16610ea659883ab16250d9e04092e885d73ba47a382eb004d0c9e4ee835307f10bae1be82eb130108c60cb80d083eb1cac19393b7215107060328a571412151c54041778752171207cca57074e2822068c0d101220704118809d01f205dc0fa8784864f1cac0af81bf058a4c3413e80b304721dac5f986e10f720c5c3fe930e83eb238c01f417783ea03e40e0809103220344118809d037e05dc1b380f7064d0d9e47c88fb05a21b8418b41f581a208c404e8a53073605de07c819101a208c404e870a81f303441188091038203e404e82c502ed03e61188091038206fc16281f5076e4c740cd87a5083e04d47cc81e1117e03e4996815502a632e4514882b0942182c67641f583ea066a193c315063e0b443708ac50e1507d60688231013a070404883271eda0444618871103e90c9e0df932d062a1b8416885188463070419381138f0a0ec49eb819102ce02440df82c525c6204439e8975227e) (ReplayFast.packedGroup 6 0x155c00a87c10aca01ac0a9807d135e3d1c01381a90bf101ae1d7931d282e08bc7f6917d03be3d1c0d48026802b04d42d48bd30e6e155c2768a0b178e0e445d187cb0fc207ac1b28f1116ce0054035833102b234f41bc837d1b6e3e1c1bd8ec30a022c048948d43098a48dc1068d6e8303155c0c04231806e32241d7813529e2019411883d702ef04d43e0803f17a64c742ab80c702b2043c2b28177027508c601b803f075e04d4a7882c903eb16a401f8bd3263a155c09a84ed018e0564087813b0eae53a41f0817712f21c74245833b19a63ada0bbc5a91aee3ac418340c78b522f4c2ab81531dae141c3ab813a80b307d40638177007e0f2c0c88058844b0ed409e871b27ca00fc78741f5818e00dc158823103ea05de0638037007e276c2df819b02ee031c1588037007e08948338231911e2782112c135018e0ac437280c7056205dc3a280370b7e219c07b87c9116907965898c83167d05de06382b1006e3aac425888502ed06f61d7870126ee026401f81351f321e941728d590c5e0dfc0b581bd240e0f6c00341bd951646847c0913520b648ec0ee8ee503fd05de37689dc828f0dd48c38372827744f47c18a8a818f00fc0de843113b6031c0de813b083e00fc3a0843102ee212c44292bb13c1031e0de8431007e031c595819103c9031e0de83b50e8a00fc0a3822502761c6c04c91171e52129c46283d7007e0ed409e87c10b7a08c4120868f018e001a120c5a7095614c4356423182ca058c1798f190ada0ba40e08047000d08960de81f5876a4c7401f8f0f0275051e0de83b50e8a051c09d8099094e04f41da803f17f20f5c88b925b1d6a0bcc2f0856d039e079a0a3c1bd028e04ea0f3cc71151507961a98aa2839700fc0e041c99ef22e920e0cdff151506f633781bd0aae00fc09d85bb083e02641c889db076e129c3d2871b0aae04d42768745013a070485890b70f2e3f5c3d284ed0aae2cbc03583b7263a12f44e78c4f119d07063a2809d1fae0edc25387a509da155c597806b263a1c6c2dd8135007e21bc799880509d612f40b584ab144e0f5c71b8e69052636ca0dec1bd0aae04d427685910e8a070409d841f0e3642c432a85490b86212c44294e1274507060de85570e8a00fc09d85bb076e107c4d480990722129c0e0921107ae4684003886516324b920e0c7a509da155c597806b0b7604d438d886f076e107c04c84a7191e07c4256803f07224c740a194f11fae12f40b584ab0d1e29dc1eb913d1ef24b2410e8d69043e538474e8e931d321e8c6cf41bd8aae04d42768745007e16fc04e83af050e06f40e0813b01321c6c3d29377098642c40b590b706fd07063a2809d075e04d40de8557263a3f5c01f828709da04ec2dd80990e362cbc3d29377072221bc79484ad097a05ac255868f14ee39e46ca83d7084506f63a2856a82ef16440bb4181821e4de20bbd1cb137505d639d870f1681056e3ab831682af01b429b8f2882531d2c5a6839d1639049e2d394e88243320c4164113869a2d3207dc34d154103e653b891114f9036e089803713b9030e0bb80f880bb279c0328a84807f00fc3c180c300ba036c01f877f15360ed44f688e30322274498e813d01f6044c5318df32106224c770812906b2285c16287c1037e0e140fa40fb807e06444e891830379036e061805d086200fc0c8817b0efe049c06d80fb13c24b04841858f0b1a22644f382b110a21a1c93488ad0982195452689e481f710c401f9183110d02362ab8f3523da4b7ca74408793ae278443889f080bb048407d819b018601740ab803f0efe2fdc0cd8a050226298c0ae9003056216642d9872d25a2226485e85171076114c44987ff0e1a103c546885b019a144c7328869105a238c01f80870d3e285c16281bf1d9e0b441b58239051209f433586870d9a0234542415781f6066c09081c900bb00fc3bf815710a621242c98c8300b9055e429884b0f7621243fe8f0b006e00fc80185931412299c52283a1230a3e4c66382fb06c103ee1eb80c3024205d401f819b0efe0ebc2b2815b0e1a03ec09a94f127ae281452083ad02ba320c804840f10e620b444c8a8d20aa3e84158818122c213b42d4855702ae03342898fbb0dc21d5c37a89810e4a0d440e08f470c72285c43d8a7c82b715241eb80371fae155c01f85a9075e03ec09a94f10e6e10049eb815b02ae13043ab86f50382102c48985e70486260413e827f1c1641c43648501285d05d609080c3033605d40e4c03f0efe2a6a0bac03f0efe15940ba415b806e3f5c2ab85a9075e03ec09a94f10e6e10049eb81570eae1bd40e0840b1226179c121898104fe382c059942f01ee056c43c41c1a3da47441414175807e1dfc50483d7007e1dfc1d780fb148a214c42587bb006e155c2d4813529e24f5c0ab87570dea0d4450d87c10856260405991d11e8e1e2493841579fae16a409a94f10e6e100434c8ec320a24f9c33e8912824327b40908549007e275c64188491d5649a48fb9201115a0ac4260865513ce162c4f283f10d0e3b02090c03f0efe27c207dc13529e20b6c7ed929b0b2a3cac0f240c381f60484061813f93be019452940c38186066a094c6e10df23c0206dc0db1535048601f8783069a030c0908127937a274421889ba8243030c01f878322e1030e0908191007e1e0c0618a048243064401f877f0186))) (q (q (ReplayFast.packedGroup 6 0x207c0868bd906a62b342ab8125145e40e482b80f705522f9c7c6845517c904960498a230a9251a44248fcd0efe32145f7410da01e276a019c1b9037a00cc5f6803313b60434032900f069a2ada086c9db0066019442988491f9a024c51181bd159a2dcc086877f0ec62fba086c093021a288a019c1b9037a276c0498a2300662fac032803716e6400c086c151145d00ce0dc803313b6024c511835d145a03fe04e9003006d00ce0dc89db0126288c0198a2f200600dc3bf8c0b0126288c01b8191016e2dea019c9db037203fc158803303ca043482740338e8a024c511803317e904364ed809314461d140dc8191021a04945bd90a7181504963a28093144615240a8812481ff276c2cf87110126288c0dc84f50a861b9401b819116f605741a58a0b0f8621cc41680ff0e4a409427c8bfd0c6e03dc38f41e581260f5c51141b993b6024c0dc41df874a30b487641bd93b6024c5118015145a06e60de84f5037106f6a428a22837306f40ca81b9144506f64fa82b1144a06e451181971382276c0de8e0f144106f651289db02ba048c0de8fb1146106f61a98a1d20ce30220dcc09313b5031e15980c701a506a612b8e210e46389a033c1b9014e019c06c40838e3604d494b8083078206a2041c71b0b7606f420b813525ae54340438731010616a427684a7053e1c6c0de813525ae1cc42538087200616a42dd86ad0a623e620e5c4d51a9906f60de81352a1a13b42ab8b2f01061dfc3be841b033e266c1e08f3308a106f627685570e3616ec09a886f15b206a63be877f033d06062d4868282ef05dc049892f0d3a24ea0bbc9970d3a263a058c9630126247a046c94f01262462043c08709da155c09a8415016249ba043c0b1011a0b3404340b187ae021a046c087026a1f041e880b1011a067a058c1e1011a2b643c5408d810e060438e813503c20ce43e0855709da3eec2f685eb0bd2020c8018ef10c5a1074046826704e6089c0c984570006042499480270efa0dbc05885d308ba29e46d3889d0126203c706408d810617742ab84ed026a0604046871d1de210742db862703c21f042d48233169e05dc38e813503c20ce43e085ed0bd63f5c1b694b9050106061658086811b16a43ab8687080e53a2043c71d0bd2179c04181350aae400c276808717a6023419d833903021054313853d0fc210740d4836d170106a62f685eb0aae16a427691a115162a5ca7485050eaa04247fc41818e3a04d42768557011a0ce419d8fbb0b6e2c9c0c08a0b0fc2188c31e8b9309c634e4682829119c90606669909d199a0db47bd408d8e3a3e240f083651f56282a043c71d0bd204d42ab90030b5213b4043808d1d86141c3ae93290af205be7c48338811b00fc937808309da155c09a871d0a7a107404385ed0bd6179c046828304fa028c0138fd7248102362768557026a1c7429e841d1f1217b42f585e9200616a4046833902de0604084932929721cdc46d4181826a13b42ab871d0a7a107420a85ed0bd6020c2d48505218211e4a5c80f323f105de0c9902082df155c09a84ed1f121c7419c87c1010e17a42f3900304fe0db4420824e81e303c47248e4f0d6e3942078c0f10d821aec72a40f18db6392a069ce950d7e1b1474f40c78d7a1b1c74d40878d0e00fc04181350aae16a427680c704e21d5ca7480871065031e3ab8687007e04d42ab85a909da141ca7482af010f49bc20a40838b5204d40c0407380ca12d202cc5e71f76119200ac0830b7e066c1ea8059002a00dc01f8bd30b5204d40c080730106021c3bf87c107ae031c09d823702ee1d5c9aa8fe51ebd005602c877f13e200544f080870e1a4b042b18bbc810f00fc4ed803f00b21dfc518808300b2164c01f877f002a13bc7e78a20810700fc21889db01060ed409e8431002a00fc1eb8661056e2f744f0408380b21dfc069407380e6064421888b913b101ce03980590efe005404180f10a92021c4f889d713b2163431d82b126be400c4ee40f1810601cc02c877f0f25020e039801513c101ce33783d500b200dc2d481350302155c801803f0efe00542df80f1010601cc5ed40f19ea61f2c38e862925e9020e02c80370b5204d40c0803f002a21b4039c3d70aae400c01f85a9111a13b40fa80c7027617bc39986ef0412140ca7c8a9718d6334c852406b9c261c8c70a4059802a02740394015802a08942df819b07ae016400a877f26ee0894078803f145e020c3d283af026a53c439e906703963de4964821d13de050c02c803f145e16ec01b84ed0aae0e440938509165e1b5c07b89cf00d503c601f868f050a195c3458615024e03c2041c03f20ce1dfc3cb82c90379005601f85bf002a1d04041819b075e0b6c0d98ad117aa3c847ed8fcb200604d41588f890a7e1634755884b1dc205bc1f58ece8107005401f87410b7e066c01f801500b20a1c0784015802a2774041801506a626ea041c0150352077c0c88083007e2f4c1588eab10920794755884b1dc216344f890970dd603dc299937313c9020e00a89dd07ae0ebc0ef813529e206440d48015007e276c01f817705623aac4258ee1212e03dc9b981dd0eae4c44041813a83bf00544ee835113b106a600a807380b227ba035c2d91b26351c6cc80731ae1005603285bf033600dc03285bf191208c41eb81350b52060401f8bd30e6e0ebca78931d1fae) (ReplayFast.packedGroup 6 0x38d46af832302920ea4409881704021fec6fe835b0da608421d4ce3b0bf6218c3e68e38839f073401f861b19c2487437c8eff1b16073401f861b19c20f5c3c181d10052487417b8cab233a0f2c6c28d751a8e0f540a482131b22040e191835b0ff21ec408183a9075507361eb803f1e2e073430b81d100962ec4006894300660ac43f883ce839b0f5c01f8033039a33842ef85dd0bc2073c5fd8d0f03530edca1881a907a31c8c73e41cf83561cdc76180e9247a0f548c641cda112073401f8f1700660f5c1ea81cf0e6e40c493d82f1874a0ac20e7c03f07ae49dc00341cd807e481c90a81cd07b20f5c00341cd807e0734007800d039e17842ef920721121cdc1e882f1075e4a0a1e8c737007e49b21e7cc29252a36ac12a8dc309ee38721dbc4df286108c639b8230876b2edc07f81290edd0ec650b806513b10eae563801500ca2b0c55a877f1dc62b221d4d003006e285a1d2d2951b56098c6e98e7509ee3a121cec66d1711077e0b081de872b198c13b400980120e521ccc0090fd50e3600489ac870b0024a5c40e9801203a21bdc00923e90dce00483ce86d700242054061801201821b4c00917310d960048f9086c3002480f435180120e32082c00902090cf600483fe867700246c343358012372a198c00926d904de0048136864f0024659431d801237da183c00929010be600494a885d7002449942e980122242173c00922190b660048f46859700248be42c58012459a157c00921150aa60049012853f00247e842998012244a149c0091dd10a1e004845085030024758427d80123aba13bc0090bf1009e004802684e30adc71d424b8496393a12dc00910b109661d48b3e83cf00fc0f38032849f00fc3464063801214d429780631e8e3bd40134189801214f45d381891dbd09065d58309041108de04c8784845734048558cba841b169c8f1850a84132ebc03c41f784e6086c67041eb8cea19cc62041e5807e348a0dcc9250372133454241b9924a2a0a0c1c093122902c638d81ad03620f0409e833c803f007c464801f069e02c20a8c1af03564c5c8d08032824b09f45458032803f00fc01988b7030606bc0d881b90be606ac2f2801f024a05446f2825b0d164a8a00fc009035e06c41bc85f70be606ac0118011003e17940f28add12260c8c4b741b9830622dc01f80330bee06bc0d581b107a62a2c8f18a50830706e445b83d3007e00cc0d781ab151606ac0d88182837306e40d781b106f21dfc4c485f30bda1aac0f5869f1c4907ae0d781b106f226242f981ad0bda1aac34f8e6f053238220f2c1af036206b470141b9916e00fc01981af035606c409281511bca096c95181838eae29420a8c125116e06bc0d8837903560d7c56e4125916e06bc0d581b11c2e0be46ee4091964200ca00dc009035e4012009cf6b26521b743ae400991520024009820d0efe006c00a812520060544048897d068625b20a8c00900260494801801b00ca083400a893e824b004c106801b002a1dfc0928091120225f2092c01b00ca083400a8941069a23da048c20d003600542a491af1185006e0048013041a1e0c00d89830122400c0fb890d1f9623f2048c013041a00963bf84b48037004c106878300362524004877f136e2e844868021a00612d200dc009002616a4106877f0f0626dc386803f006654149c4898280270834009801b007e00cc2f885e30d2248b401089b5126e060c4d3402180120f84a5681e4802700fc00980210182049200dc54900260094010801b002a024449c897b00ca40344a54091812222a2092c0090be2178c0924091807e004c01080c1007e00242f885e3012204962d381ea8123019401f8033002617c42f18691012207540a881831289024601f81e4801308ac104812501260f2c12085f50bc608dc37e80090be20f8c344828103723afc048827104ee1dd4971824f12ca391c1c4892684570824120800907c2004c49e8259268a49e49b0822b045a1d8212cc125048224f404985e300122b544958241127a0964092809300260094010801b049e208403d4259925a0492104c125079608dc12c895f0bc617c43488241245a082413fc4c12551049611b812511d5096612082370be2178c345893c824b2c1412c8125050209fc4c64281848200242f883e30bd61aac75f4125848217d42f182370dfa17c4140893d03721a2c09282771c7d0a0612c8515048109662f1823708ce17c434482410bea1bf400483e104fe0964338936115aa25cc93c822d1cad09fe2f182370be21a242fa86fd007e497c742425993224eec4c54241846e09043c6424f846e004c0128021003624e4372807a84830904454424b8e46395a120c03f006608dc01b89b5093e17d42f186fd0be21a2c9e14237846e09042b2424387ae2a2a120c2411152019447142418f06083211bc77f0419024600485f507c6178c75f80911ddd08c61d88b50841b23cc45442099b8e300c16590f1000d07d61668e3a83d71a2ca2841e58be2008412580ae800f001c0dec27f006506e600483e107ca5072092c973007e0adc019410d813e44141ed831c815f0a0412c803393b600cc0868125015e276c0dc8093223106e60868a2c824b04343a28a251459043601989db0126288c0328015021a2dcc1a18b70821b15244ed80931446005401b803328d2212c42687bb104a)) (q (ReplayFast.packedGroup 6 0x10cc21f81891f7e05021d4c3a904f51706129824f04f6185c277803e80f3090403c82fb1b1d0a861ea803f0e8213bc12985c10e760f5c150473b9b2e1af46cd42a1807e094c12785f50e8213bc6c082a11b11170601f82530e8213bca6f85190e761704014821f056e35f23a0c6170e77093c12983d704f5182e01f80371e29093e32e8253049e185c30586130e5f0f5c387c03f18d21c8c91c46a39c3e373471b445784f600fc8f7804f0096112e1e782b084a7536c01f42378d4600fa0ffc11129fd00f61eb803f04f61c3c01e875729be121c62484a10cb21754129828506b6333428b84c51f1a3acc91d86c70d7638f201ec3d7007e0d6c13d8ccd0e1e19ac129871f0e5e536c243848b024e0ac401e86c118da182c3408ea724761c9c11b831f01ee054ca0b844b0e922cda01ec3d7007e09eca6d8487091600f40228457063e07740ff8c950c8e4d543148cc283ff0f5c01f923b238e505c0ff472f8e3e066a390c2531e5a14fca5887531eb91c7e387803f07ae09ec129878329be065c24592290a0e4f3c11d42538eb61234a6f423b84f64bb413d803f056234bc94a8dd104a608ea38ac2f714a23d640ee470f87ae049225dc4b90976106435546fb8e6e0302376cdf305311b762ec84ee8db7506c5034031885217f401887a68daf45b4a098afc8d171a2c738432198420c8461846d3861a4ca232ac65513d91b36014895c8d93301c9658041015d1b06a6d8c6d091a028475387530a7d1afe30b804b03a11a8e3c194de81eb03d496d469ba9b6325c28789ca8d3312ac25680cb048d1a5e72f8b348d27197434245638ac6178475246918a660034a36468f896a2cea346c77d033d1a2e3918e6a85cf177c17340598afa01620a3c377028d0c8619087208603011c1804689a4820492008c5e100210e560d78394818b011c0624687988a007a342ccc5007d09ee8d0827a8d07203400f467fa57e007a201c42108050d462ac835086030bdc180467d83c2354226fc03f0f150cf640684de8023004419e4283a27a0a0a33bc09306aa2ca2337c6271eb519b62ca82868ccf33bc67d82571a490fce0d785e70bde19741f94661800e0f6c0924657861a1192328cea707b5193e6658d2504c233ea24fc64f13dd107e054849f083d0e0616c83808c7f12ac2c443958c460e52318c34f0686189661c806516851866538806513c518361588a6907d229aa1d5c5bd0755180652c83a314e911ce2418472899b29c42668a6c87a73cb430a83d28213042401345fb8cc609322fccc5101262d4a268c61109a2130c00345f78c2e0f2a2f6ce6d1c36095c719438f871e0e6c62843bb8c2e17b216bcc5306fe0eec92740f19aae0b5a069cff121860f12063c0f1018e1b0c06942e78bce116c17345f59c66364412a8e1a84a3470c66240c184a20302100c251040117c61288bfa8bdb09447a440f584a203d2086c251021917ae128921489930944330418184a21322019c1810065051e1288146839309440e4413b84a204ea0e0c25103810e161c2803282fb09440be4401880200ca1b5c36b006500fe01f80328bcb09447d645e384a2254a2eac2511d211716128905a8b87094433b420584a208122cac251103516461288db68aef0944655456d84a237522b5c2510ed11596128856c8ac70944a2b455f84a222322a7c25117a5152e1289104872309441c84547a88200ca1b2c36500650d861b080328a8b3ab4019433b867600ca29fc2511e7d14e62ca8032866b0cd4019453384a21fc2267c251099d14c61288b868a3309444bc451784a2484a28ac251295914461288b7e87b709441ed450d84a226c2284c2511765141e1288b9a8a0b0944852450384a23f8a280c2511a450a16128828489ff09447cf44fd84a24c6227dc2511ec913be128912683f309440fc44eb84a23d82236c25108d9138e1288f7889bf09445f144d184a228fa262c2511cfd130e1289180897b09444b844af84a251fa256c2510abd12ae12891868813094420444a584a2514a1fdc25107f5128e12891988943094486d449f84a23baa24ec25125c91196128932e88c30944422445d84a23d7a22ac251254111463a7803288870944656443984a2343a218c251242110be12890f088570944786442784a2452a20fc251251d105e128919c881b0944830440b84a2211a203c25110290ffe1288f8a87f3094478b43eb84a23c4a1f2c25110c90f8e1288f2487c30944349427d84fa00ca1ecc67f006509e613c803284eb09d401941d584a20752136c26d006509ce1398032817f02fc019426f84de00ca133c267006509a61348032817b02f401941bf837e00ca0e8c25103a10b2612882c8848f094412343d384a21a42064c25101910936128824c85070a0c019427b84f600ca1e5c2510d1507ce43f8e65100203dc44181f287732c0c01943b78d0e00ca1d5c13d08290ea6187830d079d0bc601f80330a120bc2060c81b01820b64051837e86b733bc67d825319950b3e16780a3024908462d2875c83df4a546e8825703de39d2100c91d0391073e16d8316839b0ee45634103807e00cc059802904be468489e8cc90eb636da014c03f00660f2c0e6919d0c36487437c8eff03a232ac17b80290f061d5c1eb81cf0402098c7318dd31ada0f540a48213020639b2100c03f1e2e0f2c6638e2f1b92) (q (ReplayFast.packedGroup 6 0x26640bc8f35061a10cc13c81bc81fb00b40bc84ed017213c4279852b0a4203f436982f303b62664120cd2f1b6107b629584ed0a4202e44cc83f900ee18f43ef41db82f200b407e80b90fd20a2c05c87e9128e199c279817909e200b407e82f303b6188c1af41db837e259a07ec0b909da013c896857f05b6138c79a803f0772069418e8786805b05e4a25830d01fa00b427680b90a5e110477281bf007e210a0d2c26d04de1fa2016c17928960c3429780b909da03f42208ee5087613c4896861d084206ac2bf83f903e2087c165863d0452192c074802d00ee1f7c0f6407789da33bc3338d2f04a900b62768cbb1a22336c63b84b1034a015c016807715ea243c585879f0dd21b8c0ed85da81fb05e4a25830d017214bc12083f926e203f40d580b909da44b4027944b061a0fe4297937109e613c417a85810afe14ac296856f0a421d7414089991a5e11fc12a844f06ce33bc10e836d003618d40c785c30efe066207ec4ed0e720ac43f180fd13a509060bc944b09da02e4896857f007e0ee40df867718760d2c5e7417989da02e489682410afe0ee401f817904f30af4539424f807e13b405c80c5a25a15f42b780c4848305e415980b909da44b4120841f040e325c24086c51a39090605c84e306320fe40bc82b3009e13b489684f30a561484697847f04aa33bc3ef863d089e022408b420781720fe4159804f09da44b430e81ab09e213cc2908667083e328c24080a3004e0d9c0f6c395040d05e605c84ed0a5614840bc81ed09c609044cc828f10ad090605c817903da0fe42768d111a1634bc12a8cef0fbe18f40de41ed99f613b42958521133209cc3f4885682f315fc2b7866b0eba13b405c912d0c3a14ac290817909c607b4147821383f2113c26e83d70f1907b605c83f90cd6013c276912d0c3a06ac27884f30a42199c20f8c930902028c681802706ce0e5435b8d0c82f319ac0bc8cfa837b1c8c6834179807e15fc2b7875d09da02e4896857d04e6099c2a2878c818b094c24a40b9867a02e467d40bb98c2024c5af40b98172085410981fb1a42337c31487e718f502e605c83ed02f206fc01f80c5062613b42248421048203140bc80b9037a024c68c80bb04da4a7c1278cee817702ec64b40b98afe0fb4062830d02f20c4c2b7875d04de06ac0df81ed0a5a14bc19c8cef017200fc2958521089a054c42141ed8afe0fb40628179062615bc3ae81ab09e209f429585210c5210920dec179037a07b467741bd867a33ec1f680c5061a14b429781bd067206ac29585211a4a09e4212c44d02a62d6a13cc7790fa506f60bc842519de06f413c8d24884b05e40f6c26f1a4906f60d5824107da03141898179037e0cf42128239037a14ac2908cdd089a4c140f64425807e11142128cfb0fea13b4224cbcd1a59111611c81bd01731de43f64097807e14b429783391a32344c64b8cdf0c06025c2388325017210fe0498c36867b0fb40bc81bf051105e60bc83ed018a0c4c18687f3051f184419e417982f2031414786bf0607107c64b428f8a5a14841f680c5060614ac226817904aa33bc025824109e6071c97e821d00360a3c20f845d0fbd107e4578cfa86070fb40bc825519de03141868313009609042c0857f0afa13c427684f30a5615bc29084430c220e54224923f0eba045c3b981971a860f5420f41798482536a062c1790a5e031477282410d35031606282b90c3605e40fc8cfa82f303141f681bf007e0b3467d40c5818a05e4677830303561814127430395820fb20bcc0c507da05e415c861b048214ac296843f088a328c3ef826f060615dc10e845d89de18d2222c4f10a5614842228447072a1ae46524445888a1b0c65040c587da0acc062843f1b6103161f682b90a4214ac224844d02f20acc0d58c9708ba199c3bc80c5041511760bc8c97056606fc13c919506bd10fe120923c887318d49314433994e05e4688422b845610cc0bc8ca6886708ac0bc8c8b09ee327a1f6c4f109da0fb430d870287db1e4415cc4ed134a0ac2144c03f0599093e1448cae8483093c12084dd09ae15f4295852d0ade148415c84970c2e10cc22683ed0aee0954044821d19de1f7c4ae863503421dfc3574433886608a416444338c2e095467787df0cba18f426742b9849e090424382b9087208a4637866686bf34944188cfa857309042438047049e06ac279852b0a4211341af866701460ae4013435f844e0b2215cd2fd1fa50a8612a8cee851f324c646828f190d095664b825519f5094e26e878c849f090426e857d0ade093c24b83b7007e1e32127c24109ba06ac279852f070a093c03f8ee5007e067c13984ed09e644d40df803f19f60ae430c424f807e090426e81a0848315f4295856f0a42123c2488449088e110c13c423788c200fa104c3091ae901e61208bab041201e412a82fb1c6101ae1eb806a8313134c4f3406b80d600fc129824f29be00fc13d861703aa1d6c3ab845680d701aca6f803e82a33c544f6406b8b82094c12782a1007e10cc0a883d50eae0de4614868b243601ac3918e6080d70d7c90f8e250d7a01aa0a8c253049e0a840818433007e09ec30b94b10cb6054428c82af08ba07145ef8443043e08dc1ea877f0eae3bf40c485f4886709ec01f830d107a0ac489683a883130de4199831902ea481430584ed0222042c36f855529f2) (ReplayFast.packedGroup 6 0x6764f191a3111620d43df88831f9a3c2c0af859b0ce2119c3958bf31e7a05cc53880f7033a064c4fe92d1217629d4524871b034a0ac427386e508d64dba0d2c1350ab610d40ac419d93c6468c44587bf02be220c7e688c9012e0664a84885d056228dc27685a10aa63d9c0ce834d0de6292409e84c7210629b453a8fbb058a0a7c889417f8f9e278a0bcc0870e05048e39b84ae823f080c10c8d4a818b022411940bb9d4e198205ccd1319960bfc65e40b5913a024c42a4097812e00fc05c89d3016a275439489bb0d3e235c6a78882816b02ec78e89c90f0202d44e840bb937a3c744e487811c32274205cc09701721dfc4ea40b9817226f44dd809313921e0c4e88015282902e64dd809300ca27243c189d0816b01944dd40979e3a2722040c1610e5a432c9684061816a23c403085490102232c04b8015118246bc45340b5812e01842d784e907ba229c04988cb002a23042a48711025a20e4424939f0efe23a204bc8ab00c20194453406180c2232c040c093114d018647088a700c223a40408197114102062cf84e907ba0f7c2a88781032a23c445585b30e521c34091815d0a3d01863c188e080bf1d94030805e80ff13b42798191022d01860de827480bf13b4279805f00c2017c276802d0f3201fc18789a480ff13b40168799134a186ca16406180960c3408d405f9a4a15f42b784ed005a1e6403084970afe017c10d8f1b19de020403f93310eba325c68c821b266200fc23880bb0dca34b203fcf1b19de02042be856f09da00b43cc8497012e01fc64b40979e36086c01686c880ff00fc276802d0f3252fc03f8d190a1e4e9a03fc4ed005a1e6404994bf1a32143c596405f80fe018402f826709da00b43cc8cef0afa15bc24b809719be31ec68c829d005a10a46908d290452191202fc07f00be14b429783390afa15bc276802d0f32018424b8cdf1a26105c1928c971a3234b463d847105fa30fc6088429051e348203fc05f0afa15bc276802d0f32018424b8227266201fc22187f280ff089c03f84ed005a1e6401f826719de025c1f4852d0a5e0ce405a407f89da00b43cc8d1880bf15f42b784ed005a1e64030849700fe089c02f861b0aee346401f852d0a5e0ce464b8471016b344c66f80c5064a10fa03fc061192e01842be856f09da00b43cc849700fe52fc296852f067202d405c8cc10292320205cc03f08e202e40df8adb068102e605c80c5964a2d5c1a28b448173024c61b8349179502d62b7803f297e15f4276802d0f32125c68c8471155a024c57f407fa97e14b4297833919be344c192850f09da00b43cc8aa715e2047c05a8c9e80c309cc03084171a5a251c3f74061928e13b401687990a5a14bc4d28d191a26348430d92f703ee52fc63d850f0672337c214832515dd017e276802d0f320ae2016c0b9009e017c2e680b900c23cd40bc84ed048200b202fc061017200b46f68cef09da44b40d5847f02f214ac290844f0ef21f62016c0b900be01841fc802d04da33bc0bc861d19f63c7c3ed405f817201841fc802d04da13b489681ab09e60e1401f861d0b0214bc3ca860500be01fc76581db01f900b605c806107f200fc016874509da03120bcc0b907f20a2207ec52b0a5a10e2030c02d0e8a02e4276912d0a5614840bc80610452089c07e40819a4a097464b406180c202e402784ed225a06ac2be84f30ade06940f6807702fe08d421e8081092a028c013417f82fe07b60d2817900c200b43a280b909da44b430e81ab09e206fc38281ed046a10ec7338c251a2235143628d3a83db15f4279856f087a02041c28494834b05e40168745017213b4896861d035613c423f81a5037e0f6438282cb1cce30946888d410d8e34ea0d2c0b9005a1d144ae807682f30f5c01f80b900c200b43a2804f09da44b40d5857d09e615bc03b8179046a10f404080270146257424a4179805a07b433982071a15018627680b9225a14ac290821b043e08743ca844f08fe0184181803e80c313b405c912d0a56148410f821d089e13749b5802d805a01840bf8179051905fe05c861d09e20fe40f6822900ee0e541af4179817213b4220912d0c3a06ac278852d0a5e00fc0d283b70e063bfc18981bf1dca465493186290672210a030c02d0172013c276912d035615f4279852b0a5a14bc290817f089e05e40fc803f076e22041c280bd06ce01fc4d58061108507e62958521089e02e4276912d0c3a15f42b781f900ee31bc3ab849482f314ac290817f089e00b405c84ed225a18740d5857d09e214b42b7817907f207e410e807718de0fcc24a8277050a18d20bcc0b909da05fc0bc8d2f1bc505e601680b90c3a13c42768705062605fc0bc8db082ff00b405c843d0a5e084c1898ee5017213b4896848109ba05fc6d84213817213cc7a580b909c600fc276912d09ba10f42978ee50341076e0cc94b5031d05e6276912d0afa14ac2b78521133209cc24a40fd84a6113a016c17901fa00b405c843d1bc505e60bc80fd005a15fc2b7875d03b61e5412741db817213b4896861d0a561484271830d03b6084c33341db8172138c6378db1037b0f5c0c6402d805a05e427680b90a5614844cc81bd09c601dc16d8460837b02e4276912d005a05e40d5857f09e214bc01f83b9067606f40df87c1218a20da0dec4ed017244b42bf83b9007e14ac29080fd1a5e))))) (q (q (q (ReplayFast.packedGroup 6 0x169c7f08523007e00f432e84ed0a1900960f981e9038201ac0d883d7007e080c32e9265004a0c7c919897709fa052c1bb82e305b61c3c28180e90c5208bc0818119039a00dc07d8b1e82330afc6bc402587ae00fc634811903ba070c00a8b3b004a469a0e1c1c3006e0c6a103c4fb031d080e0f981e9038201ac1eb803f007a09ec246847b0e2a141c9e7831f05da005452041f3838201ac1eb803f03e61d6c246827b0cba07de281872e83e70f5c01f81f304f607dc0fcc377095907de0e081f307ae09ec32e803f19a6097c28641f3838249940c8803c83db161c2bd85810aea0dd428241e98f0600fc0e0806b0b46174c38f865d0796185434980a321c507660ec8e8483bf0c2c6e441d99bea098471f41c187ae0a0c01f81c1059e16aca6d41c187ae04940ec836d06ea0ddc14180a3007e152c1eb803f0c9e427414181dd063e07042b8846d0a160ac452186730dca3a120e0c31f03ba00fc1eb864f213a16242e781c107ae049414180a3007e141c2f141c187ae00fc00a868f03824dda0ecc3d703cd04e609c8127171505ce72081730d861ae4745417382e63a2208fcd53041e047a0e7cf3b07a506963b8938e833b0d1c5a4411d8106047202fc05f0ca105ce35e8e8c821f04e42a78b8a8213043c084416f869e05ba08ec34f023905c681d84b282df0d4c555415d8caa024c266412b8a4e0802090caf707462c1a043c6f50dde021c13b411d86862d0a085c6590e8504164ad8ed9281104061608020816f0bf471740ab835606bc092409ba6ce1622042c53b0a4e17142a5815881030a0c09d87bd29b501662d082b103d207dc53440218f1600463c3801100420ac2008c9e300222924026809b13f900460828a75009a27f44f1801100b228dc0909054802329d438684f513c629a431c81011be6004202cc55913c601344fe815d010229b401082b10a861e1c02c80851ce63b2c84d80b3267a0f9c4d1887c810b1e1c02c802105620204536841309b6278c02689fd02ba02142ac8a7514d624c40448a130c76150c38685b3075a320c34f90091aca0aec439886911261b2c39284690dc2248c39382108103278c02689fd02ba0fbc53a40598eae156453a8081020a1c3480189e3009a27f40ae809b1492021479c80ab14da136c209936100b24d6422380890fb902ae2078a7480b304d42ac84db08263b248a2936126b2111c05580590112190a04dc0b714e9020602689fd13c604142ac85b714ea19ec3a9808114921c4c34a869d281e29b2040ca75119204d41758415005a073c18b8a5905a22002008c9e3009a27f40ae82b10b32150c2738a750b662324463806114d218e40858a5914de020485e926b1cca1b8437186e908a6026c28d812b103a1ee42a08a6b002205bc1db82810c3e05cc0ef823d023905be2d285d3221100462d286810ba6004489b848f01661e640ec81708217278c53a870d0202169416d810b0dee14e49158ec3039e1afc18c410b94ea16dc082855b026a278c386810105b605bc2d285d3021505be38e816f067218a4317869f1a7d042e02689fd0c82042a080c2b10b3228dc5c7810111fd042e39b8a690c720ac42a18a750e1a232408587250dc23b0c074866b14d618342014021820a16fc4f180210f0d042e3508a74820b013404b89fd14ea1c3467e89e2809b18640c9804d14b204140d2404d8c3201340858a490326460c60f404d820a29d44f1804d05621864539819329da025a082c6190efa04140c98097069a29247148c1e820b296402682b113c629cc0379509012d013630c804d14ea0674082404d8ebe278c032804d0969067630c855309da16f44f188c90216292438d83c10efa04f453985d306a628dc7148a59033a29ac7fd891707fa4d0c53483590c72284c73b8f290996445c1438a6d05ba0dea026c75f009a1e1a0d2c09714ea278c0f6835d0f0e013415881a511261804876404d8df20132037c06f0c32067a037c1f91492278c539859f14b2057c101819313fa01bc51b86e70742200c17d88fa80df067453585a109da156c4f1859f022207fc35893751f1a07cc1f38fd900de29a453a888b0c72153459788231dd9080e0fc8a4913c629cc52c82b10dca150c273855b0e56167c0ce8a7b1bf229ac07b8883111622242d193750f7e20d403784f903260f9c4fe8bf322b202cc2298491098213747fb8a6883f32964539872b0406076c0fc82b11bf2220c0c98f0b217627f2101ca710c323f544fe41f994b229cc4f1819313fa3f0c85d41e98ab21b943888597025a16d41a680970696284c2e581e883ef169453985a3277629aa0f4c54301121e6c31b88ff22b603dc1f383828217042c30c41db869a025a026c9e3009a07b2085c34d020b064c04b404d93c618640ed90511ece044404b804d1df20414782404d9ece044404b810b03d23f94535859d119248a4026855309da1d7c0af8ab9069a29b4524837b09b637cc1d58ec70ea61b741b241e99fca29ac2ce88c91ece48a402685a91d861d7452c858302be07b455c810b14da0dec76241db8c323d9c2d489e314d2076c7618a5903da044404b8359142633ac0f441ed8ebe01ca0f4c5a90eba1cd42c18ec311923d9c914804d0ebe042c0df86890c020acc0f4917314da13041bd84ba83b73d9c914804d09da459423b83b7250e16c20d2c7bb2129) (ReplayFast.packedGroup 6 0xac34a80750f1a1e2c39880a91a4a4e843d5899b07a2492474287590b71052e072802b0d2a34940de803f04d2388c14e8e071ee2303c2eb83d11d0a09fc3c6878b0eb21d444cd85b92491052614e8e0681cb00ac0218e3b152a01867b88e0700c200aa04ac0f5058d01d6703806180060a9473640559c0e0a74711404385660a0c0158109052a062c736402b9b6a00ac018c2971c7500ae0188db500c200aa018c0311ada36d407a82c7044205fa018c02b1b6a37c402a802f07ae018416394db03e2119c03a804309d639f473a80310bfa20643ea8353037501d66da86951cf250a424d8a6d012627a2030c2690295010e111817e805736d414181d900560f5ca2f817e80570a0c015803583e21dda015c02b1cea39f46f88283006a35b402a8429037a526a01ac28302fe08843bb402b9be239f46cc8035012a0a0c10780431ada0154030802b1ba6039403a8421034e0d8c74240e59be2083c6cc803503461e7c3d0878f0fa203940dd82f71e9649fa015c20f006a0c140a4802b0375069e01a80950c0e1f543d683d7034e06347b14043808610f4966817e83b31a5454981d91ada36d4135817e83b336d473c849b0d2a1aec73e81d91b3239e473a8493055a11bc7638a8283b3183c6da82a71eee381a0bfc2a71c0d052e1518e22822707f410b8e07296639f2084c2911c0d03d601f83d704e1019e5b28ab3002a044a024c0930e7a16ec127825304aa01240c6806702960a0c12f865d0a1a168c2d0817f01ea36740848d848297024c127825304aa01240c6806712ba0adc0498e3b0ce629ca084c2b10dca09e203bc1f31d09019e39e827b000e019c06f889d1ae2360c6d74067a9be0eec2d18ebf00ce532202fc55b021216847b94049831a16ec39e824f04aa092c2ad839129b6168c158805f00ee0124932864e809316ec39e824b049e095403b80a318da01242a5855b0722536c2d182b100be024c932814b03b24be4286414b984a236427f8dc909ee38d203bc55b0722536c2d182b100be08142ca8093024a0d6c2b2851709163d7426280a105b2171403b937511b20c0451b407789fe4a5202fc2050b2a017c63783db008e0e04753814b1f7201dc4d24255833e094e127824b03261e32127c093009a1a32125c1a10e7a16ec0cc816725c6173c31f83bf0a5e14b425e90f8844b090404b819b00ca08941a68a528483025c4f681a1002a0d344ef4103882e0904081827a848f33341ad85168143028c0508ccd06b63d72120c757082e4994a6f84a1199a0d6c24686590a2d08f664d8dae8467045c8c841b5848e092400e8e42835f53ac22c80de82db06bc25b8ffd0836006a04dc5ad0135049e0da80df02da40ba08ac115024e046a118c3eb09c62c2424b80a308a908be2f485e1055e0ee2115ce3719e638f2113d2870331087630982188103065401f83d70ba60f5404041e9807e1a4c1d24081807a00940f48081043319741e5421383d20202108ce5f146d081e0c6827a8407193471641f9a45e0a1a0f9ce3f04c636720f6c72304961ad472c41e99a7a0faa0d4c007024a011c25184d10351073671d8e7d0d7a3a0a0e1cd97189a38e20e0c03f008e31b4919831882cb011c30b86c082970c349fe4045808a03cc012814b008e06c405080270b2a00fa022c14b007e009403580450cae1234976848b0c2e059415889a50e410596035848d25da122c65f82b0829700fc01281650d22052c3ad803f004a195c0b281ed00d61d4c0148783008a0f5c0e281c3039a070415881e9045611ca0f4c03f09560f0a0e6c47708fe3cec36f802d226d070e01f86570b7a14d45b682b1197e1e649b8819a82cb00fc1ea83d70bea0094035804502960a845ef867b0ea61dfc3ad87830c2e115c24e81c308fe3cec07981cd03d20b7c00a829902ca2fda0f4c0f303620bd42f481e9030a3cc4359820a83d300fc2fa81cf876a066a0e6c03f07ae0a840a5875317be01ac01280450eb6115c24e81c31e7611fc23b86570f0606c411882d9033629848239136838700fc0e083a90561052e1ea806b038612241eb803f004a25745ef85f705423cb40e681cf0776052c16e82db0f0a06540b680a7814e082a0e7c03f0bee0eec32c84a6839b00940a583d7007e070c027806b09120c3402281b10bee0eec2b2895d0cb22f7c15081cf01e60bd416c8167039a1e048a485271fd21e64530819a839b00fc1eb80c30be9070e012806b02960704186803f008a0f5c158895d079d07062d3891a829701ac012803f008a1274a73846509c60f5c22581198d2200fa022c4170db20c3c3ab945b09c60832012c3d7007e0094022827b0506040e32e87570941011601f94db004a1b640d883d7007e0114092909d0c9e028c08c837706ea331422d810282330f5c02281e50249040e2ef858905ce169c37e4045804a1b641eb803f0eae184c24680451ef633341ad850705ea14fc7bd803d032a00fc142875707aa161c07dc4a70f09011601f804503da059c01e4045804a1d5c1ea803f28e21282012c1c100d60f5c01f802509da169c1ea80fb0b7a040c13d848b25da011428b8fe1084e161c86e410381f60f540e0806b004a169c01f81ed02063f84294820681f700940e0803d01f6040e01f81ed00d6169c27683d7091611dc669858906ee08da07dc03d007e07e401281c100d6)) (q (ReplayFast.packedGroup 6 0x84200bc6d9002d00662ee85e902f1005e17a8f190dee1bb2001c013000a0edc0578125007e16ac233874500320bdc071803100061df439883c10eea0b340f88315252250840b191010b1211d4a50847902ba005c6d08dbb1b5a368c6ed8038802f21d400b8ddf1bf5005e0db87d70f3a005c71582a31d35005e30482030cf1000e01883b7024a02bc00280130032137c0c3800301c619fc18a831f0dee1d441db803f059a0f14069832d065e0cd41c294b510f6005c8a3822d00d900c6009803f00610066009803f003200c6810819e803316f40098005076e02bc092803f0006061c00c877d0e620f043ba805d077252447ba80b902ba11d45d44019807e08443c58193006205ba00bc66900320bac07e8c5b002d004e1db80af002600ec04886f90e6e02fc1db803f17fe0de41b5837f0b0216140b3822700a6035489c8c588077004c01f803b05b6010c0cc8ed30099010e01f804325c6064c3c54043802600ec39b836f007e067c3be8c908077004c011c0050629005e20e853d00d218d2009c3b7015e004c0b48737007e0dfc00f80bf002e0e04172803b00464b8c0c984de80471cdc009801f076e02bc05f801707020b9401f8aec8027024401f80130332024400983b7015e007c1c28005024a00fc02180230ab6067a029c5d3033d010e04880130e6e4f1c01f803b8d1a0f22011d42f0599004e39b816705ad00161db80af017e008c00285bd0086007c08d8f572926004c048816705ce314c04394a48027010c1db803f000a02bc011805300ba02fc08d8f57005607c41a7803f00ba004c3c58065007e0472009c5ab076e004c01f805d09ea119c2fc8b5900e61cc404183b90c4a3d2c1698e5d00763792029c1931ead010e0028023076e02bc0218053070a02f405f81370326015408b8091062e08bc7fd83610e7e0bba029c3b70086001401180af017e1a0c0c980548087001401180f7076e02bc05f80bd016600fc02186e10df21bdc378831109be25d488b8053070a01d40ae806100f617e46338b5902be16642a18edb1d9d01ee83f82b080c301840ce407581ae0b1496c406190ce532a029c019126a0194433807a808700fc87283b8800b001401f819e800b008c1db80af017e049401f85b70efa001404880550286156c02984811e960d8c17b8311084205340a98c5306f21604001866f1d9601840d68075018a010a03ac5f30d5206b401f8f7f03e205dc03a8da51a9210b46d44075913a02d40c14061817a00fc1c283f528be4a4a029c3b7015e02fc01180050122015439b85ab0ba6123c62c845b18a6499ca528311010e046a021c11f011900ae01f83b7059a0492002c03f076e1df401180af024a16ac16683c7000a037c357802b0332054c021801300ea08440498c3d1165010e39980430ea21142021c1b1242e055c1c2402b876e02bc1dc8f6b00461df40928005007e02241db80af017e008c1dc8f6b017a1df409280050d5e19a406f803f078e0b3429c86ed0de20e1c0218351035a05dc14d4005807e0b340f883b70efa0f1c05e949d017e136422c909b28b2066459985d90286054c01583b922023d2c1b18f6b03660bdc2108ec5070e036463f8ccf00a60012015c7350ea20a64177831714a20842011c3b7015e02fc05e8017004613cc07680610b6e1df4173802b09b2116411f87510116036425d408b8efa064c39984d90ba2022c75f841904ee039c4bb408b8bb21aac31583988057022c076802309e601842db82e7007e1df40778089076e1df401f80af024a0b3405f80bd00561142045c03f00c21df407680ef18a60f147b78199020e022601880758d5e203c459869680c303b4279803f09be1cc4880819f007e3dbc1e081a1020e18c402ec6971cbe01946114055aa36045a021c77d0dee1d5c37c86210d5e02fc05e87510b560c4402180550662017491893cf01ba0e0407683c5031e066202ec0bd020e0e1420e807d03c6174c0c981af25310156a0081530d0d010e0758117064e053ca00402b8df200ac09a868705d100ae166802b06721c7419888a50063024c010402b835a0784198401b949e024c032838f0c49000607a802b003638ec0008031056a0132018c2b513f9006e0c68001833e00040d0813100ba013404989ed0b1e134c04989ed00363a0c6928e790b8e139427088490aba3f3485887090ee253d44f8839313bd000602180310342067c0268093000207c410a81f4800327b40a1842108ce0ec40448d6d12d6000473a87a107e21f4415885ff1d5637c442581bf1dc227743758f50808700c400d8e831a4a349c73e81a1033e04c42ae878b0ee242c421b815d1cf100c600d80311896067c0268093039627b2018c19f0ca60132015c17b033d006e07a801b006a00c471d802b0d2a073410f8108806b284c04989d8806300ac01881bd04cd00c60158e230eee086c0a4401b806200ac01a801b04ce388a01ac1f10129006e00d82a31b6900c600d80311b69006e0f8801b1ada00d40898e3a803700ac00d8695013e07c402d8041011e529ca0791ba803707c40158d251a4e0154015804303e20104045805b011e15746928d271c76001c00d812f16ce07ec70340559e2219f45eb404383e20f5c163826700a900ae01580431c7500ae0de802b00ea018473e4075807e01d413f80e480eb18dc0a580af01ca) (ReplayFast.packedGroup 6 0xe6025803880a7010c018877f002a019407f86d680870f5c001803f07aa17b4011802b082e02ac021824d095e179c2f780e9247a00ea021c3d7000600fc1ea85ed014600ee01f80f5198e098c6c84031805600c44f64039821e1152018c3d7000600fc1ea80390bda00544f0802300961dfc01d804318de152403f813f200e162c0184043802a121201dc015090a06440334039802a1dfc0ba402b8efe008c00183d7000a00ac00a803902ea005401f80370b2616a401d84e30a122ec407a855503523054370867504623e7461340398056008c0028003007e00e403280370a9e066a01dc6f9063100e600a877f13c200e459f8b4d06321be41588eab10920d347858ab32176064458e403993c200fc1eb83d50bda0fac014803b0086140401c4043838a2c243db8b388077162c7e74039807e0f541eb89e10bda005401c84a31b6200c201cc31909c608c45988bb116ba2182018c031007d00ae3bf83d507ae0014001803f0072278459d8b6506321cb438686e10eb21be43a8802b0562001c6d8854307d60e8c68b8fc50b12225405688250bf61c9431b8172807300fc1eb80030efe12d418c802b1b621d641ea800700622fdc2de86988063001c68b8698805700fc28087510eb21dfc1ea83d7000600fc33385ed17ee16f405d402387ae000c0f3400f8ce630aa002c003007e0f5c00281250506009460680a30a9500161eb80f505ee00fc271800503aa128c2f0800f26520bcc298801d000e50c4064801983de0fec158400f85ee00140ea85df094600242f89431016e095c17e8e16801301dc05b82fd04c6362a002c2f7001a003c023804b000e09342f782f317c2098c6bd40038006001403580090032122c2468785007e17dc32c83bb07aa1dec09584c48033002401f85f70cb2185c10c85d507760f541eb806b0f0a1dec26285270b4e080423f8c750d4608ac36381c2801301141eb80230012185c01f82190aca01ac18c84e3041a112a004c617007e086401185f70cb20eec0d5804b001200ac3c28191007e0f5c30b821907aa012c1508bdf0bee19641dd806b0ef614dc85f8019030a3cb42d38f6f022d00ae01f83bb0c2e08642fb8659004606ac0258009005602741eb83d50bea2fdc04e803f07ae0f542fa84a70ae500ae01f83d7008a0f542fa86a300d6195485f853720661dec0ba400987ae00fc1508bdf07aa01ac23980ed005606440c28117001241ca015c3d7014e5272011c03f0c2e08641dd80450986043400cc3d70415001602283d7000601ac01f800504f600f424685070322159400c83171eae08ea00cc61302060c5437f4005808a0f5c001806b007e19747bd84fd000a169c24184892432140c91c84a105620c5c5c586c72529001601f84fd015a0f5c7bd8cd304be0fac0228589043a159418b80990215000e035803f0b560f5c3a9800500063dec27e83eb04be334c06540058eae1a0c3bf804507aa0f5c03586810cf600fc0148237000a064400c802b004617d2015c1910b7a011401f84c3038213b40b24023804601944f0813f073e019a011c70b027e007e1cf83b2803304f446883370e2e09da002c2370ea61d5c02283d507ae1dfc00c8005002a2fda00cc06b0b561a0401f85f509860c6468a8d170a2e00fa002c7570efe01ac01f8bb7000a00dc00c94e7093900663bf81ce800b04a44f0400380060044002804502b5001600c80038006081c00287530eae004400185ab031a091c976883e800b0014092401788b2511a008c011003e005c00185ab00561d5c3a98023006204046f081df18c500c6123827a8057008c0924011803e004400b878a8023007c00b8e5f0021008e001818d003f007c00b801901c2000c2d5875707ae1d4c13d80a10a964bb406d401f80321d5c0228a508033090c00140178efe1a34002812500061cc42d5877d0eae017413d824703b9004e1de94f0800b0634001c03f076e02bc09280bd017e00140098003002e1df439883b9033e06840988023003e00ac253871b010600648e182cd0d5a240c79481f9220100ae01f805d2922006c01c40238e6200fc2d58023062a4a44a1080f32029008e058838d0599005e0028017063e00fc0ee8210802f004c00283b7015e02f401f85ab0ea2008c00b878b03264ce4a5f8126802f00c437c80e305ee008c1db802b03e21b840098005015e02cc01f803b0562010c18a81b1002d010e403812112b60414416856902be3f343d78c54802f1d440018013076e02bc05f80bd007e119c3a28016807700c407182f700460edc01581f10ea2000c0098005015e02fc05e803f08ce1d141cb867f062a005e021803b002e376c9fc40178b5634c400b8198807716ac667803a808716ac677803b824e005e0c2902f05ce3dbc00b403180461d440098005007e16ac1088c0d106e3c640cc8185205e5282011c005007e00ec0188023007700ec1db802b0006004c00280af007e06c402186f90f16066405f80bd1d6a0da41c292910ba621ec3248c5880871b64a488171033100ee1db802b0ea2000c0098005015e02fc01f85ab007606c41938043106e524478c937301e61e2c3e0823f1d66174c3578a92808716ac1db80af017e1d440928005005600ec0d88327007e1be49b8913b0f16426c2ad86af02b2174c1168a9280770c5401f8030807318cc6e74031981a))) (q (q (ReplayFast.packedGroup 6 0x6ac01f873d018100061eb81ab007e00242dd877f0f02002c001800506f2409c69e89750e7a07144ae819b06fa2ffc181803b02d60b6400a81330b92000400e84970f32298421d85e5082e00ac64e82b703da38e200ec005026617241eb8003060e002c272840514c2157489480f7043e0ac401f8023006e127c433400183561254000912d05f203e2004c3d7007e00242db87830b9e00c400e895d06061a6200ec031001203840e385cf0f0616dc00e83d7007e0a8400385f5008a14fc1dd8041066632c41054041a50228244fc839f13f500c61eb8031000e01141bc403180121e0c4ae803b01c20c1c00e80c280570554a1c814d1f11008e2b581511afe36341948a52803b0654004401580fa066a004c785001e00140d58003007e1cdc3bf8029038e071418383d707aa0de48138d3d236e2ffc2c0857b05b2007401185910a1a1d7400485e7101e1b5400a402382d610aa00ec005005207140d58003001e0f548db82d902d615ec2c0877f0e6e2ffc69e902706f20f5c18381c7007e1644286842b0eba40c42f380370daa0054485800980123a0a00ac16d083612fc031840b00b6117c11a400f800a000c00583d7005207140e3830d0e6e0c3c02280308017000c1eb8045000e0ddc01f800506060c3416d82e303561e142dd800b0cc6101c3b8850d001e169c01183f90c3a09dc1ca862d046a3014112400f87ae0114003803f00161e1418185bb0cc6000c1bb850d000a0b8c0d585ad001e005416284e0802b0c3c1868f3709c9003e1eb8045000e00fc255842f000a000c187830d05c606ac00081b9058a12e40e3852502f9002e00183d7008a001c1bb83750f0a16ec01f8303095616241ea877b0a6e002c25b84bf07ae011400380a90a76149c002830f061a000c17081ab007e0bc41fc804f08fa0dec2d683730335002e3c283d500060f5c022800706ee1dec38c8527000a0c3c18682e303560bc4005861d04ed002e022800307ae001c1bb87850b7600fc1ba83030956162407a8003000a0b841eb8045000e09140d583d506ee1e143bd8527061a0c3c178803f07f214ec16d80090016003a004c009007d003e00183d7008a001c12285270f0a16ec1bb8375007e001418183d5061e0c34178809b08fa1adc000400b9fd20dcc0f5834d03a5002671e82631b3500161eb801d000a0024158803f09c651949fe83cf02320e92004c03f003a002c00282b109c6003c01f80f50e020022007c465093a0034380803f03d201e2005c0050562007401f80d10ce603d4271846512ba17dc20883ce800b00ac00e803f09c6000c00580f500820054172800f1f7215ac00294e702290106005803f0ac60102002c077061200141318dc88083000c015800700160ddc1ea801d007e138c1f182f10a4e14a42ab87850ef610bc87c819a801700fc1ea801d0006409c2af800b0096527c132400b83924c042aa818109c6142c251915100160104922402b803a00fc271806b08ca1594106401d800600fc00e83d5008a1a441bc401d8052000c01f8007003a05ac844802b04a100e612c8037073900ae84484a30082002c2ba8737094a001c1b883750af60c0c2848051260214342f39244803b001c0018737007e138c00e83af06fa00ac9fe8022805716a40a38508804700fc1588eff074900760018737007e138c1ea837d07c63b0c2d482b127fa0e92002c20900ed000600084231b29000e1ea802b007e000c02e801c8007000c002803f005600342fd801d07aa12bc07d400380060f540028023003a00ac0f2803b007e0f5c07a80150156010c02980770e4600e4308821f03aa0ccc16f8395049219942538bf680a73ee430d88d117ee0a7c21884a6808700fc00183d7004600ac0f280f503a2184430d80770e4600e66cb82631c7100ae002801d002a008c00183d701560f5401f80070bda011c015801f07ee3172015c03f084e04f4336401d800a000c01c803f07ae000c00e83d50bda0014015809d003e1c1a015c03f07ae000c00e83d50bda0e6c4f0401d807e140400e800507aa0f5c001803f01ea00ec01583230073007c5a5809d188d00ae6c582631c5d007e01f867301e900760da803e800b008c1eb8003007e00a400f83e5000a0f847ef81c7038a00ac280803116c200740914031807e40c43ae82b117720e92015c00500561dfc1ea83d7000600fc00385ed016600c402a8174806300fc00283d700060f542f6877f064100160018023007e007c1f2908900521dfc1ea83d7002a00140e2803900622fdc2f640398efe0054002803f0a0200e2002c0050d1d00e600a8003004600fc00f83e521121dfc01483d507ae071c0e2830d006200e4a318d6b17ee05ca01cc03f093200e2015c02b14c500e61788bb91fce10240cd4031807e04f40c784c9084e001a015c9e10006008c01f801f0efe0054032803707c2153c81880cf0e4e214c424834d1f9a30d48b68fc4803f1dfc011800307ae0f5401f802b0096105c84480430072001c213801f0062014c0d4403197ee063c09e8320803f00fc011802b00960f5c0018039000e109c05980430062105c844877f07aa01545fb8191031e007c09e813e80ab057c5bc4039806200ac0118003007e00e402a8037095a40c202ac03f00aa010c3bf83d517ee064400f813f00bb04f4264405594c600fc011802b00a6) (ReplayFast.packedGroup 5 0x662015c001149100a600089fc804b000453940238002278a00fc001146d007638d813d2161006e1ab8096801f00043c68001009a1df4007809313d9003e3be800f07820d1c09f400f802a18e400783891cd6191c0f8834700360054049834f06ae00741598e110452088c1168b471bd238146b3858d00ae00bc368807118fa4ffa00ec2bd1c65006e0008015001e1df400f835d003a0f3401190930d2a266c00d402389aa1534078401d803a00943988e6b0c8e4d1c6328023058200cc15490010c81008e7198e11004500961e08023a05a3b4a00fc0010efa024c1a38b4901060d5c557401d8c720052007c00f0efa007c00e8567002d007e00c80171c52399a007c01d002e024c0078b630326391200ec001002e16fc00c8015012618e426a924b12ca213c43583470d9e4e9409f401980023be2007c0011df2003c0c980171da61d142dd813d0e3640ec71493770ba23ccc72f81a51de21b9c3808d2c802f000402640158002312a007c00126d5003600081a0801700045094009800200d2003c0010f150016000878c8007067c000c03f00020f5401280050f06000c1bc91b7015a14cc00287830006000401283d5236e47841bc80ad0e6e47243bf83d7007e0a0c912813b29b6152c2e28f8f062a30345d68038800b00fc000802507ae0f5400280e10b9e174c0408195062e184c109803c800b00fc000802507aa000c3c283790e7a25d41be819b015a001404283ff0ef500160008025000600fc1eb83d506f20a0c32e821d03ed000601f800107f20014003894307b6536c05285a30ba6123a003c005007e00041fc8515056200a4004800b07f2001c35f84c5079d00260028197007e00041fc85150052257416482b1007e0fe400683a5009648cc0e885df00110036014803f0c364be40e8800d001100160008005007e0fe40148003002a003c00b86cd07ae0f543c28303204e25d4467819b03fe33142ef92f90819005e00183d506f100560018001005206ac01f804718de16541ea825b0f09002e01f80010591001601f80e10bd60012004c685000d00061ea803f0002011c00480030b6e1e0c0708781032e06542e885cf038e31bc1ed856d014a0054740800a802b00fc28383d70b120e442788667008a08ca005c03f0006536c6378047084e06543c087830b6e0f5c2bf86c1003e197ca6486db047900260058307038e00240008047035600fc2138c6f0b2a141ca6d80c106f215fc2bc8293008a00541eb8197032a174c2e88141002e189c35780c6802b00fc000804703561bec00487848017000402383d7007e138c8b5851118de0f6ca6d943102720062004c001008e)) (q (ReplayFast.packedGroup 4 0x7c01580210046005c014800121421f14770800908a2151c37080f702220ac42cc85608013001c010800300121df401240098006001c010803f003e008c00081bf0056005c01483a70e2204b485087c70fee0b4419581d700120b8c412929b0e7a00c42db803b0d621c942a1854d0562005427694d5018a0b2c23193e701aa009a004c6370c72031400a4007800e003400c8093067e27c2003c01b0126000c0068019032600e40b0838b06aa002401b94c310524a2c404880b0a26147442a8885104a001c392834f0dc2397c3be94d513de4ebc158400d801e024c006870d13e1003e0068093028a27c2006c093068e0d3c1ab89df1cbe407404b40078c6e18e42548014800b1df4001c0070006005c04989ed000a00641208033077e4b8c098800d13be0d1c00b400d8472033404985bb0e364ddc34a8f4f006e010442487e5257a0aaa002c017012627b4452800f06ba0014398800d0aba010c041803505621a5402286550312007476586a70d4a0bac0169273002101162c685490126463c427886b058600249b980f7006e219c39182d480873b7400b4041915a3aac00a8f4d056100060008048807f00049be403d800201ba01dc00100b1008600080208073000477340378002259201ac001133500ce0008dc080630004464402f8002) (q (ReplayFast.packedGroup 2 0x2c3bb863b057638e48ca8e3e8003001c010800d0132008c0018005004a007c1a98097007a000400483bd080204d438d80311e52004c02f8ade801b001c00b802f000a00240038021203a00f2002c007000a0082004c0070056076c003802b001a00241a5800a801b001c00180210efa00f2004c007007e) (ReplayFast.packedGroup 0 0x12001c0108005004a003400f8353012e00f49bb86e70002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31120 : (runProg 6 (evenMask 217) (s31120,get4 s31120 0) p31120).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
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
  have Z2193 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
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
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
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
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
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
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [40] 0 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6581 := (m.poolC false [29, 51] [40] 0 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h23 h28 h30 h56 h60 h64 h72 h78 h80 h87 h94 h120 h124 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u92 := (R u28 Z1413 28)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s31120 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3595,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u28 Z997 28),(R (R Z4777 u8 8) u72 72),(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z1777,Z5483,Z1777,Z1777⟩,⟨(R u49 Z2527 49),Z7510,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z177,Z3869,Z177,Z177⟩,⟨(R Z1146 u94 94),(R (R Z4875 u8 8) u72 72),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1982,Z6002,Z1982,Z1982⟩,⟨Z2777,(R (R Z7789 u30 30) u94 94),Z2777,Z2777⟩⟩,⟨⟨Z478,Z4084,Z478,Z478⟩,⟨Z1316,Z5015,Z1316,Z1316⟩,⟨Z2201,Z6466,Z2201,Z2201⟩,(R Z2995 u124 124)⟩,⟨⟨(R Z748 u16 16),Z4516,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1517 u94 94),Z5236,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2324 109),Z6959,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u128 Z3300 128)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3656,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1021,(R (R Z4802 u8 8) u72 72),Z1021,Z1021⟩,⟨Z1837,Z5611,Z1837,Z1837⟩,⟨Z2600,(R (R Z7600 u30 30) u94 94),Z2600,Z2600⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z3975 u8 8) u72 72),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u23 Z1163 23),(R Z4905 u78 78),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2017,Z6082,Z2017,Z2017⟩,(R u56 (R u23 Z2797 23) 56)⟩,⟨⟨(R u43 Z516 43),(R Z4140 u78 78),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1360,(R Z5077 u78 78),Z1360,Z1360⟩,⟨(R u107 Z2226 107),(R (R Z6582 u30 30) u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u60 (R u28 Z3056 28) 60)⟩,⟨⟨(R u80 (R (R Z829 u72 72) u78 78) 80),Z4616,(R u80 (R (R Z829 u72 72) u78 78) 80),(R u80 (R (R Z829 u72 72) u78 78) 80)⟩,⟨(R u23 Z1586 23),Z5267,(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u109 Z2356 109),Z7047,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3735,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1076,(R (R Z4833 u8 8) u72 72),Z1076,Z1076⟩,⟨Z1879,Z5685,Z1879,Z1879⟩,⟨(R (R Z2675 u120 120) u124 124),Z7662,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R (R Z4003 u8 8) u72 72),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u56 Z1216 56),Z4936,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2049,Z6206,Z2049,Z2049⟩,(R u56 Z2852 56)⟩,⟨⟨Z559,Z4208,Z559,Z559⟩,⟨(R u28 Z1416 28),(R Z5127 u78 78),(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨(R u43 Z2244 43),Z6682,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u109 Z3151 109)⟩,⟨⟨Z921,(R (R Z4736 u8 8) u72 72),Z921,Z921⟩,⟨Z1617,Z5362,Z1617,Z1617⟩,⟨(R Z2456 u64 64),Z7216,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3811,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1108,(R (R Z4853 u8 8) u72 72),Z1108,Z1108⟩,⟨(R u109 Z1931 109),Z5766,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2719 113),(R (R Z7700 u30 30) u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R (R Z4031 u8 8) u72 72),(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨Z1286,Z4983,Z1286,Z1286⟩,⟨(R (R Z2099 u72 72) u120 120),(R (R Z6368 u30 30) u94 94),(R (R Z2099 u72 72) u120 120),(R (R Z2099 u72 72) u120 120)⟩,Z2946⟩,⟨⟨(R u45 Z634 45),Z4424,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1487 u30 30),(R Z5177 u78 78),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u45 Z2300 45),Z6824,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R Z3232 u64 64)⟩,⟨⟨Z971,(R (R (R Z4757 u8 8) u72 72) u78 78),Z971,Z971⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5442,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2508 113),(R (R Z7425 u30 30) u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3615,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1001,(R (R Z4783 u8 8) u72 72),Z1001,Z1001⟩,⟨Z1781,Z5501,Z1781,Z1781⟩,⟨(R u49 Z2532 49),(R (R Z7536 u30 30) u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z187,Z3876,Z187,Z187⟩,⟨(R u23 Z1151 23),(R (R Z4882 u8 8) u72 72),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1986,Z6032,Z1986,Z1986⟩,⟨(R Z2781 u120 120),Z7808,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z489,Z4092,Z489,Z489⟩,⟨(R u28 Z1323 28),Z5034,(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨Z2205,Z6476,Z2205,Z2205⟩,Z2999⟩,⟨⟨(R u80 Z755 80),Z4550,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u23 Z1574 23),Z5242,(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u109 Z2328 109),Z6979,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u128 (R Z3313 u124 124) 128)⟩⟩,⟨⟨⟨Z35,Z3683,Z35,Z35⟩,⟨Z1028,(R (R Z4806 u8 8) u72 72),Z1028,Z1028⟩,⟨Z1853,Z5638,Z1853,Z1853⟩,⟨(R u113 Z2605 113),Z7609,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z3980 u8 8) u72 72) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u23 Z1168 23),(R Z4910 u78 78),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2022,Z6110,Z2022,Z2022⟩,(R Z2834 u120 120)⟩,⟨⟨(R u43 Z525 43),(R Z4152 u78 78),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1371,(R Z5086 u78 78),Z1371,Z1371⟩,⟨(R u107 Z2230 107),(R (R Z6590 u30 30) u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4644,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u23 Z1590 23),Z5276,(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u109 Z2361 109),Z7092,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3758,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1090 u87 87),(R (R Z4839 u8 8) u72 72),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1885,Z5701,Z1885,Z1885⟩,⟨(R (R Z2680 u120 120) u124 124),Z7673,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4010 u8 8) u72 72),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R (R (R Z1250 u72 72) u87 87) u120 120),Z4951,(R (R (R Z1250 u72 72) u87 87) u120 120),(R (R (R Z1250 u72 72) u87 87) u120 120)⟩,⟨Z2054,Z6304,Z2054,Z2054⟩,(R (R u56 Z2861 56) u64 64)⟩,⟨⟨(R u28 Z579 28),Z4236,(R u28 Z579 28),(R u28 Z579 28)⟩,⟨(R u28 Z1421 28),(R Z5133 u78 78),(R u28 Z1421 28),(R u28 Z1421 28)⟩,⟨(R u60 (R u43 Z2248 43) 60),Z6745,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨Z926,(R (R Z4741 u8 8) u72 72),Z926,Z926⟩,⟨(R Z1623 u87 87),Z5373,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7229 u30 30) u94 94),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3826,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1124,(R (R Z4859 u8 8) u72 72),Z1124,Z1124⟩,⟨Z1946,Z5777,Z1946,Z1946⟩,⟨Z2731,(R (R Z7770 u30 30) u94 94),Z2731,Z2731⟩⟩,⟨⟨Z429,(R (R Z4043 u8 8) u72 72),Z429,Z429⟩,⟨Z1296,Z4990,Z1296,Z1296⟩,⟨(R u45 (R u43 Z2113 43) 45),Z6386,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,(R u60 Z2960 60)⟩,⟨⟨(R u109 Z663 109),Z4448,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R Z1491 u30 30),Z5197,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u45 Z2311 45),(R (R Z6850 u30 30) u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3237⟩,⟨⟨(R Z984 u87 87),(R (R (R Z4761 u8 8) u72 72) u78 78),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1742,Z5448,Z1742,Z1742⟩,⟨(R u113 Z2512 113),(R (R Z7453 u30 30) u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3620,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1005,(R (R Z4788 u8 8) u72 72),Z1005,Z1005⟩,⟨(R u43 Z1801 43),Z5590,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2552 113),Z7570,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z192 u72 72),Z3881,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u23 Z1155 23),(R (R Z4888 u8 8) u72 72),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z1991,Z6052,Z1991,Z1991⟩,⟨Z2785,Z7819,Z2785,Z2785⟩⟩,⟨⟨Z501,Z4116,Z501,Z501⟩,⟨Z1343,Z5056,Z1343,Z1343⟩,⟨(R u43 Z2213 43),Z6486,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u60 (R u43 Z3009 43) 60)⟩,⟨⟨(R u80 Z809 80),Z4568,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1578,Z5250,Z1578,Z1578⟩,⟨(R u45 Z2332 45),(R (R Z7001 u30 30) u94 94),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3710,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1037 u92 92),(R (R Z4812 u8 8) u72 72),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1863,Z5658,Z1863,Z1863⟩,⟨(R u113 Z2616 113),Z7641,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z244,(R (R Z3989 u8 8) u72 72),Z244,Z244⟩,⟨(R u23 Z1174 23),(R Z4919 u78 78),(R u23 Z1174 23),(R u23 Z1174 23)⟩,⟨Z2035,Z6138,Z2035,Z2035⟩,(R (R Z2838 u87 87) u120 120)⟩,⟨⟨(R u107 Z545 107),(R Z4166 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1401,(R Z5115 u78 78),Z1401,Z1401⟩,⟨(R u107 Z2235 107),Z6614,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u109 Z3134 109)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4688,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1601,Z5301,Z1601,Z1601⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7137 u30 30) u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3413⟩⟩,⟨⟨⟨Z87,Z3762,Z87,Z87⟩,⟨Z1095,(R (R Z4843 u8 8) u72 72),Z1095,Z1095⟩,⟨Z1889,Z5712,Z1889,Z1889⟩,⟨(R u49 Z2687 49),Z7679,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u23 Z317 23),(R (R Z4020 u8 8) u72 72),(R u23 Z317 23),(R u23 Z317 23)⟩,⟨Z1254,Z4957,Z1254,Z1254⟩,⟨(R u56 Z2061 56),Z6330,(R u56 Z2061 56),(R u56 Z2061 56)⟩,(R (R u56 Z2866 56) u64 64)⟩,⟨⟨(R u80 Z596 80),Z4276,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u60 (R u28 Z1428 28) 60),(R Z5139 u78 78),(R u60 (R u28 Z1428 28) 60),(R u60 (R u28 Z1428 28) 60)⟩,⟨(R u60 (R u43 Z2252 43) 60),(R (R Z6784 u30 30) u94 94),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,(R u128 Z3185 128)⟩,⟨⟨Z932,(R (R Z4746 u8 8) u72 72),Z932,Z932⟩,⟨(R u80 Z1659 80),Z5381,(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u128 (R u80 Z2480 80) 128),(R (R Z7259 u30 30) u94 94),(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,Z3489⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3854,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1131,(R (R Z4863 u8 8) u72 72),Z1131,Z1131⟩,⟨Z1962,Z5855,Z1962,Z1962⟩,⟨(R u56 Z2748 56),(R (R Z7774 u30 30) u94 94),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4047 u8 8) u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1304,Z4994,Z1304,Z1304⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6416 u30 30) u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2979⟩,⟨⟨(R Z693 u16 16),Z4476,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1506,Z5209,Z1506,Z1506⟩,⟨(R u109 Z2315 109),(R (R Z6892 u30 30) u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u128 Z3242 128)⟩,⟨⟨Z989,(R (R (R Z4767 u8 8) u72 72) u78 78),Z989,Z989⟩,⟨Z1768,Z5456,Z1768,Z1768⟩,⟨(R u113 Z2516 113),(R (R Z7457 u30 30) u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3559⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3639,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u28 Z1009 28),(R (R Z4797 u8 8) u72 72),(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨(R u107 Z1827 107),Z5600,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2556 113),Z7586,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3885,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u23 Z1159 23),(R (R Z4896 u8 8) u72 72),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z1995,(R (R Z6068 u30 30) u94 94),Z1995,Z1995⟩,⟨(R u56 (R u23 Z2791 23) 56),Z7835,(R u56 (R u23 Z2791 23) 56),(R u56 (R u23 Z2791 23) 56)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4126 u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R (R Z1356 u92 92) u94 94),(R Z5063 u78 78),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u43 Z2222 43),(R (R Z6574 u30 30) u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u80 (R (R Z824 u72 72) u78 78) 80),Z4588,(R u80 (R (R Z824 u72 72) u78 78) 80),(R u80 (R (R Z824 u72 72) u78 78) 80)⟩,⟨Z1582,Z5257,Z1582,Z1582⟩,⟨(R u45 Z2336 45),(R (R Z7005 u30 30) u94 94),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3716,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1042,(R (R Z4829 u8 8) u72 72),Z1042,Z1042⟩,⟨Z1873,Z5667,Z1873,Z1873⟩,⟨(R u60 (R u56 Z2645 56) 60),(R (R Z7655 u30 30) u94 94),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z272,(R (R Z3999 u8 8) u72 72),Z272,Z272⟩,⟨(R u23 Z1206 23),Z4924,(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z2044,Z6160,Z2044,Z2044⟩,(R u56 Z2844 56)⟩,⟨⟨(R u107 Z554 107),(R Z4184 u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1410 u92 92),(R Z5119 u78 78),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2239 107),Z6664,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u109 Z3143 109)⟩,⟨⟨Z906,Z4732,Z906,Z906⟩,⟨Z1608,Z5343,Z1608,Z1608⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7149,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3769,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1101,(R (R Z4849 u8 8) u72 72),Z1101,Z1101⟩,⟨(R u109 Z1918 109),Z5738,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2712 113),Z7685,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R (R Z4027 u8 8) u72 72),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨Z1278,Z4965,Z1278,Z1278⟩,⟨Z2077,Z6352,Z2077,Z2077⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z615 u92 92),Z4308,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u60 (R u28 Z1433 28) 60),(R Z5152 u78 78),(R u60 (R u28 Z1433 28) 60),(R u60 (R u28 Z1433 28) 60)⟩,⟨(R u107 Z2273 107),Z6795,(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u128 Z3196 128)⟩,⟨⟨(R u23 Z941 23),(R (R (R Z4752 u8 8) u72 72) u78 78),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1678,Z5431,Z1678,Z1678⟩,⟨(R u49 Z2496 49),Z7400,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3498⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3861,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1140,(R (R Z4869 u8 8) u72 72),Z1140,Z1140⟩,⟨Z1976,Z5984,Z1976,Z1976⟩,⟨Z2759,(R (R Z7783 u30 30) u94 94),Z2759,Z2759⟩⟩,⟨⟨Z466,Z4062,Z466,Z466⟩,⟨(R u28 Z1309 28),Z5007,(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨Z2176,Z6440,Z2176,Z2176⟩,Z2991⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4496,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R Z1513 u94 94),Z5216,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2320 109),Z6934,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3255⟩,⟨⟨Z993,(R (R Z4772 u8 8) u72 72),Z993,Z993⟩,⟨Z1772,Z5473,Z1772,Z1772⟩,⟨(R u113 Z2521 113),Z7475,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3596,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u28 Z998 28),(R (R Z4778 u8 8) u72 72),(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z1778,Z5489,Z1778,Z1778⟩,⟨(R u49 Z2528 49),(R (R Z7513 u30 30) u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z181,Z3873,Z181,Z181⟩,⟨(R Z1147 u94 94),(R (R Z4876 u8 8) u72 72),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1983,Z6010,Z1983,Z1983⟩,⟨Z2778,(R (R Z7791 u30 30) u94 94),Z2778,Z2778⟩⟩,⟨⟨Z480,Z4088,Z480,Z480⟩,⟨Z1317,Z5016,Z1317,Z1317⟩,⟨Z2202,Z6470,Z2202,Z2202⟩,(R Z2996 u124 124)⟩,⟨⟨(R Z749 u16 16),Z4536,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1518,Z5237,Z1518,Z1518⟩,⟨(R u109 Z2325 109),(R (R Z6962 u30 30) u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u128 Z3306 128)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3658,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1022,(R (R Z4803 u8 8) u72 72),Z1022,Z1022⟩,⟨Z1840,Z5612,Z1840,Z1840⟩,⟨(R u113 Z2602 113),(R (R Z7601 u30 30) u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z3976 u8 8) u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u23 Z1164 23),(R Z4906 u78 78),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2018,Z6086,Z2018,Z2018⟩,(R u23 Z2807 23)⟩,⟨⟨(R u43 Z519 43),(R Z4142 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u28 Z1361 28),(R Z5078 u78 78),(R u28 Z1361 28),(R u28 Z1361 28)⟩,⟨(R u107 Z2227 107),(R (R Z6584 u30 30) u94 94),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u60 (R u28 Z3067 28) 60)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4620,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u23 Z1587 23),Z5269,(R u23 Z1587 23),(R u23 Z1587 23)⟩,⟨(R u109 Z2357 109),Z7076,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3737,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1077,(R (R Z4836 u8 8) u72 72),Z1077,Z1077⟩,⟨Z1880,Z5692,Z1880,Z1880⟩,⟨(R (R Z2676 u120 120) u124 124),Z7663,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R (R Z4004 u8 8) u72 72),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R u56 Z1219 56),Z4940,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2050,Z6214,Z2050,Z2050⟩,(R u56 Z2853 56)⟩,⟨⟨Z565,Z4220,Z565,Z565⟩,⟨(R u60 (R u28 Z1417 28) 60),(R Z5128 u78 78),(R u60 (R u28 Z1417 28) 60),(R u60 (R u28 Z1417 28) 60)⟩,⟨(R u60 (R u43 Z2245 43) 60),Z6690,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,Z3153⟩,⟨⟨Z922,(R (R Z4738 u8 8) u72 72),Z922,Z922⟩,⟨(R Z1619 u87 87),Z5365,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R Z2457 u16 16),(R (R Z7218 u30 30) u94 94),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3813,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1111,(R (R Z4854 u8 8) u72 72),Z1111,Z1111⟩,⟨(R u109 Z1936 109),Z5767,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2720 113),(R (R Z7701 u30 30) u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z4032 u8 8) u72 72),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1287,Z4985,Z1287,Z1287⟩,⟨(R (R Z2100 u72 72) u120 120),Z6372,(R (R Z2100 u72 72) u120 120),(R (R Z2100 u72 72) u120 120)⟩,(R u60 Z2949 60)⟩,⟨⟨(R u109 Z657 109),Z4430,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1488 u30 30),(R Z5185 u78 78),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u45 Z2301 45),Z6827,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R Z3234 u64 64)⟩,⟨⟨Z972,(R (R (R Z4758 u8 8) u72 72) u78 78),Z972,Z972⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5443,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2509 113),Z7429,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3616,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1002,(R (R Z4784 u8 8) u72 72),Z1002,Z1002⟩,⟨Z1782,Z5502,Z1782,Z1782⟩,⟨(R u113 Z2549 113),Z7543,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z188 u72 72),Z3878,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u23 Z1152 23),(R (R Z4883 u8 8) u72 72),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z1988,Z6034,Z1988,Z1988⟩,⟨(R Z2782 u120 120),Z7809,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z495,Z4100,Z495,Z495⟩,⟨Z1327,Z5045,Z1327,Z1327⟩,⟨Z2206,Z6478,Z2206,Z2206⟩,(R u60 (R u43 Z3002 43) 60)⟩,⟨⟨(R u80 Z758 80),Z4556,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1575,Z5245,Z1575,Z1575⟩,⟨Z2329,(R (R Z6983 u30 30) u94 94),Z2329,Z2329⟩,(R u128 (R (R Z3315 u120 120) u124 124) 128)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3684,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1031,(R (R Z4807 u8 8) u72 72),Z1031,Z1031⟩,⟨Z1858,Z5645,Z1858,Z1858⟩,⟨(R u113 Z2612 113),Z7619,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z3983 u8 8) u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u23 Z1171 23),(R Z4911 u78 78),(R u23 Z1171 23),(R u23 Z1171 23)⟩,⟨Z2026,Z6120,Z2026,Z2026⟩,(R (R Z2835 u87 87) u120 120)⟩,⟨⟨(R u43 Z530 43),(R Z4156 u78 78),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1386,(R Z5089 u78 78),Z1386,Z1386⟩,⟨(R u107 Z2232 107),(R (R Z6592 u30 30) u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u45 Z3115 45)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4648,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1591,Z5284,Z1591,Z1591⟩,⟨(R u109 Z2363 109),(R (R Z7098 u30 30) u94 94),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3759,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1091 u87 87),(R (R Z4840 u8 8) u72 72),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1886,Z5707,Z1886,Z1886⟩,⟨Z2681,Z7674,Z2681,Z2681⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),(R (R Z4011 u8 8) u72 72),(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨(R (R (R Z1251 u72 72) u87 87) u120 120),Z4953,(R (R (R Z1251 u72 72) u87 87) u120 120),(R (R (R Z1251 u72 72) u87 87) u120 120)⟩,⟨(R u56 Z2055 56),(R (R Z6314 u30 30) u94 94),(R u56 Z2055 56),(R u56 Z2055 56)⟩,(R (R u56 Z2862 56) u64 64)⟩,⟨⟨(R Z587 u16 16),Z4246,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u60 (R u28 Z1422 28) 60),(R Z5136 u78 78),(R u60 (R u28 Z1422 28) 60),(R u60 (R u28 Z1422 28) 60)⟩,⟨(R u43 Z2249 43),Z6779,(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨Z927,(R (R Z4743 u8 8) u72 72),Z927,Z927⟩,⟨Z1625,Z5374,Z1625,Z1625⟩,⟨(R u128 Z2475 128),Z7236,(R u128 Z2475 128),(R u128 Z2475 128)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3829,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1125,(R (R Z4860 u8 8) u72 72),Z1125,Z1125⟩,⟨Z1950,Z5781,Z1950,Z1950⟩,⟨Z2734,(R (R Z7771 u30 30) u94 94),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4044 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1299,Z4991,Z1299,Z1299⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6401,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u60 Z2962 60)⟩,⟨⟨(R u109 Z664 109),Z4452,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1492,Z5200,Z1492,Z1492⟩,⟨(R u45 Z2312 45),(R (R Z6851 u30 30) u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u128 Z3238 128)⟩,⟨⟨(R Z985 u87 87),(R (R (R Z4762 u8 8) u72 72) u78 78),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1749,Z5449,Z1749,Z1749⟩,⟨(R u113 Z2513 113),(R (R Z7454 u30 30) u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3553⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3632,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u28 Z1006 28),(R (R Z4789 u8 8) u72 72),(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨(R u107 Z1815 107),Z5593,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2553 113),Z7573,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z193 u72 72),Z3882,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u23 Z1156 23),(R (R Z4889 u8 8) u72 72),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z1992,Z6054,Z1992,Z1992⟩,⟨(R Z2786 u120 120),Z7821,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z505,Z4120,Z505,Z505⟩,⟨Z1353,(R Z5060 u78 78),Z1353,Z1353⟩,⟨(R u43 Z2214 43),(R (R Z6498 u30 30) u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u43 Z3018 43)⟩,⟨⟨(R u80 Z810 80),Z4570,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1579,Z5251,Z1579,Z1579⟩,⟨(R u45 Z2333 45),(R (R Z7002 u30 30) u94 94),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3323⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3712,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1039 u92 92),(R (R Z4826 u8 8) u72 72),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1866,Z5661,Z1866,Z1866⟩,⟨(R u113 Z2617 113),(R (R Z7652 u30 30) u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z247,(R (R Z3992 u8 8) u72 72),Z247,Z247⟩,⟨Z1201,(R Z4920 u78 78),Z1201,Z1201⟩,⟨Z2038,Z6140,Z2038,Z2038⟩,(R Z2839 u87 87)⟩,⟨⟨(R u107 Z547 107),(R Z4168 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1407 u92 92),(R Z5116 u78 78),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2236 107),Z6620,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u109 Z3137 109)⟩,⟨⟨Z883,Z4692,Z883,Z883⟩,⟨Z1602,Z5302,Z1602,Z1602⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7139 u30 30) u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3418⟩⟩,⟨⟨⟨Z88,Z3763,Z88,Z88⟩,⟨Z1096,(R (R Z4844 u8 8) u72 72),Z1096,Z1096⟩,⟨Z1890,Z5715,Z1890,Z1890⟩,⟨(R u49 Z2688 49),Z7680,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u23 Z320 23),(R (R Z4024 u8 8) u72 72),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1255,Z4960,Z1255,Z1255⟩,⟨(R u56 Z2063 56),Z6332,(R u56 Z2063 56),(R u56 Z2063 56)⟩,(R u49 Z2902 49)⟩,⟨⟨(R u80 Z602 80),Z4284,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R u60 (R u28 Z1429 28) 60),(R Z5143 u78 78),(R u60 (R u28 Z1429 28) 60),(R u60 (R u28 Z1429 28) 60)⟩,⟨(R u107 Z2269 107),Z6788,(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u128 Z3186 128)⟩,⟨⟨Z933,(R (R Z4749 u8 8) u72 72),Z933,Z933⟩,⟨(R u128 Z1660 128),Z5388,(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u128 (R u80 Z2481 80) 128),(R (R Z7261 u30 30) u94 94),(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,Z3491⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3858,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1133,(R (R Z4866 u8 8) u72 72),Z1133,Z1133⟩,⟨Z1972,Z5958,Z1972,Z1972⟩,⟨(R u56 Z2749 56),(R (R Z7777 u30 30) u94 94),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4048 u8 8) u72 72),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1305,Z4997,Z1305,Z1305⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6420,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2982⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4480,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1507,Z5210,Z1507,Z1507⟩,⟨(R u109 Z2316 109),Z6906,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u128 Z3244 128)⟩,⟨⟨Z990,(R (R Z4768 u8 8) u72 72),Z990,Z990⟩,⟨Z1769,Z5458,Z1769,Z1769⟩,⟨(R u113 Z2517 113),(R (R Z7458 u30 30) u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3560⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3641,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1016,(R (R Z4798 u8 8) u72 72),Z1016,Z1016⟩,⟨(R u107 Z1828 107),Z5603,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2557 113),(R (R Z7597 u30 30) u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3886,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u23 Z1160 23),(R (R Z4897 u8 8) u72 72),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2006,Z6070,Z2006,Z2006⟩,⟨(R u56 (R u23 Z2794 23) 56),Z7837,(R u56 (R u23 Z2794 23) 56),(R u56 (R u23 Z2794 23) 56)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4128 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1357 u92 92),(R Z5066 u78 78),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u43 Z2223 43),(R (R Z6576 u30 30) u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u107 Z3044 107)⟩,⟨⟨(R u80 (R (R Z825 u72 72) u78 78) 80),Z4592,(R u80 (R (R Z825 u72 72) u78 78) 80),(R u80 (R (R Z825 u72 72) u78 78) 80)⟩,⟨(R u23 Z1583 23),Z5258,(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u45 Z2337 45),(R (R Z7006 u30 30) u94 94),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3718,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u23 Z1044 23),(R (R Z4830 u8 8) u72 72),(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1875,Z5670,Z1875,Z1875⟩,⟨(R u60 (R u56 Z2646 56) 60),(R (R Z7656 u30 30) u94 94),(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨(R Z273 u8 8),(R (R Z4000 u8 8) u72 72),(R Z273 u8 8),(R Z273 u8 8)⟩,⟨(R u56 (R u23 Z1208 23) 56),Z4926,(R u56 (R u23 Z1208 23) 56),(R u56 (R u23 Z1208 23) 56)⟩,⟨Z2046,Z6186,Z2046,Z2046⟩,(R u56 Z2846 56)⟩,⟨⟨(R u107 Z556 107),(R Z4186 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1411 u92 92),(R Z5122 u78 78),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2240 107),Z6666,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u109 Z3145 109)⟩,⟨⟨Z907,(R (R (R Z4733 u8 8) u72 72) u78 78),Z907,Z907⟩,⟨Z1610,Z5347,Z1610,Z1610⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7159,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3773,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1102,(R (R Z4850 u8 8) u72 72),Z1102,Z1102⟩,⟨(R u109 Z1924 109),Z5741,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2713 113),(R (R Z7697 u30 30) u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z348 u72 72),(R (R Z4028 u8 8) u72 72),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1281,Z4979,Z1281,Z1281⟩,⟨Z2080,Z6354,Z2080,Z2080⟩,(R u113 Z2934 113)⟩,⟨⟨Z618,Z4340,Z618,Z618⟩,⟨(R u28 Z1434 28),(R Z5156 u78 78),(R u28 Z1434 28),(R u28 Z1434 28)⟩,⟨(R u107 Z2275 107),Z6801,(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u128 Z3198 128)⟩,⟨⟨(R u23 Z954 23),(R (R (R Z4753 u8 8) u72 72) u78 78),(R u23 Z954 23),(R u23 Z954 23)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5432,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2505 49),Z7406,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3500⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3863,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R Z1142 u94 94),(R (R Z4870 u8 8) u72 72),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1979,(R (R Z5994 u30 30) u94 94),Z1979,Z1979⟩,⟨Z2768,(R (R Z7784 u30 30) u94 94),Z2768,Z2768⟩⟩,⟨⟨Z471,Z4072,Z471,Z471⟩,⟨(R u28 Z1310 28),Z5010,(R u28 Z1310 28),(R u28 Z1310 28)⟩,⟨Z2177,(R (R Z6458 u30 30) u94 94),Z2177,Z2177⟩,Z2992⟩,⟨⟨Z724,Z4508,Z724,Z724⟩,⟨(R Z1514 u94 94),Z5217,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2321 109),(R (R Z6937 u30 30) u94 94),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3263⟩,⟨⟨(R u28 Z994 28),(R (R Z4773 u8 8) u72 72),(R u28 Z994 28),(R u28 Z994 28)⟩,⟨Z1774,Z5474,Z1774,Z1774⟩,⟨(R u49 Z2523 49),Z7476,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3613,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z999,(R (R Z4779 u8 8) u72 72),Z999,Z999⟩,⟨Z1779,Z5494,Z1779,Z1779⟩,⟨(R u49 Z2529 49),(R (R Z7531 u30 30) u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z182,Z3874,Z182,Z182⟩,⟨(R u23 Z1149 23),(R (R Z4878 u8 8) u72 72),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1984,Z6018,Z1984,Z1984⟩,⟨Z2779,(R (R Z7792 u30 30) u94 94),Z2779,Z2779⟩⟩,⟨⟨Z483,Z4089,Z483,Z483⟩,⟨(R u28 Z1321 28),Z5019,(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨Z2203,Z6472,Z2203,Z2203⟩,Z2997⟩,⟨⟨(R u80 Z752 80),Z4545,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1572,Z5239,Z1572,Z1572⟩,⟨(R u109 Z2326 109),(R (R Z6973 u30 30) u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u128 (R (R Z3311 u120 120) u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3670,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1025,(R (R Z4804 u8 8) u72 72),Z1025,Z1025⟩,⟨Z1841,Z5615,Z1841,Z1841⟩,⟨(R u113 Z2603 113),(R (R Z7602 u30 30) u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z3978 u8 8) u72 72) u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u23 Z1166 23),(R Z4908 u78 78),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2020,Z6090,Z2020,Z2020⟩,Z2827⟩,⟨⟨(R u43 Z521 43),(R Z4144 u78 78),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u28 Z1362 28),(R Z5080 u78 78),(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨(R u107 Z2228 107),(R (R Z6586 u30 30) u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4628,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1588,Z5271,Z1588,Z1588⟩,⟨(R u109 Z2358 109),Z7079,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3739,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1088,(R (R Z4837 u8 8) u72 72),Z1088,Z1088⟩,⟨Z1882,Z5696,Z1882,Z1882⟩,⟨(R Z2677 u120 120),Z7664,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4008 u8 8) u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1238,Z4942,Z1238,Z1238⟩,⟨Z2051,Z6226,Z2051,Z2051⟩,(R u56 Z2856 56)⟩,⟨⟨(R u28 Z568 28),Z4224,(R u28 Z568 28),(R u28 Z568 28)⟩,⟨(R u28 Z1418 28),(R Z5130 u78 78),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u43 Z2246 43),Z6694,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3158⟩,⟨⟨Z923,(R (R Z4739 u8 8) u72 72),Z923,Z923⟩,⟨(R Z1620 u87 87),Z5366,(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7225,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3817,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1114,(R (R Z4857 u8 8) u72 72),Z1114,Z1114⟩,⟨Z1939,Z5773,Z1939,Z1939⟩,⟨(R u113 Z2725 113),(R (R Z7702 u30 30) u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z406,(R (R Z4041 u8 8) u72 72),Z406,Z406⟩,⟨Z1292,Z4986,Z1292,Z1292⟩,⟨(R (R Z2101 u72 72) u120 120),Z6380,(R (R Z2101 u72 72) u120 120),(R (R Z2101 u72 72) u120 120)⟩,(R u60 Z2958 60)⟩,⟨⟨(R u109 Z659 109),Z4432,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1489 u30 30),(R Z5186 u78 78),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 Z2309 45),Z6835,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R Z3235 u64 64)⟩,⟨⟨Z982,(R (R (R Z4759 u8 8) u72 72) u78 78),Z982,Z982⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5445,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2510 113),(R (R Z7435 u30 30) u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3618,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u28 Z1003 28),(R (R Z4786 u8 8) u72 72),(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨Z1784,Z5587,Z1784,Z1784⟩,⟨(R u113 Z2550 113),Z7554,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3879,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u23 Z1153 23),(R (R Z4884 u8 8) u72 72),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z1989,Z6046,Z1989,Z1989⟩,⟨(R Z2783 u120 120),Z7812,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z499,Z4104,Z499,Z499⟩,⟨Z1341,Z5049,Z1341,Z1341⟩,⟨(R u43 Z2210 43),Z6482,(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R u60 (R u43 Z3005 43) 60)⟩,⟨⟨Z764,Z4560,Z764,Z764⟩,⟨Z1576,Z5247,Z1576,Z1576⟩,⟨(R u45 Z2330 45),Z6988,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u128 (R (R Z3316 u120 120) u124 124) 128)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3707,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1034,(R (R Z4808 u8 8) u72 72),Z1034,Z1034⟩,⟨Z1861,Z5653,Z1861,Z1861⟩,⟨(R u113 Z2613 113),Z7620,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z3984 u8 8) u72 72),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u23 Z1172 23),(R Z4913 u78 78),(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨Z2028,Z6124,Z2028,Z2028⟩,(R (R Z2836 u87 87) u120 120)⟩,⟨⟨(R u43 Z531 43),(R Z4160 u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1397,(R Z5094 u78 78),Z1397,Z1397⟩,⟨(R u107 Z2233 107),(R (R Z6594 u30 30) u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u45 Z3121 45)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4656,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u23 Z1592 23),Z5291,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R Z2381 u78 78),Z7101,(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3760,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1093,(R (R Z4841 u8 8) u72 72),Z1093,Z1093⟩,⟨Z1887,Z5709,Z1887,Z1887⟩,⟨(R u49 Z2682 49),Z7675,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z300,(R (R Z4012 u8 8) u72 72),Z300,Z300⟩,⟨(R (R (R Z1252 u72 72) u87 87) u120 120),Z4954,(R (R (R Z1252 u72 72) u87 87) u120 120),(R (R (R Z1252 u72 72) u87 87) u120 120)⟩,⟨(R u56 Z2057 56),(R (R Z6316 u30 30) u94 94),(R u56 Z2057 56),(R u56 Z2057 56)⟩,(R (R u56 Z2864 56) u64 64)⟩,⟨⟨(R u80 Z592 80),Z4248,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R u60 (R u28 Z1423 28) 60),(R Z5137 u78 78),(R u60 (R u28 Z1423 28) 60),(R u60 (R u28 Z1423 28) 60)⟩,⟨(R u60 (R u43 Z2250 43) 60),Z6781,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z930,(R (R Z4744 u8 8) u72 72),Z930,Z930⟩,⟨(R u28 Z1630 28),Z5376,(R u28 Z1630 28),(R u28 Z1630 28)⟩,⟨(R u80 Z2476 80),(R (R Z7239 u30 30) u94 94),(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3467⟩⟩,⟨⟨⟨Z139,Z3830,Z139,Z139⟩,⟨Z1127,(R (R Z4861 u8 8) u72 72),Z1127,Z1127⟩,⟨Z1955,Z5830,Z1955,Z1955⟩,⟨(R u56 Z2736 56),(R (R Z7772 u30 30) u94 94),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4045 u8 8) u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1301,Z4992,Z1301,Z1301⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6404,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2965⟩,⟨⟨(R Z665 u78 78),Z4468,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1503,Z5201,Z1503,Z1503⟩,⟨(R u109 Z2313 109),(R (R Z6852 u30 30) u94 94),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u128 Z3239 128)⟩,⟨⟨Z986,(R (R (R Z4763 u8 8) u72 72) u78 78),Z986,Z986⟩,⟨Z1754,Z5452,Z1754,Z1754⟩,⟨(R u113 Z2514 113),(R (R Z7455 u30 30) u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3555⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3635,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u28 Z1007 28),(R (R Z4793 u8 8) u72 72),(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨(R u107 Z1818 107),Z5597,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2554 113),Z7576,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3883,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u23 Z1157 23),(R (R Z4892 u8 8) u72 72),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z1993,Z6056,Z1993,Z1993⟩,⟨Z2787,Z7833,Z2787,Z2787⟩⟩,⟨⟨(R Z506 u78 78),(R Z4122 u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R (R Z1354 u92 92) u94 94),(R Z5061 u78 78),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u43 Z2216 43),(R (R Z6570 u30 30) u94 94),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u80 Z813 80),Z4572,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u23 Z1580 23),Z5253,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u45 Z2334 45),(R (R Z7003 u30 30) u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3324⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3713,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1040 u92 92),(R (R Z4827 u8 8) u72 72),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1867,Z5662,Z1867,Z1867⟩,⟨Z2626,(R (R Z7653 u30 30) u94 94),Z2626,Z2626⟩⟩,⟨⟨Z267,(R (R Z3997 u8 8) u72 72),Z267,Z267⟩,⟨(R u23 Z1203 23),Z4921,(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z2041,Z6150,Z2041,Z2041⟩,(R u56 Z2841 56)⟩,⟨⟨(R u107 Z548 107),(R Z4170 u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1408 u92 92),(R Z5117 u78 78),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2237 107),Z6658,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u109 Z3139 109)⟩,⟨⟨Z904,Z4704,Z904,Z904⟩,⟨Z1604,Z5305,Z1604,Z1604⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7141 u30 30) u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3764,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1098,(R (R Z4847 u8 8) u72 72),Z1098,Z1098⟩,⟨(R u45 Z1892 45),Z5716,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2700 49),Z7682,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z341,(R (R Z4025 u8 8) u72 72),Z341,Z341⟩,⟨Z1275,Z4961,Z1275,Z1275⟩,⟨(R u56 Z2066 56),Z6334,(R u56 Z2066 56),(R u56 Z2066 56)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u80 Z604 80),Z4292,(R u80 Z604 80),(R u80 Z604 80)⟩,⟨(R u60 (R u28 Z1431 28) 60),(R Z5147 u78 78),(R u60 (R u28 Z1431 28) 60),(R u60 (R u28 Z1431 28) 60)⟩,⟨(R u107 Z2270 107),Z6789,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3189⟩,⟨⟨Z934,(R (R Z4750 u8 8) u72 72),Z934,Z934⟩,⟨(R u128 (R u80 Z1661 80) 128),Z5398,(R u128 (R u80 Z1661 80) 128),(R u128 (R u80 Z1661 80) 128)⟩,⟨(R u49 Z2490 49),(R (R Z7263 u30 30) u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3495⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3859,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1134,(R (R Z4867 u8 8) u72 72),Z1134,Z1134⟩,⟨Z1973,Z5972,Z1973,Z1973⟩,⟨(R u56 Z2750 56),(R (R Z7778 u30 30) u94 94),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z455,(R Z4052 u78 78),Z455,Z455⟩,⟨Z1306,Z5000,Z1306,Z1306⟩,⟨Z2155,Z6432,Z2155,Z2155⟩,Z2989⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4484,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1509,Z5211,Z1509,Z1509⟩,⟨(R u109 Z2317 109),(R (R Z6908 u30 30) u94 94),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u128 Z3246 128)⟩,⟨⟨(R u28 Z991 28),(R (R Z4769 u8 8) u72 72),(R u28 Z991 28),(R u28 Z991 28)⟩,⟨Z1770,Z5459,Z1770,Z1770⟩,⟨(R u113 Z2518 113),(R (R Z7459 u30 30) u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3561⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3652,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1018,(R (R Z4800 u8 8) u72 72),Z1018,Z1018⟩,⟨(R u107 Z1830 107),Z5606,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2558 113),(R (R Z7598 u30 30) u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3934,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u23 Z1161 23),(R (R Z4903 u8 8) u72 72),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2009,Z6072,Z2009,Z2009⟩,⟨(R u56 Z2795 56),Z7838,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4132 u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1358 u94 94),(R Z5072 u78 78),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u43 Z2224 43),(R (R Z6578 u30 30) u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u107 Z3045 107)⟩,⟨⟨(R u80 (R Z826 u78 78) 80),Z4600,(R u80 (R Z826 u78 78) 80),(R u80 (R Z826 u78 78) 80)⟩,⟨Z1584,Z5263,Z1584,Z1584⟩,⟨(R u45 Z2338 45),(R (R Z7007 u30 30) u94 94),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3719,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1051,(R (R Z4831 u8 8) u72 72),Z1051,Z1051⟩,⟨Z1876,Z5671,Z1876,Z1876⟩,⟨Z2664,(R (R Z7657 u30 30) u94 94),Z2664,Z2664⟩⟩,⟨⟨Z283,(R (R Z4001 u8 8) u72 72),Z283,Z283⟩,⟨(R u56 (R u23 Z1210 23) 56),Z4929,(R u56 (R u23 Z1210 23) 56),(R u56 (R u23 Z1210 23) 56)⟩,⟨Z2047,(R (R Z6198 u30 30) u94 94),Z2047,Z2047⟩,(R u56 Z2847 56)⟩,⟨⟨(R u107 Z557 107),(R Z4188 u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1412,(R Z5125 u78 78),Z1412,Z1412⟩,⟨(R u107 Z2241 107),Z6674,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u109 Z3147 109)⟩,⟨⟨Z908,(R (R Z4734 u8 8) u72 72),Z908,Z908⟩,⟨Z1611,Z5353,Z1611,Z1611⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7160,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3787,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1105,(R (R Z4851 u8 8) u72 72),Z1105,Z1105⟩,⟨(R u109 Z1925 109),Z5745,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2714 113),(R (R Z7698 u30 30) u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R Z4029 u8 8) u72 72),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1283,Z4980,Z1283,Z1283⟩,⟨Z2086,Z6356,Z2086,Z2086⟩,(R u113 Z2937 113)⟩,⟨⟨(R u45 Z622 45),Z4348,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1466,(R Z5166 u78 78),Z1466,Z1466⟩,⟨(R u107 Z2277 107),Z6802,(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R Z3209 u94 94)⟩,⟨⟨Z960,(R (R (R Z4755 u8 8) u72 72) u78 78),Z960,Z960⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5437,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2506 113),(R (R Z7414 u30 30) u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3501⟩⟩,⟨⟨⟨Z175,Z3866,Z175,Z175⟩,⟨(R Z1143 u94 94),(R (R Z4871 u8 8) u72 72),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1980,(R (R Z5996 u30 30) u94 94),Z1980,Z1980⟩,⟨Z2769,(R (R Z7787 u30 30) u94 94),Z2769,Z2769⟩⟩,⟨⟨Z472,Z4076,Z472,Z472⟩,⟨(R u28 Z1311 28),Z5011,(R u28 Z1311 28),(R u28 Z1311 28)⟩,⟨Z2178,(R (R Z6460 u30 30) u94 94),Z2178,Z2178⟩,(R Z2993 u124 124)⟩,⟨⟨(R Z746 u16 16),Z4512,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1515 u94 94),Z5221,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2322 109),Z6947,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u128 Z3293 128)⟩,⟨⟨Z995,(R (R Z4774 u8 8) u72 72),Z995,Z995⟩,⟨Z1775,Z5476,Z1775,Z1775⟩,⟨(R u49 Z2525 49),(R (R Z7503 u30 30) u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3614,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u28 Z1000 28),(R (R Z4782 u8 8) u72 72),(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨Z1780,Z5498,Z1780,Z1780⟩,⟨(R u49 Z2531 49),(R (R Z7535 u30 30) u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z183,Z3875,Z183,Z183⟩,⟨(R u23 Z1150 23),(R (R Z4881 u8 8) u72 72),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z1985,Z6030,Z1985,Z1985⟩,⟨Z2780,Z7805,Z2780,Z2780⟩⟩,⟨⟨Z488,Z4091,Z488,Z488⟩,⟨(R u28 Z1322 28),Z5020,(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨Z2204,Z6474,Z2204,Z2204⟩,(R Z2998 u124 124)⟩,⟨⟨(R u80 Z753 80),Z4547,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1573,Z5241,Z1573,Z1573⟩,⟨(R u109 Z2327 109),Z6974,(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u128 (R (R Z3312 u120 120) u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3680,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1027,(R (R Z4805 u8 8) u72 72),Z1027,Z1027⟩,⟨Z1850,Z5617,Z1850,Z1850⟩,⟨(R u113 Z2604 113),(R (R Z7603 u30 30) u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z231 65),(R (R (R Z3979 u8 8) u72 72) u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u23 Z1167 23),(R Z4909 u78 78),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2021,Z6094,Z2021,Z2021⟩,Z2830⟩,⟨⟨(R u43 Z522 43),(R Z4148 u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u28 Z1365 28),(R Z5081 u78 78),(R u28 Z1365 28),(R u28 Z1365 28)⟩,⟨(R u107 Z2229 107),(R (R Z6588 u30 30) u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3105⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4632,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u23 Z1589 23),Z5275,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u109 Z2360 109),Z7089,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3756,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1089 u87 87),(R (R Z4838 u8 8) u72 72),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1884,Z5700,Z1884,Z1884⟩,⟨(R (R Z2679 u120 120) u124 124),Z7665,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R (R Z4009 u8 8) u72 72),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R (R Z1249 u87 87) u120 120),Z4947,(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨(R u56 Z2052 56),Z6296,(R u56 Z2052 56),(R u56 Z2052 56)⟩,(R u56 Z2859 56)⟩,⟨⟨(R u28 Z573 28),Z4232,(R u28 Z573 28),(R u28 Z573 28)⟩,⟨(R u60 (R u28 Z1420 28) 60),(R Z5132 u78 78),(R u60 (R u28 Z1420 28) 60),(R u60 (R u28 Z1420 28) 60)⟩,⟨(R u43 Z2247 43),(R (R Z6722 u30 30) u94 94),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R Z3179 u64 64)⟩,⟨⟨Z924,(R (R Z4740 u8 8) u72 72),Z924,Z924⟩,⟨(R Z1622 u87 87),Z5372,(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7227,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3823,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1122,(R (R Z4858 u8 8) u72 72),Z1122,Z1122⟩,⟨Z1943,Z5774,Z1943,Z1943⟩,⟨(R u113 Z2726 113),(R (R Z7703 u30 30) u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4042 u8 8) u72 72),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1293,Z4989,Z1293,Z1293⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6382,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u60 Z2959 60)⟩,⟨⟨(R u109 Z660 109),Z4440,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R Z1490 u30 30),Z5196,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u45 Z2310 45),(R (R Z6848 u30 30) u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R Z3236 u64 64)⟩,⟨⟨(R Z983 u87 87),(R (R (R Z4760 u8 8) u72 72) u78 78),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1731,Z5446,Z1731,Z1731⟩,⟨(R u113 Z2511 113),Z7440,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3539⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3619,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u28 Z1004 28),(R (R Z4787 u8 8) u72 72),(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨(R u43 Z1789 43),Z5588,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2551 113),(R (R Z7569 u30 30) u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3880,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u23 Z1154 23),(R (R Z4887 u8 8) u72 72),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z1990,Z6048,Z1990,Z1990⟩,⟨(R Z2784 u120 120),Z7818,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z500,Z4115,Z500,Z500⟩,⟨Z1342,Z5050,Z1342,Z1342⟩,⟨(R u43 Z2212 43),Z6484,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u60 (R u43 Z3007 43) 60)⟩,⟨⟨Z776,Z4562,Z776,Z776⟩,⟨(R u23 Z1577 23),Z5248,(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u45 Z2331 45),Z6990,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3708,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1036 u92 92),(R (R Z4811 u8 8) u72 72),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1862,Z5655,Z1862,Z1862⟩,⟨(R u113 Z2614 113),(R (R Z7634 u30 30) u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z3988 u8 8) u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u23 Z1173 23),(R Z4916 u78 78),(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨Z2034,(R (R Z6134 u30 30) u94 94),Z2034,Z2034⟩,(R (R Z2837 u87 87) u120 120)⟩,⟨⟨(R u107 Z542 107),(R Z4162 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1399,(R Z5101 u78 78),Z1399,Z1399⟩,⟨(R u107 Z2234 107),(R (R Z6596 u30 30) u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3127⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4676,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1599,Z5298,Z1599,Z1599⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7109 u30 30) u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3403⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3761,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1094 u87 87),(R (R Z4842 u8 8) u72 72),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1888,Z5711,Z1888,Z1888⟩,⟨(R u49 Z2686 49),Z7678,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨(R u23 Z314 23),(R (R Z4016 u8 8) u72 72),(R u23 Z314 23),(R u23 Z314 23)⟩,⟨(R (R Z1253 u72 72) u120 120),Z4955,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2060,Z6318,Z2060,Z2060⟩,(R (R u56 Z2865 56) u64 64)⟩,⟨⟨Z593,Z4274,Z593,Z593⟩,⟨(R u60 (R u28 Z1426 28) 60),(R Z5138 u78 78),(R u60 (R u28 Z1426 28) 60),(R u60 (R u28 Z1426 28) 60)⟩,⟨(R u43 Z2251 43),Z6782,(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨Z931,(R (R Z4745 u8 8) u72 72),Z931,Z931⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5380,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u128 (R u80 Z2477 80) 128),(R (R Z7257 u30 30) u94 94),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,Z3488⟩⟩,⟨⟨⟨Z141,Z3831,Z141,Z141⟩,⟨Z1128,(R (R Z4862 u8 8) u72 72),Z1128,Z1128⟩,⟨Z1956,Z5846,Z1956,Z1956⟩,⟨(R u56 Z2745 56),(R (R Z7773 u30 30) u94 94),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4046 u8 8) u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1302,Z4993,Z1302,Z1302⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6414 u30 30) u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2978⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4470,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1504,Z5207,Z1504,Z1504⟩,⟨(R u109 Z2314 109),Z6869,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u128 Z3241 128)⟩,⟨⟨(R Z988 u87 87),(R (R (R Z4766 u8 8) u72 72) u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1756,Z5453,Z1756,Z1756⟩,⟨(R u113 Z2515 113),(R (R Z7456 u30 30) u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3557⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3637,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1008,(R (R Z4794 u8 8) u72 72),Z1008,Z1008⟩,⟨(R u107 Z1819 107),Z5598,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2555 113),(R (R Z7579 u30 30) u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3884,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u23 Z1158 23),(R (R Z4893 u8 8) u72 72),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z1994,(R (R Z6066 u30 30) u94 94),Z1994,Z1994⟩,⟨(R u56 Z2789 56),Z7834,(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4124 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R Z1355 u92 92) u94 94),(R Z5062 u78 78),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u43 Z2218 43),(R (R Z6572 u30 30) u94 94),(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u80 Z822 80),Z4586,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R u23 Z1581 23),Z5256,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u45 Z2335 45),(R (R Z7004 u30 30) u94 94),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3715,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1041 u92 92),(R (R Z4828 u8 8) u72 72),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1869,Z5664,Z1869,Z1869⟩,⟨Z2628,(R (R Z7654 u30 30) u94 94),Z2628,Z2628⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z3998 u8 8) u72 72),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u56 (R u23 Z1205 23) 56),Z4922,(R u56 (R u23 Z1205 23) 56),(R u56 (R u23 Z1205 23) 56)⟩,⟨Z2043,Z6156,Z2043,Z2043⟩,(R u56 Z2843 56)⟩,⟨⟨(R u107 Z551 107),(R Z4172 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1409 u92 92),(R Z5118 u78 78),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2238 107),Z6662,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u109 Z3141 109)⟩,⟨⟨Z905,Z4708,Z905,Z905⟩,⟨Z1605,Z5306,Z1605,Z1605⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7142 u30 30) u94 94),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3765,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1099,(R (R Z4848 u8 8) u72 72),Z1099,Z1099⟩,⟨Z1913,Z5731,Z1913,Z1913⟩,⟨(R u113 Z2708 113),Z7683,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z344,(R (R Z4026 u8 8) u72 72),Z344,Z344⟩,⟨Z1276,Z4964,Z1276,Z1276⟩,⟨Z2076,Z6338,Z2076,Z2076⟩,(R u113 Z2924 113)⟩,⟨⟨(R u80 Z609 80),Z4296,(R u80 Z609 80),(R u80 Z609 80)⟩,⟨(R u60 (R u28 Z1432 28) 60),(R Z5149 u78 78),(R u60 (R u28 Z1432 28) 60),(R u60 (R u28 Z1432 28) 60)⟩,⟨(R u107 Z2272 107),Z6794,(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u128 Z3195 128)⟩,⟨⟨Z936,(R (R (R Z4751 u8 8) u72 72) u78 78),Z936,Z936⟩,⟨(R u128 (R u80 Z1671 80) 128),Z5402,(R u128 (R u80 Z1671 80) 128),(R u128 (R u80 Z1671 80) 128)⟩,⟨(R u49 Z2492 49),Z7399,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3496⟩⟩,⟨⟨⟨Z165,Z3860,Z165,Z165⟩,⟨Z1137,(R (R Z4868 u8 8) u72 72),Z1137,Z1137⟩,⟨Z1975,Z5982,Z1975,Z1975⟩,⟨Z2754,(R (R Z7782 u30 30) u94 94),Z2754,Z2754⟩⟩,⟨⟨Z459,Z4056,Z459,Z459⟩,⟨Z1307,Z5002,Z1307,Z1307⟩,⟨Z2175,Z6436,Z2175,Z2175⟩,Z2990⟩,⟨⟨(R Z696 u30 30),Z4492,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1510,Z5214,Z1510,Z1510⟩,⟨(R u109 Z2319 109),Z6915,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3252⟩,⟨⟨Z992,(R (R Z4771 u8 8) u72 72),Z992,Z992⟩,⟨Z1771,Z5463,Z1771,Z1771⟩,⟨(R u113 Z2519 113),Z7468,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3654,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1019,(R (R Z4801 u8 8) u72 72),Z1019,Z1019⟩,⟨Z1833,Z5609,Z1833,Z1833⟩,⟨Z2575,(R (R Z7599 u30 30) u94 94),Z2575,Z2575⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z3974 u8 8) u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u23 Z1162 23),(R Z4904 u78 78),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2015,Z6074,Z2015,Z2015⟩,⟨(R u56 (R u23 Z2796 23) 56),Z7843,(R u56 (R u23 Z2796 23) 56),(R u56 (R u23 Z2796 23) 56)⟩⟩,⟨⟨Z512,(R Z4138 u78 78),Z512,Z512⟩,⟨(R (R Z1359 u92 92) u94 94),(R Z5076 u78 78),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u43 Z2225 43),(R (R Z6581 u30 30) u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R Z3047 u124 124)⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),Z4604,(R u80 (R (R Z827 u72 72) u78 78) 80),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨Z1585,Z5266,Z1585,Z1585⟩,⟨(R u45 Z2339 45),Z7025,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3733,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1067,(R (R Z4832 u8 8) u72 72),Z1067,Z1067⟩,⟨Z1877,Z5672,Z1877,Z1877⟩,⟨Z2670,(R (R Z7658 u30 30) u94 94),Z2670,Z2670⟩⟩,⟨⟨Z292,(R (R Z4002 u8 8) u72 72),Z292,Z292⟩,⟨(R u56 Z1214 56),Z4935,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2048,(R (R Z6200 u30 30) u94 94),Z2048,Z2048⟩,(R u56 Z2850 56)⟩,⟨⟨(R u107 Z558 107),Z4204,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u28 Z1414 28),(R Z5126 u78 78),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u43 Z2243 43),Z6678,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u109 Z3150 109)⟩,⟨⟨Z920,(R (R Z4735 u8 8) u72 72),Z920,Z920⟩,⟨Z1614,Z5358,Z1614,Z1614⟩,⟨Z2435,(R (R Z7193 u30 30) u94 94),Z2435,Z2435⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3810,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1107,(R (R Z4852 u8 8) u72 72),Z1107,Z1107⟩,⟨(R u109 Z1930 109),Z5746,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2718 113),(R (R Z7699 u30 30) u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),(R (R Z4030 u8 8) u72 72),(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨Z1284,Z4981,Z1284,Z1284⟩,⟨(R Z2096 u120 120),(R (R Z6366 u30 30) u94 94),(R Z2096 u120 120),(R Z2096 u120 120)⟩,Z2942⟩,⟨⟨(R u45 Z628 45),Z4364,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1477,(R Z5170 u78 78),Z1477,Z1477⟩,⟨(R u45 Z2299 45),(R (R Z6820 u30 30) u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3211⟩,⟨⟨Z970,(R (R (R Z4756 u8 8) u72 72) u78 78),Z970,Z970⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5438,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2507 113),Z7417,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3521⟩⟩,⟨⟨⟨Z176,Z3868,Z176,Z176⟩,⟨(R Z1145 u94 94),(R (R Z4874 u8 8) u72 72),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1981,Z5998,Z1981,Z1981⟩,⟨Z2770,(R (R Z7788 u30 30) u94 94),Z2770,Z2770⟩⟩,⟨⟨Z477,Z4080,Z477,Z477⟩,⟨Z1315,Z5013,Z1315,Z1315⟩,⟨Z2193,Z6464,Z2193,Z2193⟩,(R Z2994 u124 124)⟩,⟨⟨(R Z747 u16 16),Z4514,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1516 u94 94),Z5235,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2323 109),Z6955,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u128 Z3294 128)⟩,⟨⟨Z996,(R (R Z4775 u8 8) u72 72),Z996,Z996⟩,⟨Z1776,Z5481,Z1776,Z1776⟩,⟨(R u49 Z2526 49),Z7507,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3591⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31120 ok31120)
